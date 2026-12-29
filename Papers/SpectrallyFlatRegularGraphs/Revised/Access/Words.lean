import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Bases
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Probes
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Prices

/-! ## Linear binary orders with explicit encoding, decoding and concatenation -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

structure Tape (X : Type*) [AddCommGroup X] [Module Bit X] where
  width : ℕ
  link : X ≃ₗ[Bit] Word width

namespace Tape
variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]

def pack (m n : ℕ) : (Word m × Word n) ≃ₗ[Bit] Word (n+m) where
  toFun x := Fin.append x.2 x.1
  invFun z := (fun i => z (Fin.natAdd n i), fun j => z (Fin.castAdd m j))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv z := by
    funext i
    cases i using Fin.addCases <;> simp
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.addCases <;> simp

lemma pack_number {m n : ℕ} (x : Word m) (y : Word n) :
    index (pack m n (x,y)) = index x*2^n+index y := by
  change index (Fin.append y x) = _
  rw [index,Fin.sum_univ_add,add_comm]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add]
  rw [index,index,sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

def join (v : Tape X) (w : Tape Y) : Tape (X × Y) :=
  ⟨w.width+v.width,(v.link.prodCongr w.link).trans (pack v.width w.width)⟩

def pull (e : X ≃ₗ[Bit] Y) (w : Tape Y) : Tape X := ⟨w.width,e.trans w.link⟩
def word (k : ℕ) : Tape (Word k) := ⟨k,LexBits.reverse k⟩

def bit : Tape Bit := ⟨1,{
  toFun := fun x _ => x
  invFun := fun x => x 0
  left_inv := fun _ => rfl
  right_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
}⟩

variable (v : Tape X)
def no (x : X) := index (v.link x)
def read (r : ℕ) := v.link.symm (bitsOf v.width r)

lemma number (x : X) : v.no x < 2^v.width := (bits_index _).2
lemma read_no (x : X) : v.read (v.no x) = x := by
  rw [read,no,(bits_index _).1,LinearEquiv.symm_apply_apply]
lemma no_read {r : ℕ} (hr : r < 2^v.width) : v.no (v.read r) = r := by
  rw [no,read,LinearEquiv.apply_symm_apply,index_bits hr]

lemma injective : Function.Injective v.no := Function.LeftInverse.injective v.read_no

def equiv : X ≃ Fin (2^v.width) := v.link.toEquiv.trans (codes v.width).symm

lemma card [Fintype X] : Fintype.card X = 2^v.width := by
  rw [Fintype.card_congr v.equiv,Fintype.card_fin]

@[simp] lemma no_zero : v.no 0 = 0 := by simp [no,index]

lemma no_join (w : Tape Y) (x : X) (y : Y) :
    (v.join w).no (x,y) = v.no x * 2^w.width+w.no y := pack_number _ _

lemma no_pull (e : X ≃ₗ[Bit] Y) (w : Tape Y) (x : X) :
    (pull e w).no x = w.no (e x) := rfl

lemma no_bit (b : Bit) : bit.no b = b.val := by
  change index (fun _ : Fin 1 => b) = _
  simp [index]

end Tape

end FlatGraphs.Strips
end

/-! ## Affine probes from bit tests to the verified elimination interface -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset BinaryCount

namespace Guard
structure Probe (X : Type*) [AddCommGroup X] where
  width : ℕ
  read : X → Word width
  valid : Affine read
  bound : ℕ
end Guard

namespace Guard
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def make {m : ℕ} (f : X → Word m) (h : Affine f) (b : ℕ) : Probe X :=
  ⟨m,f,h,min b (2^m)⟩

namespace Probe
variable (p : Probe X)

def accepts (x : X) := decide (index (p.read x) < p.bound)
def compile [Module Bit X] (o : Tape X) : Digit.Test 2 o.width :=
  ⟨p.width,fun j => BinaryCount.row (fun x => p.read (o.link.symm x) j),p.bound⟩

theorem flag [Module Bit X] (o : Tape X) (v : Word o.width) :
    (p.compile o).flag v = if p.accepts (o.link.symm v) then 1 else 0 := by
  have he : (p.compile o).image v = p.read (o.link.symm v) := by
    funext j
    exact BinaryCount.row_eval (fun x => p.read (o.link.symm x) j) (fun x y => congrFun
      (show p.read (o.link.symm (x+y))+p.read (o.link.symm 0) =
        p.read (o.link.symm x)+p.read (o.link.symm y) by
        rw [map_add,map_zero];exact p.valid _ _) j) v
  simp only [Digit.Test.flag,he,Threshold.as_index,accepts,decide_eq_true_eq]
  rfl

def along (f : Y → X) (h : Affine f) : Probe Y :=
  ⟨p.width,p.read ∘ f,by
    intro x y
    have hx := p.valid (f x) (f y)
    have hy := p.valid (f (x+y)) (f 0)
    rw [h x y] at hy
    exact hy.symm.trans hx,p.bound⟩

end Probe

theorem make_accept {m : ℕ} (f : X → Word m) (h : Affine f) (b : ℕ) (x : X) :
    (make f h b).accepts x ↔ index (f x) < b := by
  simp [Probe.accepts,make,(bits_index (f x)).2]

inductive Tree (X : Type*) [AddCommGroup X]
  | fixed (v : Bool)
  | atom (a : Probe X)
  | meet (l r : Tree X)
  | flip (q : Tree X)

end Guard

end FlatGraphs.Strips
end

/-! ## Boolean combinations of bounded affine word tests -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset BinaryCount

namespace Guard
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

namespace Tree

def check : Tree X → X → Bool
  | fixed b => fun _ => b
  | atom p => fun x => p.accepts x
  | meet l r => fun x => l.check x && r.check x
  | flip q => fun x => !(q.check x)

def span : Tree X → ℕ
  | fixed _ => 0
  | atom p => p.width
  | meet l r => max l.span r.span
  | flip q => q.span

def steps : Tree X → ℕ
  | fixed _ => 0
  | atom _ => 1
  | meet l r => l.steps+r.steps
  | flip q => q.steps+1

def along (f : Y → X) (h : Affine f) : Tree X → Tree Y
  | fixed b => fixed b
  | atom p => atom (p.along f h)
  | meet l r => meet (l.along f h) (r.along f h)
  | flip q => flip (q.along f h)

@[simp] lemma check_along (q : Tree X) (f : Y → X) (h : Affine f) (x : Y) :
    (q.along f h).check x = q.check (f x) := by
  induction q <;> simp_all [along,check,Probe.along,Probe.accepts]

@[simp] lemma span_along (q : Tree X) (f : Y → X) (h : Affine f) :
    (q.along f h).span = q.span := by
  induction q <;> simp_all [along,span,Probe.along]

@[simp] lemma steps_along (q : Tree X) (f : Y → X) (h : Affine f) :
    (q.along f h).steps = q.steps := by
  induction q <;> simp_all [along,steps]

def union (l r : Tree X) := (l.flip.meet r.flip).flip
def branch (q l r : Tree X) := (q.meet l).union (q.flip.meet r)

@[simp] lemma check_branch (q l r : Tree X) (x : X) :
    (q.branch l r).check x = if q.check x then l.check x else r.check x := by
  unfold branch union
  simp only [check]
  cases q.check x <;> simp

lemma measure (q l r : Tree X) :
    (q.branch l r).steps = 2*q.steps + l.steps+r.steps+4 ∧
    (q.branch l r).span = max q.span (max l.span r.span) := by
  simp only [branch,union,steps,span];omega

variable [Module Bit X]
abbrev Solver (m : ℕ) := List (Digit.Test 2 m) → ℕ × ℕ

def fold (o : Tape X) : Tree X → Solver o.width → Solver o.width
  | fixed b, t => fun a => if b then t a else (0,0)
  | atom p, t => fun a => t (p.compile o::a)
  | meet l r, t => l.fold o (r.fold o t)
  | flip q, t => fun a =>
    let x := t a
    let y := q.fold o t a
    (x.1-y.1, x.2+y.2)

def run (q : Tree X) (o : Tape X) := q.fold o (Digit.Test.measured []) []

end Tree

end Guard

end FlatGraphs.Strips
end

/-! ## Correctness of the test compiler with arbitrary remaining restrictions -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset BinaryCount

namespace Guard
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

namespace Tree

variable [Module Bit X] [Fintype X] (o : Tape X)

def sat (s : List (Digit.Test 2 o.width)) (x : X) := (s.map (fun u => u.flag (o.link x))).prod

def Implements (t : Solver o.width) (w : X → Bool) :=
  ∀ s, (t s).1 = ∑ x, if w x then sat o s x else 0

lemma initial : Implements o (Digit.Test.measured []) (fun _ => true) := by
  intro s
  rw [Digit.Test.measured_eq,Digit.Test.tally_eq]
  symm
  refine Eq.trans ?_ (Equiv.sum_comp o.link.toEquiv
    (fun v => (s.map (fun u => u.flag v)).prod*Digit.Equation.weight [] v))
  apply sum_congr rfl
  intro x _
  simp [sat,Digit.Equation.weight,Digit.Equation.Sat]

theorem compile_ok (q : Tree X) (t : Solver o.width) (w : X → Bool) (h : Implements o t w) :
    Implements o (q.fold o t) (fun x => q.check x && w x) := by
  induction q generalizing t w with
  | fixed b =>
    intro s
    cases b <;> simp [check,fold,h s]
  | atom p =>
    intro s
    rw [fold,h]
    refine sum_congr rfl fun x _ => ?_
    simp only [sat,List.map_cons,List.prod_cons,Probe.flag,LinearEquiv.symm_apply_apply,check]
    cases w x <;> cases p.accepts x <;> simp
  | meet l r hl hr =>
    have he := hl _ _ (hr _ _ h)
    simpa only [check,fold,Bool.and_assoc] using he
  | flip q ih =>
    intro s
    simp only [fold]
    apply Nat.sub_eq_of_eq_add
    rw [h s,ih t w h s,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [check]
    by_cases hx : q.check x = true <;> simp [hx]

theorem run_eq (q : Tree X) : (q.run o).1 = ∑ x, if q.check x then 1 else 0 := by
  simpa only [run,Bool.and_true,sat,List.map_nil,List.prod_nil] using
    compile_ok o q _ _ (initial o) []

theorem total_bound (q : Tree X) : (q.run o).1 ≤ Fintype.card X := by
  rw [run_eq,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_univ _

end Tree

end Guard

end FlatGraphs.Strips
end

/-! ## Ordered thresholds, equality and bounded substitution -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset BinaryCount

namespace Guard
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

namespace Tree

variable {k N : ℕ} [Module Bit X]

def before (o : Tape X) (n : ℕ) : Tree X :=
  atom (make o.link (by intro x y;rw [map_add,map_zero,add_zero]) n)

@[simp] theorem before_ok (o : Tape X) (n : ℕ) (x : X) :
    (before o n).check x ↔ o.no x < n := make_accept _ _ _ _

def equal (o : Tape X) (z : X) :=
  (before o 1).along (fun x => x-z) (by intro x y;dsimp;abel)

@[simp] theorem equal_ok (o : Tape X) (z x : X) :
    (equal o z).check x ↔ x = z := by
  rw [equal,check_along,before_ok,Nat.lt_one_iff]
  rw [← o.no_zero,o.injective.eq_iff,sub_eq_zero]

lemma before_size (o : Tape X) (n : ℕ) :
    (before o n).steps=1 ∧ (before o n).span=o.width := ⟨rfl,rfl⟩

lemma equal_size (o : Tape X) (z : X) :
    (equal o z).steps=1 ∧ (equal o z).span=o.width := by
  rw [equal,steps_along,span_along]
  exact before_size _ _

def Fits (q : Tree X) (N k : ℕ) := q.span ≤ N ∧ q.steps ≤ k

omit [Module Bit X] in
lemma Fits.along {q : Tree X} (hq : q.Fits N k) (f : Y → X) (h : Affine f) :
    (q.along f h).Fits N k := by simpa [Fits] using hq

omit [Module Bit X] in
lemma Fits.combine {p q : Tree X} {l : ℕ} (hp : p.Fits N k) (hq : q.Fits N l) :
    (p.meet q).Fits N (k+l) :=
  ⟨max_le hp.1 hq.1,Nat.add_le_add hp.2 hq.2⟩

omit [Module Bit X] in
lemma Fits.relax {p : Tree X} {l M : ℕ} (hp : p.Fits N k) (hm : N ≤ M) (hl : k ≤ l) :
    p.Fits M l := ⟨hp.1.trans hm,hp.2.trans hl⟩

lemma prefix_size (o : Tape X) (n : ℕ) : (before o n).Fits o.width 1 := ⟨le_rfl,le_rfl⟩
lemma point_size (o : Tape X) (z : X) : (equal o z).Fits o.width 1 :=
  ⟨(equal_size o z).2.le,(equal_size o z).1.le⟩

end Tree

end Guard

end FlatGraphs.Strips
end

/-! ## Number of calls to linear elimination from the actual restricted execution -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset BinaryCount

namespace Guard
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

namespace Tree

variable [Module Bit X] (o : Tape X) {N : ℕ}

open Digit.Test

def Charge (t : Solver o.width) (a : ℕ) :=
  ∀ s, (t s).2 ≤ a*budget 2 s

theorem fold_charge (q : Tree X) (hq : q.span ≤ N)
    (t : Solver o.width) {a : ℕ} (ht : Charge o t a) :
    Charge o (q.fold o t) ((2*N+2)^q.steps*a) := by
  induction q generalizing t a with
  | fixed b =>
    intro s
    cases b <;> simp [fold,steps,ht s]
  | atom p =>
    intro s
    refine (ht (p.compile o::s)).trans ?_
    rw [steps,pow_one]
    change a*((p.width*2+1)*budget 2 s) ≤ _
    rw [← mul_assoc,mul_comm a]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by change p.width ≤ N at hq;omega))
  | meet l r hl hr =>
    rw [span,max_le_iff] at hq
    rw [fold,steps,pow_add,mul_assoc]
    exact hl hq.1 _ (hr hq.2 _ ht)
  | flip q ih =>
    intro s
    rw [fold]
    let m := (2*N+2)^q.steps
    have he : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
    have hh : 1+m ≤ (2*N+2)*m := by nlinarith
    refine (Nat.add_le_add (ht s) (ih hq t ht s)).trans ?_
    rw [steps,pow_succ']
    have h := Nat.mul_le_mul_right (a*budget 2 s) hh
    dsimp [m] at h
    linarith only [h]

theorem run_charge (q : Tree X) (hq : q.span ≤ N) {k : ℕ} (hk : q.steps ≤ k) :
    (q.run o).2 ≤ (2*N+2)^k := by
  have he : Charge o (Digit.Test.measured []) 1 := fun s => by
    rw [one_mul];exact measured_le _ _
  apply (fold_charge o q hq _ he []).trans
  simp only [mul_one,budget,List.map_nil,List.prod_nil]
  exact Nat.pow_le_pow_right (by omega) hk

end Tree

end Guard

end FlatGraphs.Strips
end

/-! ## Uniform bounds under splitting and conjunction -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset BinaryCount

namespace Guard
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

namespace Tree

variable {N M k l j : ℕ}

lemma constant (b : Bool) : (fixed (X:=X) b).Fits N k :=
  ⟨Nat.zero_le _,Nat.zero_le _⟩

lemma Fits.branch {p q r : Tree X} (hp : p.Fits N k) (hq : q.Fits N l) (hr : r.Fits N j) :
    (p.branch q r).Fits N (2*k+l+j+4) := by
  obtain ⟨ha,hb⟩ := measure p q r
  constructor
  · rw [hb]
    exact max_le hp.1 (max_le hq.1 hr.1)
  rw [ha]
  have := hp.2;have := hq.2;have := hr.2;omega

lemma Fits.neg {p : Tree X} (hp : p.Fits N k) : p.flip.Fits N (k+1) :=
  ⟨hp.1,Nat.succ_le_succ hp.2⟩

lemma Fits.inter {p q : Tree X} (hp : p.Fits N k) (hq : q.Fits M l) :
    (p.meet q).Fits (max N M) (k+l) :=
  (hp.relax (le_max_left _ _) le_rfl).combine (hq.relax (le_max_right _ _) le_rfl)

lemma Fits.work [Module Bit X] {q : Tree X} (hq : q.Fits N k) (o : Tape X) :
    (q.run o).2 ≤ (2*N+2)^k := run_charge o q hq.1 hq.2

def constantTest (P : Prop) [Decidable P] : Tree X := fixed (decide P)

lemma check_const (P : Prop) [Decidable P] (x : X) :
    (constantTest P).check x ↔ P := by simp [constantTest,check]

lemma first_aff : Affine (fun x : X × Y => x.1) := by intro x y;exact add_zero _
lemma second_aff : Affine (fun x : X × Y => x.2) := by intro x y;exact add_zero _

def left (q : Tree X) : Tree (X × Y) := q.along Prod.fst first_aff
def right (q : Tree Y) : Tree (X × Y) := q.along Prod.snd second_aff

lemma Fits.left {q : Tree X} (hq : q.Fits N k) : (q.left (Y:=Y)).Fits N k :=
  hq.along _ _
lemma Fits.right {q : Tree Y} (hq : q.Fits N k) : (q.right (X:=X)).Fits N k :=
  hq.along _ _

end Tree

end Guard

end FlatGraphs.Strips
end

/-! ## A bound for every linear system issued by a mask query -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier

namespace Guard.Tree
open Digit
variable {X : Type*} [AddCommGroup X] [Module Bit X] (o : Tape X)

def capped (H : ℕ) : Solver o.width :=
  fun l => if Test.height l ≤ H then Test.measured [] l else (0,0)

lemma same_fold (q : Tree X) {N : ℕ} (hq : q.span ≤ N) (f g : Solver o.width)
    (s : List (Test 2 o.width))
    (h : ∀ t, Test.height t ≤ Test.height s + N*q.steps → f t = g t) :
    q.fold o f s = q.fold o g s := by
  induction q generalizing s f g with
  | fixed b =>
    rw [fold, fold]
    cases b
    · rfl
    exact h s (by omega)
  | atom p =>
    apply h
    simp only [Test.height,List.map_cons,List.sum_cons,steps,mul_one]
    change p.width + _ ≤ _
    change p.width ≤ N at hq
    omega
  | meet l r hl hr =>
    simp only [steps,mul_add] at h
    obtain ⟨ha,hb⟩ := max_le_iff.mp hq
    apply hl ha (r.fold o f) (r.fold o g) s
    intro t ht
    apply hr hb f g t
    exact fun u hu => h u (by omega)
  | flip q ih =>
    simp only [fold]
    rw [ih hq f g s (fun t ht => h t (by rw [steps,mul_add];omega)),
      h s (by omega)]

theorem Fits.height_bound {q : Tree X} {N k : ℕ} (h : q.Fits N k) :
    q.run o = q.fold o (capped o (N*k)) [] := by
  apply same_fold o q h.1
  intro s hs
  have hp : Test.height s ≤ N*k := by
    simpa only [Test.height,List.map_nil,List.sum_nil,zero_add] using
      hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left N h.2) _)
  exact (if_pos hp).symm

end Guard.Tree

end FlatGraphs.Strips
end
