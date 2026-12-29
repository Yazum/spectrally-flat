import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Bisection
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Labels
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Fan

/-! ## Prefix selection on ordered subsets with an explicit decoder -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

structure Roster (E : Type*) [Fintype E] (t : ℕ) where
  id : E → ℕ
  read : ℕ → E
  keep : E → Bool
  left : ∀ v, read (id v) = v
  right : ∀ k, k < Fintype.card E → id (read k) = k
  bound : ∀ v, id v < Fintype.card E
  size : (∑ v, if keep v then (1:ℕ) else 0) = t

namespace Roster
variable {E : Type*} [Fintype E] {t : ℕ} (l : Roster E t)

def below (a : ℕ) := ∑ x, if l.keep x ∧ l.id x < a then 1 else 0
def rank (x : E) := l.below (l.id x)
def number (i : ℕ) := Prefix.unrank l.below (Fintype.card E) i
def pick (i : ℕ) := l.read (l.number i)

lemma start : l.below 0 = 0 := by simp [below]

lemma total : l.below (Fintype.card E) = t := by simp [below,l.bound,l.size]

lemma mono : Monotone l.below := by
  intro i j hij
  apply sum_le_sum
  intro x _
  split
  · next h => rw [if_pos ⟨h.1,h.2.trans_le hij⟩]
  exact Nat.zero_le _

lemma eq_index {x y : E} (h : l.id x = l.id y) : x=y :=
  (l.left x).symm.trans ((congrArg l.read h).trans (l.left y))

lemma step (v : E) : l.below (l.id v+1) = l.rank v + if l.keep v then 1 else 0 := by
  classical
  have h (x : E) : (if l.keep x ∧ l.id x < l.id v+1 then (1:ℕ) else 0) =
      (if l.keep x ∧ l.id x < l.id v then 1 else 0) +
      (if x=v then if l.keep v then 1 else 0 else 0) := by
    by_cases hx : x=v
    · subst x;simp
    have he : l.id x ≠ l.id v := fun hh => hx (l.eq_index hh)
    simp [hx,show l.id x < l.id v + 1 ↔ l.id x < l.id v by omega]
  simp only [below,h,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rfl

theorem exact_at (i : ℕ) (hi : i < t) :
    l.keep (l.pick i) ∧ l.rank (l.pick i)=i ∧ l.id (l.pick i)=l.number i := by
  obtain ⟨h,h₁,h₂⟩ := Prefix.unrank_spec l.start (n:=Fintype.card E) (x:=i)
    (by rw [l.total];exact hi)
  have h₀ : l.id (l.pick i)=l.number i := l.right _ h
  have hh := l.step (l.pick i)
  rw [h₀] at hh
  change l.below (l.number i) ≤ i at h₁
  change i < l.below (l.number i+1) at h₂
  have h₃ : l.rank (l.pick i) ≤ i := by rw [rank,h₀];exact h₁
  split at hh
  · exact ⟨by assumption,by omega,h₀⟩
  omega

end Roster

end FlatGraphs.Strips
end

/-! ## Rank and recovery in the original order, with the actual sequence of reads -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Roster
variable {E : Type*} [Fintype E] {t : ℕ} (l : Roster E t)

lemma rank_lt {x : E} (h : l.keep x) : l.rank x < t := by
  have hh := l.mono (Nat.succ_le_of_lt (l.bound x))
  rw [l.step,l.total,if_pos h] at hh;omega

lemma pick_rank {x : E} (h : l.keep x) : l.pick (l.rank x) = x := by
  have he := Prefix.unrank_eq l.start l.mono (l.bound x) (x:=l.rank x)
    ⟨le_rfl,by rw [l.step,if_pos h];omega⟩
  rw [pick,number,he,l.left]

lemma pos_unique {x y : E} (hx : l.keep x) (hy : l.keep y) (he : l.rank x=l.rank y) :
    x=y := by rw [← l.pick_rank hx,he,l.pick_rank hy]

theorem ordered {i j : ℕ} (h : i < j) (ht : j < t) : l.id (l.pick i) < l.id (l.pick j) := by
  by_contra! he
  have hh : l.rank (l.pick j) ≤ l.rank (l.pick i) := l.mono he
  rw [(l.exact_at i (h.trans ht)).2.1,(l.exact_at j ht).2.1] at hh;omega

theorem evaluate {A : Type*} [AddCommMonoid A] (g : E → A) :
    (∑ z, if l.keep z then g z else 0) = ∑ i ∈ range t, g (l.pick i) := by
  rw [← sum_filter]
  refine sum_bij (fun z _ => l.rank z) (fun z h => mem_range.mpr (l.rank_lt (mem_filter.mp h).2))
    (fun z hz w hw he => l.pos_unique (mem_filter.mp hz).2 (mem_filter.mp hw).2 he) ?_ ?_
  · intro i hi
    obtain ⟨hx,hy,_⟩ := l.exact_at i (mem_range.mp hi)
    exact ⟨l.pick i,mem_filter.mpr ⟨mem_univ _,hx⟩,hy⟩
  intro z hz
  rw [l.pick_rank (mem_filter.mp hz).2]

def reads (i : ℕ) :=
  Prefix.readings l.below i ((Fintype.card E).log2+1) 0 (Fintype.card E)

theorem cost (i : ℕ) :
    (l.reads i).1 = l.number i ∧ (l.reads i).2.length ≤ Uniform.bits (Fintype.card E)+1 ∧
    ∀ r ∈ (l.reads i).2, r ≤ Fintype.card E := by
  obtain ⟨ha,hb,hc⟩ := Prefix.readings_spec l.below i ((Fintype.card E).log2+1)
    (Nat.zero_le (Fintype.card E)) le_rfl
  exact ⟨ha,hb.le.trans (Prefix.depth _),hc⟩

end Roster

end FlatGraphs.Strips
end

/-! ## List indices are taken before translating the rows -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Finset Fourier Weyl.Frame Chain Quad

set_option synthInstance.maxSize 32000
set_option maxHeartbeats 700000

open scoped Matrix.Norms.L2Operator

namespace Board
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] {s : Sheet} {e : ℕ} (b : Board E s e)

include b in
omit [DecidableEq E] in
lemma half : 2*s.t ≤ Fintype.card E := by
  rw [b.card]
  exact b.ok.hi.trans (s.after e)

def pull (k : Sheet.Key s.m) (v : s.Space e) :=
  match k with
  | none => v
  | some (_,σ) => s.shift e σ v

lemma invol (k : Sheet.Key s.m) : Function.Involutive (pull (s:=s) (e:=e) k) := by
  rcases k with _|⟨i,σ⟩
  · exact fun _ => rfl
  exact s.involution e σ

def fromKey (k : Sheet.Key s.m) : Roster E s.t where
  id z := (s.order e).no (pull k (b.coord z))
  read a := b.coord.symm (pull k ((s.order e).read a))
  keep := b.mask k
  left z := by rw [Tape.read_no,invol _ _,LinearEquiv.symm_apply_apply]
  right a ha := by
    rw [LinearEquiv.apply_symm_apply,invol _ _,Tape.no_read]
    rwa [s.full_power,← b.card]
  bound z := by rw [b.card,← s.full_power];exact Tape.number _ _
  size :=
    (Equiv.sum_comp b.coord.toEquiv (fun v => if s.chosen e k v then (1:ℕ) else 0)).trans
      (b.ok.actual_list _ _)

def roster (i j : Label s.m) := b.fromKey (Sheet.key i j)

omit [DecidableEq E] in
lemma reversed (i j : Label s.m) : b.roster i j = b.roster j i := by
  rw [roster,roster,Sheet.key_flip]

omit [DecidableEq E] in
lemma keep (i j : Label s.m) (z : E) : (b.roster i j).keep z = b.uses i j z := rfl

omit [DecidableEq E] in
lemma selected (i j : Label s.m) (n : ℕ) (h : n<s.t) :
    b.uses i j ((b.roster i j).pick n) := ((b.roster i j).exact_at _ h).1

end Board

end FlatGraphs.Strips
end

/-! ## The full Walsh action on cell coordinates -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

def had (E : Type*) [Field E] [Algebra Bit E] : Matrix (Cell E) (Cell E) ℝ :=
  of fun x y => sign (tr (base x y))

omit [DecidableEq E] in
lemma annihilate {x : Cell E} (hx : x ≠ 0) : ∃ y, tr (base x y) ≠ 0 := by
  by_cases h : x.1=0
  · obtain ⟨y,hy⟩ := detects (show x.2 ≠ 0 from fun hu => hx (Prod.ext h hu))
    exact ⟨(y,0),by simp only [base,h,zero_mul,zero_add,hy,ne_eq,one_ne_zero,not_false_eq_true]⟩
  obtain ⟨y,hy⟩ := detects h
  exact ⟨(0,y),by simp [base,hy]⟩

lemma had_norm : ‖had E‖ ≤ (Fintype.card E:ℝ) := by
  have he : (Fintype.card E:ℝ) = Real.sqrt (Fintype.card (Cell E)) := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)]
  rw [he]
  apply gram_bound (r:=0) le_rfl
  intro x y
  by_cases h : x=y
  · subst y;simp [had]
  have hn : x+y≠0 := fun ht => h (add_right_cancel (ht.trans (Twisted.twice _).symm))
  obtain ⟨v,hv⟩ := annihilate hn
  rw [if_neg h,sub_zero]
  simp only [had,of_apply,← sign_add,tr,← map_add, same _ x, same _ y,← base_add]
  exact cancel (fun z => tr (base (x+y) z)) (fun a b => by
    dsimp only;rw [same,base_add,same a,same b];exact map_add _ _ _) hv

def shift (r s : E) (g : E → ℝ) (x y : Cell E) :=
  if y.2=x.2+r then
    sign (tr (enter s (lane x+lane y) y))*g (lane x+lane y) else 0

lemma shift_sum (r s : E) (g : E → ℝ) (x y : Cell E) :
    shift r s g x y = ∑ z : E, if x=y+twist r z then sign (tr (enter s z y))*g z else 0 := by
  have hr (z : E) : x=y+twist r z ↔ y.2=x.2+r ∧ z=lane x+lane y := by
    constructor
    · rintro rfl
      refine ⟨by simp [twist,add_assoc,Twisted.twice],?_⟩
      simp only [lane,Prod.fst_add,Prod.snd_add,twist]
      linear_combination -Twisted.twice (y.1+y.2+r)
    · rintro ⟨h,rfl⟩
      ext <;> simp only [twist,Prod.fst_add,Prod.snd_add,lane,h]
      · linear_combination -Twisted.twice (y.1+x.2+r)
      rw [add_assoc,Twisted.twice,add_zero]
  simp [hr,ite_and,shift]

theorem had_shift (r s : E) (g : E → ℝ) (x y : Cell E) :
    ∑ l, had E x l * shift r s g l y =
      ∑ z, sign (tr (base x y+enter r z x+enter s z y))*g z := by
  simp only [shift_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,had,of_apply]
  rw [same,base_add,same y,enters,← mul_assoc,← sign_add]
  unfold tr
  rw [map_add (Algebra.trace Bit E) (base x y+_)]

end Quad

end FlatGraphs.Strips
end

/-! ## Centering before the Walsh transform and permuting cells at every nonzero frequency -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
abbrev Cells (J E : Type*) := J × Cell E
abbrev Blocks (J E : Type*) := Matrix (Cells J E) (Cells J E) ℝ
variable (r : J → J → E) (g : J → J → E → ℝ)
def shifted : Blocks J E :=
  Matrix.of fun x y => shift (r x.1 y.1) (r y.1 x.1) (g x.1 y.1) x.2 y.2

namespace Constant
variable (K : Constant E) {j : ℕ} (u : Portion E j)

def nominal (μ : Letter E j) : Blocks J E :=
  Matrix.of fun x y => ∑ z,
    sign (pairing μ (K.func u x.2 y.2 (r x.1 y.1) (r y.1 x.1) z)) * g x.1 y.1 z

omit [Nonempty J] in
theorem expanded (x y : Cells J E) :
    (((1 : Matrix J J ℝ) ⊗ₖ had E)*shifted r g) x y =
      ∑ z, sign (tr (base x.2 y.2 + enter (r x.1 y.1) z x.2 + enter (r y.1 x.1) z y.2)) *
        g x.1 y.1 z := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type, sum_eq_single x.1]
  · simpa only [Matrix.kroneckerMap_apply, one_apply,if_true,one_mul,shifted,of_apply]
      using had_shift (r x.1 y.1) (r y.1 x.1) (g x.1 y.1) x.2 y.2
  · intro i _ hi;simp [Ne.symm hi]
  simp

theorem nominal_bound {μ : Letter E j} (hμ : μ≠0) :
    ‖K.nominal r g u μ‖ ≤ (Fintype.card E:ℝ)*‖shifted r g‖ := by
  let h := (1 : Matrix J J ℝ) ⊗ₖ had E
  let e := Equiv.prodCongr (Equiv.refl J) (K.permute (u.freq μ) (u.freq_ne hμ))
  refine (via_relabel _ (h*shifted r g) e ?_).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((second_norm _).trans had_norm) (norm_nonneg _)))
  intro x y
  rw [show h= _ from (rfl : h = (1 : Matrix J J ℝ) ⊗ₖ had E),expanded]
  simp only [nominal,of_apply,K.func_character]
  rfl
end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## The same ordered slope lists on both sides of the field transform -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Finset Fourier Weyl.Frame Chain Quad

set_option synthInstance.maxSize 32000
set_option maxHeartbeats 700000

open scoped Matrix.Norms.L2Operator

namespace Board
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] {s : Sheet} {e : ℕ} (b : Board E s e)

def shuffle : Cells (Label s.m) E ≃ s.Index e E :=
  Equiv.prodCongr (Equiv.refl _) (decompose.trans (Equiv.prodCongr (Equiv.refl _) b.coord.toEquiv))

omit [Fintype E] in
lemma align (x y : Cells (Label s.m) E) :
    shifted b.code b.diff x y = s.transform b.axes e b.lastPlane (s.wholeList e)
      (b.shuffle x) (b.shuffle y) := by
  let z := lane x.2 + lane y.2
  change (if y.2.2=x.2.2+b.code x.1 y.1 then
    sign (tr (enter (b.code y.1 x.1) z y.2))*b.diff x.1 y.1 z else 0) =
    (if y.2.2=x.2.2+b.code x.1 y.1 then sign (tr (b.code y.1 x.1*y.2.2)) *
      sign (s.slope e b.lastPlane (b.coord (lane x.2)+b.coord (lane y.2)) (b.coord (lane y.2))) *
        s.wholeList e (Sheet.key x.1 y.1) (b.coord (lane x.2)+b.coord (lane y.2)) else 0)
  rw [← map_add,← b.split,enter,tr,map_add,sign_add]
  rfl

theorem nominal_norm {j : ℕ} (K : Constant E) (u : Portion E j) {μ : Letter E j}
    (hμ : μ ≠ 0) (hc : ∀ f, s.loadAt e f ≤ s.ceiling e) :
    ‖K.nominal b.code b.diff u μ‖ ≤ (Fintype.card E:ℝ)*(Real.sqrt (s.ceiling e)+3*s.T) := by
  apply (K.nominal_bound _ _ _ hμ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (via_relabel _ _ b.shuffle b.align).trans (s.lists b.axes e b.lastPlane b.ok hc)

end Board

end FlatGraphs.Strips
end

/-! ## The full rule at equal lanes and its symmetry under reversal -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

structure Deck (E L : Type*) [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] (s : Sheet) (e j : ℕ) where
  b : Board E s e
  f : Fan E L
  K : Constant E
  tail : Portion E j
  ord : Tape E
  quota : ℕ
  below : quota < Fintype.card E

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

abbrev Site (s : Sheet) (E : Type*) := Cells (Label s.m) E
abbrev Place (s : Sheet) (E : Type*) (j : ℕ) := Site s E × Letter E j

def origin (x y : Site s E) (z : E) :=
  d.K.func d.tail x.2 y.2 (d.b.code x.1 y.1) (d.b.code y.1 x.1) z

def actual (x y : Site s E) (z : E) : Letter E j :=
  if lane x.2 = lane y.2 then
    ((d.origin x y 0).1 + d.f.point ((d.b.roster x.1 y.1).rank z), (d.origin x y z).2)
  else d.origin x y z

def spare (x y : Site s E) := (d.origin x y (d.b.reserved x.1 y.1)).1

lemma turn (x y : Site s E) (z : E) : d.origin y x z = d.origin x y z :=
  d.K.symm d.tail _ _ _ _ _

lemma transpose (x y : Site s E) (z : E) : d.actual y x z = d.actual x y z := by
  by_cases h : lane y.2=lane x.2
  · rw [actual,actual,if_pos h,if_pos h.symm,d.turn x y 0,d.turn x y z,d.b.reversed y.1 x.1]
  rw [actual,actual,if_neg h,if_neg (Ne.symm h),d.turn]

lemma spare_sym (x y : Site s E) : d.spare y x = d.spare x y := by
  rw [spare,spare,d.turn,d.b.same_spare]

lemma first_shift (x y : Site s E) (z : E) :
    (d.origin x y z).1 = (d.origin x y 0).1 + z*(lane x.2+lane y.2) :=
  apart _ _ _ _ _

lemma exception {x y : Site s E} (h : lane x.2=lane y.2) (z : E) :
    (d.origin x y z).1 = (d.origin x y 0).1 := by
  rw [d.first_shift,h,Twisted.twice,mul_zero,add_zero]

lemma tail_kept (x y : Site s E) (z : E) :
    (d.actual x y z).2 = (d.origin x y z).2 := by
  unfold actual;split <;> rfl

lemma collision_free (x y : Site s E) {z w : E}
    (hz : d.b.uses x.1 y.1 z) (hw : d.b.uses x.1 y.1 w)
    (he : (d.actual x y z).1 = (d.actual x y w).1) : z=w := by
  by_cases hx : lane x.2 = lane y.2
  · rw [actual,actual,if_pos hx,if_pos hx] at he
    have hh := congrArg d.f.rank (add_left_cancel he)
    let l := d.b.roster x.1 y.1
    exact l.pos_unique hz hw (((d.f.bounds d.b.half ⟨_,l.rank_lt hz⟩).symm.trans hh).trans
      (d.f.bounds d.b.half ⟨_,l.rank_lt hw⟩))
  rw [actual,actual,if_neg hx,if_neg hx] at he
  exact first_ne hx _ _ he

lemma clear (x y : Site s E) {z : E} (hz : d.b.uses x.1 y.1 z) :
    (d.actual x y z).1 ≠ d.spare x y := by
  rw [actual,spare]
  split
  · next he =>
    rw [d.exception he (d.b.reserved _ _)];exact fun h => d.f.nonzero _ (add_left_cancel (h.trans (add_zero _).symm))
  next he =>
    intro h
    have hh : z = d.b.reserved x.1 y.1 := first_ne he _ _ h
    rw [hh,d.b.disjoint] at hz
    contradiction

end Deck

end FlatGraphs.Strips
end
