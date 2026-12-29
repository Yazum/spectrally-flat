import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Masks
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Transfer
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Affine

/-! ## Only the 256 actual row symbols need be scanned -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Sheet
variable (s : Sheet) (e : ℕ)

def cardSlot : Key s.m → Row → Guard.Tree (s.Space e)
  | none, r => if r=0 then before (s.order e) s.t else Guard.Tree.fixed false
  | some (i,_), r => s.dispatch i e r

def number : Key s.m → s.Space e → Row
  | none, _ => 0
  | some (_,σ), x => x.1.2.1+rowOf σ

lemma handles (k : Key s.m) (x : s.Space e) (r : Row) :
    (s.cardSlot e k r).check (Board.pull k x) ↔ r=s.number e k x ∧ s.chosen e k x := by
  rcases k with _|⟨i,σ⟩
  · by_cases h : r=0
    · simp [number,cardSlot,h,chosen,Board.pull]
    simp [number,cardSlot,h,check]
  simp only [cardSlot,number,Board.pull,dispatch_iff,chosen,shift,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hr : r=x.1.2.1+rowOf σ
  · rw [hr];simp
  simp [hr,Ne.symm hr]

lemma small_scan (k : Key s.m) (r : Row) :
    (s.cardSlot e k r).Fits (s.order e).width 35 := by
  rcases k with _|⟨i,σ⟩
  · rw [cardSlot]
    split
    · exact (prefix_size _ _).relax le_rfl (by decide)
    exact constant _
  exact s.dispatch_fits _ _ _

theorem row_total : Fintype.card Row = 256 := Fintype.card_congr symbol |>.trans (Fintype.card_fin _)

end Sheet

namespace Board
open Sheet
variable {E : Type*} [Field E] [Algebra Bit E] {s : Sheet} {e : ℕ} (b : Board E s e)

def beforeShift (k : Key s.m) (x : E) := pull k (b.coord x)

theorem affine (k : Key s.m) : Affine (b.beforeShift k) := by
  intro x y
  simp only [beforeShift,map_add,map_zero]
  rcases k with _|⟨i,σ⟩
  · exact add_zero _
  simp [pull,shift,Prod.ext_iff]
  abel_nf
  trivial

end Board

end FlatGraphs.Strips
end

/-! ## Counting actual slopes subject to arbitrary additional affine restrictions -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Board
open Sheet
variable {E : Type*} [Field E] [Algebra Bit E] {s : Sheet} {e : ℕ} (b : Board E s e)
    {A : Type*} [AddCommGroup A] [Module Bit A]
    (k : Key s.m) (o : Tape A) (f : A → E) (hf : Affine f) (q : Guard.Tree A)

def inSlot (r : Row) :=
  (((s.cardSlot e k r).along (b.beforeShift k) (b.affine k)).along f hf).meet q

omit [Module Bit A] in
lemma tests (r : Row) (a : A) : (b.inSlot k f hf q r).check a ↔
    r=s.number e k (b.coord (f a)) ∧ b.mask k (f a) ∧ q.check a := by
  simp only [inSlot,check,Bool.and_eq_true,check_along,beforeShift,s.handles,mask,and_assoc]

def filterSum := ∑ r : Row, (b.inSlot k f hf q r).run o

theorem filtered [Fintype A] :
    (b.filterSum k o f hf q).1 = ∑ a, if b.mask k (f a) ∧ q.check a then 1 else 0 := by
  rw [filterSum,Prod.fst_sum]
  simp_rw [run_eq,tests]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (s.number e k (b.coord (f a)))]
  · simp
  · intro r _ hr
    exact if_neg (fun h => hr h.1)
  simp

lemma filter_work {N K : ℕ} (ho : (s.order e).width ≤ N) (hq : q.Fits N K) :
    (b.filterSum k o f hf q).2 ≤ 256*(2*N+2)^(35+K) := by
  rw [filterSum,Prod.snd_sum]
  have ht (r : Row) : (b.inSlot k f hf q r).Fits N (35+K) :=
    ((((s.small_scan e k r).along _ _).along _ _).relax ho le_rfl).combine hq
  apply (sum_le_sum (s:=univ) (fun r _ => (ht r).work o)).trans
  rw [sum_const,card_univ,row_total,smul_eq_mul]

end Board

end FlatGraphs.Strips
end

/-! ## Rank and inverse in the unshifted order by filtered elimination only -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Board
open Sheet
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]
    {s : Sheet} {e : ℕ} (b : Board E s e) (k : Key s.m) (o : Tape E)

def orderTest (n : ℕ) :=
  (before (s.order e) n).along (b.beforeShift k) (b.affine k)

def lookup (n : ℕ) := b.filterSum k o id (fun _ _ => add_zero _) (b.orderTest k n)

def baseRank (x : E) := (b.lookup k o ((b.fromKey k).id x)).1

theorem lookup_eq (n : ℕ) : (b.lookup k o n).1 = (b.fromKey k).below n := by
  rw [lookup,filtered]
  unfold Roster.below
  simp only [orderTest,check_along,before_ok]
  rfl

theorem base_eq (x : E) : b.baseRank k o x = (b.fromKey k).rank x :=
  b.lookup_eq k o _

def inverse (a : ℕ) :=
  let z := Prefix.unrank (fun x => (b.lookup k o x).1) (Fintype.card E) a
  (b.fromKey k).read z

theorem inverse_eq (a : ℕ) : b.inverse k o a = (b.fromKey k).pick a := by
  simp only [inverse,b.lookup_eq]
  rfl

def walk (a : ℕ) := Prefix.readings (fun n => (b.lookup k o n).1)
    a ((Fintype.card E).log2+1) 0 (Fintype.card E)

theorem walk_eq (a : ℕ) : b.walk k o a = (b.fromKey k).reads a := by
  simp only [walk,b.lookup_eq]
  rfl

lemma walks (a : ℕ) :
    (b.fromKey k).read (b.walk k o a).1 = b.inverse k o a ∧
    (b.walk k o a).2.length ≤ Uniform.bits (Fintype.card E)+1 ∧
    ∀ n ∈ (b.walk k o a).2, n ≤ Fintype.card E := by
  rw [b.walk_eq,b.inverse_eq]
  obtain ⟨he,ht⟩ := (b.fromKey k).cost a
  exact ⟨congrArg _ he,ht⟩

omit [Fintype E] in
lemma lookup_work (n : ℕ) :
    (b.lookup k o n).2 ≤ 256*(2*(s.order e).width+2)^36 :=
  b.filter_work k o id (fun _ _ => add_zero _) (b.orderTest k n) (K:=1) le_rfl
    ((prefix_size (s.order e) n).along (b.beforeShift k) (b.affine k))

end Board

end FlatGraphs.Strips
end

/-! ## Reducing a pair of prefixes to translated sums, including an empty prefix -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Tape
variable {X : Type*} [AddCommGroup X] [Module Bit X] (o : Tape X)

variable [Fintype X]

def evaluate (f : X → ℕ) (u : X) (h : ℕ) := ∑ z, f z*o.hit h (z+u)

lemma block_sum (f : X → ℕ) (a b : ℕ) (r s : o.Choice) :
    2^min (o.free r) (o.free s) * o.evaluate f
        (o.representative a r+o.representative b s) (max (o.free r) (o.free s)) =
    ∑ x, ∑ y, o.inside a r x*o.inside b s y*f (x+y) := by
  symm
  calc
    _ = ∑ x, ∑ z, (o.inside a r x*o.inside b s (x+z))*f z := by
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      simp only [Equiv.coe_addLeft,← add_assoc,Twisted.twice,zero_add]
    _ = _ := by
      rw [sum_comm,evaluate,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_mul,o.shifted]
      ring

def expand (g : X → ℕ → ℕ) (a b : ℕ) :=
  ∑ r ∈ o.parts a, ∑ s ∈ o.parts b, 2^min (o.free r) (o.free s) *
    g (o.representative a r+o.representative b s) (max (o.free r) (o.free s))

lemma box (g : X → ℕ → ℕ) (f : X → ℕ)
    (hg : ∀ u h, h ≤ o.width → g u h = o.evaluate f u h)
    {a b : ℕ} (ha : a ≤ Fintype.card X) (hb : b ≤ Fintype.card X) :
    o.expand g a b = ∑ i ∈ range a, ∑ j ∈ range b, f (o.read i+o.read j) := by
  rw [expand]
  calc
    _ = ∑ r ∈ o.parts a, ∑ s ∈ o.parts b, ∑ x, ∑ y,
        o.inside a r x*o.inside b s y*f (x+y) := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      rw [hg _ _ (max_le (o.at_most _) (o.at_most _)),o.block_sum]
    _ = _ := by
      simp_rw [sum_comm (s:=o.parts b) (t:=univ)]
      rw [sum_comm (s:=o.parts a) (t:=univ)]
      rw [o.read_sum ha (fun x => ∑ j ∈ range b, f (x+o.read j))]
      refine sum_congr rfl fun x _ => ?_
      rw [o.read_sum hb (fun y => f (x+y))]
      simp_rw [sum_comm (s:=o.parts a) (t:=univ)]
      simp_rw [← sum_mul,← mul_sum,o.expansion]
      by_cases hx : o.no x < a <;> simp [hx,ite_mul,o.expansion]

omit [Fintype X] in
lemma calls (a b : ℕ) :
    ∑ _r ∈ o.parts a, ∑ _s ∈ o.parts b, (1:ℕ) ≤ (2*o.width+1)^2 := by
  rw [sq,mul_comm 2]
  simp only [sum_const,smul_eq_mul,mul_one]
  exact Nat.mul_le_mul (o.count_parts _) (o.count_parts _)

end Tape

end FlatGraphs.Strips
end

/-! ## One affine system on the list, of arbitrary height including zero -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000

namespace Board
open Sheet
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]
    {s : Sheet} {e : ℕ} (b : Board E s e) (k : Key s.m) (o : Tape E)
    {h : ℕ} (F : E → Word h) (hl : Affine F) (z : Word h)

/-- Treat all prescribed equations as one equality, including when
their number is a polynomial in the input length. -/
def system := (equal (Tape.word h) z).along F hl

def solve := b.filterSum k o id (fun _ _ => add_zero _) (system F hl z)

theorem solve_eq :
    (b.solve k o F hl z).1 =
      ∑ i ∈ range s.t, if F ((b.fromKey k).pick i) = z then 1 else 0 := by
  have he := (b.fromKey k).evaluate (fun v => if F v = z then 1 else (0:ℕ))
  rw [solve,filtered,← he]
  apply sum_congr rfl
  intro x _
  simp only [id_eq,system,check_along,equal_ok]
  change (if b.mask k x ∧ F x = z then 1 else 0) =
    if b.mask k x then (if F x=z then 1 else 0) else 0
  by_cases hx : b.mask k x <;> simp [hx]

omit [Fintype E] in
theorem solve_le {N : ℕ} (ho : (s.order e).width ≤ N) (hh : h ≤ N) :
    (b.solve k o F hl z).2 ≤ 256*(2*N+2)^36 :=
  b.filter_work k o id (fun _ _ => add_zero _) (system F hl z) (K:=1) ho
    (((point_size (Tape.word h) z).along F hl).relax hh le_rfl)

end Board

end FlatGraphs.Strips
end
