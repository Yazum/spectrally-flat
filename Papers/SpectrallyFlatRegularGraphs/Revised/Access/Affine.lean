import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Packing

/-! ## Total decoders with ordered types and the two boundary fragments -/
noncomputable section
namespace FlatGraphs.Strips
open Weyl.Frame Fourier Finset

namespace Tape
variable {X : Type*} [AddCommGroup X] [Module Bit X] [Fintype X]
    (o : Tape X)

lemma no_read' {i : ℕ} (h : i < Fintype.card X) : o.no (o.read i) = i :=
  o.no_read (by rwa [← o.card])

lemma no_lt (x : X) : o.no x < Fintype.card X := by
  rw [o.card];exact o.number x

lemma read_sum {k : ℕ} (hk : k ≤ Fintype.card X) (f : X → ℕ) :
    ∑ i ∈ range k, f (o.read i) = ∑ x, if o.no x < k then f x else 0 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun x _ => o.no x)
  · exact fun x hx => mem_range.mpr (mem_filter.mp hx).2
  · exact fun _ _ _ _ h => o.injective h
  · intro i hi
    have he := o.no_read' ((mem_range.mp hi).trans_le hk)
    exact ⟨o.read i,mem_filter.mpr ⟨mem_univ _,he.trans_lt (mem_range.mp hi)⟩,he⟩
  intro x _
  rw [o.read_no]

lemma read_all (f : X → ℕ) :
    ∑ i ∈ range (Fintype.card X), f (o.read i) = ∑ x, f x := by
  rw [o.read_sum le_rfl]
  exact sum_congr rfl fun x _ => if_pos (o.no_lt x)

end Tape

namespace Sheet
variable (s : Sheet)

def typeAt (a : ℕ) : Label s.m := (⟨a/2%(2*Chain.size s.m+1),Nat.mod_lt _ (by omega)⟩, a)

lemma type_bound {a : ℕ} (ha : a < s.T) :
    2*(s.typeAt a).1.val+(s.typeAt a).2.val = a := by
  unfold typeAt
  have h : a/2 < 2*Chain.size s.m+1 := by
    rw [← s.types,Fintype.card_prod,Fintype.card_fin,ZMod.card] at ha
    omega
  simp only [Nat.mod_eq_of_lt h,ZMod.val_natCast]
  exact Nat.div_add_mod a 2

end Sheet

namespace Rank
lemma mulPlus {x m : ℕ} (hx : x < m) (i : ℕ) :
    (i*m+x)/m=i ∧ (i*m+x)%m=x := by
  rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hx,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,zero_add];exact ⟨rfl,rfl⟩

lemma merge {m a b : ℕ} (hf : a/m=b/m) (hs : a%m=b%m) : a=b := by
  exact (Rect.Summaries.chop a m).symm.trans (by rw [hf,hs,Rect.Summaries.chop])

end Rank

end FlatGraphs.Strips
end

/-! ## Measuring a filtered subrectangle in an ordered binary product -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Guard.Tree
variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]
    (q : Guard.Tree (X × Y)) (o : Tape X) (w : Tape Y)

def box (a b : ℕ) :=
  ((before o a).left.meet ((before w b).right.meet q)).run (o.join w)

theorem box_work {N k : ℕ} (h : q.Fits N k) (ho : o.width ≤ N) (hw : w.width ≤ N)
    (a b : ℕ) :
    (q.box o w a b).2 ≤ (2*N+2)^(1+(1+k)) :=
  (((prefix_size o a).relax ho le_rfl).left.combine
    (((prefix_size w b).relax hw le_rfl).right.combine h)).work _

variable [Fintype X] [Fintype Y]

theorem box_sum {a b : ℕ} (ha : a ≤ Fintype.card X) (hb : b ≤ Fintype.card Y) :
    (q.box o w a b).1 =
      ∑ i ∈ range a, ∑ j ∈ range b, if q.check (o.read i,w.read j) then 1 else 0 := by
  rw [box,run_eq,Fintype.sum_prod_type,
    o.read_sum ha (fun x => ∑ j ∈ range b, if q.check (x,w.read j) then 1 else 0)]
  apply sum_congr rfl
  intro x _
  rw [w.read_sum hb (fun y => if q.check (x,y) then 1 else 0)]
  simp only [check,left,right,Bool.and_eq_true,check_along,before_ok]
  by_cases hx : o.no x < a <;> simp [hx,ite_and]

theorem box_limit {a b : ℕ} (ha : a ≤ Fintype.card X) (hb : b ≤ Fintype.card Y) :
    (q.box o w a b).1 ≤ a*b := by
  rw [q.box_sum o w ha hb]
  apply le_trans (b:=∑ _ ∈ range a, ∑ _ ∈ range b, (1:ℕ))
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split <;> decide
  simp

end Guard.Tree

end FlatGraphs.Strips
end

/-! ## Free low bits describe nested translation subgroups -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Tape
variable {X : Type*} [AddCommGroup X] [Module Bit X] (o : Tape X)

lemma zero_high {k r : ℕ} (hr : r ≤ k) (x : Word k) :
    index x < 2^r ↔ ∀ i : Fin k, r ≤ i.val → x i = 0 := by
  constructor
  · intro h i hi
    have he := Digit.read x i
    rw [Threshold.as_index,Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi))] at he
    simpa using he
  intro h
  have he := Digit.sameHigh (p:=2) (x:=Digit.encode x) (y:=0) hr (by
    intro i hi
    apply ZMod.val_injective
    rw [Digit.digit (0:Fin (2^k)),show Digit.decode 2 k (Digit.encode x)=x from
      Equiv.apply_symm_apply _ _,h _ hi]
    simp)
  rw [Threshold.as_index,Fin.val_zero,Nat.zero_div] at he
  exact (Nat.div_eq_zero_iff.mp he).resolve_left (by positivity)

lemma add_cap {r : ℕ} (hr : r ≤ o.width) {x : X} (hx : o.no x < 2^r) (y : X) :
    o.no (x+y) < 2^r ↔ o.no y < 2^r := by
  rw [no,map_add,zero_high hr,no,zero_high hr]
  have hh := (zero_high hr (o.link x)).mp hx
  simp only [Pi.add_apply]
  exact forall_congr' fun i => imp_congr_right fun h => by rw [hh i h,zero_add]

lemma cap_zero (x : X) : o.no x < 2^0 ↔ x=0 := by
  rw [pow_zero,Nat.lt_one_iff,← o.no_zero,o.injective.eq_iff]

lemma split_cap {Y : Type*} [AddCommGroup Y] [Module Bit Y] (w : Tape Y)
    (x : X) (y : Y) {r : ℕ} (h : w.width ≤ r) :
    (o.join w).no (x,y) < 2^r ↔ o.no x < 2^(r-w.width) := by
  conv_lhs => rhs; rw [← Nat.sub_add_cancel h,pow_add]
  rw [o.no_join,← Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^w.width),
    add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (w.number y),zero_add]

lemma narrow_cap {Y : Type*} [AddCommGroup Y] [Module Bit Y] (w : Tape Y)
    (x : X) (y : Y) {r : ℕ} (h : r ≤ w.width) :
    (o.join w).no (x,y) < 2^r ↔ x=0 ∧ w.no y < 2^r := by
  rw [o.no_join]
  by_cases hh : x=0
  · simp [hh]
  have hh' : 0 < o.no x := Nat.pos_of_ne_zero (fun he => hh
    (o.injective (he.trans o.no_zero.symm)))
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    (Nat.le_mul_of_pos_left _ hh')
  exact iff_of_false (by omega) (fun he => hh he.1)

end Tape

end FlatGraphs.Strips
end

/-! ## Two cut labels are unions of only linearly many affine cylinders -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Tape
variable {X : Type*} [AddCommGroup X] [Module Bit X] (o : Tape X)

abbrev Choice := Digit.Index 2 o.width
def free : o.Choice → ℕ
  | none => o.width
  | some (i,_) => i.val
def representative (b : ℕ) (c : o.Choice) :=
  o.link.symm fun i => (Digit.cyl b c i).getD 0

lemma at_most (c : o.Choice) : o.free c ≤ o.width := by
  rcases c with _|⟨i,t⟩
  · exact le_rfl
  exact i.isLt.le

lemma agree (b : ℕ) (c : o.Choice) (x : X) :
    Digit.Accept (Digit.cyl b c) (o.link x) ↔ o.no (x+o.representative b c) < 2^o.free c := by
  rw [no,zero_high (o.at_most c),map_add,representative,LinearEquiv.apply_symm_apply]
  unfold Digit.Accept
  apply forall_congr'
  intro j
  have h (a b : Bit) : a+b=0 ↔ b=a :=
    ⟨fun he => add_left_cancel (he.trans (Twisted.twice a).symm),
      by rintro rfl;exact Twisted.twice _⟩
  rcases c with _|⟨i,t⟩
  · simp [Digit.cyl,free,not_le.mpr j.isLt]
  rcases lt_trichotomy i j with hg|hg|hg
  · simp [Digit.cyl,free,hg,h,hg.le]
  · subst i;simp [Digit.cyl,free,h]
  simp [Digit.cyl,free,hg.ne,not_lt.mpr hg.le,show ¬i.val≤j.val from not_le.mpr hg]

def parts (b : ℕ) := Digit.parts 2 o.width b
def inside (b : ℕ) (c : o.Choice) (x : X) :=
  if o.no (x+o.representative b c)<2^o.free c then 1 else 0

lemma expansion (b : ℕ) (x : X) :
    ∑ z ∈ o.parts b, o.inside b z x = if o.no x<b then 1 else 0 := by
  simpa only [parts,inside,no,Threshold.as_index,agree] using Digit.cover b (o.link x)

lemma count_parts (b : ℕ) : (o.parts b).card ≤ o.width*2+1 := Digit.size _ _ _

end Tape

end FlatGraphs.Strips
end

/-! ## The sum of two affine label cylinders has uniform multiplicity -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Tape
variable {X : Type*} [AddCommGroup X] [Module Bit X] (o : Tape X)

variable [Fintype X]

def hit (r : ℕ) (x : X) := if o.no x < 2^r then 1 else 0

lemma cap_volume (r : ℕ) (h : r ≤ o.width) :
    ∑ x, o.hit r x = 2^r :=
  Strip.pfx_size _ _ (Nat.pow_le_pow_right (by decide) h)

lemma cap_product {r s : ℕ} (h : r ≤ s) (hs : s ≤ o.width) (y : X) :
    ∑ x, o.hit r x * o.hit s (x+y) = 2^r * o.hit s y := by
  rw [← o.cap_volume r (h.trans hs),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold hit
  split
  · next h₀ =>
    simp only [o.add_cap hs (h₀.trans_le (Nat.pow_le_pow_right (by decide) h))]
  simp

lemma multiplicity {r s : ℕ} (hr : r ≤ o.width) (hs : s ≤ o.width) (y : X) :
    ∑ x, o.hit r x * o.hit s (x+y) = 2^min r s * o.hit (max r s) y := by
  rcases le_total r s with h|h
  · rw [min_eq_left h,max_eq_right h,o.cap_product h hs]
  rw [min_eq_right h,max_eq_left h,← o.cap_product h hr,← Equiv.sum_comp (Equiv.addRight y)]
  exact sum_congr rfl fun x _ => by simp [add_assoc,Twisted.twice,mul_comm]

lemma shifted (a b : ℕ) (r s : o.Choice) (z : X) :
    ∑ x, o.inside a r x * o.inside b s (x+z) =
      2^min (o.free r) (o.free s) *
        o.hit (max (o.free r) (o.free s)) (z+(o.representative a r+o.representative b s)) := by
  rw [← o.multiplicity (o.at_most r) (o.at_most s),
    ← Equiv.sum_comp (Equiv.addRight (o.representative a r))]
  refine sum_congr rfl fun x _ => ?_
  have he : x + o.representative a r + z + o.representative b s =
      x+(z+(o.representative a r+o.representative b s)) := by abel
  simp only [inside,hit,Equiv.coe_addRight,he,add_assoc x (o.representative a r) (o.representative a r),
    Twisted.twice,add_zero]

end Tape

end FlatGraphs.Strips
end
