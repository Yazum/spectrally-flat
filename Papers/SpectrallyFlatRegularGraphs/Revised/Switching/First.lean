import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Forbidden sums for edges in a first list -/
noncomputable section
namespace FlatGraphs.Reflection
open Finset

/-- A first-edge test is the disjunction over the multipliers. This layer
may have loops. An endpoint not retained when clipping is never a witness. -/
structure First (F : Type*) (D k : ℕ) where
  live : F → Fin D → Bool
  test : F → F → Fin D → Fin D → Fin k → Bool
  symmetric : ∀ a b i j, (∃ t, test a b i j t) ↔ (∃ t, test b a j i t)

namespace First
variable {F : Type*} {D k p : ℕ} (H : First F D k)

def seen (a b : F) (i j : Fin D) : Bool :=
  H.live a i && H.live b j && (List.finRange k).any (H.test a b i j)

theorem seen_iff (a b : F) (i j : Fin D) :
    H.seen a b i j ↔ H.live a i ∧ H.live b j ∧ ∃ t, H.test a b i j t := by
  simp [seen,and_assoc]

theorem seen_swap (a b : F) (i j : Fin D) :
    H.seen a b i j = H.seen b a j i := by
  apply Bool.eq_iff_iff.mpr
  rw [seen_iff,seen_iff,H.symmetric]
  exact and_left_comm

def forbidden (a b : F) : Finset (Fin D) :=
  (univ.filter fun u : Fin D × Fin D => H.seen a b u.1 u.2).image fun u => u.1+u.2

theorem mem_forbidden (a b : F) (s : Fin D) :
    s ∈ H.forbidden a b ↔ ∃ i j, H.seen a b i j ∧ i+j = s := by
  simp [forbidden]

theorem same_forbidden (a b : F) : H.forbidden a b = H.forbidden b a := by
  ext s
  rw [mem_forbidden,mem_forbidden]
  constructor <;> rintro ⟨i,j,h,rfl⟩ <;> exact ⟨j,i,(seen_swap _ _ _ _ _).trans h,add_comm _ _⟩

/-- Each side has at most two occupied segments. On a segment the rank
differs from its slot by a fixed residue. The only input about the first
construction is the lowest-digit equation at every retained hit. -/
structure Digits (p : ℕ) where
  segment : F → Fin D → Fin 2
  rank : F → Fin D → ℕ
  shift : F → Fin 2 → ZMod p
  target : F → F → Fin 2 → Fin 2 → Fin k → ZMod p
  offset : ∀ a i, H.live a i →
    (rank a i : ZMod p) = (i.val : ZMod p) + shift a (segment a i)
  low : ∀ a b i j t, H.live a i → H.live b j → H.test a b i j t →
    (rank a i : ZMod p) + (rank b j : ZMod p) = target a b (segment a i) (segment b j) t

variable {H} (L : H.Digits p)

def mark (a b : F) (u : Fin 2 × Fin 2 × Fin k) : ZMod p :=
  L.target a b u.1 u.2.1 u.2.2 - L.shift a u.1 - L.shift b u.2.1

lemma rank_sum (a b : F) (i j : Fin D) (t : Fin k) (hi : H.live a i) (hj : H.live b j)
    (ht : H.test a b i j t) :
    ((i.val+j.val : ℕ) : ZMod p) = mark L a b (L.segment a i,L.segment b j,t) := by
  simp only [mark,← L.low a b i j t hi hj ht,L.offset a i hi,L.offset b j hj,Nat.cast_add]
  abel

variable [NeZero D]

def code (a b : F) (u : Fin 2 × Fin 2 × Fin k) : Fin D :=
  ⟨(mark L a b u).val % D,Nat.mod_lt _ (NeZero.pos D)⟩

theorem forced (hp : 2*D < p) (a b : F) (i j : Fin D) (t : Fin k)
    (hi : H.live a i) (hj : H.live b j) (ht : H.test a b i j t) :
    i+j = code L a b (L.segment a i,L.segment b j,t) := by
  apply Fin.ext
  simp only [Fin.val_add,code,← rank_sum L a b i j t hi hj ht]
  rw [ZMod.val_natCast_of_lt (by omega)]

include L in
theorem forbidden_card (hp : 2*D < p) (a b : F) :
    (H.forbidden a b).card ≤ 4*k := by
  have sub : H.forbidden a b ⊆ univ.image (code L a b) := by
    intro s hs
    obtain ⟨i,j,he,rfl⟩ := (H.mem_forbidden a b s).mp hs
    obtain ⟨hi,hj,t,ht⟩ := (H.seen_iff a b i j).mp he
    exact mem_image.mpr ⟨_,mem_univ _,(forced L hp a b i j t hi hj ht).symm⟩
  apply ((card_le_card sub).trans card_image_le).trans
  simp [Fintype.card_prod]
  omega

end First

end FlatGraphs.Reflection
end

/-! ## Why a fiber of length D supplies just two possible offsets -/
noncomputable section
namespace FlatGraphs.Reflection

namespace First
variable {F : Type*} {D k r p : ℕ}

/-- A first cell has length r. A fiber may start inside a cell. -/
def segment (r x : ℕ) (i : Fin D) : Fin 2 := if x%r+i.val < r then 0 else 1

lemma decompose (hr : D < r) (x : ℕ) (i : Fin D) :
    (x+i.val)/r = x/r + (segment r x i).val ∧
      (x+i.val)%r + r*(segment r x i).val = x%r+i.val := by
  have hp : 0 < r := by omega
  have ha := Nat.mod_lt x hp
  have hb := Nat.mod_add_div x r
  have hl : (x+i.val)/r = x/r + (segment r x i).val := by
    apply Nat.div_eq_of_lt_le
    · rw [add_mul,mul_comm (x/r) r]
      unfold segment
      split <;> simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul] <;> omega
    · rw [add_mul,add_mul,one_mul,mul_comm (x/r) r]
      unfold segment
      split <;> simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul] <;> omega
  have ht := Nat.mod_add_div (x+i.val) r
  rw [hl,mul_add] at ht
  exact ⟨hl,by omega⟩

/-- The same actual ranks may come from a partial last fiber. Nothing
is required of the first equation on dummy slots. -/
def fromRanks (H : First F D k) (hr : D < r) (x : F → ℕ)
    (c : ℕ → ℕ → Fin k → ZMod p)
    (hl : ∀ a b i j t, H.live a i → H.live b j → H.test a b i j t →
      (↑((x a+i.val)%r) : ZMod p) + ↑((x b+j.val)%r) =
        c ((x a+i.val)/r) ((x b+j.val)/r) t) :
    H.Digits p where
  segment a := segment r (x a)
  rank a i := (x a+i.val)%r
  shift a u := ↑(x a%r) - (r:ZMod p)*u.val
  target a b u v := c (x a/r+u.val) (x b/r+v.val)
  offset a i _ := by
    have he := congrArg (fun z : ℕ => (z:ZMod p)) (decompose hr (x a) i).2
    push_cast at he
    rw [← add_sub_assoc,add_comm _ (↑(x a%r):ZMod p),← he,add_sub_cancel_right]
  low a b i j t hi hj ht := by
    rw [hl a b i j t hi hj ht,(decompose hr (x a) i).1,(decompose hr (x b) j).1]

end First

end FlatGraphs.Reflection
end
