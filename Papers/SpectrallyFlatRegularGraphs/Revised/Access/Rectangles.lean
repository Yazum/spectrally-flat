import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Directed half-open rectangle counts, including overlapping intervals -/
namespace FlatGraphs.Rect
open Finset

variable {n : ℕ}

abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

def slice (n a b : ℕ) := univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b

@[simp] lemma mem_slice {a b : ℕ} {i : Fin n} :
    i ∈ slice n a b ↔ a ≤ i.val ∧ i.val < b := by simp [slice]

@[simp] lemma full : slice n 0 n = univ := by ext i; simp

@[simp] lemma empty {a b : ℕ} (hab : b ≤ a) : slice n a b = ∅ := by
  ext i
  simp only [mem_slice,notMem_empty,iff_false]
  omega

@[simp] lemma single (i : Fin n) : slice n i (i.val+1) = {i} := by
  ext j
  simp only [mem_slice,mem_singleton,Fin.ext_iff]
  omega

lemma split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice n a c = slice n a b ∪ slice n b c := by
  ext i
  simp only [mem_slice,mem_union]
  omega

lemma disjoint (n a b c : ℕ) : Disjoint (slice n a b) (slice n b c) := by
  exact disjoint_left.mpr (fun _ hl hr => (mem_slice.mp hl).2.not_ge (mem_slice.mp hr).1)

lemma sum_split {M : Type*} [AddCommMonoid M] (f : Fin n → M)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ i ∈ slice n a c, f i = ∑ i ∈ slice n a b, f i + ∑ i ∈ slice n b c, f i := by
  rw [split hab hbc,sum_union (disjoint _ _ _ _)]

lemma slice_card {a b : ℕ} (hb : b ≤ n) : (slice n a b).card = b-a := by
  have he : (slice n a b).image Fin.val = Ico a b := by
    ext i
    simp only [mem_image,mem_slice,mem_Ico]
    exact ⟨by rintro ⟨j,h,rfl⟩; exact h,fun h => ⟨⟨i,h.2.trans_le hb⟩,h,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,Nat.card_Ico]

def edges (B : Board n) (a b c d : ℕ) : ℕ :=
  ∑ i ∈ slice n a b, ∑ j ∈ slice n c d, B i j

lemma left_split (B : Board n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x y : ℕ) :
    edges B a c x y = edges B a b x y + edges B b c x y :=
  sum_split _ hab hbc

lemma right_split (B : Board n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x y : ℕ) :
    edges B x y a c = edges B x y a b + edges B x y b c := by
  simp only [edges,sum_split _ hab hbc,sum_add_distrib]

lemma transpose (B : Board n) (a b c d : ℕ) :
    edges B.transpose a b c d = edges B c d a b := by
  simp only [edges,Matrix.transpose_apply]
  rw [sum_comm]

lemma symmetric {B : Board n} (h : B.IsSymm) (a b c d : ℕ) :
    edges B a b c d = edges B c d a b := by
  simpa only [h.eq] using transpose B a b c d

@[simp] lemma offset (B : Board n) (i j : Fin n) :
    edges B i (i.val+1) j (j.val+1) = B i j := by simp [edges]

lemma row_sum (B : Board n) (i : Fin n) (c d : ℕ) :
    edges B i (i.val+1) c d = ∑ j ∈ slice n c d, B i j := by simp [edges]

lemma extend_prefix (B : Board n) (i j : Fin n) :
    edges B i (i.val+1) 0 (j.val+1) = edges B i (i.val+1) 0 j + B i j := by
  rw [right_split B (Nat.zero_le j.val) (Nat.le_succ _) _ _,offset]

end FlatGraphs.Rect
