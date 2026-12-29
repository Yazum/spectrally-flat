import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Simple

/-! ## Periodic row intervals

An absolute slot has one source row, a column given by its residue, and an
incoming index given by its quotient. Empty rows need no special search.
-/
namespace FlatGraphs.Prefix

def load (Q total j : ℕ) : ℕ := total / Q + if j < total % Q then 1 else 0

lemma load_iff {Q j T k : ℕ} (hj : j < Q) :
    k < load Q T j ↔ j + Q*k < T := by
  have hQ : 0 < Q := by omega
  have ht := Nat.mod_add_div T Q
  have hm := Nat.mod_lt T hQ
  unfold load
  rcases lt_trichotomy k (T/Q) with h | h | h
  · have he := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at he
    omega
  · subst k
    split <;> omega
  · have he := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at he
    split <;> omega

structure Rows (n Q : ℕ) where
  f : ℕ → ℕ
  start : f 0 = 0
  mono : Monotone f
  width : ∀ i < n, f (i+1) ≤ f i + Q
  pos : 0 < Q

namespace Rows
variable {n Q : ℕ} (r : Rows n Q)

def count (i : Fin n) := r.f (i.val+1) - r.f i

end Rows
end FlatGraphs.Prefix

/-! ## Whole-interval access to consecutive rows of cyclic tokens -/
namespace FlatGraphs.Rect
open Finset Prefix
variable {Q : ℕ}

def loadSum (Q T x : ℕ) := x*(T/Q) + min x (T%Q)

lemma load_sum (T : ℕ) {x : ℕ} (hx : x ≤ Q) :
    ∑ j ∈ slice Q 0 x, load Q T j = loadSum Q T x := by
  unfold load loadSum
  rw [sum_add_distrib,← sum_filter]
  have he : (slice Q 0 x).filter (fun j => j.val < T%Q) = slice Q 0 (min x (T%Q)) := by
    ext j
    simp only [mem_filter,mem_slice]
    omega
  rw [he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,slice_card hx,
    slice_card ((min_le_left _ _).trans hx)]
  simp

lemma load_total (T : ℕ) (hq : 0 < Q) : ∑ j : Fin Q, load Q T j = T := by
  have h := load_sum T (le_refl Q)
  rw [full,loadSum,min_eq_right (Nat.mod_lt T hq).le,Nat.div_add_mod] at h
  exact h

lemma load_mono (j : Fin Q) {x y : ℕ} (h : x ≤ y) : load Q x j ≤ load Q y j := by
  by_contra! hn
  exact (lt_irrefl _ ((load_iff j.isLt).mpr (((load_iff j.isLt).mp hn).trans_le h)))

lemma load_width (j : Fin Q) {x y : ℕ} (h : y ≤ x+Q) :
    load Q y j ≤ load Q x j + 1 := by
  by_contra! hn
  have hl := (load_iff j.isLt).mp hn
  rw [Nat.mul_succ] at hl
  exact lt_irrefl _ ((load_iff j.isLt).mpr (by omega : j.val+Q*load Q x j < x))

end FlatGraphs.Rect

/-! ## Consecutive modular runs with different source and target sizes -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect Prefix

variable {m q : ℕ} (r : Rows m q)

def hit (i : Fin m) (j : Fin q) :=
  load q (r.f (i.val+1)) j - load q (r.f i) j

theorem hit_bit (i : Fin m) (j : Fin q) : hit r i j ≤ 1 := by
  have := load_width j (r.width _ i.isLt)
  unfold hit
  omega

lemma hit_add (i : Fin m) (j : Fin q) :
    hit r i j + load q (r.f i) j = load q (r.f (i.val+1)) j :=
  Nat.sub_add_cancel (load_mono j (r.mono (Nat.le_succ _)))

theorem sent_hit (i : Fin m) : ∑ j, hit r i j = r.count i := by
  have he := sum_congr (s₁ := (univ : Finset (Fin q))) rfl (fun j _ => hit_add r i j)
  rw [sum_add_distrib,load_total _ r.pos,load_total _ r.pos] at he
  unfold Rows.count
  omega

theorem received (j : Fin q) {b : ℕ} (hb : b ≤ m) :
    ∑ i ∈ slice m 0 b, hit r i j = load q (r.f b) j := by
  induction b with
  | zero => simp [r.start,load]
  | succ b ih =>
    have hi : b < m := hb
    rw [sum_split _ (Nat.zero_le b) (Nat.le_succ b),single (⟨b,hi⟩ : Fin m),
      sum_singleton,ih hi.le,add_comm]
    exact hit_add r ⟨b,hi⟩ j

theorem received_all (j : Fin q) : ∑ i, hit r i j = load q (r.f m) j := by
  simpa only [full] using received r j (le_refl m)

/-- The two prefix lengths in each coordinate are clipped separately. -/
def hits (m q : ℕ) (f : ℕ → ℕ) : Counter := fun a b x y =>
  let h := fun u v => loadSum q (f (min u m)) (min v q)
  if a ≤ b ∧ x ≤ y then h b y + h a x - (h a y + h b x) else 0

lemma head_hit (b y : ℕ) : (∑ i ∈ slice m 0 b, ∑ j ∈ slice q 0 y, hit r i j) =
    loadSum q (r.f (min b m)) (min y q) := by
  have he (n t : ℕ) : slice n 0 t = slice n 0 (min t n) := by
    ext i; rw [mem_slice,mem_slice]; omega
  rw [he m b,he q y,sum_comm]
  simp only [received r _ (min_le_right _ _),load_sum _ (min_le_right _ _)]

theorem hits_eq (a b x y : ℕ) :
    hits m q r.f a b x y = ∑ i ∈ slice m a b, ∑ j ∈ slice q x y, hit r i j := by
  unfold hits
  dsimp only
  split
  · next h =>
    simp only [← head_hit r]
    rw [sum_split _ (Nat.zero_le a) h.1,sum_split _ (Nat.zero_le a) h.1]
    have ht := sum_congr (s₁ := slice m a b) rfl fun i _ =>
      sum_split (hit r i) (Nat.zero_le x) h.2
    rw [sum_add_distrib] at ht
    omega
  · next h =>
    by_cases ha : a ≤ b
    · simp [empty (by omega : y ≤ x)]
    · simp [empty (by omega : b ≤ a)]

end FlatGraphs.Triangle
end
