import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Cells

/-! ## Symmetric sums of disjoint additive matchings -/
namespace FlatGraphs.Rect
open Finset

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {Q n : ℕ}
    (e : Fin Q ≃ A)

def matchTile (s : Finset A) : Board Q :=
  fun x y => if e x + e y ∈ s then 1 else 0

lemma matchTile_swap (s : Finset A) : (matchTile e s).transpose = matchTile e s := by
  ext x y
  simp only [Matrix.transpose_apply,matchTile,add_comm]

lemma matchTile_bit (s : Finset A) (x y : Fin Q) : matchTile e s x y ≤ 1 := by
  unfold matchTile
  split <;> simp

/-- The row count is preserved when the labels are replaced but their number is kept. -/
theorem matchTile_sum (s : Finset A) (x : Fin Q) : ∑ y, matchTile e s x y = s.card := by
  simp only [matchTile,← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_bij (fun y _ => e x + e y)
  · intro y hy
    exact (mem_filter.mp hy).2
  · exact fun _ _ _ _ he => e.injective (add_left_cancel he)
  · intro a ha
    obtain ⟨y,hy⟩ := e.surjective (a - e x)
    have he : e x + e y = a := by rw [hy,add_comm,sub_add_cancel]
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact ha⟩,he⟩

def oneShift (t : A) (a b : ℕ) :=
  ((slice Q 0 a).filter fun x => (e.symm (t - e x)).val < b).card

theorem shift_head (s : Finset A) (a b : ℕ) :
    headCount (matchTile e s) a b = ∑ t ∈ s, oneShift e t a b := by
  have count (i j : Fin Q) : matchTile e s i j =
      ∑ t ∈ s, if j = e.symm (t - e i) then (1:ℕ) else 0 := by
    have hi (t : A) : j = e.symm (t - e i) ↔ e i + e j = t := by
      rw [← e.apply_eq_iff_eq,e.apply_symm_apply,eq_sub_iff_add_eq,add_comm]
    simp only [hi,Finset.sum_ite_eq,matchTile]
  rw [headCount,edges]
  simp_rw [count]
  rw [sum_comm (s := slice Q 0 a) (t := slice Q 0 b)]
  simp_rw [sum_comm (s := slice Q 0 a) (t := s)]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  simp [oneShift,Finset.sum_boole]

variable (hq : 0 < Q) (S : ℕ → ℕ → Finset A)

def additiveGrid (n : ℕ) (hq : 0 < Q) (S : ℕ → ℕ → Finset A) : Board n :=
  grid n hq (fun i j => matchTile e (S i j))

theorem additive_binary (hs : ∀ i j, i*Q < n → j*Q < n → S i j = S j i) :
    Binary (additiveGrid e n hq S) := by
  apply Grid.binary
  · intro i j hi hj
    rw [matchTile_swap,hs i j hi hj]
  · exact fun _ _ _ _ => matchTile_bit e _

theorem additive_regular (n : ℕ) :
    Grid.RegularTiles n (fun i j => matchTile e (S i j)) (fun i j => (S i j).card) :=
  fun _ _ _ _ => matchTile_sum e _

end FlatGraphs.Rect

/-! ## A counter for additive shifts from whole-cell summaries -/
namespace FlatGraphs.Rect
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K] {n p w : ℕ}
    (l : Fin p ≃ K) (hp : 0 < p) (S : ℕ → ℕ → Finset K)
    {H tot row : ℕ → ℕ → ℕ}

def pairShift (i j a b : ℕ) : ℕ := ∑ t ∈ S i j, oneShift l t a b

theorem additive_summaries
    (ht : ∀ i j, tot i j = ∑ a ∈ range i, ∑ b ∈ range j, H a b)
    (hr : ∀ i j, row i j = ∑ b ∈ range j, H i b) :
    Summaries n p H (additiveGrid l n hp S) tot row (pairShift l S) := by
  apply Grid.summaries hp
  · exact fun i j _ _ => ht i j
  · exact fun i j _ _ => hr i j
  · exact fun i j a b _ _ _ _ _ _ => (shift_head l (S i j) a b).symm

theorem additive_rows (hs : ∀ i j, S i j = S j i)
    (h : ∀ i j, (S i j).card = H i j) :
    CellRows (additiveGrid l n hp S) p H := by
  apply Grid.rows hp (additive_binary l hp S fun i j _ _ => hs i j).1
  exact fun i j _ _ x => (matchTile_sum l (S i j) x).trans (h i j)

theorem additive_bound (hw : ∀ i j, (S i j).card ≤ w) :
    CellBound (additiveGrid l n hp S) p w :=
  Grid.bound hp (additive_regular l S n) (fun i j _ _ => hw i j)

end FlatGraphs.Rect
