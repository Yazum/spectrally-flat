import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Boundary
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Sums

/-! ## The real matrix of a binary array -/
noncomputable section
namespace FlatGraphs.Rect
open Finset
open scoped Matrix.Norms.L2Operator
variable {n g : ℕ} {A B : Board n}

def realBoard (B : Board n) := B.map (fun z => (z:ℝ))

lemma realBoard_apply (B : Board n) (i j : Fin n) : realBoard B i j = (B i j:ℝ) := rfl

lemma Binary.gap (hA : Binary A) (hB : Binary B) (i j : Fin n) :
    |(A i j:ℝ) - B i j| ≤ 1 := by
  have ha : (A i j:ℝ) ≤ 1 := by exact_mod_cast hA.bit i j
  have hb : (B i j:ℝ) ≤ 1 := by exact_mod_cast hB.bit i j
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (A i j) (α := ℝ)],
    by linarith [Nat.cast_nonneg (B i j) (α := ℝ)]⟩

namespace Partition
variable (P : Partition n g)

def links (i : Fin n) :=
  (univ.filter (fun j => P.link i j)) ∪ (univ.filter (fun j => P.link j i))

lemma small_links (i : Fin n) : (P.links i).card ≤ 2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add
    (show (univ.filter (fun j => P.link i j)).card ≤ 1 from ?_)
    (show (univ.filter (fun j => P.link j i)).card ≤ 1 from ?_))
  · apply card_le_one.mpr
    intro j hj l hl
    have hj' := (mem_filter.mp hj).2
    have hl' := (mem_filter.mp hl).2
    have he : P.locate j = P.locate l := Fin.ext (hj'.2.2.trans hl'.2.2.symm)
    exact Fin.ext (hj'.2.1.trans ((congrArg P.left he).trans hl'.2.1.symm))
  · apply card_le_one.mpr
    intro j hj l hl
    have hj' := (mem_filter.mp hj).2
    have hl' := (mem_filter.mp hl).2
    have he : P.locate j = P.locate l :=
      Fin.ext (Nat.succ.inj (hj'.2.2.symm.trans hl'.2.2))
    exact Fin.ext (hj'.1.trans ((congrArg P.left he).trans hl'.1.symm))

lemma keep (hA : Binary A) (hB : Binary B) (h : P.LocalEdit A B)
    {i j : Fin n} (hij : P.locate i ≠ P.locate j) (hn : j ∉ P.links i) : A i j = B i j := by
  simp only [links,mem_union,mem_filter,mem_univ,true_and,not_or] at hn
  rcases lt_or_gt_of_ne (show i ≠ j from fun he => hij (congrArg P.locate he)) with hi|hi
  · exact h i j hi hij hn.1
  · rw [hA.eq j i,hB.eq j i]
    exact h j i hi (Ne.symm hij) hn.2

theorem row_gap (hA : Binary A) (hB : Binary B) (h : P.LocalEdit A B) (i : Fin n) :
    ∑ j, |(A i j:ℝ) - B i j| ≤ (P.size (P.locate i):ℝ) + 2 := by
  let k := P.locate i
  let s := slice n (P.left k) (P.right k)
  have hs : s.card = P.size k := slice_card (P.upper k)
  have hz (j : Fin n) (_ : j ∈ univ) (hj : j ∉ s ∪ P.links i) :
      |(A i j:ℝ) - B i j| = 0 := by
    have h₁ : P.locate i ≠ P.locate j := fun he => hj
      (mem_union_left _ ((P.within_iff _ _).mpr he.symm))
    rw [P.keep hA hB h h₁ (fun he => hj (mem_union_right _ he)),sub_self,abs_zero]
  rw [← sum_subset (subset_univ (s ∪ P.links i)) hz]
  have hc : (s ∪ P.links i).card ≤ P.size k + 2 :=
    (card_union_le _ _).trans (Nat.add_le_add hs.le (P.small_links i))
  exact (sum_le_card_nsmul _ _ _ (fun j _ => hA.gap hB i j)).trans
    (by rw [nsmul_eq_mul,mul_one]; exact_mod_cast hc)

theorem edit_cost (hA : Binary A) (hB : Binary B) (h : P.LocalEdit A B)
    {L : ℕ} (hL : ∀ k, P.size k ≤ L) :
    ‖realBoard A - realBoard B‖ ≤ (L:ℝ)+2 := by
  have hh (C : Board n) (hc : Binary C) : (realBoard C).IsHermitian := by
    ext i j
    simp [realBoard,hc.eq i j]
  refine weighted_norm ((hh _ hA).sub (hh _ hB)) (w := fun _ => 1)
    (fun _ => one_pos) (by positivity) ?_
  intro i
  simp only [rowCost,mul_one,Matrix.sub_apply,realBoard_apply]
  exact (P.row_gap hA hB h i).trans (by exact_mod_cast Nat.add_le_add_right (hL _) 2)

end Partition
end FlatGraphs.Rect
end

/-! ## Computing all residual prefixes from separated queries -/
namespace FlatGraphs.Rect.Partition
open Finset
variable {n g : ℕ} (P : Partition n g) (B : Board n) (d : ℕ)

lemma blank (k : Fin g) : P.block (P.external B d) k = 0 := by
  ext i j
  exact P.erase B d _ _ (by rw [P.locate_place,P.locate_place])

def externalCut (P : Partition n g) (d : ℕ) (c : Counter) : ℕ → ℕ → ℕ :=
  P.updated c (fun _ _ _ _ _ => 0) (switched n d c)

theorem externalCut_eq {x y : ℕ} (h : x ≤ y) (hy : y ≤ n) :
    P.externalCut d (edges B) x y = edges (P.external B d) 0 x y n := by
  refine P.updated_eq (P.external_local B d) _ _ _ (fun _ _ _ _ => rfl) ?_
    (P.external_switched B d) _ _ h hy
  intro k a b u v
  simp [P.blank,edges]

def externalSum (P : Partition n g) (d : ℕ) (c : Counter) (k : Fin g) (z : ℕ) : ℕ :=
  let f := P.externalCut d c
  let l := P.left k
  let r := P.right k
  (f l l - f l z) + (f z r - f l r)

lemma same_zero (k : Fin g) {z : ℕ} (hz : z ≤ P.right k) :
    edges (P.external B d) (P.left k) z (P.left k) (P.right k) = 0 := by
  rw [P.local_edges _ k le_rfl hz le_rfl le_rfl]
  simp [P.blank,edges]

lemma externalSum_eq (hB : Binary B) (k : Fin g) {z : ℕ}
    (hl : P.left k ≤ z) (hr : z ≤ P.right k) :
    P.externalSum d (edges B) k z =
      ∑ i ∈ slice n (P.left k) z, ∑ j, P.external B d i j := by
  let l := P.left k
  let E := P.external B d
  have hn := P.upper k
  have hz := hr.trans hn
  have hh : edges E l z 0 n = ∑ i ∈ slice n l z, ∑ j, E i j := by rw [edges,full]
  change P.externalSum d (edges B) k z = ∑ i ∈ slice n l z, ∑ j, E i j
  rw [← hh,right_split _ (Nat.zero_le l) (hl.trans hz) l z,
    right_split _ (hl.trans hr) hn l z,P.same_zero B d k hr,
    symmetric (P.external_binary B d hB).symm l z 0 l]
  dsimp only [externalSum]
  rw [P.externalCut_eq B d le_rfl (hl.trans hz),P.externalCut_eq B d hl hz,
    P.externalCut_eq B d hr hn,P.externalCut_eq B d (hl.trans hr) hn,
    right_split _ hl hz 0 (P.left k),left_split _ (Nat.zero_le _) hl (P.right k) n]
  dsimp only [E,l]
  omega

def demandSum (P : Partition n g) (d : ℕ) (c : Counter) (k : Fin g) (t : ℕ) : ℕ :=
  t*d - P.externalSum d c k (P.left k+t)

theorem demandSum_eq (hB : Binary B) (hd : ∀ i, ∑ j, P.external B d i j ≤ d)
    (k : Fin g) {t : ℕ} (ht : t ≤ P.size k) :
    P.demandSum d (edges B) k t =
      ∑ i ∈ slice (P.size k) 0 t, P.need B d (P.place k i) := by
  have hl := Nat.le_add_right (P.left k) t
  have hr : P.left k+t ≤ P.right k := by unfold size at ht; have := P.part k; omega
  rw [demandSum,P.externalSum_eq B d hB k hl hr,P.sum_inside k _ le_rfl hr,
    Nat.sub_self,Nat.add_sub_cancel_left]
  symm
  have he : (∑ i ∈ slice (P.size k) 0 t, P.need B d (P.place k i)) +
      (∑ i ∈ slice (P.size k) 0 t, ∑ j, P.external B d (P.place k i) j) = t*d := by
    rw [← sum_add_distrib]
    simp only [need,Nat.sub_add_cancel (hd _),sum_const,smul_eq_mul,slice_card ht,Nat.sub_zero]
  omega

end FlatGraphs.Rect.Partition

/-! ## The row error and demand bounds -/
noncomputable section
namespace FlatGraphs.Rect
open Finset

variable {n g d R L : ℕ} {B : Board n} {p : ℝ}

structure Near (B : Board n) (d R L : ℕ) (p : ℝ) : Prop where
  bin : Binary B
  degree : ∀ i, |(↑(∑ j, B i j):ℝ) - (d - (R:ℝ))| ≤ (R:ℝ)/20
  density : ∀ (i : Fin n) (a b : ℕ), a ≤ b → b ≤ n → b-a ≤ L →
    |(edges B i (i.val+1) a b:ℝ) - p*(b-a:ℕ)| ≤ (R:ℝ)/20

namespace Partition
variable (P : Partition n g)

lemma changed_links (h : Binary B) (d : ℕ) (i : Fin n) :
    |(↑(∑ j, P.external B d i j):ℝ) +
      edges B i (i.val+1) (P.left (P.locate i)) (P.right (P.locate i)) -
      (↑(∑ j, B i j):ℝ)| ≤ 2 := by
  let f (j : Fin n) := (P.external B d i j:ℝ) + (P.inside B i j:ℝ) - B i j
  have hi : ∑ j, P.inside B i j =
      edges B i (i.val+1) (P.left (P.locate i)) (P.right (P.locate i)) := by
    rw [row_sum]
    have he : slice n (P.left (P.locate i)) (P.right (P.locate i)) =
        univ.filter (fun j => P.locate i = P.locate j) := by
      ext j
      simp only [within_iff,mem_filter,mem_univ,true_and,eq_comm (a := P.locate j)]
    rw [he,sum_filter]
    rfl
  have he : ∑ j ∈ P.links i, f j = ∑ j, f j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    by_cases hl : P.locate i = P.locate j
    · simp [f,inside,hl,P.erase B d i j hl]
    have h' := P.keep (P.external_binary B d h) h (P.external_local B d) hl hj
    simp [f,h',inside,hl]
  rw [← hi,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,← sum_sub_distrib,← he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hf (j : Fin n) : |f j| ≤ 1 := by
    by_cases hl : P.locate i = P.locate j
    · simp [f,inside,hl,P.erase B d i j hl]
    simpa [f,inside,hl] using (P.external_binary B d h).gap h i j
  exact (sum_le_card_nsmul _ _ _ (fun j _ => hf j)).trans
    (by rw [nsmul_eq_mul,mul_one]; exact_mod_cast P.small_links i)

theorem signed_error (h : Near B d R L p) (hL : ∀ k, P.size k ≤ L) (i : Fin n) :
    |(d:ℝ) - ↑(∑ j, P.external B d i j) - p*P.size (P.locate i) - R| ≤ (R:ℝ)/10 + 2 := by
  have hd := abs_le.mp (h.degree i)
  have hm := abs_le.mp (h.density i _ _ (P.part (P.locate i)).le (P.upper _) (hL _))
  have he := abs_le.mp (P.changed_links h.bin d i)
  unfold size
  exact abs_le.mpr ⟨by linarith only [hd.2,hm.1,he.2],by linarith only [hd.1,hm.2,he.1]⟩

theorem fits (h : Near B d R L p) (hL : ∀ k, P.size k ≤ L)
    (hR : 500 ≤ R) (hp : 0 ≤ p) (i : Fin n) : ∑ j, P.external B d i j ≤ d := by
  have hr : (500:ℝ) ≤ R := by exact_mod_cast hR
  have he := (abs_le.mp (P.signed_error h hL i)).1
  have hh := mul_nonneg hp (Nat.cast_nonneg (P.size (P.locate i)) : (0:ℝ) ≤ _)
  exact_mod_cast (show (↑(∑ j, P.external B d i j):ℝ) ≤ d by linarith)

theorem demand_error (h : Near B d R L p) (hL : ∀ k, P.size k ≤ L)
    (hR : 500 ≤ R) (hp : 0 ≤ p) (k : Fin g) (i : Fin (P.size k)) :
    |(P.need B d (P.place k i):ℝ) - p*P.size k - R| ≤ (R:ℝ)/10 + 2 := by
  rw [need,Nat.cast_sub (P.fits h hL hR hp _)]
  simpa only [P.locate_place] using P.signed_error h hL (P.place k i)

end Partition
end FlatGraphs.Rect
end
