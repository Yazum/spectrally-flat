import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Energy

/-! ## Weighted row bound for a symmetric edit matrix -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

def rowCost (A : Matrix I I ℝ) (w : I → ℝ) (i : I) := ∑ j, |A i j| * w j

theorem weighted_norm {A : Matrix I I ℝ} (hs : A.IsHermitian) {w : I → ℝ}
    (hw : ∀ i, 0 < w i) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, rowCost A w i ≤ C * w i) : ‖A‖ ≤ C := by
  rw [norm_spectral hs, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨x, hx, he⟩ := (spectral_iff hs (hs.eigenvalues i)).mp ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i => |x i| / w i)
    (univ_nonempty_iff.mpr ⟨j⟩)
  have hp := (div_pos (abs_pos.mpr hj) (hw j)).trans_le (hk j (mem_univ _))
  let b := |x k| / w k
  have hb : b * w k = |x k| := div_mul_cancel₀ _ (hw k).ne'
  have hk' : 0 < |x k| := hb ▸ (mul_pos hp (hw k) : 0 < b * w k)
  apply le_of_mul_le_mul_right _ hk'
  rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← he, mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |A k j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, b * (|A k j| * w j) := sum_le_sum fun j hj => by
      rw [abs_mul,mul_left_comm b]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw j)).mp (hk j hj)) (abs_nonneg _)
    _ ≤ b * (C * w k) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h k) hp.le
    _ = _ := by rw [mul_left_comm,hb]

end FlatGraphs
end

/-! ## Comparing norms of real matrices by their absolute values -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem norm_domination {A B : Matrix I I ℝ}
    (h : ∀ i j, |A i j| ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  refine norm_le_via_sqsum (norm_nonneg _) fun x => ?_
  have he : sqsum (fun i => |x i|) = sqsum x := by simp [sqsum]
  rw [← he]
  refine le_trans ?_ (sqsum_mulVec _ _)
  refine sum_le_sum fun i _ => ?_
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self _)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _))

theorem norm_from_load {M : Matrix I I ℝ} {L : ℝ} (hL : 0 ≤ L) (hm : ∀ i j, 0 ≤ M i j)
    (hl : ∀ j, ∑ i, (∑ k, M i k) * M i j ≤ L) :
    ‖M‖ ≤ Real.sqrt L := by
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  apply norm_of_row_bound (isHermitian_conjTranspose_mul_self _) hL
  intro j
  have hp (k : I) : 0 ≤ (Mᴴ * M) j k := by
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial]
    exact sum_nonneg fun i _ => mul_nonneg (hm i j) (hm i k)
  simp_rw [abs_of_nonneg (hp _), Matrix.mul_apply, conjTranspose_apply, star_trivial]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  simpa only [mul_comm] using hl j

end FlatGraphs
end
