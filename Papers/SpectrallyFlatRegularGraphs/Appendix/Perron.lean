import Papers.SpectrallyFlatRegularGraphs.Revised.Energy.Graphs

/-! # The largest eigenvalue and the degree second moment -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open scoped Matrix.Norms.L2Operator
namespace Budget

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Shifting by the operator norm makes every spectral value nonnegative. -/
lemma shift_norm (ha : A.IsHermitian) {t : ℝ} (ht : ∀ i, ha.eigenvalues i ≤ t)
    (ht₀ : 0 ≤ t) : ‖A + ‖A‖ • (1:Matrix (Fin n) (Fin n) ℝ)‖ ≤ t+‖A‖ := by
  let U := ha.eigenvectorUnitary
  let d (i : Fin n) := ha.eigenvalues i + ‖A‖
  have he : A + ‖A‖ • (1:Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (diagonal d) := by
    have hd : diagonal d = diagonal (fun i => ha.eigenvalues i) +
        ‖A‖ • (1:Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases e : i=j <;> simp [e,d]
    rw [hd,map_add,map_smul,map_one]
    exact congrArg (· + ‖A‖ • (1:Matrix (Fin n) (Fin n) ℝ)) ha.spectral_theorem
  rw [he,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hi := abs_le.mp (spectral_le ha i)
  have hh : 0 ≤ d i := by unfold d; linarith
  rw [Real.norm_eq_abs,abs_of_nonneg hh]
  exact add_le_add (ht i) le_rfl

lemma perron (ha : A.IsHermitian) (h₀ : ∀ i j, 0 ≤ A i j) {t : ℝ}
    (ht : ∀ i, ha.eigenvalues i ≤ t) (ht₀ : 0 ≤ t) : ‖A‖ ≤ t := by
  rw [norm_spectral ha,pi_norm_le_iff_of_nonneg ht₀]
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨x,hx,he⟩ := (spectral_iff ha _).mp ⟨i,rfl⟩
  let z (j) := |x j|
  let M := A + ‖A‖ • (1:Matrix (Fin n) (Fin n) ℝ)
  have hm (j) : (|ha.eigenvalues i|+‖A‖)*z j ≤ (M *ᵥ z) j := by
    have hh : |ha.eigenvalues i| * z j ≤ (A *ᵥ z) j := by
      rw [show z j = |x j| from rfl,← abs_mul,← smul_eq_mul,← Pi.smul_apply,← he]
      simp only [mulVec,dotProduct]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun k _ => by rw [abs_mul,abs_of_nonneg (h₀ j k)]
    unfold M
    rw [add_mul,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact add_le_add hh le_rfl
  have hz : 0 < sqsum z := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    change x j ≠ 0 at hj
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ j,by
      exact pow_pos (abs_pos.mpr hj) 2⟩
  have hsq : (|ha.eigenvalues i|+‖A‖)^2 * sqsum z ≤ sqsum (M *ᵥ z) := by
    unfold sqsum
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by unfold z; positivity) (hm j) 2
  have hp := (le_of_mul_le_mul_right (hsq.trans (sqsum_mulVec M z)) hz)
  have hs := (sq_le_sq₀ (by positivity) (norm_nonneg M)).mp hp
  exact le_of_add_le_add_right (hs.trans (shift_norm ha ht ht₀))

end Budget

end FlatGraphs.Appendix
