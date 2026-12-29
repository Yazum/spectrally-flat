import Papers.SpectrallyFlatRegularGraphs.Appendix.CopyTail
import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Appendix.Normalization

/-! # The boundary example separating (A.1) and (A.2) -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology
variable {n : ℕ}

theorem complete_max (hn : 0<n) : M n (n-1) = 2*(n:ℝ)-2 := by
  have hv : (1:ℝ)≤n := by exact_mod_cast hn
  apply le_antisymm
  · apply (max_upper (show n-1<n by omega) (Nat.even_mul_pred_self n)).trans
    rw [Nat.cast_sub hn,Nat.cast_one,show (n:ℝ)-(n-1:ℝ) = 1 by ring,mul_one,← sq,
      Real.sqrt_sq (sub_nonneg.mpr hv)]
    linarith
  let G : Regular n 0 := ⟨⊥,fun i => by simp⟩
  exact (complete_energy hn).symm.le.trans (le_max (opposite G))

lemma complete_benchmark (hn : 0<n) :
    benchmark n (n-1) = (n:ℝ)*RMS.factor n := by
  have hp : 0<(n:ℝ) := by positivity
  rw [benchmark,Nat.cast_sub hn,Nat.cast_one,show (n:ℝ)-(n-1:ℝ)=1 by ring,mul_one,
    RMS.factor,← Real.sqrt_sq hp.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  congr 1
  field_simp

theorem complete_limits :
    Tendsto (fun n : ℕ => benchmark n (n-1)/n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => M n (n-1) / benchmark n (n-1)) atTop (𝓝 2) := by
  have hb : Tendsto (fun n : ℕ => benchmark n (n-1)/n) atTop (𝓝 1) := by
    apply RMS.factor_limit.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [complete_benchmark hn,mul_div_cancel_left₀ _ (by positivity)]
  have hm : Tendsto (fun n : ℕ => M n (n-1)/n) atTop (𝓝 2) := by
    have ht : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu := (tendsto_const_nhds (x:=(2:ℝ))).sub ht
    rw [sub_zero] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [complete_max hn,sub_div,mul_div_cancel_right₀ _ (by positivity)]
  have hr := hm.div hb one_ne_zero
  rw [div_one] at hr
  refine ⟨hb,hr.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

end FlatGraphs.Appendix
