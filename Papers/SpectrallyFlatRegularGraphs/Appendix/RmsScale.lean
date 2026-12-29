import Papers.SpectrallyFlatRegularGraphs.Appendix.Rms
import Papers.SpectrallyFlatRegularGraphs.Appendix.EquivalentScales

/-! # Using the exact RMS normalization in asymptotic statements -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology
namespace RMS
variable {N D : ℕ → ℕ} {n d : ℕ}

def factor (n : ℕ) := Real.sqrt (((n:ℝ)-1)/n)

lemma factor_positive (hn : 1<n) : 0 < factor n :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (by exact_mod_cast hn)) (by positivity))

lemma factor_limit : Tendsto factor atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).sqrt
  rw [sub_zero,Real.sqrt_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [factor,sub_div,div_self (by positivity)]

theorem scale_factor_exact (hn : 1<n) (hd : d<n) :
    scale n d = value n d * factor n := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (nn n d) (Real.sqrt_nonneg _))).mp
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  have hp : (1:ℝ)<n := by exact_mod_cast hn
  change (n:ℝ)*scale n d ^ 2 = (n:ℝ)*(value n d*factor n)^2
  rw [scale_sq hd,← squares hn hd,mul_pow,factor,Real.sq_sqrt
    (div_nonneg (sub_nonneg.mpr hp.le) (Nat.cast_nonneg _))]
  field_simp

lemma scale_positive (h : d<n) (hd : 0<d) : 0 < scale n d := by
  have hn : 1<n := by omega
  rw [scale_factor_exact hn h]
  exact mul_pos (pos h hd) (factor_positive hn)

lemma normalization (G : Regular n d) (hn : 1<n) (h : d<n) :
    ratio G = G.flatRatio * factor n := by
  rw [ratio,Regular.flatRatio,scale_factor_exact hn h,← div_div,
    div_mul_cancel₀ _ (factor_positive hn).ne']

theorem transfer (G : ∀ i, Regular (N i) (D i)) (hn : Tendsto N atTop atTop) {a : ℝ} :
    Tendsto (fun i => ratio (G i)) atTop (𝓝 a) ↔
      Tendsto (fun i => (G i).flatRatio) atTop (𝓝 a) := by
  have hl := factor_limit.comp hn
  have ht := hn.eventually (eventually_gt_atTop 1)
  constructor
  · intro h
    have hu := h.div hl one_ne_zero
    rw [div_one] at hu
    apply hu.congr'
    filter_upwards [ht] with i hi
    change ratio (G i)/factor (N i) = _
    rw [normalization (G i) hi (regular_lt (G i) (by omega)),
      mul_div_cancel_right₀ _ (factor_positive hi).ne']
  intro h
  have hu := h.mul hl
  rw [mul_one] at hu
  exact hu.congr' (ht.mono fun i hi => (normalization (G i) hi (regular_lt (G i) (by omega))).symm)

theorem on_sparse (h : Sparse N D) (G : ∀ i, Regular (N i) (D i)) :
    Tendsto (fun i => ratio (G i)) atTop (𝓝 1) ↔
      Tendsto (fun i => (G i).normRatio) atTop (𝓝 1) :=
  (transfer G h.order).trans (h.equivalent_scales G).symm

end RMS

end FlatGraphs.Appendix
