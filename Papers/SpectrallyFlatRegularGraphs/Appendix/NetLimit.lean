import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Extrema

/-! # The net graph at half the slopes and along arbitrary interior slope densities -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Net
open Filter Topology
variable {q t : ℕ} {Q T : ℕ → ℕ} {p : ℝ}

def peak (q t : ℕ) : ℝ := max ((q:ℝ)-t) t

lemma degree_lt (ht : t < q) : t*(q-1)<q^2 := by
  rw [sq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    (Nat.mul_lt_mul_of_pos_right ht (Nat.zero_lt_of_lt ht))

lemma half (hq : 4 ≤ q) (ht : 2*t=q) : peak q t = RMS.value (q^2) (t*(q-1)) := by
  have h₁ : 1 < q^2 := by nlinarith
  have h₂ : (0:ℝ)<(q^2:ℕ)-1 := sub_pos.mpr (by exact_mod_cast h₁)
  have he : (q:ℝ) = 2*t := by exact_mod_cast ht.symm
  rw [peak,show (q:ℝ)-t=t by linarith,max_self]
  apply (sq_eq_sq₀ (Nat.cast_nonneg _) (RMS.nn _ _)).mp
  apply mul_left_cancel₀ h₂.ne'
  rw [RMS.squares h₁ (degree_lt (by omega)),Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),
    Nat.cast_one,Nat.cast_pow,he]
  ring

lemma peak_ratio (hq : 1<q) (ht : t<q) :
    peak q t / RMS.value (q^2) (t*(q-1)) =
    max (1-(t:ℝ)/q) ((t:ℝ)/q) * RMS.factor (q^2) /
      Real.sqrt (density (q^2) (t*(q-1))*(1-density (q^2) (t*(q-1)))) := by
  have h₁ : 1<q^2 := by nlinarith
  have hs := RMS.scale_factor_exact h₁ (degree_lt ht)
  have hv := RMS.factor_positive h₁
  rw [scale_factor,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] at hs
  have hu : peak q t / q = max (1-(t:ℝ)/q) ((t:ℝ)/q) := by
    rw [peak,← max_div_div_right (Nat.cast_nonneg q),sub_div,div_self (by positivity)]
  rw [← hu,div_mul_eq_mul_div,div_div, mul_comm (q:ℝ),hs]
  exact (mul_div_mul_right _ _ hv.ne').symm

theorem slope_limit (hq : Tendsto Q atTop atTop)
    (ht : ∀ᶠ i in atTop, T i < Q i)
    (hd : Tendsto (fun i => (T i:ℝ)/Q i) atTop (𝓝 p)) (hp : 0<p) (hu : p<1) :
    Tendsto (fun i => peak (Q i) (T i) / RMS.value (Q i^2) (T i*(Q i-1))) atTop
      (𝓝 (max (1-p) p / Real.sqrt (p*(1-p)))) := by
  have hh : Tendsto (fun i => 1/(Q i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hq)
  have hr := hd.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hh)
  rw [sub_zero,mul_one] at hr
  have hc : Tendsto (fun i => density (Q i^2) (T i*(Q i-1))) atTop (𝓝 p) := by
    apply hr.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 1)] with i hi
    rw [density,Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_one,Nat.cast_pow]
    field_simp
  have hv := RMS.factor_limit.comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hq)
  have hn := ((tendsto_const_nhds (x:=(1:ℝ))).sub hd).max hd
  have hw := (hc.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hc)).sqrt
  have hl := (hn.mul hv).div hw (Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hu))).ne'
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [hq.eventually (eventually_gt_atTop 1),ht] with i hi hj
  exact (peak_ratio hi hj).symm

theorem strict (hp : 0<p) (hu : p<1) (h : p ≠ 1/2) :
    1 < max (1-p) p / Real.sqrt (p*(1-p)) := by
  have ha := sub_pos.mpr hu
  rw [one_lt_div (Real.sqrt_pos.mpr (mul_pos hp ha)),Real.sqrt_lt
    (mul_nonneg hp.le ha.le) (le_max_of_le_right hp.le)]
  rcases lt_or_gt_of_ne h with ht|ht
  · rw [max_eq_left (by linarith)]
    nlinarith
  rw [max_eq_right (by linarith)]
  nlinarith
end Net

end FlatGraphs.Appendix
