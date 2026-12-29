import Papers.SpectrallyFlatRegularGraphs.Appendix.ScaleGap
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Fallback
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Extrema

/-! # Overlap of the random regular graph ranges and growth of both scales -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RandomReg
open RMS Filter Topology
variable {N D : ℕ → ℕ} {η : ℝ}

def grows (N D : ℕ → ℕ) := Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop atTop

lemma both (hn : Tendsto N atTop atTop) (hd : grows N D)
    (hp : 0<η) (hc : ∀ᶠ i in atTop, density (N i) (D i) ≤ 1-η) :
    grows N (fun i => small (N i) (D i)) := by
  have h₀ := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn
  have h₁ := (Real.tendsto_sqrt_atTop.comp h₀).const_mul_atTop (show 0<η/2 by positivity)
  have h₂ := h₀.const_mul_atTop (show 0<η/2 by positivity)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp hd b),h₁.eventually (eventually_ge_atTop b),
    h₂.eventually (eventually_ge_atTop 1),hc,hn.eventually (eventually_gt_atTop 0)]
      with i hi hy hz hw hm
  change b ≤ η/2*Real.sqrt (N i) at hy
  change 1 ≤ η/2*(N i:ℝ) at hz
  rw [density,div_le_iff₀ (by positivity : (0:ℝ)<N i)] at hw
  unfold small
  rcases min_choice (D i) (N i-1-D i) with he|he
  · rw [he]; exact hi
  rw [he,le_div_iff₀ (by positivity)]
  have ht : (N i:ℝ) ≤ (N i-1-D i:ℕ)+(D i:ℝ)+1 := by
    exact_mod_cast (show N i ≤ (N i-1-D i)+D i+1 by omega)
  have hh := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg (N i))
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)] at hh
  linarith

lemma degree_grows (hn : Tendsto N atTop atTop) (hd : grows N D) : Tendsto D atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply tendsto_atTop_mono' _ _ (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  filter_upwards [tendsto_atTop.mp hd 1,hn.eventually (eventually_gt_atTop 0)] with i hi hp
  exact (one_le_div (by positivity : 0<Real.sqrt (N i))).mp hi

lemma root_grows (hn : Tendsto N atTop atTop)
    (hd : grows N (fun i => small (N i) (D i))) (h : ∀ᶠ i in atTop, D i<N i) :
    Tendsto (fun i => value (N i) (D i)) atTop atTop := by
  have ha := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (degree_grows hn hd)
  apply tendsto_atTop_mono' _ _ (Real.tendsto_sqrt_atTop.comp (ha.atTop_div_const (by norm_num : (0:ℝ)<2)))
  filter_upwards [h,hn.eventually (eventually_gt_atTop 1)] with i hi hj
  exact Real.sqrt_le_iff.mpr ⟨nn _ _,by change (small (N i) (D i):ℝ)/2 ≤ _; linarith [lower_value hj hi]⟩

lemma logarithm (hn : Tendsto N atTop atTop) (hd : grows N D) :
    Tendsto (fun i => Real.log (N i)^10/(D i:ℝ)) atTop (𝓝 0) := by
  have ha := ((isLittleO_log_rpow_rpow_atTop (↑(10:ℕ)) (show (0:ℝ)<1/2 by norm_num)
    ).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hn))
  simp only [Function.comp_def,Real.rpow_natCast,← Real.sqrt_eq_rpow] at ha
  apply (ha.div_atTop hd).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_div_div_cancel_right₀ (by positivity : Real.sqrt (N i)≠0) _ _

lemma overlap (hn : Tendsto N atTop atTop) (hc : 0<η) :
    ∀ᶠ i in atTop, (N i:ℝ)^(2/3+1/12:ℝ) ≤ η*N i := by
  have ha := (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [ha.eventually (eventually_ge_atTop (1/η)),
    hn.eventually (eventually_gt_atTop 0)] with i hi hj
  change 1/η ≤ (N i:ℝ)^(1/4:ℝ) at hi
  have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hi)
    (by positivity : 0 ≤ (N i:ℝ)^(2/3+1/12:ℝ))
  rw [← mul_assoc,← Real.rpow_add (by positivity),
    show (2/3+1/12:ℝ)+1/4=1 by norm_num,Real.rpow_one,mul_one,mul_comm] at ht
  exact ht
end RandomReg

end FlatGraphs.Appendix
