import Papers.SpectrallyFlatRegularGraphs.Appendix.Stability

/-! # Extremal graphs under a budget are close to regular at fixed density -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Budget
open Filter Topology Edit
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {c : ℝ}

lemma gaps (G : AnyGraph n) (hn : 0 < n) (hb : Within c G) (hu : c ≤ 1/2) :
    (p G-c)^2 + (rho G ^ 2 - p G ^ 2) ≤ curve c ^ 2 - tail G ^ 2 ∧
      tail G ≤ curve c := by
  have hp := p_le G hn
  have hp₀ := p_nn G
  have hcap := budget_cap G hn hb
  have he : (p G-c)^2 + (rho G ^ 2 - p G ^ 2) ≤ curve c ^ 2 - tail G ^ 2 := by
    rw [curve_sq (hp₀.trans hcap) (by linarith),tail,Real.sq_sqrt
      (sub_nonneg.mpr (energy_residual G hn).1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hcap) (by linarith : 0 ≤ 1-2*c)]
  exact ⟨he,(sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp (by
    change tail G ^ 2 ≤ curve c ^ 2
    nlinarith [sq_nonneg (p G-c),pow_le_pow_left₀ hp₀ hp 2])⟩

lemma inv_sqrt : Tendsto (fun n : ℕ => 1/Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma from_below {f : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (1-ε)*x ≤ f n)
    (hu : ∀ᶠ n in atTop, f n ≤ 1/Real.sqrt n+x) : Tendsto f atTop (𝓝 x) := by
  apply tendsto_order.2
  constructor
  · intro y hy
    have h := he ((x-y)/(2*x)) (by have := sub_pos.mpr hy; positivity)
    filter_upwards [h] with n hn
    have hh : (1-(x-y)/(2*x))*x = (x+y)/2 := by field_simp; ring
    linarith
  intro y hy
  filter_upwards [hu,inv_sqrt.eventually (gt_mem_nhds (sub_pos.mpr hy))] with n hn ht
  linarith

lemma yield_limit (h : AtBudget c) (hc : 0 < c) (hu : c ≤ 1/2) :
    Tendsto (fun n => yieldEnergy (best hc.le n)) atTop (𝓝 (curve c)) := by
  apply from_below (curve_pos hc (by linarith)) (fun _ e => almost h hc.le e)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (energy_residual _ hn).2.trans
    (add_le_add le_rfl (gaps _ hn (under hc.le n) hu).2)

theorem tail_limit (h : AtBudget c) (hc : 0 < c) (hu : c ≤ 1/2) :
    Tendsto (fun n => tail (best hc.le n)) atTop (𝓝 (curve c)) := by
  have hl := (yield_limit h hc hu).sub inv_sqrt
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change yieldEnergy (best hc.le n) - 1/Real.sqrt n ≤ tail (best hc.le n)
    linarith only [(energy_residual (best hc.le n) hn).2]
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (gaps _ hn (under hc.le n) hu).2


theorem densities (h : AtBudget c) (hc : 0 < c) (hu : c ≤ 1/2) :
    Tendsto (fun n => p (best hc.le n)) atTop (𝓝 c) ∧
      Tendsto (fun n => rho (best hc.le n)) atTop (𝓝 c) := by
  have hv := (tail_limit h hc hu).pow 2
  have hg := (tendsto_const_nhds (x:=curve c ^ 2)).sub hv
  rw [sub_self] at hg
  have hp : Tendsto (fun n => p (best hc.le n)) atTop (𝓝 c) := by
    have hd : Tendsto (fun n => (p (best hc.le n)-c)^2) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
        (Eventually.of_forall (fun _ => sq_nonneg _))
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr
        (pow_le_pow_left₀ (p_nn _) (p_le _ hn) 2))) (gaps _ hn (under hc.le n) hu).1
    have hh := hd.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hh
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)
  refine ⟨hp,?_⟩
  have hw := hp.sub hv
  rw [curve_sq hc.le (by linarith),show c-c*(1-c)=c^2 by ring] at hw
  have hm : Tendsto (fun n => rho (best hc.le n)^2) atTop (𝓝 (c^2)) := by
    apply hw.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [tail,Real.sq_sqrt (sub_nonneg.mpr (energy_residual _ hn).1),sub_sub_cancel]
  have hz (n : ℕ) : 0 ≤ rho (best hc.le n) := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  simpa only [Real.sqrt_sq (hz _),Real.sqrt_sq hc.le] using hm.sqrt

variable {N D : ℕ → ℕ}

theorem deviation (h : AtBudget c) (hc : 0 < c) (hu : c ≤ 1/2)
    (hN : Tendsto N atTop atTop) (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => dev (best hc.le (N i)).graph (D i) / (N i:ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨hp,hr⟩ := densities h hc hu
  have hs := (hp.comp hN)
  have he := (((hr.comp hN).pow 2).sub (hs.pow 2)).add ((hs.sub hd).pow 2)
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
  have hz := he.sqrt
  rw [Real.sqrt_zero] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => div_nonneg (dev_nonneg _ _) (sq_nonneg _)
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
  exact Real.le_sqrt_of_sq_le (variance (best hc.le (N i)) hi (D i))

end Budget

end FlatGraphs.Appendix
