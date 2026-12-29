import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Revised.Construction

/-! # Flatness above the critical scale, allowing changes of branch -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RMS
open Filter Topology
variable {N D : ℕ → ℕ} {η : ℝ}

lemma beta_grows (hd : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop atTop) :
    Tendsto (fun i => beta (N i) (D i)) atTop atTop := by
  have ht := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hd
  apply ht.congr'
  filter_upwards with i
  rw [Function.comp_apply,div_pow,Real.sq_sqrt (by positivity)]; rfl

/-- No hypothesis that the density converges or stays on one side of 1/2. -/
theorem above (tz : OrbitPlane.ThornerZaman) (f : Strips.Engine)
    (h : ∀ i, D i < N i ∧ Even (N i*D i)) (hn : Tendsto N atTop atTop)
    (hd : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop atTop)
    (hp : 0 < η) (hc : ∀ᶠ i in atTop, density (N i) (D i) ≤ 1-η) :
    Tendsto (fun i => ratio (Revised.regular f (h i).1 (h i).2)) atTop (𝓝 1) := by
  let G := fun i => Revised.regular f (h i).1 (h i).2
  obtain ⟨A,hA,h₁⟩ := Revised.theorem1_dense (lt_min hp (by norm_num : (0:ℝ)<1/2))
  obtain ⟨B,hB,h₂⟩ := Revised.theorem1_global tz
  have hb := beta_grows hd
  have hx := (Revised.goes.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul A
  have hy := (Revised.goes.comp hb).const_mul B
  have ht := (hx.add hy).const_add 1
  simp only [mul_zero,add_zero,Function.comp_apply] at ht
  apply (transfer G hn).mpr
  have hs : ∀ᶠ i in atTop, 1 ≤ (G i).flatRatio ∧
      (G i).flatRatio ≤ 1+(A*Revised.decay (N i)+B*Revised.decay (beta (N i) (D i))) := by
    filter_upwards [hc,hb.eventually (eventually_ge_atTop 1)] with i hi hg
    have hl : 0 < D i := by
      by_contra! he
      norm_num [beta,Nat.eq_zero_of_le_zero he] at hg
    have hd' := (h i).1
    have hn' := hl.trans hd'
    have hv := scale_positive hd' hl
    refine ⟨(one_le_div hv).mpr ((G i).lower hd'),(div_le_iff₀ hv).mpr ?_⟩
    by_cases hm : 2*D i < N i
    · apply (h₂ _ _ hd' (h i).2 ⟨hm,hg⟩ f).trans
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (le_add_of_nonneg_left (mul_nonneg hA.le (Revised.speed_nonneg (Nat.cast_nonneg _))))) hv.le
    have hz : (N i:ℝ) ≤ 2*D i := by exact_mod_cast le_of_not_gt hm
    have hu : Revised.compact (min η (1/2)) (N i) (D i) := by
      refine ⟨(min_le_right _ _).trans ((le_div_iff₀ (by positivity : (0:ℝ)<N i)).mpr ?_),
        hi.trans (sub_le_sub_left (min_le_left _ _) _)⟩
      linarith
    apply (h₁ _ _ hd' (h i).2 hu f).trans
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (le_add_of_nonneg_right (mul_nonneg hB.le (Revised.speed_nonneg (zero_le_one.trans hg))))) hv.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hs.mono fun _ hi => hi.1) (hs.mono fun _ hi => hi.2)
end RMS

end FlatGraphs.Appendix
