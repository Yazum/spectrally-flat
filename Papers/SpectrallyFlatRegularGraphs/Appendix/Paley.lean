import Papers.SpectrallyFlatRegularGraphs.Appendix.ClassicalParameters

/-! # Asymptotic equality for the quoted Paley and Peisert spectra -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RMS
open Filter Topology
variable {q d : ℕ}

lemma half_rms (hq : 1<q) (hd : 2*d+1=q) : value q d = Real.sqrt ((q:ℝ)+1)/2 := by
  have hv : (1:ℝ)<q := by exact_mod_cast hq
  have he : 2*(d:ℝ)+1=q := by exact_mod_cast hd
  apply (sq_eq_sq₀ (nn q d) (by positivity)).mp
  apply mul_left_cancel₀ (sub_pos.mpr hv).ne'
  rw [squares hq (by omega),div_pow,Real.sq_sqrt (by positivity),← he]
  ring

lemma paley_bound (G : Regular q d) (hq : 1<q) (hd : 2*d+1=q)
    (hs : spectrumIn G ((-1+Real.sqrt q)/2) ((-1-Real.sqrt q)/2)) :
    1 ≤ ratio G ∧ ratio G ≤ 1+1/Real.sqrt q := by
  have hp := pos (show d<q by omega) (by omega)
  have ht : 0<Real.sqrt q := by positivity
  rw [ratio,one_le_div hp,div_le_iff₀ hp]
  refine ⟨lower G hq,le_trans (b:=((1:ℝ)+Real.sqrt q)/2) ?_ ?_⟩
  · apply bound_pair G hq hs <;> rw [abs_le] <;> constructor <;> linarith
  rw [half_rms hq hd,show ((1:ℝ)+Real.sqrt q)/2 =
      (1+1/Real.sqrt q)*(Real.sqrt q/2) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (by linarith)) (by norm_num)) (by positivity)

theorem paley_peisert {Q D : ℕ → ℕ} (G : ∀ i, Regular (Q i) (D i)) (hq : Tendsto Q atTop atTop)
    (hd : ∀ᶠ i in atTop, 2*D i+1=Q i)
    (hs : ∀ᶠ i in atTop, spectrumIn (G i)
      ((-1+Real.sqrt (Q i))/2) ((-1-Real.sqrt (Q i))/2)) :
    Tendsto (fun i => ratio (G i)) atTop (𝓝 1) := by
  have hu : Tendsto (fun i => 1/Real.sqrt (Q i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hq))
  have hv := hu.const_add 1
  rw [add_zero] at hv
  have he : ∀ᶠ i in atTop, 1 ≤ ratio (G i) ∧ ratio (G i) ≤ 1+1/Real.sqrt (Q i) := by
    filter_upwards [hq.eventually (eventually_gt_atTop 1),hd,hs] with i hi ha hb
    exact paley_bound (G i) hi ha hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
end RMS

end FlatGraphs.Appendix
