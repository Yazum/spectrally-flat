import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Revised.Construction
import Papers.SpectrallyFlatRegularGraphs.Revised.LocalGraph
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Extrema

/-! # The precise denominators in Theorem 1 and the endpoint n = 1 -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Stated
open Revised Uniform Strips
open scoped Matrix.Norms.L2Operator
variable {n d : ℕ}

theorem singleton (f : Engine) (he : Even (1*0)) :
    radius (regular f (by decide : 0<1) he).graph 0 = 0 := by
  unfold radius
  apply norm_eq_zero.mpr
  ext i j
  rw [Subsingleton.elim i j]
  simp [centered,flat]

theorem scale_eq (n d : ℕ) (hn : 0<n) :
    scale n d = Real.sqrt (d*(1-density n d)) := by
  rw [scale,density,mul_div_cancel₀ _ (by positivity)]

theorem complement (hd : d<n) :
    scale n (n-1-d)^2 - scale n d ^ 2 = 1-(2*(d:ℝ)+1)/n := by
  have hp : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt hd
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sub,scale_sq hd,scale_sq (show n-1-d<n by omega),mul_sub,mul_one,
    mul_div_cancel₀ _ hp.ne',Nat.cast_sub (by omega : d≤n-1),
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  ring

lemma log_le_bits (hn : 1<n) : Real.log n ≤ bits n := by
  have hx : (n:ℝ) ≤ (2:ℝ)^(bits n) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) n)
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hl
  exact hl.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

theorem low_natural_log (tz : OrbitPlane.ThornerZaman) :
    ∃ C : ℝ, 0<C ∧ ∀ (n d : ℕ) (hd : d<n) (he : Even (n*d)),
    1≤d → d≤(n-1)/2 → 1/2 ≤ beta n d → beta n d ≤ (bits n:ℝ)^64 →
    ∀ f, (regular f hd he).flatRatio ≤
      1 + C*(1/Real.log n + OrbitPlane.penalty (beta n d)) := by
  obtain ⟨C,hC,h⟩ := theorem1_low tz
  refine ⟨C,hC,?_⟩
  intro n d hd he hp ht hb hu f
  have hn : 1<n := by omega
  rw [Regular.flatRatio,div_le_iff₀ (RMS.scale_positive hd hp)]
  apply (h _ _ hd he ⟨by omega,hb,hu⟩ f).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hl := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn)
  have hx := log_le_bits hn
  rw [lowRate,one_div]
  exact add_le_add ((inv_le_inv₀ (hl.trans_le hx) hl).mpr hx) le_rfl

theorem global_ratio (tz : OrbitPlane.ThornerZaman) :
    ∃ C : ℝ, 0<C ∧ ∀ (n d : ℕ) (hd : d<n) (he : Even (n*d)),
    1≤d → d≤(n-1)/2 → 1 ≤ beta n d → ∀ f,
    (regular f hd he).flatRatio ≤ 1 + C*decay (beta n d) := by
  obtain ⟨C,hC,h⟩ := theorem1_global tz
  refine ⟨C,hC,?_⟩
  intro n d hd he hp ht hb f
  exact (div_le_iff₀ (RMS.scale_positive hd hp)).mpr (h _ _ hd he ⟨by omega,hb⟩ f)

end Stated

end FlatGraphs.Appendix
