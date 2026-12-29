import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Codegrees

/-! ## Graph density and the spectral normalization -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator

def density (n d : ℕ) := (d:ℝ)/n

def scale (n d : ℕ) := Real.sqrt ((n:ℝ) * density n d * (1-density n d))

variable {n d : ℕ}

theorem scale_factor (n d : ℕ) :
    scale n d = Real.sqrt (density n d*(1-density n d)) * Real.sqrt n := by
  rw [scale,mul_assoc,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm]

theorem scale_sq (h : d < n) :
    (n:ℝ)*scale n d ^ 2 = (n:ℝ)*d - (d:ℝ)^2 := by
  have h₀ : 0 < n := by omega
  have hd : density n d ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n)).mpr
    (by exact_mod_cast h.le)
  have hp : 0 ≤ density n d := by unfold density; positivity
  have hq := sub_nonneg.mpr hd
  rw [scale,Real.sq_sqrt (by positivity)]
  unfold density
  field_simp

theorem Regular.lower (G : Regular n d) (h : d < n) : scale n d ≤ radius G.graph d := by
  have h₀ : 0 < n := by omega
  have : NeZero n := ⟨h₀.ne'⟩
  have hG := radius_bound G.regular
  rw [Fintype.card_fin,← scale_sq h] at hG
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  change (n:ℝ)*scale n d ^ 2 ≤ (n:ℝ)*radius G.graph d ^ 2
  linarith [sq_nonneg (radius G.graph d)]

end FlatGraphs
end
