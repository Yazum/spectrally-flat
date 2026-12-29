import Papers.SpectrallyFlatRegularGraphs.Appendix.RoundLoss

/-! # The four exceptional singular values and the uniform gain h/(5a) -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Raise

lemma real_pair (t u : ℝ) (hu : 0 ≤ u) :
    |t+u| + |t-u| = 2*max |t| u := by
  rcases le_total u t with h|h
  · rw [abs_of_nonneg (hu.trans h),max_eq_left h,abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; ring
  rcases le_total (-u) t with g|g
  · rw [max_eq_right (abs_le.mpr ⟨g,h⟩),abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]; ring
  rw [abs_of_nonpos (by linarith : t ≤ 0),max_eq_left (by linarith),
    abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  ring

def increase (z : ℝ) := (Real.sqrt (1+z^2)+max 1 z-2)/(2*z)

lemma short_increase {z : ℝ} (hz : 0 < z) (ht : z ≤ 1) :
    increase z = z / (2*(Real.sqrt (1+z^2)+1)) ∧ z/5 ≤ increase z := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1+z^2 by positivity)
  have he : increase z = z / (2*(Real.sqrt (1+z^2)+1)) := by
    rw [increase,max_eq_left ht,div_eq_div_iff (by positivity) (by positivity)]
    linarith
  refine ⟨he,?_⟩
  rw [he]
  apply div_le_div_of_nonneg_left hz.le (by positivity)
  nlinarith [Real.sqrt_nonneg (1+z^2),show z^2 ≤ 1 by nlinarith]

lemma long_increase {z : ℝ} (hz : 1 ≤ z) (ht : z ≤ 2) :
    (1+z)/Real.sqrt 2 ≤ Real.sqrt (1+z^2) ∧
    0 < (1+z)/Real.sqrt 2 + z - 2 - 2*z^2/5 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,h2]
    nlinarith [sq_nonneg (z-1)]
  have h : (7:ℝ)/10 < 1/Real.sqrt 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hh : (1+z)*(7/10) < (1+z)/Real.sqrt 2 := by
    simpa only [← mul_div_assoc,mul_one] using mul_lt_mul_of_pos_left h (by linarith : 0<1+z)
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ht)]

lemma gain_unit {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 2) :
    2+(2/5)*z^2 ≤ Real.sqrt (1+z^2) + max 1 z := by
  rcases hz.eq_or_lt with rfl|hz
  · norm_num
  rcases le_total z 1 with h|h
  · have h' := (short_increase hz h).2
    rw [increase,le_div_iff₀ (by positivity)] at h'
    linarith
  rw [max_eq_right h]
  obtain ⟨h₁,h₂⟩ := long_increase h ht
  linarith

lemma gain {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (ht : u ≤ 2*a) :
    4*u*(a+u/(5*a)) ≤ 4*(u-1)*a+2*max a u + 2*Real.sqrt (a^2+u^2) := by
  have h := mul_le_mul_of_nonneg_left
    (gain_unit (by positivity : 0 ≤ u/a) ((div_le_iff₀ ha).mpr ht)) ha.le
  have he : a * Real.sqrt (1+(u/a)^2) = Real.sqrt (a^2+u^2) := by
    calc
      _ = Real.sqrt (a^2) * Real.sqrt (1+(u/a)^2) := by rw [Real.sqrt_sq ha.le]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp
  rw [mul_add a (Real.sqrt _),he,mul_max_of_nonneg _ _ ha.le,mul_one,mul_div_cancel₀ _ ha.ne'] at h
  have hi : 4*u*(a+u/(5*a)) = 4*(u-1)*a+2*(a*(2+2/5*(u/a)^2)) := by field_simp; ring
  rw [hi]
  linarith

lemma gain_range {a q u : ℝ} (ha : 0 < a) (hu : 8*u ≤ 5*q) (hh : q^2 ≤ 8*a^2) :
    u ≤ 2*a := by nlinarith

end Raise

end FlatGraphs.Appendix
