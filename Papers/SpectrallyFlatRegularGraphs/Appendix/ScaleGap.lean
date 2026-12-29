import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale

/-! # Two normalizations and a complementary degree shift -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RandomReg
open RMS
variable {n d k : ℕ}

lemma gap_aux {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hu : x^2-y^2 ≤ 1) (hl : y^2-x^2 ≤ 1) : |x-y| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra! hh
    nlinarith
  by_contra! hh
  nlinarith

theorem scale_gap (hn : 1<n) (h : d<n) : |value n d - scale n d| ≤ 1 := by
  have hp : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hl : value n d ^ 2 ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    rw [squares hn h]
    have hm : (d:ℝ) ≤ n-1 := by
      have ht : (d:ℝ)+1 ≤ n := by exact_mod_cast (show d+1≤n by omega)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]
  apply gap_aux (nn n d) (show 0 ≤ scale n d from Real.sqrt_nonneg _)
  · apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by positivity)
    linarith [scale_sq h,squares hn h]
  apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by positivity)
  linarith [scale_sq h,squares hn h,sq_nonneg (value n d)]

theorem flip_gap (hn : 1<n) (h : d<n) (e : k=n-1-d) :
    |value n d - value n k| ≤ 1 := by
  have hp : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have ht : (k:ℝ)+d+1=n := by exact_mod_cast (show k+d+1=n by omega)
  have he : ((n:ℝ)-1)*(value n d ^ 2-value n k ^ 2) = (d:ℝ)-k := by
    rw [mul_sub,squares hn h,squares hn (show k<n by omega)]
    rw [← ht]
    ring
  apply gap_aux (nn n d) (nn n k) <;>
    apply le_of_mul_le_mul_left _ hp <;>
    linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) d]

def small (n d : ℕ) := min d (n-1-d)

theorem under_half (h : d<n) : 2*small n d < n := by unfold small; omega

theorem compare (hn : 1<n) (h : d<n) : |value n d - scale n (small n d)| ≤ 2 := by
  have hs := scale_gap hn (d:=small n d) (by have := under_half h; omega)
  apply (abs_sub_le (value n d) (value n (small n d)) _).trans
  rcases min_choice d (n-1-d) with hl|hl
  · rw [show small n d=d from hl,sub_self,abs_zero,zero_add]
    rw [show small n d=d from hl] at hs
    linarith
  linarith [flip_gap hn h (k:=small n d) hl]

lemma lower_value (hn : 1<n) (h : d<n) :
    (small n d:ℝ) ≤ 2*value n d ^ 2 := by
  have hh : (small n d:ℝ) ≤ d := by exact_mod_cast min_le_left d (n-1-d)
  have hu : (small n d:ℝ)+d ≤ n := by exact_mod_cast (show small n d+d ≤ n by unfold small; omega)
  have ht : (d:ℝ)<n := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0<(n:ℝ)-1 by exact sub_pos.mpr (by exact_mod_cast hn))
  linarith [squares hn h,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht.le),Nat.cast_nonneg (α:=ℝ) (small n d)]

end RandomReg

end FlatGraphs.Appendix
