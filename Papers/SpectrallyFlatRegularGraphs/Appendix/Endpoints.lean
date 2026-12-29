import Papers.SpectrallyFlatRegularGraphs.Appendix.RoundLoss

/-! # The endpoint constants in the final convexity estimate of Appendix A.3 -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Endpoint

def cost (q x : ℝ) := 1/x + 3*x/16 + (5*x/8-1)/q

variable {q a b x : ℝ}

lemma small (hq : 0<q) :
    cost q (Real.sqrt 2) ≤ 11*Real.sqrt 2/16 ∧ 11*Real.sqrt 2/16 < 1 := by
  have hu := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : 1/Real.sqrt 2 = Real.sqrt 2/2 :=
    (div_eq_div_iff (by positivity) (by norm_num)).mpr (by linarith)
  have hn : 5*Real.sqrt 2/8-1 ≤ 0 := by nlinarith
  rw [cost,he]
  exact ⟨by linarith [div_nonpos_of_nonpos_of_nonneg hn hq.le],by nlinarith⟩

lemma large (hq : 8≤q) :
    cost q (Real.sqrt 8) ≤ 25*Real.sqrt 2/32-1/8 ∧ 25*Real.sqrt 2/32-1/8 < 1 := by
  have hu := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht : Real.sqrt 8 = 2*Real.sqrt 2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hu,Real.sq_sqrt (by norm_num)]
    norm_num
  have he : 1/(2*Real.sqrt 2) = Real.sqrt 2/4 :=
    (div_eq_div_iff (by positivity) (by norm_num)).mpr (by nlinarith)
  have hn : 0 ≤ 5*(2*Real.sqrt 2)/8-1 := by nlinarith [Real.sqrt_nonneg 2]
  rw [cost,ht,he]
  exact ⟨by linarith [div_le_div_of_nonneg_left hn (by norm_num : (0:ℝ)<8) hq],by nlinarith⟩

lemma four : cost 4 2 = 15/16 ∧ (15:ℝ)/16 < 1 := by norm_num [cost]

/-- Multiply by the positive argument to reduce the secant estimate to a quadratic. -/
lemma inside (hq : 0<q) (ha : 0<a) (h₁ : a≤x) (h₂ : x≤b)
    (hl : cost q a < 1) (hr : cost q b < 1) : cost q x < 1 := by
  rcases h₁.eq_or_lt with rfl|h₁
  · exact hl
  rcases h₂.eq_or_lt with rfl|h₂
  · exact hr
  have hx := ha.trans h₁
  have hb := hx.trans h₂
  have he : (b-x)*(a*(cost q a-1))+(x-a)*(b*(cost q b-1)) =
      (b-a)*(x*(cost q x-1)) + (x-a)*(b-x)*(b-a)*(3/16+5/(8*q)) := by
    unfold cost
    field_simp
    ring
  have hleft := mul_neg_of_pos_of_neg (sub_pos.mpr h₂) (mul_neg_of_pos_of_neg ha (sub_neg.mpr hl))
  have hright := mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (mul_neg_of_pos_of_neg hb (sub_neg.mpr hr))
  by_contra! hn
  have ho := sub_pos.mpr (h₁.trans h₂)
  have hp := sub_pos.mpr h₁
  have ht := sub_pos.mpr h₂
  have hz := sub_nonneg.mpr hn
  have H : 0 ≤ (b-a)*(x*(cost q x-1)) + (x-a)*(b-x)*(b-a)*(3/16+5/(8*q)) := by positivity
  linarith only [he,hleft,hright,H]

theorem strict (hq : q=4 ∨ 8≤q) (hx : 0<x) (hl : 2≤x^2) (hu : x^2≤8)
    (h4 : q=4 → x≤2) : cost q x < 1 := by
  have hq' : 0<q := by rcases hq with rfl|h <;> linarith
  have hs := (small hq').1.trans_lt (small hq').2
  have ht := (Real.sqrt_le_iff.mpr ⟨hx.le,hl⟩)
  rcases hq with rfl|h
  · exact inside hq' (by positivity) ht (h4 rfl) hs (four.1.trans_lt four.2)
  exact inside hq' (by positivity) ht (Real.le_sqrt_of_sq_le hu) hs
    ((large h).1.trans_lt (large h).2)

end Endpoint

end FlatGraphs.Appendix
