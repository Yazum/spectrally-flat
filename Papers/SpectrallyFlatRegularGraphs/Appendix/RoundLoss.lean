import Papers.SpectrallyFlatRegularGraphs.Appendix.Rounding

/-! # The strict additive margin in (A.3) from (A.4) -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

def gamma (h : ℝ) : ℝ := if h < 0 then 1 else 1/5

def schedule (q a h : ℝ) : ℝ := (1-1/q)*(a + gamma h*h/a) + 1/q

variable {q a h : ℝ}

lemma asymmetric (hq : 4 ≤ q) (hl : -3*q/8 < h) (hu : h ≤ 5*q/8) :
    1/2+(1/2-gamma h+gamma h/q)*h ≤ 3*q/16+5/8 := by
  have hq0 : 0 < q := by linarith
  unfold gamma
  split
  · have hp : 0 ≤ 1/2-1/q := by field_simp; linarith
    have hk := mul_le_mul_of_nonneg_left (neg_lt_neg hl).le hp
    have hid : (1/2-1/q) * -(-3*q/8) = 3*q/16-3/8 := by field_simp; ring
    linarith
  · have hk := mul_le_mul_of_nonneg_left hu (show 0 ≤ 3/10+1/(5*q) by positivity)
    have hid : (3/10+1/(5*q))*(5*q/8) = 3*q/16+1/8 := by field_simp; ring
    have he : 1/2-1/5+1/5/q = 3/10+1/(5*q) := by ring
    rw [he]
    linarith

lemma x_bound (hq : 4 ≤ q) (ha : 0 < a)
    (hl : 2*a^2 ≤ q^2) (hu : q^2 ≤ 8*a^2) (h4 : 8 ≤ q ∨ q^2 ≤ 4*a^2) :
    a/q + (3*q/16+5/8)/a - 1/q ≤ 1 := by
  have hp : 0 < q := by linarith
  have hx : 2 ≤ (q/a)^2 := by rw [div_pow]; exact (le_div_iff₀ (by positivity)).mpr hl
  have hy : (q/a)^2 ≤ 8 := by rw [div_pow]; exact (div_le_iff₀ (by positivity)).mpr hu
  have hz : 8 ≤ q ∨ q/a ≤ 2 := by
    apply h4.imp_right
    intro hh
    rw [div_le_iff₀ ha]
    nlinarith
  apply le_trans _ (endpoint_bound hq hx hy (by positivity) hz)
  exact le_of_eq (by field_simp; ring)

lemma round_loss (hq : 4 ≤ q) (ha : 0 < a) (hl : -3*q/8 < h) (hu : h ≤ 5*q/8)
    (hx : 2*a^2 ≤ q^2) (hy : q^2 ≤ 8*a^2) (hz : 8 ≤ q ∨ q^2 ≤ 4*a^2) :
    Real.sqrt (a^2 + h + 1) - 1 ≤ schedule q a h := by
  have hp : 0 < q := by linarith
  have ht : Real.sqrt (a^2+h+1) ≤ a+(h+1)/(2*a) := by
    by_cases he : 0 ≤ a^2+h+1
    · have hroot := Real.sq_sqrt he
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt (a^2+h+1)-a)]
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge he),← sub_le_iff_le_add',
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q-1)]
  have hv : (1/2+(1/2-gamma h+gamma h/q)*h)/a ≤ (3*q/16+5/8)/a :=
    div_le_div_of_nonneg_right (asymmetric hq hl hu) ha.le
  have hi : a+(h+1)/(2*a)-schedule q a h =
      a/q + (1/2+(1/2-gamma h+gamma h/q)*h)/a - 1/q := by
    unfold schedule
    field_simp
    ring
  linarith only [hi,hv,ht,x_bound hq ha hx hy hz]

variable {r t s : ℕ}

lemma Rounding.q4 (h : Rounding r t s) : 4 ≤ (t:ℝ) := by
  have := h.size
  exact_mod_cast (show 4 ≤ t by omega)

lemma Rounding.inputs (h : Rounding r t s) :
    0 < Real.sqrt ((s:ℝ)*t) ∧
    2*Real.sqrt ((s:ℝ)*t)^2 ≤ (t:ℝ)^2 ∧ (t:ℝ)^2 ≤ 8*Real.sqrt ((s:ℝ)*t)^2 ∧
    (8 ≤ (t:ℝ) ∨ (t:ℝ)^2 ≤ 4*Real.sqrt ((s:ℝ)*t)^2) := by
  have hs := h.start
  have ht : 0 < t := by have := h.size; omega
  rw [Real.sq_sqrt (by positivity)]
  refine ⟨by positivity,?_,?_,?_⟩
  · exact_mod_cast (show 2*(s*t) ≤ t^2 by nlinarith [Nat.mul_le_mul_right t h.upper])
  · exact_mod_cast (show t^2 ≤ 8*(s*t) by nlinarith [Nat.mul_le_mul_right t h.lower])
  rcases h.size with hq|hq
  · right; subst t
    exact_mod_cast (show 4^2 ≤ 4*(s*4) by omega)
  exact Or.inl (by exact_mod_cast hq)

lemma Rounding.target (h : Rounding r t s) :
    Real.sqrt ((r:ℝ)+1)-1 ≤ schedule t (Real.sqrt ((s:ℝ)*t)) (r-s*(t:ℝ)) := by
  obtain ⟨ha,hx,hy,hz⟩ := h.inputs
  have hl : 8*((s:ℝ)*t) < 8*r + 3*t := by exact_mod_cast h.minus
  have hu : 8*(r:ℝ) ≤ 8*(s*(t:ℝ))+5*t := by exact_mod_cast h.plus
  have he := round_loss (h:=(r:ℝ)-s*t) h.q4 ha (by linarith) (by linarith) hx hy hz
  rw [Real.sq_sqrt (by positivity),add_sub_cancel] at he
  exact he

end FlatGraphs.Appendix
