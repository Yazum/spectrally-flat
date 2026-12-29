import Papers.SpectrallyFlatRegularGraphs.Appendix.Endpoints

/-! # The numerical margin for the scheduled degree and the positive residual -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Endpoint
variable {r q s : ℕ}

/-- All quantities refer to the same rounded degree. The middle estimate also
bounds the positive residual divided by a when that residual is nonzero. -/
theorem actual (h : Rounding r q s) :
    let a := Real.sqrt ((s:ℝ)*q)
    let x := (q:ℝ)/a
    let u := (r:ℝ)-s*q
    Real.sqrt 2 ≤ x ∧ x ≤ Real.sqrt 8 ∧ u/a ≤ 5*Real.sqrt 8/8 ∧ 5*Real.sqrt 8/8 < 2 ∧
    Real.sqrt ((r:ℝ)+1) - schedule q a u ≤ cost q x ∧ cost q x < 1 := by
  intro a x u
  have hq := h.q4
  have hp : 0<(q:ℝ) := by linarith
  have ha : 0<a := h.inputs.1
  have hsq : a^2=(s:ℝ)*q := Real.sq_sqrt (by positivity)
  have hl : -3*(q:ℝ)/8 < u := by
    have hm : 8*((s:ℝ)*q) < 8*r+3*q := by exact_mod_cast h.minus
    unfold u; linarith
  have hu : u ≤ 5*(q:ℝ)/8 := by
    have hm : 8*(r:ℝ) ≤ 8*((s:ℝ)*q)+5*q := by exact_mod_cast h.plus
    unfold u; linarith
  have hx : 2≤x^2 := by
    rw [show x=(q:ℝ)/a from rfl,div_pow,le_div_iff₀ (by positivity)]
    exact h.inputs.2.1
  have hy : x^2≤8 := by
    rw [show x=(q:ℝ)/a from rfl,div_pow,div_le_iff₀ (by positivity)]
    exact h.inputs.2.2.1
  have hz : (q:ℝ)=4 → x≤2 := by
    intro h4
    have hm : (q:ℝ)^2 ≤ 4*a^2 := h.inputs.2.2.2.resolve_left (by linarith)
    rw [show x=(q:ℝ)/a from rfl,div_le_iff₀ ha]
    nlinarith
  have hx' : 0<x := div_pos hp ha
  have hy' := Real.le_sqrt_of_sq_le hy
  refine ⟨Real.sqrt_le_iff.mpr ⟨hx'.le,hx⟩,hy',?_,?_,?_,strict
    (by exact_mod_cast h.size) hx' hx hy hz⟩
  · exact (div_le_div_of_nonneg_right hu ha.le).trans (by
      rw [show 5*(q:ℝ)/8/a = 5*x/8 by unfold x; ring]
      linarith)
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
  have ht : Real.sqrt ((r:ℝ)+1) ≤ a+(u+1)/(2*a) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    unfold u
    nlinarith [Real.sq_sqrt (by positivity : 0≤(r:ℝ)+1),sq_nonneg (Real.sqrt ((r:ℝ)+1)-a)]
  have hv := div_le_div_of_nonneg_right (asymmetric hq hl hu) ha.le
  have hi : a+(u+1)/(2*a)-schedule q a u =
      a/q + (1/2+(1/2-gamma u+gamma u/q)*u)/a - 1/q := by
    unfold schedule
    field_simp
    ring
  have he : cost q x = a/q+(3*(q:ℝ)/16+5/8)/a-1/q := by
    unfold x cost
    field_simp
    ring
  linarith only [ht,hv,hi,he]

end Endpoint

end FlatGraphs.Appendix
