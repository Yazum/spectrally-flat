import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Order
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! ## Normalize the quadratic tower returned by the fixed irreducible polynomial routine -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E]

open Polynomial
structure Tower (E : Type*) [Field E] where
  poly : E[X]
  m : poly.Monic
  irr : Irreducible poly
  two : poly.natDegree = 2

namespace Tower
variable (r : Tower E)
abbrev A := r.poly.coeff 1
abbrev B := r.poly.coeff 0

omit [Algebra Bit E] in
theorem express : r.poly = X^2 + C r.A * X + C r.B := by
  have h := r.poly.as_sum_range_C_mul_X_pow' (n:=3) (by rw [r.two];decide)
  have he : r.poly.coeff 2 = 1 := by rw [← r.two]; exact r.m
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    he,map_one,one_mul,mul_one,A,B,add_comm,add_left_comm,add_assoc] using h

omit [Algebra Bit E] in
theorem no_zero (x : E) : x^2+r.A*x+r.B ≠ 0 := by
  have h : ¬r.poly.IsRoot x := r.irr.not_isRoot_of_natDegree_ne_one (by rw [r.two];decide)
  unfold Polynomial.IsRoot at h
  rw [r.express] at h
  simpa using h

variable [Fintype E]

theorem first : r.A ≠ 0 := by
  intro h
  exact r.no_zero (root r.B) (by rw [root_square,h,zero_mul,add_zero,Twisted.twice])

def constant : Constant E where
  κ := r.B / r.A^2
  ok x := by
    intro h
    apply r.no_zero (r.A*x)
    have ha := r.first
    field_simp at h
    linear_combination h

/-- The constant coefficient is free and is set to zero in the trace equation. -/
theorem reset (z : E) : z*r.A=1 ↔ z=r.A⁻¹ := by
  rw [← one_div,eq_div_iff r.first]
end Tower

/-- Inhabitation of the normalized arithmetic, independent of a particular algorithm. -/
theorem constant_exists [Fintype E] : Nonempty (Constant E) := by
  obtain ⟨w,hw⟩ := Algebra.trace_surjective Bit E 1
  refine ⟨⟨w, fun x h => ?_⟩⟩
  have he := congrArg (Algebra.trace Bit E) h
  rw [map_add,map_add,Overlap.trace_sq,Twisted.twice,zero_add,hw,map_zero] at he
  exact one_ne_zero he

end Quad

end FlatGraphs.Strips
end

/-! ## The trace-one generator selected by the trace equation in polynomial coordinates -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

open Polynomial
namespace Tower
variable (r : Tower E)
local instance step : Fact (Irreducible r.poly) := ⟨r.irr⟩

abbrev Outer := AdjoinRoot r.poly
abbrev inc : E →+* r.Outer := algebraMap E r.Outer
abbrev θ := AdjoinRoot.root r.poly
def alpha := r.A⁻¹ • r.θ

omit [Fintype E] [Algebra Bit E] in
lemma dimension : Module.finrank E r.Outer = 2 := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' r.m), Fintype.card_fin,r.two]

omit [Fintype E] in
lemma theta_trace : Algebra.trace E r.Outer r.θ = r.A := by
  have h := (AdjoinRoot.powerBasis r.m.ne_zero).trace_gen_eq_nextCoeff_minpoly
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic r.m] at h
  rw [show r.poly.nextCoeff = r.A by simp [Polynomial.nextCoeff,r.two,A],
    neg_eq_of_add_eq_zero_right (Twisted.twice r.A)] at h
  exact h

omit [Fintype E] in
lemma trace_inc (x : E) : Algebra.trace E r.Outer (r.inc x) = 0 := by
  rw [inc,Algebra.trace_algebraMap,r.dimension,two_smul,Twisted.twice]

theorem alpha_trace : Algebra.trace E r.Outer r.alpha = 1 := by
  rw [alpha,map_smul,r.theta_trace,smul_eq_mul,inv_mul_cancel₀ r.first]

theorem first_solution (x y : E) :
    Algebra.trace E r.Outer (r.inc x + y • r.θ) = 1 ↔ y=r.A⁻¹ := by
  rw [map_add,r.trace_inc,zero_add,map_smul,r.theta_trace,smul_eq_mul,r.reset]

omit [Fintype E] in
lemma theta_relation : r.θ^2 = r.inc r.A*r.θ + r.inc r.B := by
  have ht : aeval r.θ r.poly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have h := (congrArg (aeval r.θ) r.express.symm).trans ht
  simp only [map_add,map_pow,map_mul,aeval_X,aeval_C] at h
  rw [add_assoc] at h
  exact add_right_cancel (h.trans (Twisted.twice _).symm)

lemma alpha_relation : r.alpha^2 = r.alpha + r.inc r.constant.κ := by
  rw [alpha, Algebra.smul_def, mul_pow, r.theta_relation]
  change r.inc r.A⁻¹ ^ 2 * _ = r.inc r.A⁻¹ * _ + r.inc (r.B / r.A^2)
  rw [div_eq_mul_inv, map_mul, ← inv_pow, map_pow]
  have ha := congrArg r.inc (inv_mul_cancel₀ r.first)
  rw [map_mul,map_one] at ha
  linear_combination r.inc r.A⁻¹*r.θ*ha
end Tower

end Quad

end FlatGraphs.Strips
end

/-! ## Conversion between cell words and the actual quadratic extension -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

open Polynomial
namespace Tower
variable (r : Tower E)
local instance stepCoords : Fact (Irreducible r.poly) := ⟨r.irr⟩

def write (x : E × E) : r.Outer := x.1 • r.alpha + r.inc x.2

lemma relative (x : E × E) : Algebra.trace E r.Outer (r.write x) = x.1 := by
  rw [write,map_add,r.trace_inc,add_zero,map_smul,r.alpha_trace,smul_eq_mul,mul_one]

lemma absolute (x : E × E) : Algebra.trace Bit r.Outer (r.write x) = tr x.1 := by
  letI : Module.Finite E r.Outer := r.m.finite_adjoinRoot
  rw [← Algebra.trace_trace (S:=E),r.relative]

omit [Algebra Bit E] [Fintype E] in
lemma write_add (x y : E × E) : r.write (x+y) = r.write x + r.write y := by
  simp only [write,Prod.fst_add,Prod.snd_add,map_add,add_smul];abel

lemma write_mul (x y : E × E) :
    r.write (r.constant.times x y) = r.write x * r.write y := by
  simp only [write,Constant.times, Algebra.smul_def, inc, map_add, map_mul]
  have h := r.alpha_relation
  unfold inc at h
  linear_combination -(algebraMap E r.Outer x.1 * algebraMap E r.Outer y.1)*h

def synth : E × E →ₗ[E] r.Outer where
  toFun := r.write
  map_add' := r.write_add
  map_smul' c x := by simp [write,Algebra.smul_def,mul_add,mul_assoc,inc]

lemma unique : Function.Injective r.synth := by
  intro x y he
  change r.write x = r.write y at he
  have h := congrArg (Algebra.trace E r.Outer) he
  rw [r.relative,r.relative] at h
  refine Prod.ext h ?_
  rw [write,write,h] at he
  exact (algebraMap E r.Outer).injective (add_left_cancel he)

def coords : (E × E) ≃ₗ[E] r.Outer := by
  letI : Module.Finite E r.Outer := r.m.finite_adjoinRoot
  exact LinearEquiv.ofInjectiveOfFinrankEq r.synth r.unique
    (by rw [Module.finrank_prod,r.dimension,Module.finrank_self])

lemma bits (x : E × E) : r.coords x = r.write x := rfl
end Tower

end Quad

end FlatGraphs.Strips
end

/-! ## Non-vacuity of the quadratic polynomial routine over the prescribed base -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

open Polynomial

/-- Inhabitation of the output type. Execution uses the fixed extension
routine applied to the actual representation of the base field. -/
theorem available : Nonempty (Tower E) := by
  obtain ⟨u,hu⟩ := Algebra.trace_surjective Bit E 1
  let f : E[X] := X^2+X+C u
  have hdeg : f.natDegree = 2 := by
    dsimp [f];compute_degree!
  have hm : f.Monic := by
    dsimp [f];monicity!
  refine ⟨⟨f,hm,irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) ?_,hdeg⟩⟩
  intro v hv
  have he := congrArg (Algebra.trace Bit E) (show v^2+v+u = 0 by
    simpa [f,IsRoot] using hv)
  rw [map_add,map_add,hu,map_zero,show Algebra.trace Bit E (v^2)=_ from tr_sq v,
    Twisted.twice,zero_add] at he
  exact one_ne_zero he

end Ordered

end FlatGraphs.Strips
end
