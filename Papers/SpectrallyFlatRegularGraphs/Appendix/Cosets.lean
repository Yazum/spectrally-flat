import Papers.SpectrallyFlatRegularGraphs.Appendix.CoverRadius
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Orbits

/-! # Nagy’s coset graph and the centered sum–product matrix -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cosets
open scoped Matrix.Norms.L2Operator
open Mathon
variable {F : Type} [Field F] {K : Subgroup Fˣ}

/-- A representative z is the inverse of the chosen power in the Nagy coordinates. -/
def changeLabels (z : (Fˣ ⧸ K) → Fˣ) : ((Fˣ ⧸ K) × F) ≃ ((Fˣ ⧸ K) × F) where
  toFun x := (x.1,x.2*(z x.1:F))
  invFun x := (x.1,x.2*((z x.1)⁻¹:Fˣ))
  left_inv x := by simp
  right_inv x := by simp

def Eligible (K : Subgroup Fˣ) (u v : Fˣ) (a b : F) :=
  ∃ t : K, a+b=((t:Fˣ):F)*(u*v)

theorem invariant (u v : Fˣ) (a b : F) (c d : K) :
    Eligible K (u*c) (v*d) a b ↔ Eligible K u v a b := by
  unfold Eligible
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t*(c*d),h.trans ?_⟩
    simp only [Subgroup.coe_mul,Units.val_mul]; ring
  rintro ⟨t,h⟩
  refine ⟨t*(c*d)⁻¹,h.trans ?_⟩
  have ht : (t:Fˣ)*(u*v) = ((t:Fˣ)*((c:Fˣ)*d)⁻¹)*((u*c)*(v*d)) := by
    rw [mul_mul_mul_comm u (c:Fˣ),mul_comm (u*v),mul_assoc,inv_mul_cancel_left]
  exact congrArg (fun z : Fˣ => (z:F)) ht

theorem dividing (u v : Fˣ) (a b : F) :
    inside K ((v:F)*a+(u:F)*b) ↔
      Eligible K u⁻¹ v⁻¹ (a*((u⁻¹:Fˣ):F)) (b*((v⁻¹:Fˣ):F)) := by
  have h : (a*((u⁻¹:Fˣ):F) + b*((v⁻¹:Fˣ):F)) =
      ((v:F)*a+(u:F)*b) * (((u⁻¹:Fˣ):F)*((v⁻¹:Fˣ):F)) := by
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  unfold Eligible inside
  rw [h]
  have hn : ((u⁻¹:Fˣ):F)*((v⁻¹:Fˣ):F) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  simp only [mul_left_inj' hn,eq_comm]

theorem nagy (z : (Fˣ ⧸ K) → Fˣ) (x y : (Fˣ ⧸ K) × F) :
    inside K (((z y.1)⁻¹:Fˣ)*x.2+((z x.1)⁻¹:Fˣ)*y.2) ↔
    Eligible K (z x.1) (z y.1) (changeLabels z x).2 (changeLabels z y).2 := by
  simpa only [inv_inv,changeLabels,Equiv.coe_fn_mk] using
    (dividing (K:=K) (z x.1)⁻¹ (z y.1)⁻¹ x.2 y.2)

def mult (K : Subgroup Fˣ) : K →* F where
  toFun t := (t:Fˣ)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem acts (z : (Fˣ ⧸ K) → Fˣ) (hz : ∀ i, QuotientGroup.mk' K (z i) = i) :
    Function.Injective (Orbit.act (mult K) fun i => (z i:F)) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ he
  have ht : (c:Fˣ)*z i = (d:Fˣ)*z j := Units.ext he
  have hh := congrArg (QuotientGroup.mk' K) ht
  have hc (t : K) : QuotientGroup.mk' K (t:Fˣ) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr t.property
  rw [map_mul,map_mul,hc,hc,hz,hz,one_mul i,one_mul j] at hh
  subst j
  exact Prod.ext rfl (Subtype.ext (mul_right_cancel ht))

end Cosets

end FlatGraphs.Appendix
