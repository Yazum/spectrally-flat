import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Fraction

/-! ## Separate the row and column terms on an exceptional coset -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

def atLane (d x : E) : Cell E := (d+x,x)

def coordinates : Cell E ≃ Cell E where
  toFun x := (lane x,x.2)
  invFun x := atLane x.1 x.2
  left_inv x := by simp only [atLane,lane,add_assoc,Twisted.twice,add_zero]
  right_inv x := by simp only [atLane,lane,add_assoc,Twisted.twice,add_zero]

namespace Constant
variable (K : Constant E)

omit [Fintype E] [DecidableEq E] in
lemma both (u : Cell E) (x y : E) :
    base (K.times u (x,x)) (K.times u (y,y)) = u.2^2*x*y := by
  rw [K.twist_both,K.pairing_square]
  simp only [radial,times]
  linear_combination Twisted.twice (u.2^2*x*y+u.1^2*(2*K.κ+2)*x*y)

def leftAt (u : Cell E) (r z a x : E) :=
  base (K.times u (x,x)) (K.times u (a,0)) + enter r z (K.times u (atLane a x))

def rightAt (u : Cell E) (s z a y : E) :=
  base (K.times u (a,0)) (K.times u (atLane a y)) + enter s z (K.times u (atLane a y))

omit [Fintype E] [DecidableEq E] in
lemma split_at (u : Cell E) (r s z a x y : E) :
    K.phase u (atLane a x) (atLane a y) r s z =
      K.leftAt u r z a x + u.2^2*x*y + K.rightAt u s z a y := by
  have hx : K.times u (atLane a x) = K.times u (a,0) + K.times u (x,x) := by
    rw [← K.muladd];simp [atLane]
  have hy : K.times u (atLane a y) = K.times u (a,0) + K.times u (y,y) := by
    rw [← K.muladd];simp [atLane]
  rw [phase,leftAt,rightAt]
  conv_lhs => arg 1;arg 1;rw [hx,base_add]
  rw [same (K.times u (x,x)) (K.times u (atLane a y))]
  conv_lhs => arg 1;arg 1;arg 2;rw [hy,base_add, same _ (K.times u (x,x)),K.both]
  rw [mul_right_comm (u.2^2) y x]
  abel

end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## Norm of a phase restricted to the equal-lane pairs -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

def singleMode (a : E) : Square E := of fun x y => sign (tr (a*x*y))

lemma one_mode {a : E} (ha : a ≠ 0) : ‖singleMode a‖ ≤ Real.sqrt (Fintype.card E) := by
  apply gram_bound (r:=0) le_rfl
  intro x y
  by_cases h : x=y
  · subst y; simp [singleMode]
  have h₁ : a*(x+y) ≠ 0 := mul_ne_zero ha (fun ht =>
    h (add_right_cancel (ht.trans (Twisted.twice _).symm)))
  have hh := full (a*(x+y))
  rw [if_neg h₁] at hh
  rw [if_neg h,sub_zero,← hh]
  refine sum_congr rfl fun z _ => ?_
  simp only [singleMode,of_apply,← sign_add,tr,← map_add]
  congr 2
  ring

namespace Constant
variable (K : Constant E)
def restricted (u : Cell E) (r s z : E) : Square (Cell E) :=
  of fun x y => if lane x=lane y then sign (tr (K.phase u x y r s z)) else 0

theorem restriction {u : Cell E} (hu : u.2 ≠ 0) (r s z : E) :
    ‖K.restricted u r s z‖ ≤ Real.sqrt (Fintype.card E) := by
  let B : Square (E × E) := of fun a b => if a.1=b.1 then
    sign (tr (K.phase u (atLane a.1 a.2) (atLane b.1 b.2) r s z)) else 0
  refine (via_relabel _ B coordinates ?_).trans (split_bound (by positivity) ?_ ?_)
  · intro x y
    simp only [B,restricted,coordinates,of_apply,Equiv.coe_fn_mk]
    have hh (w : Cell E) : atLane (lane w) w.2=w := by
      simp only [atLane,lane,add_assoc,Twisted.twice,add_zero]
    rw [hh,hh]
  · intro a b hab x y; simp [B,hab]
  intro a
  let f (x : E) := sign (tr (K.leftAt u r z a x))
  let g (y : E) := sign (tr (K.rightAt u s z a y))
  have he : cut B a a = of fun x y => f x*singleMode (u.2^2) x y*g y := by
    ext x y
    simp only [cut,B,of_apply,if_true,K.split_at,f,g,singleMode,tr,map_add,sign_add]
  rw [he]
  exact (Modes.signed _ f g (fun _ => abs_sign _) (fun _ => abs_sign _)).trans
    (one_mode (pow_ne_zero 2 hu))

end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## The exact complete-slope kernel and the nonprincipal bound after permutation -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

namespace Constant
variable (K : Constant E)

def allSlopes (u : Cell E) (r s : E) : Square (Cell E) :=
  of fun x y => ∑ z, sign (tr (K.phase u x y r s z))

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
lemma vary (u x y : Cell E) (r s z : E) :
    K.phase u x y r s z = K.phase u x y r s 0 +
      (lane (K.times u x)+lane (K.times u y))*z := by
  simp only [phase,enter];ring

lemma all_eq (u x y : Cell E) (r s : E) :
    K.allSlopes u r s x y = if lane (K.times u x)=lane (K.times u y) then
      (Fintype.card E:ℝ) * sign (tr (K.phase u x y r s 0)) else 0 := by
  have he (z : E) : sign (tr (K.phase u x y r s z)) =
      sign (tr (K.phase u x y r s 0)) *
        sign (tr ((lane (K.times u x)+lane (K.times u y))*z)) := by
    rw [K.vary _ _ _ _ _ z,tr,map_add,sign_add]
  have hh (v w : E) : v+w=0 ↔ v=w := ⟨fun h => add_right_cancel
    (h.trans (Twisted.twice w).symm),by rintro rfl; exact Twisted.twice _⟩
  rw [allSlopes,of_apply,sum_congr rfl (fun z _ => he z),← Finset.mul_sum,full]
  simp only [hh]
  split <;> ring

lemma complete_bound {u : Cell E} (hu : u≠0) (r s : E) :
    ‖K.allSlopes u r s‖ ≤ (Fintype.card E:ℝ)*Real.sqrt (Fintype.card E) := by
  let A := (Fintype.card E:ℝ) • K.restricted (0,1) r s 0
  refine (via_relabel _ A (K.permute u hu) ?_).trans ?_
  · intro x y
    rw [K.all_eq]
    have ht (v : Cell E) : K.times (0,1) v=v := by simp [times]
    simp only [A,smul_apply,smul_eq_mul,restricted,of_apply,permute,
      Equiv.coe_fn_mk,phase,ht,mul_ite,mul_zero]
  rw [show A= _ from (rfl : A = (Fintype.card E:ℝ) • K.restricted (0,1) r s 0),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (K.restriction (u:=(0,1)) one_ne_zero _ _ _) (by positivity)

end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## Exact cancellation on the repeated cells when the second frequency vanishes -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

namespace Constant
variable (K : Constant E)

omit [Fintype E] [DecidableEq E] [Algebra Bit E] in
lemma principal_tail (a : E) (x : Cell E) :
    lane (K.times (0,a) x) = a*lane x := by rw [K.lane_product,zero_mul,add_zero]

omit [Fintype E] in
theorem fixed_equal (a r s z : E) :
    K.restricted (0,a) r s z = K.restricted (0,a) r s 0 := by
  ext x y
  rw [restricted,restricted,of_apply,of_apply]
  split
  · next h =>
    rw [K.vary _ _ _ _ _ z,K.principal_tail,K.principal_tail,h,Twisted.twice,zero_mul,add_zero]
  rfl

theorem all_equal {a : E} (ha : a ≠ 0) (r s : E) :
    K.allSlopes (0,a) r s = (Fintype.card E:ℝ) • K.restricted (0,a) r s 0 := by
  ext x y
  simp only [K.all_eq,smul_apply,smul_eq_mul,restricted,of_apply,K.principal_tail,
    mul_right_inj' ha,mul_ite,mul_zero]

end Constant

end Quad

end FlatGraphs.Strips
end
