import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Planes

/-! ## The scalar resolution of a product of alternating blocks -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

/-- A real orthogonal character table, twisted by the quadratic part of an
alternating form. Orthogonality is stated on points, not assumed on rows. -/
structure Resolution (X : Type*) [AddCommGroup X] [Fintype X] [DecidableEq X] where
  beta : X → X → Bit
  wave : X → X → ℝ
  law : ∀ f x y, wave f (x+y) = sign (beta x y)*wave f x*wave f y
  abs : ∀ f x, |wave f x| = 1
  first : ∀ f, wave f 0 = 1
  columns : ∀ x y, (∑ f, wave f x * wave f y) =
    if x=y then (Fintype.card X:ℝ) else 0

namespace Resolution
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
open Strip

def block (h : ℕ) : Resolution (Point h) where
  beta := pair
  wave := amp
  law := add_amp
  abs := same_point
  first := at_zero
  columns x y := by
    rw [orthogonal,total_card,Nat.cast_pow,Nat.cast_ofNat]

def tensor (a : Resolution X) (b : Resolution Y) : Resolution (X × Y) where
  beta x y := a.beta x.1 y.1 + b.beta x.2 y.2
  wave f x := a.wave f.1 x.1 * b.wave f.2 x.2
  law f x y := by
    simp only [Prod.fst_add,Prod.snd_add,a.law,b.law,sign_add]
    ring
  abs f x := by rw [abs_mul,a.abs,b.abs,mul_one]
  first f := by rw [Prod.fst_zero,Prod.snd_zero,a.first,b.first,mul_one]
  columns x y := by
    rw [Fintype.sum_prod_type]
    simp only [mul_mul_mul_comm (a.wave _ _) (b.wave _ _) (a.wave _ _) (b.wave _ _),
      ← Finset.mul_sum,← Finset.sum_mul,a.columns,b.columns]
    rw [Fintype.card_prod,Nat.cast_mul]
    by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2 <;> simp [Prod.ext_iff,hx,hy]

variable (a : Resolution X)

def had := Matrix.of fun x f => a.wave f x

open Matrix
lemma reverse : a.had * a.hadᵀ = (Fintype.card X:ℝ) • (1 : Matrix X X ℝ) := by
  ext x y
  rw [mul_apply,smul_apply,one_apply]
  change (∑ f, a.wave f x*a.wave f y) = _
  rw [a.columns]
  split <;> simp

lemma normal [Nonempty X] :
    a.hadᵀ * a.had = (Fintype.card X:ℝ) • (1 : Matrix X X ℝ) := by
  have he : a.had * ((Fintype.card X:ℝ)⁻¹ • a.hadᵀ) = 1 := by
    rw [Matrix.mul_smul,a.reverse,inv_smul_smul₀ (by positivity)]
  have h := mul_eq_one_comm.mp he
  rw [Matrix.smul_mul] at h
  exact (inv_smul_eq_iff₀ (by positivity : (Fintype.card X:ℝ) ≠ 0)).mp h

end Resolution

end FlatGraphs.Strips
end

/-! ## Real simultaneous functional calculus for the stripped commuting weights -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

open scoped Matrix.Norms.L2Operator
namespace Resolution
variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (a : Resolution X)

def calcM (v : X → ℝ) :=
  (Fintype.card X:ℝ)⁻¹ • ((a.had*diagonal v) * a.hadᵀ)

lemma cancel_right {M N : Matrix X X ℝ} (h : M*a.had = N*a.had) : M = N := by
  have hp : (Fintype.card X:ℝ) ≠ 0 := by positivity
  have hh := congrArg (fun z => z*a.hadᵀ) h
  dsimp only at hh
  rw [mul_assoc,mul_assoc,a.reverse,Matrix.mul_smul,Matrix.mul_smul,
    mul_one,mul_one] at hh
  exact smul_right_injective _ hp hh

lemma action (v : X → ℝ) : a.calcM v * a.had = a.had*diagonal v := by
  rw [calcM,Matrix.smul_mul,mul_assoc _ a.hadᵀ a.had,a.normal,Matrix.mul_smul,
    mul_one,inv_smul_smul₀ (by positivity)]

lemma realize (M : Matrix X X ℝ) (v : X → ℝ) (h : M*a.had = a.had*diagonal v) :
    M = a.calcM v :=
  a.cancel_right (h.trans (a.action v).symm)

lemma mul_calc (u v : X → ℝ) :
    a.calcM u * a.calcM v = a.calcM (fun x => u x * v x) := by
  apply a.realize
  rw [mul_assoc,a.action,← mul_assoc,a.action,mul_assoc,diagonal_mul_diagonal]

lemma sym (v : X → ℝ) : (a.calcM v)ᵀ = a.calcM v := by
  rw [calcM,transpose_smul,transpose_mul,transpose_mul,transpose_transpose,
    diagonal_transpose,mul_assoc]

lemma comm (u v : X → ℝ) : Commute (a.calcM u) (a.calcM v) := by
  unfold Commute SemiconjBy
  rw [a.mul_calc,a.mul_calc,show (fun x => u x * v x) = fun x => v x * u x from
    funext fun _ => mul_comm _ _]

lemma sq_calc (u : X → ℝ) : (a.calcM u)^2 = a.calcM (fun x => (u x)^2) := by
  simp only [sq,a.mul_calc]

lemma smul_calc (t : ℝ) (u : X → ℝ) :
    t • a.calcM u = a.calcM (fun x => t*u x) := by
  apply a.realize
  rw [Matrix.smul_mul,a.action,← Matrix.mul_smul,← diagonal_smul]
  rfl

lemma add_calc (u v : X → ℝ) :
    a.calcM u + a.calcM v = a.calcM (fun x => u x + v x) := by
  apply a.realize
  rw [add_mul,a.action,a.action,← mul_add,diagonal_add]

lemma sum_calc {J : Type*} [Fintype J] (v : J → X → ℝ) :
    (∑ j, a.calcM (v j)) = a.calcM (fun x => ∑ j, v j x) := by
  apply a.realize
  rw [Matrix.sum_mul]
  simp_rw [a.action]
  rw [← Matrix.mul_sum]
  congr 1
  ext x y
  simp only [Matrix.sum_apply,diagonal_apply]
  split <;> simp

theorem bound {v : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, |v x| ≤ C) :
    ‖a.calcM v‖ ≤ C := by
  have hd : ‖diagonal v‖ ≤ C := by
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hC]
    simpa only [Real.norm_eq_abs] using hv
  have hh : ‖a.had‖ * ‖a.had‖ = Fintype.card X := by
    rw [← l2_opNorm_conjTranspose_mul_self,conjTranspose_eq_transpose_of_trivial,
      a.normal,norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one]
  have ht : ‖a.hadᵀ‖ = ‖a.had‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose a.had
  rw [calcM,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans ?_)
  rw [ht,mul_right_comm,hh]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Resolution

end FlatGraphs.Strips
end

/-! ## Entry formula on the alternating part, without a normalization assumption -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

open scoped Matrix.Norms.L2Operator
namespace Resolution
variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (a : Resolution X)

def shift (z : X) : Matrix X X ℝ :=
  Matrix.of fun x y => if y=x+z then sign (a.beta z y) else 0

variable [Module Bit X]

lemma shift_action (z : X) : a.shift z = a.calcM (fun f => a.wave f z) := by
  apply a.realize
  ext x f
  rw [mul_diagonal,mul_apply,sum_eq_single (x+z)]
  · simp only [shift,had,of_apply,if_true]
    have ht := a.law f z (x+z)
    rw [show z+(x+z)=x by rw [add_left_comm,Twisted.twice,add_zero]] at ht
    have hp := a.abs f z
    have he : a.wave f z*a.wave f z = 1 := by rw [← sq,← sq_abs,hp,one_pow]
    rw [ht]
    linear_combination -(sign (a.beta z (x+z))*a.wave f (x+z))*he
  · intro y _ hy; simp [shift,hy]
  simp

lemma kernel (g : X → ℝ) (x y : X) :
    a.calcM (fun f => ∑ z, g z * a.wave f z) x y =
      g (x+y) * sign (a.beta (x+y) y) := by
  have he : a.calcM (fun f => ∑ z, g z * a.wave f z) = ∑ z, g z • a.shift z := by
    simp_rw [a.shift_action,a.smul_calc,a.sum_calc]
  rw [he,Matrix.sum_apply,sum_eq_single (x+y)]
  · simp only [shift,of_apply,smul_apply,smul_eq_mul,← add_assoc,Twisted.twice,zero_add,if_true]
  · intro z _ hz
    have hh : y ≠ x+z := fun h => hz (by rw [h,← add_assoc,Twisted.twice,zero_add])
    simp [shift,hh]
  simp

theorem reduced (b : X → Bool) (p : ℝ) (x y : X) :
    a.calcM (fun f => 2*(∑ z, if b z then a.wave f z else 0) -
      2*p*(∑ z, a.wave f z)) x y =
      2*((if b (x+y) then 1 else 0)-p) * sign (a.beta (x+y) y) := by
  let g : X → ℝ := fun z => 2*((if b z then 1 else 0)-p)
  refine Eq.trans ?_ (a.kernel g x y)
  have he : (fun f => 2*(∑ z, if b z then a.wave f z else 0) -
      2*p*(∑ z, a.wave f z)) = fun f => ∑ z, g z * a.wave f z := by
    funext f
    rw [Finset.mul_sum, Finset.mul_sum,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [g];split <;> ring
  rw [he]

end Resolution

end FlatGraphs.Strips
end
