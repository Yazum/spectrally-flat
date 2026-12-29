import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Energy
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Slices

/-! ## Acting on a single coordinate in two different enumerations -/

noncomputable section
namespace FlatGraphs.Fourier
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq Y] [DecidableEq J]

def along (e : I ≃ X × Y) (f : J ≃ X × Y) (B : Matrix Y Y ℝ) :
    Matrix I J ℝ :=
  Matrix.of fun i j => if (e i).1 = (f j).1 then B (e i).2 (f j).2 else 0

omit [DecidableEq X] [DecidableEq Y] in
lemma split_sqsum (e : I ≃ X × Y) (v : I → ℝ) :
    sqsum v = ∑ x, sqsum (fun y => v (e.symm (x,y))) := by
  rw [sqsum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

omit [Fintype I] [DecidableEq Y] [DecidableEq J] in
lemma along_apply (e : I ≃ X × Y) (f : J ≃ X × Y) (B : Matrix Y Y ℝ) (v : J → ℝ)
    (x : X) (y : Y) :
    (along e f B *ᵥ v) (e.symm (x,y)) = (B *ᵥ (fun z => v (f.symm (x,z)))) y := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp f.symm, Fintype.sum_prod_type]
  simp [along, ite_mul, mulVec, dotProduct]

theorem along_norm (e : I ≃ X × Y) (f : J ≃ X × Y) (B : Matrix Y Y ℝ) :
    ‖along e f B‖ ≤ ‖B‖ := by
  apply norm_le_via_sqsum (norm_nonneg _)
  intro v
  rw [split_sqsum e, split_sqsum f, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp_rw [along_apply]
  exact sqsum_mulVec _ _

end FlatGraphs.Fourier
end

/-! ## Partial rows and columns on an image fiber -/
noncomputable section
namespace FlatGraphs.Fourier
open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {U X T : Type*} [Fintype U] [Fintype X] [DecidableEq T] [DecidableEq X]
  (p : U → T) (e : U → X)

def selector (s : T) : Matrix U X ℝ :=
  Matrix.of fun i j => if p i = s ∧ e i = j then 1 else 0

theorem selector_norm (he : Function.Injective (fun i => (p i, e i))) (s : T) :
    ‖selector p e s‖ ≤ 1 := by
  refine norm_le_via_sqsum zero_le_one fun x => ?_
  have ha (i : U) : (selector p e s *ᵥ x) i = if p i = s then x (e i) else 0 := by
    by_cases h : p i = s <;> simp [selector, h, mulVec, dotProduct, ite_mul]
  have hi : Set.InjOn e (↑(univ.filter fun i => p i = s) : Set U) := by
    intro i hi j hj h
    exact he (Prod.ext (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm) h)
  have aux (i : U) : ((selector p e s *ᵥ x) i)^2 = if p i = s then (x (e i))^2 else 0 := by
    rw [ha]; split <;> simp
  simp only [sqsum, aux, one_pow, one_mul, ← sum_filter]
  rw [← sum_image (f := fun j => x j ^ 2) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem slice_le [DecidableEq U] (he : Function.Injective (fun i => (p i,e i)))
    (A : Matrix U U ℝ) (B : Matrix X X ℝ) (r : T × T)
    (hb : ∀ i j, p i = r.1 → p j = r.2 → A i j = B (e i) (e j)) :
    ‖slice p A r‖ ≤ ‖B‖ := by
  have eq : slice p A r = selector p e r.1 * B * (selector p e r.2)ᴴ := by
    ext i j
    by_cases hi : p i = r.1 <;> by_cases hj : p j = r.2 <;>
      simp [slice, selector, Matrix.mul_apply, hi, hj, mul_ite, ite_mul]
    exact hb i j hi hj
  rw [eq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  refine (mul_le_of_le_one_right (norm_nonneg _) (selector_norm p e he _)).trans ?_
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (selector_norm p e he _))

end FlatGraphs.Fourier
end

/-! ## A bound via the Gram matrix -/

noncomputable section
namespace FlatGraphs.Fourier
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {K : Type*} [Fintype K] [DecidableEq K]

theorem gram_bound {A : Matrix K K ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ i j, ∑ k, A k i * A k j =
      (if i = j then (Fintype.card K : ℝ) else 0) - r) :
    ‖A‖ ≤ Real.sqrt (Fintype.card K) := by
  have h : Aᵀ * A = (Fintype.card K : ℝ) • (1 : Matrix K K ℝ) - flat r := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, hg, Matrix.sub_apply, flat_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  apply norm_le_via_sqsum (by positivity)
  intro x
  have he : x ⬝ᵥ (flat r *ᵥ x) = r * (∑ k, x k)^2 := by
    simp only [mulVec, dotProduct, flat_apply, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  have he' : x ⬝ᵥ ((Aᵀ*A) *ᵥ x) = sqsum (A *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sqsum_dot]
  rw [← he', h, Matrix.sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, he, Real.sq_sqrt (by positivity), sqsum_dot]
  exact sub_le_self _ (mul_nonneg hr (sq_nonneg _))

end FlatGraphs.Fourier
end
