import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-! ## Maximum over mutually orthogonal blocks, over the reals or complexes -/

noncomputable section
namespace FlatGraphs.Fourier
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜] {A B : Matrix I I 𝕜}

lemma spectral_union (h : A * B = 0) {x : ℝ} (hx : x ∈ spectrum ℝ (A + B)) :
    x ∈ spectrum ℝ A ∨ x ∈ spectrum ℝ B := by
  by_contra! hn
  let z := algebraMap ℝ (Matrix I I 𝕜) x
  have hu : IsUnit ((z-A)*(z-B)) :=
    (spectrum.notMem_iff.mp hn.1).mul (spectrum.notMem_iff.mp hn.2)
  have e : (z-A)*(z-B) = z*(z-(A+B)) := by
    have hz : z * A = A * z := Algebra.commutes x A
    rw [sub_mul, mul_sub, mul_sub, h, sub_zero, mul_sub, mul_add, hz]
    abel
  rw [e, Matrix.isUnit_iff_isUnit_det, det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff] at hu
  exact (spectrum.mem_iff.mp hx) ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu.2))

lemma hermitian_norm (hs : A.IsHermitian) {L : ℝ} (hL : 0 ≤ L) :
    ‖A‖ ≤ L ↔ ∀ x ∈ spectrum ℝ A, |x| ≤ L := by
  conv_lhs => lhs; rw [hs.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg hL, hs.spectrum_real_eq_range_eigenvalues]
  simp only [Set.forall_mem_range, Function.comp_apply, RCLike.norm_ofReal]

theorem hermitian_sum_le (hs : A.IsHermitian) (ht : B.IsHermitian) (h : A * B = 0)
    {L : ℝ} (hL : 0 ≤ L) (ha : ‖A‖ ≤ L) (hb : ‖B‖ ≤ L) : ‖A + B‖ ≤ L := by
  apply (hermitian_norm (hs.add ht) hL).mpr
  exact fun x hx => (spectral_union h hx).elim ((hermitian_norm hs hL).mp ha x)
    ((hermitian_norm ht hL).mp hb x)

theorem orthogonal_add (hr : Aᴴ * B = 0) (hc : A * Bᴴ = 0) {L : ℝ} (hL : 0 ≤ L)
    (ha : ‖A‖ ≤ L) (hb : ‖B‖ ≤ L) : ‖A + B‖ ≤ L := by
  have hr' : Bᴴ * A = 0 := by simpa using congrArg Matrix.conjTranspose hr
  have e : (A+B)ᴴ * (A+B) = Aᴴ*A + Bᴴ*B := by
    rw [conjTranspose_add, add_mul, mul_add, mul_add, hr, hr', add_zero, zero_add]
  have h : Aᴴ*A * (Bᴴ*B) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hc, zero_mul, mul_zero]
  apply (sq_le_sq₀ (norm_nonneg _) hL).mp
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, e]
  refine hermitian_sum_le (isHermitian_conjTranspose_mul_self _)
    (isHermitian_conjTranspose_mul_self _)
    h (by positivity) ?_ ?_
  · rw [l2_opNorm_conjTranspose_mul_self, sq]; exact mul_self_le_mul_self (norm_nonneg _) ha
  · rw [l2_opNorm_conjTranspose_mul_self, sq]; exact mul_self_le_mul_self (norm_nonneg _) hb

theorem orthogonal_sum {C : Type*} (s : Finset C) (f : C → Matrix I I 𝕜)
    (hr : ∀ a b, a ≠ b → (f a)ᴴ * f b = 0)
    (hc : ∀ a b, a ≠ b → f a * (f b)ᴴ = 0)
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ a, ‖f a‖ ≤ L) : ‖∑ a ∈ s, f a‖ ≤ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL
  | @insert a s ha ih =>
    rw [sum_insert ha]
    apply orthogonal_add _ _ hL (hb a) ih
    · rw [Finset.mul_sum]
      exact sum_eq_zero fun b h => hr a b (ne_of_mem_of_not_mem h ha).symm
    · rw [conjTranspose_sum, Finset.mul_sum]
      exact sum_eq_zero fun b h => hc a b (ne_of_mem_of_not_mem h ha).symm

end FlatGraphs.Fourier
end

/-! ## Restriction to disjoint blocks -/
noncomputable section
namespace FlatGraphs.Fourier
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {U T : Type*} [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
  (p : U → T) (A : Matrix U U ℝ)

def slice (r : T × T) : Matrix U U ℝ :=
  Matrix.of fun i j => if p i = r.1 ∧ p j = r.2 then A i j else 0

end FlatGraphs.Fourier
end

/-! ## Uniform block bounds by summing cyclic diagonals -/
noncomputable section
namespace FlatGraphs.Fourier
open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {U T X : Type*} [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    [Fintype X] [DecidableEq X] (p : U → T) (A : Matrix U U ℝ)

omit [DecidableEq U] [Fintype T] in
theorem separate {a b c d : T} (hr : a ≠ c) (hc : b ≠ d) :
    (slice p A (a,b))ᴴ * slice p A (c,d) = 0 ∧
      slice p A (a,b) * (slice p A (c,d))ᴴ = 0 := by
  constructor <;> ext i j <;> rw [Matrix.mul_apply,Matrix.zero_apply] <;>
    apply sum_eq_zero <;> intro k _ <;>
    simp only [slice,Matrix.of_apply,Matrix.conjTranspose_apply,star_trivial] <;>
    split_ifs <;> first | exact mul_zero _ | exact zero_mul _ | grind

theorem by_slices [Nonempty T] {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ r, ‖slice p A r‖ ≤ B) :
    ‖A‖ ≤ (Fintype.card T:ℝ)*B := by
  let N := Fintype.card T
  letI : NeZero N := ⟨Fintype.card_pos.ne'⟩
  let e : T ≃ Fin N := Fintype.equivFin T
  let g (d : Fin N) := (e.trans (Equiv.addRight d)).trans e.symm
  let M (d : Fin N) (a : T) := slice p A (a,g d a)
  have he : A = ∑ d, ∑ a, M d a := by
    rw [sum_comm]
    have hrow (a : T) : ∑ d, M d a = ∑ b, slice p A (a,b) :=
      Equiv.sum_comp ((Equiv.addLeft (e a)).trans e.symm) (fun b => slice p A (a,b))
    simp_rw [hrow]
    ext i j
    simp only [Matrix.sum_apply]
    rw [Fintype.sum_eq_single (p i)]
    · simp [slice]
    · intro a ha
      simp [slice,Ne.symm ha]
  have hd (d : Fin N) : ‖∑ a, M d a‖ ≤ B :=
    orthogonal_sum _ _ (fun _ _ h => (separate p A h ((g d).injective.ne h)).1)
      (fun _ _ h => (separate p A h ((g d).injective.ne h)).2) hb (fun _ => h _)
  calc
    ‖A‖ = ‖∑ d, ∑ a, M d a‖ := congrArg norm he
    _ ≤ ∑ _d : Fin N, B := (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => hd _))
    _ = _ := by simp [N]

end FlatGraphs.Fourier
end
