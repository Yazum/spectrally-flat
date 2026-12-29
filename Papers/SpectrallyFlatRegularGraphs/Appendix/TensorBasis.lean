import Papers.SpectrallyFlatRegularGraphs.Appendix.RaiseModes

/-! # Complex orthonormal tensor eigenbases for the positive residual -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Raise
open scoped Kronecker
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def liftC (A : Matrix I I ℝ) := A.map Complex.ofRealHom

structure Frame (A U : Matrix I I ℂ) (a : I → ℂ) : Prop where
  ortho : Uᴴ * U = 1
  acts : A * U = U * diagonal a

variable {A U : Matrix I I ℂ} {B V : Matrix J J ℂ} {a : I → ℂ} {b : J → ℂ}

lemma Frame.polynomial (h : Frame A U a) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
  have he : U*Uᴴ = 1 := mul_eq_one_comm.mp h.ortho
  have ht : Uᴴ*(A*U)=diagonal a := by rw [h.acts,← Matrix.mul_assoc,h.ortho,one_mul]
  rw [← charpoly_diagonal,← ht,charpoly_mul_comm,Matrix.mul_assoc,he,mul_one]

lemma Frame.tensor (h : Frame A U a) (g : Frame B V b) :
    Frame (A ⊗ₖ B) (U ⊗ₖ V) (fun x => a x.1*b x.2) where
  ortho := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,h.ortho,g.ortho,one_kronecker_one]
  acts := by
    rw [← mul_kronecker_mul,h.acts,g.acts,mul_kronecker_mul,diagonal_kronecker_diagonal]

lemma Frame.add {T : Matrix I I ℂ} {t : I → ℂ} (h : Frame A U a) (g : Frame T U t) :
    Frame (A+T) U (fun i => a i+t i) where
  ortho := h.ortho
  acts := by rw [add_mul,h.acts,g.acts,← Matrix.mul_add,diagonal_add]

lemma Frame.identity (h : Frame A U a) : Frame 1 U (fun _ => 1) :=
  ⟨h.ortho,by rw [diagonal_one,mul_one,one_mul]⟩

lemma Frame.sum (h : Frame A U a) (g : Frame B V b) :
    Frame (A ⊗ₖ (1:Matrix J J ℂ) + (1:Matrix I I ℂ) ⊗ₖ B)
      (U ⊗ₖ V) (fun x => a x.1+b x.2) := by
  simpa only [one_mul,mul_one] using (h.tensor g.identity).add (h.identity.tensor g)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma lift_tensor (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    liftC (A ⊗ₖ B) = liftC A ⊗ₖ liftC B := by
  ext x y
  simp [liftC]

omit [Fintype I] in
lemma lift_one : liftC (1:Matrix I I ℝ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma real_basis {R : Matrix I I ℝ} (hR : R.IsHermitian) :
    ∃ W, Frame (liftC R) W (fun i => (hR.eigenvalues i:ℂ)) := by
  let U : Matrix I I ℝ := hR.eigenvectorUnitary
  have h : Uᵀ * U = 1 := by
    simpa only [U,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hv : R=U*diagonal hR.eigenvalues*Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using hR.spectral_theorem
  have ht : R*U=U*diagonal hR.eigenvalues :=
    (congrArg (fun T => T*U) hv).trans (by rw [Matrix.mul_assoc,h,mul_one])
  have hc : (liftC U)ᴴ = liftC Uᵀ := by ext; simp [liftC]
  have hg : liftC (diagonal hR.eigenvalues) = diagonal (fun i => (hR.eigenvalues i:ℂ)) := by
    ext i j; by_cases h' : i=j <;> simp [liftC,h']
  refine ⟨liftC U,?_,?_⟩
  · rw [hc,liftC,liftC,← Matrix.map_mul,h]
    exact lift_one
  rw [← hg]
  unfold liftC
  rw [← Matrix.map_mul,← Matrix.map_mul,ht]

end Raise

end FlatGraphs.Appendix
