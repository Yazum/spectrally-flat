import Papers.SpectrallyFlatRegularGraphs.Appendix.Frequency
import Papers.SpectrallyFlatRegularGraphs.Appendix.PolyTensor

/-! # Removing the signs at every nonzero frequency -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open scoped Kronecker
open Fourier Strips.Quad
variable {E I L : Type} [Field E] [Algebra Bit E] [DecidableEq I] [Fintype I]
  [Fintype E] [DecidableEq E] [Fintype L]

omit [DecidableEq E] in
lemma phase_shift (η x y a b : E) :
    phase (η^2) (x*y+(b*x)^2+(a*y)^2) =
      sign (tr (a*b)) * phase (η*x+a) (η*y+b) := by
  have he : η^2 * (x*y+(b*x)^2+(a*y)^2) =
      η^2*x*y+(η*x*b)^2+(a*(η*y))^2 := by ring
  have hg : (η*x+a)*(η*y+b) = η^2*x*y+η*x*b+a*(η*y)+a*b := by ring
  have hh (u v : E) : tr (u+v) = tr u + tr v := map_add _ _ _
  unfold phase
  rw [he,hg,← sign_add]
  simp only [hh,tr_sq]
  rw [add_comm (tr (a*b)),add_assoc _ (tr (a*b)) (tr (a*b)),twice,add_zero]

def translate (l : Vertex I → E) (η : E) (he : η ≠ 0) : Base I E ≃ Base I E where
  toFun p := (p.1,η*p.2+l p.1)
  invFun p := (p.1,(p.2+l p.1)/η)
  left_inv p := by
    simp [add_assoc,Twisted.twice,mul_div_cancel_left₀ _ he]
  right_inv p := by
    simp [mul_div_cancel₀ _ he,add_assoc,Twisted.twice]

def walsh (E : Type) [Field E] [Algebra Bit E] : Matrix E E ℝ :=
  of fun x y => phase x y

lemma walsh_square (E : Type) [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] :
    walsh E * walsh E = (Fintype.card E:ℝ) • (1:Matrix E E ℝ) := by
  ext i j
  have he (y : E) : walsh E i y = phase y i := by simp [walsh,phase,mul_comm]
  rw [mul_apply]
  simp only [he,show ∀ y, walsh E y j = phase y j from fun _ => rfl,phase_fourier,
    Matrix.smul_apply,one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]

omit [DecidableEq E] in
lemma translated {c : Vertex I → Label L} {l : Vertex I → E}
    (hl : ∀ x i, tr (l x*l (flip x i)) = form (c x) (c (flip x i)))
    (η : E) (he : η ≠ 0) (p q : Base I E) :
    mode l (η^2) p q = (signed c ⊗ₖ walsh E) (translate l η he p) (translate l η he q) := by
  simp only [mode,of_apply,shift,translate,Equiv.coe_fn_mk,kronecker_apply,signed,walsh]
  rw [phase_shift,← mul_assoc]
  by_cases h : (edges I).matrix p.1 q.1 = 0
  · simp only [h,zero_mul]
  obtain ⟨i,_,hi⟩ := ((edges I).support univ p.1 q.1).mp h
  change flip p.1 i = q.1 at hi
  rw [← hi,hl]

lemma tensor_square {c : Vertex I → Label L} (hc : Valid c) (E : Type)
    [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] :
    (signed c ⊗ₖ walsh E)^2 =
      ((Fintype.card I:ℝ)*Fintype.card E) • (1:Matrix (Base I E) (Base I E) ℝ) := by
  rw [sq,← mul_kronecker_mul,signed_square hc,walsh_square,smul_kronecker,kronecker_smul,
    one_kronecker_one,smul_smul]

lemma mode_flat {c : Vertex I → Label L} (hc : Valid c) {l : Vertex I → E}
    (hl : ∀ x i, tr (l x*l (flip x i)) = form (c x) (c (flip x i)))
    {a : E} (ha : a ≠ 0) (i : Base I E) :
    |(mode_herm l a).eigenvalues i| = Real.sqrt ((Fintype.card I:ℝ)*Fintype.card E) := by
  let H := mode l a
  have hs : H.IsHermitian := mode_herm l a
  obtain ⟨x,hx,hv⟩ := (spectral_iff hs _).mp ⟨i,rfl⟩
  have he : (H^2) *ᵥ x = hs.eigenvalues i ^ 2 • x := by
    rw [sq,← mulVec_mulVec,hv,mulVec_smul,hv,smul_smul,sq]
  have hw : H^2 = ((Fintype.card I:ℝ)*Fintype.card E) • (1:Matrix _ _ ℝ) := by
    have he : root a ≠ 0 := by
      intro e
      have h := root_square a
      rw [e,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
      exact ha h.symm
    let e := translate l (root a) he
    have hm : H = reindexAlgEquiv ℝ ℝ e.symm (signed c ⊗ₖ walsh E) := by
      ext p q
      have h := translated hl (root a) he p q
      rw [root_square] at h
      exact h
    rw [hm,← map_pow,tensor_square hc,map_smul,map_one]
  rw [hw,smul_mulVec,one_mulVec] at he
  have hh := smul_left_injective ℝ hx he
  rw [hh,Real.sqrt_sq_eq_abs]

end Cube

end FlatGraphs.Appendix
