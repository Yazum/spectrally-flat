import Papers.SpectrallyFlatRegularGraphs.Appendix.SpectralSums
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Separating a quadratic Kronecker expression in power traces -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open scoped Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma trans_kron (A : Matrix I I ℝ) (B : Matrix J J ℝ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

def polyTensor (A : Matrix I I ℝ) (X Y Z : Matrix J J ℝ) :=
  ((A^2) ⊗ₖ X) + (A ⊗ₖ Y) + ((1:Matrix I I ℝ) ⊗ₖ Z)

def onMode (t : ℝ) (X Y Z : Matrix J J ℝ) := t^2 • X + t • Y + Z

/-- The first factor is evaluated on eigenvalues, leaving arbitrary matrix
coefficients in the other factor. No commutation among X,Y,Z is needed. -/
theorem trace_modes {A : Matrix I I ℝ} {x : L → ℝ}
    (ha : ∀ m : ℕ, (A^m).trace = ∑ i, x i ^ m) (X Y Z : Matrix J J ℝ) (k : ℕ) :
    ((polyTensor A X Y Z)^k).trace = ∑ i, ((onMode (x i) X Y Z)^k).trace := by
  let M := polyTensor A X Y Z
  let D i := onMode (x i) X Y Z
  have hw (l m : ℕ) (T : Matrix J J ℝ) :
      (((A^m) ⊗ₖ T) * M^l).trace = ∑ i, (x i^m) * (T * (D i)^l).trace := by
    induction l generalizing m T with
    | zero => simp only [pow_zero,mul_one,trace_kronecker,ha,sum_mul]
    | succ l ih =>
      have ht : ((A^m) ⊗ₖ T) * M =
          ((A^(m+2)) ⊗ₖ (T*X)) + ((A^(m+1)) ⊗ₖ (T*Y)) + ((A^m) ⊗ₖ (T*Z)) := by
        simp only [M,polyTensor,mul_add,← mul_kronecker_mul,mul_one,pow_add,pow_one]
      rw [pow_succ',← Matrix.mul_assoc,ht,add_mul,add_mul,trace_add,trace_add,ih,ih,ih,
        ← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ' (D i),← Matrix.mul_assoc]
      simp only [D,onMode,mul_add,Matrix.mul_smul,add_mul,Matrix.smul_mul,trace_add,trace_smul,
        smul_eq_mul,pow_add,pow_one]
      ring
  simpa only [pow_zero,one_kronecker_one,one_mul] using hw k 0 1

/-- Powers of the h-by-h all-ones matrix. -/
lemma ones_powers (h k : ℕ) :
    ((flat 1 : Matrix (Fin h) (Fin h) ℝ)^k).trace =
      (h:ℝ)^k + ((h:ℝ)-1)*0^k := by
  rcases k with _|k
  · simp
  have hp (j : ℕ) : (flat 1 : Matrix (Fin h) (Fin h) ℝ)^(j+1) = flat ((h:ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,flat_mul_flat,Fintype.card_fin,mul_one,pow_succ']
  rw [hp]
  simp [Matrix.trace,pow_succ']

lemma ones_shift_powers (h : ℕ) (hh : 0 < h) (x y : ℝ) (k : ℕ) :
    ((x • (1:Matrix (Fin h) (Fin h) ℝ) + y • flat 1)^k).trace =
      (x+(h:ℝ)*y)^k + ((h:ℝ)-1)*x^k := by
  let J : Matrix (Fin h) (Fin h) ℝ := flat 1
  let E := x • (1:Matrix (Fin h) (Fin h) ℝ) + y • J
  have hp (j : ℕ) : E^j = (x^j) • (1:Matrix (Fin h) (Fin h) ℝ) +
      flat (((x+h*y)^j-x^j)/h) := by
    induction j with
    | zero => ext; simp
    | succ j ih =>
      rw [pow_succ,ih]
      unfold E J
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,flat_mul_flat,
        Fintype.card_fin]
      ext i l
      simp only [add_apply,Matrix.smul_apply,smul_eq_mul,flat_apply,pow_succ]
      field_simp
      ring
  change (E^k).trace = _
  rw [hp,trace_add,trace_smul,smul_eq_mul]
  simp only [Matrix.trace,diag_apply,one_apply_eq,flat_apply,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  field_simp
  ring

end FlatGraphs.Appendix
