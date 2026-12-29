import Papers.SpectrallyFlatRegularGraphs.Appendix.SpectralSums
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # The four-cycle and its two real and two imaginary modes -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Turn

def P : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i j => if j=i+1 then 1 else 0

def L := P + Pᵀ

lemma cyclic (i j : Fin 4) : P i j = if j=i+1 then 1 else 0 := by
  rfl

lemma bit (i j : Fin 4) : P i j = 0 ∨ P i j = 1 := by
  rw [cyclic]; split <;> simp

lemma right (i : Fin 4) : ∑ j, P i j = 1 := by simp [cyclic]

lemma left (j : Fin 4) : ∑ i, P i j = 1 := by
  rw [← (Equiv.addRight (1:Fin 4)).symm.sum_comp (fun i => P i j)]
  simp [cyclic]

lemma PPt : P*Pᵀ=1 := by
  ext i j
  simp only [mul_apply,transpose_apply,cyclic,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true,one_apply,add_left_inj]

lemma PtP : Pᵀ*P=1 := mul_eq_one_comm.mp PPt

def S : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i j => if i.val%2 = j.val%2 then 2 else 0

lemma square : L^2=S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide only [sq,mul_apply,Fin.sum_univ_four,L,P,S,add_apply,transpose_apply,of_apply] <;> norm_num

lemma cube : L^3=(4:ℝ) • L := by
  rw [pow_succ L 2,square]
  ext i j
  fin_cases i <;> fin_cases j <;> simp +decide only [mul_apply,Fin.sum_univ_four,L,P,S,add_apply,transpose_apply,of_apply,Matrix.smul_apply,smul_eq_mul] <;> norm_num

def modes : Fin 4 → ℝ := fun i => if i=0 then 2 else if i=1 then -2 else 0

lemma powers (k : ℕ) : (L^k).trace = ∑ i, modes i ^ k := by
  have shift (m : ℕ) : (L^(m+1+2)).trace = 4*(L^(m+1)).trace := by
    rw [show m+1+2=m+3 by omega,pow_add,cube,Matrix.mul_smul,trace_smul,smul_eq_mul,
      pow_succ]
  have aux (m : ℕ) : (L^(m+1)).trace = (2:ℝ)^(m+1) + (-2:ℝ)^(m+1) := by
    induction m using Nat.twoStepInduction with
    | zero =>
      change (L^1).trace = _
      rw [pow_one]
      simp +decide only [Matrix.trace,diag_apply,L,P,Fin.sum_univ_four,add_apply,transpose_apply,of_apply]
      norm_num
    | one =>
      change (L^2).trace = _
      rw [square]
      simp +decide only [Matrix.trace,diag_apply,S,Fin.sum_univ_four,of_apply]
      norm_num
    | more m h _ =>
      rw [show m+2+1=m+1+2 by omega,shift,h,pow_add,pow_add (-2:ℝ)]
      ring
  cases k with
  | zero => simp
  | succ m =>
    rw [aux,Fin.sum_univ_four]
    simp +decide [modes]

end Turn

end FlatGraphs.Appendix
