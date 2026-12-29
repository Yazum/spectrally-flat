import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Bases

/-! ## Cancellation at every nonzero difference in a translated subspace -/
noncomputable section
namespace FlatGraphs.Twisted
open Matrix Finset Fourier
open scoped Matrix.Norms.L2Operator

variable {E I : Type*} [AddCommGroup E] [Module Bit E] [Fintype I] [DecidableEq I]
  {B : LinearMap.BilinForm Bit E} {T : E → Matrix I I ℝ}

def coset (T : E → Matrix I I ℝ) (V : Submodule Bit E) [Fintype V] (z : E) :=
  ∑ x : V, T (z+x)

namespace Multiplier
variable (p : Multiplier B T) {V : Submodule Bit E} [Fintype V]
include p

lemma cross (z : E) (x : V) :
    (T (z+x))ᵀ * coset T V z =
      ∑ d : V, Fourier.sign (B (z+x) d) • T d := by
  rw [coset,Matrix.mul_sum,← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro d _
  rw [Equiv.coe_addLeft,Submodule.coe_add,← add_assoc,p.difference]

theorem coset_square (hv : (B.restrict V).Nondegenerate) (z : E) :
    (coset T V z)ᵀ * coset T V z = (Fintype.card V:ℝ) • (1 : Matrix I I ℝ) := by
  classical
  rw [show (coset T V z)ᵀ = ∑ x : V, (T (z+x))ᵀ from transpose_sum _ _,Matrix.sum_mul]
  simp only [p.cross]
  rw [sum_comm,sum_eq_single (0:V)]
  · simp only [Submodule.coe_zero,map_zero,sign_zero,one_smul,p.one,sum_const,card_univ,
      Nat.cast_smul_eq_nsmul]
  · intro d _ hd
    have hs (x : V) : Fourier.sign (B (z+x) d) =
        Fourier.sign (B d z) * Fourier.sign (B d x) := by
      rw [p.symm.eq (z+x) d,map_add,sign_add]
    simp only [hs]
    rw [← Finset.sum_smul,← Finset.mul_sum,character hv hd,mul_zero,zero_smul]
  · simp

theorem coset_norm [Nonempty I] (hv : (B.restrict V).Nondegenerate) (z : E) :
    ‖coset T V z‖ = Real.sqrt (Fintype.card V) := by
  have ht : ‖coset T V z‖^2 = (Fintype.card V:ℝ) := by
    rw [sq,← l2_opNorm_conjTranspose_mul_self,conjTranspose_eq_transpose_of_trivial,
      p.coset_square hv,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ht)

end Multiplier

end FlatGraphs.Twisted
end
