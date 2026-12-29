import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Words
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Systems

/-! ## Obtain the elimination rows from zero and single-coordinate probes -/
noncomputable section
namespace FlatGraphs.BinaryCount
open Fourier Coarse Finset Digit.Equation

variable {I : Type*} [Fintype I] {m : ℕ}

def row (f : Word m → Bit) : Digit.Equation Bit m :=
  ⟨fun i => f (Pi.single i 1) - f 0,-f 0⟩

def Affine {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) :=
  ∀ x y, f (x+y) + f 0 = f x + f y

theorem row_eval (f : Word m → Bit) (hf : Affine f) (x : Word m) :
    (row f).eval x = f x := by
  let g : Word m →ₗ[Bit] Bit := linBinary (fun y => f y - f 0) (by
    intro y z
    have he := hf y z
    dsimp
    rw [show f (y+z) = f y + f z - f 0 from eq_sub_of_add_eq he]
    abel)
  have he := congrArg g ((Pi.basisFun Bit (Fin m)).sum_repr x)
  simp only [map_sum,Pi.basisFun_apply,Pi.basisFun_repr,map_smul,smul_eq_mul] at he
  rw [row,eval]
  simp only [mul_comm _ (x _),sub_neg_eq_add]
  change (∑ i, x i * g (Pi.single i 1)) + f 0 = _
  rw [he]
  exact sub_add_cancel _ _

end FlatGraphs.BinaryCount
end
