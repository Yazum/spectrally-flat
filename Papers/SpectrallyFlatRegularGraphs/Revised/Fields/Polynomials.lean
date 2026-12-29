import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Coordinates
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! ## Multiplication by polynomial remainders over the prime field -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Polynomial

/-- The output specification of a standard irreducible-polynomial routine.
Its only arguments are the characteristic and extension degree. -/
structure Modulus (p a : ℕ) [Fact p.Prime] where
  poly : (ZMod p)[X]
  monic : poly.Monic
  irr : Irreducible poly
  degree : poly.natDegree = a

namespace Modulus
variable {p a : ℕ} [Fact p.Prime]

/-- Inhabitation only. No primitive element is searched for by the reader. -/
theorem available (ha : 0 < a) : Nonempty (Modulus p a) := by
  obtain ⟨v,h⟩ := Field.exists_primitive_element_of_finite_bot (ZMod p) (GaloisField p a)
  have hi := IsIntegral.of_finite (ZMod p) v
  exact ⟨⟨minpoly (ZMod p) v,minpoly.monic hi,minpoly.irreducible hi,
    ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod p) v).mp h).trans
      (GaloisField.finrank p ha.ne')⟩⟩

variable (M : Modulus p a)
local instance facts : Fact (Irreducible M.poly) := ⟨M.irr⟩

def coeffs : Digit.Basis p a (AdjoinRoot M.poly) :=
  (AdjoinRoot.powerBasisAux' M.monic).equivFun.trans
    (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr M.degree.symm))

def identify : AdjoinRoot M.poly ≃ₐ[ZMod p] GaloisField p a :=
  letI := Fintype.ofEquiv _ (Digit.listEquiv M.coeffs)
  GaloisField.algEquivGaloisFieldOfFintype p a (Digit.card_eq M.coeffs)

def digits : Digit.Basis p a (GaloisField p a) :=
  M.identify.symm.toLinearEquiv.trans M.coeffs

def read (u : (ZMod p)[X]) := M.identify (AdjoinRoot.mk M.poly u)

/-- No evaluation of the identifying isomorphism is needed on a word. -/
theorem words (u : (ZMod p)[X]) (i : Fin a) :
    M.digits (M.read u) i = (u %ₘ M.poly).coeff i := by
  change M.coeffs (M.identify.symm (M.identify _)) i = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem product (u v : (ZMod p)[X]) (i : Fin a) :
    M.digits (M.read u * M.read v) i = ((u*v) %ₘ M.poly).coeff i := by
  rw [← M.words]
  simp only [read,map_mul]

def encode (w : Digit.Word p a) : (ZMod p)[X] :=
  ∑ i : Fin a, monomial i (w i)

theorem write (w : Digit.Word p a) :
    M.digits.symm w = M.read (encode w) := by
  apply M.digits.injective
  rw [LinearEquiv.apply_symm_apply]
  have hm : encode w %ₘ M.poly = encode w := by
    rw [modByMonic_eq_self_iff M.monic,degree_eq_natDegree M.monic.ne_zero,M.degree]
    simp_rw [encode,← C_mul_X_pow_eq_monomial]
    exact degree_sum_fin_lt _
  funext i
  rw [M.words,hm,encode,finsetSum_coeff]
  simp_rw [coeff_monomial,Fin.val_eq_val,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]

theorem multiply (x y : Digit.Word p a) (i : Fin a) :
    M.digits (M.digits.symm x * M.digits.symm y) i =
    ((encode x * encode y) %ₘ M.poly).coeff i := by
  rw [M.write,M.write,M.product]

/-- Input expansion and storage of the defining polynomial need only
a linear number of prime digits, including its leading coefficient. -/
theorem stored :
    (∀ i, (M.poly.coeff i).val < p) ∧
    (∀ i, a < i → M.poly.coeff i = 0) ∧
    (∀ (x y : Digit.Word p a), (encode x * encode y).natDegree ≤ a+a) := by
  refine ⟨fun i => (M.poly.coeff i).val_lt,fun i hi => coeff_eq_zero_of_natDegree_lt
    (M.degree.trans_lt hi),fun x y => ?_⟩
  have bound (z : Digit.Word p a) : (encode z).natDegree ≤ a := by
    simp_rw [encode,← C_mul_X_pow_eq_monomial]
    exact natDegree_le_of_degree_le (degree_sum_fin_lt z).le
  exact natDegree_mul_le.trans (Nat.add_le_add (bound x) (bound y))

theorem exists_word (x : GaloisField p a) : ∃ u, M.read u = x := by
  obtain ⟨z,rfl⟩ := M.identify.surjective x
  obtain ⟨u,rfl⟩ := (AdjoinRoot.mk_surjective (g:=M.poly)) z
  exact ⟨u,rfl⟩

end Modulus

structure FieldRoutine where
  get : ∀ (p : ℕ) [Fact p.Prime] {a : ℕ}, 0 < a → Modulus p a

end FlatGraphs.OrbitPlane
end

/-! ## Coordinate bases over the prime field -/
noncomputable section
namespace FlatGraphs

structure FieldWords where
  digits : ∀ (p : ℕ) [Fact p.Prime] {a : ℕ}, 0 < a → Digit.Basis p a (GaloisField p a)
end FlatGraphs
end
