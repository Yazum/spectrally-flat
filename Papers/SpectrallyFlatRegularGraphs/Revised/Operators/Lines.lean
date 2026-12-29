import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.NormNum.Prime

/-! ## Additive characters in coordinates -/
noncomputable section
namespace FlatGraphs.Layer
open Finset
variable {K I : Type*} [Field K] [Fintype I]

def linear (θ : AddChar K ℂ) (c : I → K) : AddChar (I → K) ℂ where
  toFun x := θ (∑ i, c i * x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intros; simp [mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

omit [Fintype I] in
lemma shift_unique {θ : AddChar K ℂ} (ht : θ ≠ 0) {x y : K}
    (h : ∀ k, θ (x*k) = θ (y*k)) : x = y := by
  apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one ht)
  ext k
  simpa [AddChar.mulShift_apply,mul_comm] using h k

lemma linear_injective {θ : AddChar K ℂ} (ht : θ ≠ 0) :
    Function.Injective (linear θ (I := I)) := by
  classical
  intro c d h
  funext i
  refine shift_unique ht fun k => ?_
  have hh := congrArg (fun χ : AddChar (I → K) ℂ => χ (Pi.single i k)) h
  change θ (∑ j, c j * (Pi.single i k : I → K) j) = θ (∑ j, d j * (Pi.single i k : I → K) j) at hh
  simpa [Pi.single_apply,mul_ite] using hh

variable [Fintype K]

lemma character (K : Type*) [Field K] [Fintype K] : ∃ θ : AddChar K ℂ, θ ≠ 0 := by
  haveI : Nontrivial (AddChar K ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  exact exists_ne 0

theorem coordinates {θ : AddChar K ℂ} (ht : θ ≠ 0) (χ : AddChar (I → K) ℂ) :
    ∃ c : I → K, ∀ v, χ v = θ (∑ i, c i*v i) := by
  classical
  have hb : Function.Bijective (linear θ (I := I)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨linear_injective ht,by rw [AddChar.card_eq]⟩
  obtain ⟨c,rfl⟩ := hb.surjective χ
  exact ⟨c,fun _ => rfl⟩

end FlatGraphs.Layer
end

/-! ## A complete additive character sum -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Finset Polynomial

namespace Phase
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {θ : AddChar K ℂ}

lemma complete (ht : θ ≠ 0) (v : K) :
    ∑ s ∈ univ.erase (0:K), θ (v*s) =
      (if v = 0 then (Fintype.card K:ℂ) else 0) - 1 := by
  rw [sum_erase_eq_sub (mem_univ _),mul_zero,AddChar.map_zero_eq_one]
  congr 1
  by_cases h : v = 0
  · simp [h]
  · rw [if_neg h]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ v h) θ).trans (AddChar.sum_eq_zero_iff_ne_zero.mpr ht)

end Phase

end FlatGraphs.OrbitPlane
end

/-! ## Labels for directions -/
noncomputable section
namespace FlatGraphs.OrbitPlane

abbrev Label (K Y : Type*) := (K × K) × Y

end FlatGraphs.OrbitPlane
end

/-! ## Evaluating a polynomial along a list -/
noncomputable section
namespace FlatGraphs.Layer
open Finset Polynomial
variable {p B m D : ℕ} [Fact p.Prime]

variable {K : Type*} [Field K] [DecidableEq K]

theorem eval_list (c : Fin D → K) (t : K) :
    (ofFn D c).eval t = ∑ i, c i*t^i.val := by
  rw [ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial]

end FlatGraphs.Layer
end

/-! ## Pulling an additive character through a linear functional -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Finset

namespace Phase
variable {G I : Type*} [AddCommGroup G]

theorem pull {L : Type*} [Field L] [Fintype L] [Fintype I]
    (q : (I → L) →+ G) (hq : Function.Surjective q) {χ : AddChar G ℂ} (hχ : χ ≠ 0)
    {θ : AddChar L ℂ} (ht : θ ≠ 0) :
    ∃ d : I → L, d ≠ 0 ∧ ∀ v, χ (q v) = θ (∑ i, d i * v i) := by
  obtain ⟨d,hd⟩ := Layer.coordinates ht (χ.compAddMonoidHom q)
  change ∀ v, χ (q v) = _ at hd
  refine ⟨d,?_,hd⟩
  intro he
  apply hχ
  ext g
  obtain ⟨v,rfl⟩ := hq g
  simp [hd,he]

end Phase

end FlatGraphs.OrbitPlane
end
