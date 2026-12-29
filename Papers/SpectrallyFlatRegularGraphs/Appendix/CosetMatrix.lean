import Papers.SpectrallyFlatRegularGraphs.Appendix.Cosets

/-! # Order, exact degrees and norm for the full quotient matrix -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cosets
open scoped Matrix.Norms.L2Operator
variable {F : Type} [Field F] {K : Subgroup Fˣ} [Fintype K] [DecidableEq F]
  (z : (Fˣ ⧸ K) → Fˣ)

open scoped Classical
abbrev Site (K : Subgroup Fˣ) := (Fˣ ⧸ K) × F

def matrix : Matrix (Site K) (Site K) ℝ := .of fun x y =>
  ∑ a : K, if x.2+y.2 = ((a:Fˣ):F)*((z x.1:F)*(z y.1:F)) then 1 else 0

lemma unique (x y : Site K) :
    matrix z x y = if Eligible K (z x.1) (z y.1) x.2 y.2 then 1 else 0 := by
  classical
  let g : K → F := fun a => ((a:Fˣ):F)*((z x.1:F)*(z y.1:F))
  have hg : Function.Injective g := by
    intro a b he
    exact Subtype.ext (Units.ext (mul_right_cancel₀
      (mul_ne_zero (Units.ne_zero (z x.1)) (Units.ne_zero (z y.1))) he))
  have ht : x.2+y.2 ∈ univ.image g ↔ Eligible K (z x.1) (z y.1) x.2 y.2 := by
    simp only [Eligible,mem_image,mem_univ,true_and]
    exact exists_congr fun _ => eq_comm
  have he := Finset.sum_ite_eq (univ.image g) (x.2+y.2) (fun _ => (1:ℝ))
  rw [Finset.sum_image hg.injOn] at he
  exact he.trans (if_congr ht rfl rfl)

variable [Fintype F] [Fintype (Fˣ ⧸ K)]

omit [DecidableEq F] in
theorem size : Fintype.card (Site K) * Fintype.card K = Fintype.card F * (Fintype.card F-1) := by
  rw [Fintype.card_prod,mul_comm (Fintype.card (Fˣ ⧸ K)),Nat.mul_assoc,Mathon.counts]

omit [Fintype (Fˣ ⧸ K)] in
lemma cell (x : Site K) (i : Fˣ ⧸ K) : ∑ a : F, matrix z x (i,a) = Fintype.card K := by
  simp only [matrix,Matrix.of_apply]
  rw [sum_comm]
  simp [← eq_sub_iff_add_eq']

theorem rows (x : Site K) : ∑ y, matrix z x y = Fintype.card F - (1:ℝ) := by
  have hp : 0 < Fintype.card F := Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simp only [cell,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_mul,Mathon.counts,
    Nat.cast_sub hp,Nat.cast_one]

theorem centered_bound [DecidableEq (Fˣ ⧸ K)] (hz : ∀ i, QuotientGroup.mk' K (z i) = i) :
    ‖matrix z - flat ((Fintype.card K:ℝ)/Fintype.card F)‖ ≤ Real.sqrt (Fintype.card F) := by
  exact Orbit.seed_bound (mult K) (fun i => (z i:F)) (AddMonoidHom.id F) (acts z hz)
    Function.surjective_id

omit [DecidableEq F] in
theorem centering :
    ((Fintype.card F:ℝ)-1)/Fintype.card (Site K) = Fintype.card K/(Fintype.card F:ℝ) := by
  have hp : 0 < Fintype.card F := Fintype.card_pos
  have h : (Fintype.card (Site K):ℝ)*Fintype.card K =
      (Fintype.card F:ℝ)*(Fintype.card F - 1:ℝ) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp]
    exact_mod_cast size (K:=K)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

/-- Includes the trivial subgroup, with a single matching in every pair of cells. -/
theorem full [DecidableEq (Fˣ ⧸ K)] (hz : ∀ i, QuotientGroup.mk' K (z i) = i) :
    Fintype.card (Site K) * Fintype.card K = Fintype.card F * (Fintype.card F-1) ∧
    (∀ x, ∑ y, matrix z x y = Fintype.card F - (1:ℝ)) ∧
    (∀ x y, matrix z (changeLabels z x) (changeLabels z y) =
      if Mathon.inside K (((z y.1)⁻¹:Fˣ)*x.2+((z x.1)⁻¹:Fˣ)*y.2) then 1 else 0) ∧
    ‖matrix z - flat (((Fintype.card F:ℝ)-1)/Fintype.card (Site K))‖ ≤
      Real.sqrt (Fintype.card F) := by
  refine ⟨size,rows z,fun x y => ?_,?_⟩
  · rw [unique]
    exact if_congr (nagy z x y).symm rfl rfl
  rw [centering]
  exact centered_bound z hz

end Cosets

end FlatGraphs.Appendix
