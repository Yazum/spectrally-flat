import Papers.SpectrallyFlatRegularGraphs.Appendix.CoverPairs

/-! # The two invariant subspaces of a Mathon cover -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon
variable {F : Type} [Field F]

open scoped Classical
variable {K : Subgroup Fˣ} [Fintype F] [Fintype (Fˣ ⧸ K)]

theorem constant_fibers (v : Option F → ℝ) (x : Vertex K) :
    (cover K *ᵥ (fun z => v z.1)) x = (∑ i, v i) - v x.1 := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,← sum_mul,fiber_sum]
  rw [← add_sum_erase _ _ (mem_univ x.1),if_pos rfl,zero_mul,zero_add,
    ← sum_erase_eq_sub (mem_univ x.1)]
  exact sum_congr rfl fun j hj => by rw [if_neg (mem_erase.mp hj).1,one_mul]

variable [Fintype K]

theorem square_act (hs : (-1:Fˣ) ∈ K) (v : Vertex K → ℝ) (x : Vertex K) :
    ((cover K^2) *ᵥ v) x = Fintype.card F * v x +
      Fintype.card K * ((∑ z, v z) - ∑ b, v (x.1,b)) := by
  have he (y : Vertex K) : (cover K^2) x y * v y =
      (if x=y then (Fintype.card F:ℝ)*v y else 0) +
      (Fintype.card K:ℝ)*(v y - if x.1=y.1 then v y else 0) := by
    rw [cover_square hs]
    split_ifs <;> ring
  simp only [mulVec,dotProduct,he,sum_add_distrib,← mul_sum,sum_sub_distrib]
  rw [Fintype.sum_ite_eq]
  have ht : (∑ y : Vertex K, if x.1=y.1 then v y else 0) = ∑ b, v (x.1,b) := by
    rw [Fintype.sum_prod_type,sum_comm]
    exact sum_congr rfl fun b _ => Fintype.sum_ite_eq x.1 (fun i => v (i,b))
  rw [ht]

theorem zero_fibers (hs : (-1:Fˣ) ∈ K) (v : Vertex K → ℝ)
    (hv : ∀ i, ∑ b, v (i,b) = 0) :
    (cover K^2) *ᵥ v = (Fintype.card F:ℝ) • v := by
  have he : ∑ z, v z = 0 := by rw [Fintype.sum_prod_type]; simp only [hv,sum_const_zero]
  ext x
  rw [square_act hs,he,hv,sub_zero,mul_zero,add_zero,Pi.smul_apply,smul_eq_mul]

theorem perp (hs : (-1:Fˣ) ∈ K) {a : ℝ} (v : Vertex K → ℝ)
    (hn : v ≠ 0) (hv : ∑ z, v z = 0) (he : cover K *ᵥ v = a • v) :
    |a| ≤ Real.sqrt (Fintype.card F) := by
  have ha (x : Vertex K) : (a^2 - Fintype.card F) * v x =
      -(Fintype.card K:ℝ) * (∑ b, v (x.1,b)) := by
    have ht := square_act hs v x
    rw [sq,← mulVec_mulVec,he,mulVec_smul,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      smul_eq_mul,hv] at ht
    linarith
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  by_contra! h
  have hp := sub_pos.mpr h
  apply hn
  funext ⟨i,u⟩
  have hv' (b : Fˣ ⧸ K) : v (i,b) = v (i,u) :=
    mul_left_cancel₀ hp.ne' ((ha (i,b)).trans (ha (i,u)).symm)
  have hw := ha (i,u)
  simp only [hv',sum_const,card_univ,nsmul_eq_mul] at hw
  have hq : 0 < a^2 - Fintype.card F + (Fintype.card K:ℝ) * Fintype.card (Fˣ ⧸ K) :=
    add_pos_of_pos_of_nonneg hp (by positivity)
  exact (mul_eq_zero.mp (show (a^2 - Fintype.card F + (Fintype.card K:ℝ) *
    Fintype.card (Fˣ ⧸ K))*v (i,u)=0 by linarith only [hw])).resolve_left hq.ne'

theorem attained (hs : (-1:Fˣ) ∈ K) (hm : 1 < Fintype.card (Fˣ ⧸ K)) :
    ∃ v : Vertex K → ℝ, v ≠ 0 ∧ ∑ z, v z = 0 ∧
      (cover K^2) *ᵥ v = (Fintype.card F:ℝ) • v := by
  obtain ⟨u,w,hu⟩ := (Fintype.one_lt_card_iff_nontrivial.mp hm).exists_pair_ne
  let v : Vertex K → ℝ := fun z => (if z.2=u then 1 else 0) - (if z.2=w then 1 else 0)
  have ha (i : Option F) : ∑ b, v (i,b) = 0 := by
    simp only [v,sum_sub_distrib]
    rw [Fintype.sum_ite_eq',Fintype.sum_ite_eq',sub_self]
  refine ⟨v,?_,?_,zero_fibers hs v ha⟩
  · intro h
    have := congrFun h (none,u)
    simp [v,hu] at this
  rw [Fintype.sum_prod_type]; simp only [ha,sum_const_zero]

end Mathon

end FlatGraphs.Appendix
