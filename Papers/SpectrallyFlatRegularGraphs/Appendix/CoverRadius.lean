import Papers.SpectrallyFlatRegularGraphs.Appendix.CoverModes

/-! # Exact nontrivial radius and order of a finite Mathon cover -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open scoped Matrix.Norms.L2Operator

lemma transport_vector {I J : Type} [Fintype I] [Fintype J] {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (e : I ≃ J) (he : ∀ i j, A i j = B (e i) (e j)) (v : J → ℝ) :
    A *ᵥ (v ∘ e) = (B *ᵥ v) ∘ e := by
  ext i
  simp only [mulVec,dotProduct,Function.comp_apply,he]
  exact e.sum_comp fun j => B (e i) j * v j

theorem radius_of_square {n d : ℕ} [NeZero n] (G : Regular n d)
    {v : Fin n → ℝ} (hv : v ≠ 0) (hz : ∑ i, v i = 0)
    {q : ℝ} (hs : G.graph.adjMatrix ℝ ^ 2 *ᵥ v = q • v) :
    Real.sqrt q ≤ radius G.graph d := by
  have he : centered G.graph d ^ 2 *ᵥ v = q • v := by
    rw [centered_pow G.regular (by decide : 0<2),sub_mulVec,hs]
    have hh (a : ℝ) : flat a *ᵥ v = 0 := by ext i; simp [mulVec,dotProduct,← mul_sum,hz]
    rw [hh,sub_zero]
  obtain ⟨i,hi⟩ := (spectral_iff ((centered_hermitian G.graph d).pow 2) q).mpr ⟨v,hv,he⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,(le_abs_self _).trans ?_⟩
  rw [← hi]
  exact (spectral_le _ i).trans (norm_pow_le _ 2)

namespace Mathon

variable {F : Type} [Field F] [Fintype F] {K : Subgroup Fˣ}
  [Fintype K] [Fintype (Fˣ ⧸ K)] {n : ℕ}

theorem exact_radius (hs : (-1:Fˣ) ∈ K) (hm : 1 < Fintype.card (Fˣ ⧸ K))
    (G : Regular n (Fintype.card F)) (e : Fin n ≃ Vertex K)
    (he : ∀ i j, G.graph.adjMatrix ℝ i j = cover K (e i) (e j)) :
    radius G.graph (Fintype.card F) = Real.sqrt (Fintype.card F) := by
  classical
  letI : NeZero n := ⟨by have := e.symm (none,1); exact (Fin.pos this).ne'⟩
  apply le_antisymm
  · refine (radius_le_iff G.regular (Real.sqrt_nonneg _)).mpr ?_
    intro a v hv hz ha
    have ht (i j) : cover K i j = G.graph.adjMatrix ℝ (e.symm i) (e.symm j) := by rw [he,e.apply_symm_apply,e.apply_symm_apply]
    apply perp hs (v ∘ e.symm)
    · intro h
      apply hv
      ext i
      simpa using congrFun h (e i)
    · exact (e.symm.sum_comp v).trans hz
    rw [transport_vector e.symm ht,ha]
    rfl
  obtain ⟨v,hv,hz,ha⟩ := attained hs hm
  apply radius_of_square G (v:=v ∘ e)
  · intro h
    apply hv
    ext i
    simpa using congrFun h (e.symm i)
  · exact (e.sum_comp v).trans hz
  rw [sq] at ha
  rw [sq,← mulVec_mulVec,transport_vector e he,transport_vector e he,mulVec_mulVec,ha]
  rfl

lemma counts : Fintype.card (Fˣ ⧸ K) * Fintype.card K = Fintype.card F - 1 := by
  classical
  rw [← Fintype.card_units,← Fintype.card_prod]
  exact Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s:=K)).symm

lemma order : Fintype.card (Vertex K) * Fintype.card K = (Fintype.card F)^2-1 := by
  rw [Fintype.card_prod,Fintype.card_option,Nat.mul_assoc,counts]
  have ht : 0 < Fintype.card F := Fintype.card_pos
  have h : (Fintype.card F + 1)*(Fintype.card F-1)+1 = Fintype.card F ^ 2 := by
    cases he : Fintype.card F with
    | zero => omega
    | succ n => rw [Nat.succ_sub_one]; ring
  omega
end Mathon

end FlatGraphs.Appendix
