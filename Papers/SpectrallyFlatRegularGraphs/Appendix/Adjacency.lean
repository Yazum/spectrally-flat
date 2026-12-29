import Papers.SpectrallyFlatRegularGraphs.Appendix.SpectralSums
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Oracle

/-! # Realizing regular matrices by graphs of the exact prescribed order -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {I J : Type*} [Fintype I] [Fintype J] {d n m : ℕ}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- An adjacency matrix on a finite labeling set. -/
structure Adjacency (A : Matrix I I ℝ) (d : ℕ) : Prop where
  herm : A.IsHermitian
  bit : ∀ i j, A i j = 0 ∨ A i j = 1
  loop : ∀ i, A i i = 0
  rows : ∀ i, ∑ j, A i j = d

namespace Adjacency

lemma symm (h : Adjacency A d) (i j) : A i j = A j i := by
  simpa only [conjTranspose_apply,star_trivial] using congrFun (congrFun h.herm j) i

theorem relabel (h : Adjacency A d) (e : J ≃ I)
    (he : ∀ i j, B i j = A (e i) (e j)) : Adjacency B d where
  herm := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,he,h.symm (e j) (e i)]
  bit i j := by rw [he]; exact h.bit _ _
  loop i := by rw [he]; exact h.loop _
  rows i := by
    simp only [he]
    exact (e.sum_comp (fun j => A (e i) j)).trans (h.rows _)

lemma of_regular (G : Regular n d) : Adjacency (G.graph.adjMatrix ℝ) d where
  herm := adjHermitian G.graph
  bit i j := by rw [SimpleGraph.adjMatrix_apply]; split <;> simp
  loop i := by simp
  rows i := by
    simpa only [mulVec,dotProduct,mul_one,sum_const,nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree,G.regular i] using
      G.graph.adjMatrix_mulVec_apply i (fun _ => (1:ℝ))

theorem graph (h : Adjacency A d) (hn : Fintype.card I = n) :
    ∃ G : Regular n d, ∃ e : Fin n ≃ I, ∀ i j, G.graph.adjMatrix ℝ i j = A (e i) (e j) := by
  classical
  let e := (Fintype.equivFinOfCardEq hn).symm
  let F : SimpleGraph (Fin n) :=
    { Adj i j := A (e i) (e j) = 1
      symm := fun i j hij => (h.symm _ _).trans hij
      loopless := ⟨fun i => by simp [h.loop]⟩ }
  have he (i j) : F.adjMatrix ℝ i j = A (e i) (e j) := by
    rw [SimpleGraph.adjMatrix_apply]
    change (if A (e i) (e j) = 1 then _ else _) = _
    rcases h.bit (e i) (e j) with hx|hx <;> simp [hx]
  have hr : F.IsRegularOfDegree d := by
    intro i
    have hx := F.adjMatrix_mulVec_apply i (fun _ => (1:ℝ))
    simp only [mulVec,dotProduct,mul_one,sum_const,nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree,(h.relabel e he).rows] at hx
    exact_mod_cast hx.symm
  exact ⟨⟨F,hr⟩,e,he⟩

theorem blocks (h : Adjacency A d) (g : Adjacency B d) :
    Adjacency (fromBlocks A 0 0 B) d where
  herm := by
    ext (i|i) (j|j) <;> simp
    · exact h.symm _ _
    · exact g.symm _ _
  loop := by rintro (i|i) <;> simp [h.loop,g.loop]
  bit := by
    rintro (i|i) (j|j)
    · exact h.bit i j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact g.bit i j
  rows := by rintro (i|i) <;> simp [Fintype.sum_sum_type,h.rows,g.rows]

end Adjacency

lemma regular_even (G : Regular n d) : Even (n*d) := by
  have he := G.graph.sum_degrees_eq_twice_card_edges
  simp only [G.regular _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  exact ⟨_,he.trans (two_mul _)⟩

lemma regular_lt (G : Regular n d) (hn : 0 < n) : d < n := by
  let i : Fin n := ⟨0,hn⟩
  simpa only [G.regular i,Fintype.card_fin] using G.graph.degree_lt_card_verts i

end FlatGraphs.Appendix
