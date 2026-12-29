import Papers.SpectrallyFlatRegularGraphs.Appendix.EditCost

/-! # One move from a surplus vertex to a deficient vertex -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Edit
variable {n d : ℕ} {x y z : Fin n}

def atVertex (x i : Fin n) : ℝ := if i=x then 1 else 0

def edge (x z i j : Fin n) := atVertex x i * atVertex z j + atVertex z i * atVertex x j

lemma at_sum (x : Fin n) : ∑ i, atVertex x i = 1 := by simp [atVertex]

lemma edge_sum (x z i : Fin n) : ∑ j, edge x z i j = atVertex x i + atVertex z i := by
  simp only [edge,sum_add_distrib,← mul_sum,at_sum,mul_one]

lemma edge_symm (x z i j : Fin n) : edge x z i j = edge x z j i := by unfold edge; ring

lemma edge_loop (h : x ≠ z) (i : Fin n) : edge x z i i = 0 := by
  by_cases he : i=x
  · subst i; simp [edge,atVertex,h]
  simp [edge,atVertex,he]

lemma edge_bit (h : x ≠ z) (i j : Fin n) :
    edge x z i j = 0 ∨ (edge x z i j = 1 ∧ ((i=x ∧ j=z) ∨ (i=z ∧ j=x))) := by
  by_cases e : i=x
  · subst i
    by_cases f : j=z <;> simp [edge,atVertex,h,f]
  by_cases f : i=z
  · subst i
    by_cases g : j=x <;> simp [edge,atVertex,e,g]
  simp [edge,atVertex,e,f]

lemma edge_nonneg (x z i j : Fin n) : 0 ≤ edge x z i j := by
  have hx (a b : Fin n) : 0 ≤ atVertex a b := by unfold atVertex; split <;> simp
  exact add_nonneg (mul_nonneg (hx _ _) (hx _ _)) (mul_nonneg (hx _ _) (hx _ _))

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma surplus (hd : d < G.degree x) (hl : G.degree y < d) :
    ∃ z, G.Adj x z ∧ y ≠ z ∧ ¬G.Adj y z := by
  by_contra! h
  have hs : G.neighborFinset x ⊆ insert y (G.neighborFinset y) := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    by_cases e : y=z
    · exact mem_insert.mpr (Or.inl e.symm)
    exact mem_insert.mpr (Or.inr (by rw [SimpleGraph.mem_neighborFinset]; exact h z hz e))
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

lemma move_matrix (hx : G.Adj x z) (hy : y ≠ z) (hz : ¬G.Adj y z) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      ∀ i j, H.adjMatrix ℝ i j = G.adjMatrix ℝ i j - edge x z i j + edge y z i j := by
  classical
  let b (i j) := G.adjMatrix ℝ i j - edge x z i j + edge y z i j
  have he (i j : Fin n) : b i j = b j i := by
    unfold b
    rw [edge_symm x z i j,edge_symm y z i j]
    simp [SimpleGraph.adj_comm]
  have hb (i j : Fin n) : b i j = 0 ∨ b i j = 1 := by
    unfold b
    have h₁ : edge x z i j = 1 → G.Adj i j := by
      intro e
      rcases edge_bit hx.ne i j with h|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · linarith
      · exact hx
      exact hx.symm
    have h₂ : edge y z i j = 1 → ¬G.Adj i j := by
      intro e
      rcases edge_bit hy i j with h|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · linarith
      · exact hz
      exact fun h => hz h.symm
    rcases edge_bit hx.ne i j with h|⟨h,_⟩ <;> rcases edge_bit hy i j with g|⟨g,_⟩
    · rw [h,g,SimpleGraph.adjMatrix_apply]; split <;> simp
    · simp [h,g,h₂ g]
    · simp [h,g,h₁ h]
    exact (h₂ g (h₁ h)).elim
  let H : SimpleGraph (Fin n) :=
    { Adj i j := b i j = 1
      symm := fun i j h => (he j i).trans h
      loopless := ⟨fun i => by simp [b,edge_loop hx.ne,edge_loop hy]⟩ }
  refine ⟨H,inferInstance,fun i j => ?_⟩
  rw [SimpleGraph.adjMatrix_apply]
  change (if b i j=1 then (1:ℝ) else 0) = b i j
  rcases hb i j with e|e <;> simp [e]

end Edit

end FlatGraphs.Appendix
