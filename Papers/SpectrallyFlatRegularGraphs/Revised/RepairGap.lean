import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Theorem

/-! ## The intermediate maximum row error in the three-cell degree lemma -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Rect Triangle

open scoped Matrix.Norms.L2Operator

variable {n d R : ℕ} {ρ : ℝ} {B : Board n}

def change (v : Valid B d R ρ) (i : Fin n) : ℝ :=
  ∑ j, |(v.output.oracle.graph.adjMatrix ℕ i j:ℝ) - B i j|

theorem repair_max (v : Valid B d R ρ) :
    ∃ x : Fin n, (∀ i, change v i ≤ change v x) ∧
      ‖v.output.oracle.graph.adjMatrix ℝ - realBoard B‖ ≤ change v x ∧
      change v x ≤ 60*(R:ℝ)+2 := by
  have hn : 0 < n := (Nat.mul_pos (by decide) (Nat.zero_lt_of_lt v.big)).trans_le v.room
  obtain ⟨x,_,hx⟩ := exists_max_image univ (change v)
    (univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
  refine ⟨x,fun i => hx i (mem_univ _),?_,v.row x⟩
  have hs : (v.output.oracle.graph.adjMatrix ℝ).IsHermitian := by
    ext i j
    simp [SimpleGraph.adj_comm]
  have hb : (realBoard B).IsHermitian := by
    ext i j
    simp [realBoard,v.near.bin.eq i j]
  refine norm_of_row_bound (hs.sub hb) (by unfold change;positivity) ?_
  intro i
  apply le_trans _ (hx i (mem_univ _))
  simp [change,realBoard,SimpleGraph.adjMatrix_apply]

end FlatGraphs.Revised
end
