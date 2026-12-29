import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Extrema
import Papers.SpectrallyFlatRegularGraphs.Appendix.Maximum

/-! # Frobenius cost and degree deviations for arbitrary edge changes -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Edit
variable {n d m : ℕ} (G H J : SimpleGraph (Fin n))
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel J.Adj]

def deg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) : ℝ := G.degree i

def dev (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : ℝ := ∑ i, |deg G i-d|

/-- Twice the number of unordered changes. -/
def cost (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] : ℝ :=
  ∑ i, ∑ j, |G.adjMatrix ℝ i j - H.adjMatrix ℝ i j|

lemma sum_row (i : Fin n) : ∑ j, G.adjMatrix ℝ i j = deg G i := by
  simpa only [mulVec,dotProduct,mul_one,sum_const,nsmul_eq_mul,deg,
    SimpleGraph.card_neighborFinset_eq_degree] using
    G.adjMatrix_mulVec_apply i (fun _ => (1:ℝ))

lemma sum_deg : ∑ i, deg G i = 2*G.edgeFinset.card := by
  unfold deg; exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma Frobenius : ((G.adjMatrix ℝ - H.adjMatrix ℝ)^2).trace = cost G H := by
  simp only [cost,sq,Matrix.trace,diag_apply,mul_apply,sub_apply]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  have hs (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
      F.adjMatrix ℝ j i = F.adjMatrix ℝ i j := by simp [SimpleGraph.adj_comm]
  rw [hs G,hs H,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

lemma energy : graphEnergy G ≤ graphEnergy H + Real.sqrt (n*cost G H) := by
  have he := energy_compare (adjHermitian G) (adjHermitian H)
  rw [Frobenius,Fintype.card_fin] at he
  exact he

lemma refl : cost G G = 0 := by simp [cost]

lemma symm : cost G H = cost H G := by
  unfold cost
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm _ _

lemma triangle : cost G J ≤ cost G H + cost H J := by
  unfold cost
  simp only [← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sub_le _ _ _

lemma compare_dev (d : ℕ) : dev H d ≤ dev G d + cost G H := by
  unfold dev cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he : |deg G i - deg H i| ≤ ∑ j, |G.adjMatrix ℝ i j-H.adjMatrix ℝ i j| := by
    rw [← sum_row,← sum_row,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  linarith only [abs_sub_le (deg H i) (deg G i) (d:ℝ),he,abs_sub_comm (deg H i) (deg G i)]

lemma dev_nonneg (d : ℕ) : 0 ≤ dev G d := by unfold dev; positivity

lemma edge_discrepancy (d : ℕ) : |2*(G.edgeFinset.card:ℝ)-n*d| ≤ dev G d := by
  have h := abs_sum_le_sum_abs (fun i => deg G i-d) univ
  rwa [sum_sub_distrib,sum_deg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h

lemma exact_size (hd : d < n) (he : n*d=2*m) :
    ∃ F : Sized n m, cost G F.graph ≤ dev G d := by
  have hm : m ≤ n.choose 2 := by
    have h : 2*m ≤ n*(n-1) := he ▸ Nat.mul_le_mul_left n (show d ≤ n-1 by omega)
    rw [Nat.choose_two_right]; omega
  have ha : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hu := edge_discrepancy G d
  rw [ha] at hu
  rcases le_total G.edgeFinset.card m with h|h
  · obtain ⟨F,hdec,hf,hc⟩ := extend_edges G h hm
    refine ⟨{graph:=F,count:=hc},?_⟩
    change cost G F ≤ _
    rw [← Frobenius,Revised.square_difference G F hf,hc]
    linarith only [(abs_le.mp hu).1]
  obtain ⟨F,hf⟩ := Revised.erase_edges G h
  refine ⟨F,?_⟩
  rw [symm,← Frobenius,Revised.square_difference F.graph G hf,F.count]
  linarith only [(abs_le.mp hu).2]

end Edit

end FlatGraphs.Appendix
