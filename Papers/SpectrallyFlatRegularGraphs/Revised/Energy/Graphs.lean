import Papers.SpectrallyFlatRegularGraphs.Revised.Energy.Traces
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Ratios
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.StarOrdered

/-! ## Edge density and the normalization of the energy -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator

def edgeDensity (n m : ℕ) := 2*(m:ℝ) / (n:ℝ)^2

def edgeScale (n m : ℕ) := Real.sqrt ((n:ℝ)*edgeDensity n m*(1-edgeDensity n m))

variable {n m : ℕ}

lemma edgeScale_sq (hn : 0 < n) (hm : m ≤ n.choose 2) :
    (n:ℝ)*edgeScale n m ^ 2 = 2*m - (2*(m:ℝ)/n)^2 := by
  have hp : 0 ≤ edgeDensity n m := by unfold edgeDensity; positivity
  have hq : edgeDensity n m ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n:ℝ)^2)).mpr
    exact_mod_cast (show 2*m ≤ n^2 by
      rw [Nat.choose_two_right] at hm
      have ht : n*(n-1) ≤ n*n := Nat.mul_le_mul_left n (by omega)
      rw [sq]; omega)
  unfold edgeScale
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) hp) (sub_nonneg.mpr hq))]
  unfold edgeDensity
  field_simp

end FlatGraphs
end

/-! ## Centering and the effect of adding edges -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {n d : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma adjHermitian : (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [SimpleGraph.adj_comm]

def graphEnergy := energy (adjHermitian G)

lemma trace_graph :
    ((G.adjMatrix ℝ)^2).trace = 2 * (G.edgeFinset.card : ℝ) := by
  rw [sq]
  simp only [Matrix.trace,diag_apply,SimpleGraph.adjMatrix_mul_self_apply_self]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem edit_energy (h : G ≤ H) :
    graphEnergy G ≤ graphEnergy H +
      Real.sqrt (n * (2*((H.edgeFinset.card:ℝ)-G.edgeFinset.card))) := by
  have he : ((G.adjMatrix ℝ - H.adjMatrix ℝ)^2).trace =
      ((H.adjMatrix ℝ)^2).trace - ((G.adjMatrix ℝ)^2).trace := by
    simp only [sq,Matrix.trace,diag_apply,Matrix.mul_apply,← sum_sub_distrib,Matrix.sub_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hG : G.Adj i j
    · simp [hG,hG.symm,h hG,(h hG).symm]
    · have hG' : ¬ G.Adj j i := fun hh => hG hh.symm
      have hh : H.Adj j i ↔ H.Adj i j := H.adj_comm j i
      by_cases hH : H.Adj i j <;> simp [hG,hG',hh,hH]
  have hh := energy_compare (adjHermitian G) (adjHermitian H)
  rw [he,trace_graph,trace_graph,← mul_sub,Fintype.card_fin] at hh
  exact hh

lemma Regular.energy_centered [NeZero n] (F : Regular n d) :
    |graphEnergy F.graph - F.moment 1| ≤ d := by
  have hb := energy_center (adjHermitian F.graph) (p := (d:ℝ)/Fintype.card (Fin n))
    (centered_hermitian F.graph d)
  have he : F.moment 1 = energy (centered_hermitian F.graph d) := by
    simp only [moment,Real.rpow_one,energy,eig]
  rw [he]
  apply hb.trans
  rw [abs_of_nonneg (by positivity),mul_div_cancel₀ _ (by positivity)]

end FlatGraphs
end

/-! ## Normalizing the energy of a regular graph -/
noncomputable section
namespace FlatGraphs
open Filter Topology
variable {n d : ℕ}

def Regular.energyRatio (F : Regular n d) := graphEnergy F.graph / (n * scale n d)

lemma Regular.energy_le (F : Regular n d) (hd : d < n) :
    graphEnergy F.graph ≤ n*scale n d + n := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have he := energy_frobenius (centered_hermitian F.graph d)
  rw [centered_square_trace F.regular,Fintype.card_fin,← scale_sq hd] at he
  have hp : 0 ≤ scale n d := Real.sqrt_nonneg _
  rw [show (n:ℝ)*(n*scale n d^2) = ((n:ℝ)*scale n d)^2 by ring,
    Real.sqrt_sq (by positivity)] at he
  have hm : F.moment 1 = energy (centered_hermitian F.graph d) := by
    simp only [moment,Real.rpow_one,energy,eig]
  have hc : (d:ℝ) ≤ n := by exact_mod_cast hd.le
  linarith [(abs_le.mp F.energy_centered).2]

end FlatGraphs
end

/-! ## Average degree and the top eigenvalue of a simple graph -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma trace_ones : ((flat 1) * G.adjMatrix ℝ).trace = 2*(G.edgeFinset.card:ℝ) := by
  rw [← trace_graph,trace_mul_comm,sq]
  simp only [Matrix.trace,diag_apply,SimpleGraph.adjMatrix_mul_self_apply_self]
  apply sum_congr rfl
  intro i _
  have h := SimpleGraph.adjMatrix_mulVec_apply G i (fun _ => (1:ℝ))
  simpa only [Matrix.mul_apply,mulVec,dotProduct,mul_one,flat_apply,sum_const,
    SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul] using h

theorem top_mode [NeZero n] :
    ∃ i, (∀ j, (adjHermitian G).eigenvalues j ≤ (adjHermitian G).eigenvalues i) ∧
      2*(G.edgeFinset.card:ℝ) ≤ n * (adjHermitian G).eigenvalues i ∧
      (adjHermitian G).eigenvalues i ≤ n := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (adjHermitian G).eigenvalues univ_nonempty
  refine ⟨i,fun j => hi j (mem_univ _),?_,?_⟩
  · let U := (adjHermitian G).eigenvectorUnitary
    let M := star (U : Matrix (Fin n) (Fin n) ℝ) * flat 1 * (U : Matrix (Fin n) (Fin n) ℝ)
    have hm (j : Fin n) : 0 ≤ M j j := by
      have he : M j j = (∑ k, (U : Matrix (Fin n) (Fin n) ℝ) k j)^2 := by
        simp [M,Matrix.mul_apply,← mul_sum,sq]
      rw [he]
      exact sq_nonneg _
    have ht : ∑ j, M j j = n := by
      change M.trace = _
      unfold M
      rw [trace_mul_cycle,← Unitary.coe_star,Unitary.coe_mul_star_self,one_mul]
      simp [Matrix.trace]
    rw [← trace_ones,pairing (adjHermitian G),← ht,sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hm j)
  · apply (le_abs_self _).trans
    apply (spectral_le (adjHermitian G) _).trans
    apply norm_of_row_bound (adjHermitian G) (by positivity)
    intro j
    apply le_trans (b := ∑ _ : Fin n, (1:ℝ))
    · apply sum_le_sum
      intro k _
      rw [SimpleGraph.adjMatrix_apply]
      split <;> simp
    · simp

end FlatGraphs
end
