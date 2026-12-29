import Papers.SpectrallyFlatRegularGraphs.Appendix.Budget
import Papers.SpectrallyFlatRegularGraphs.Appendix.Perron

/-! # The spectral gap in the budget inequality controls degree dispersion -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Budget
open scoped Matrix.Norms.L2Operator
open Edit
variable {n : ℕ} (G : AnyGraph n) {c : ℝ}

def p := edgeDensity n G.graph.edgeFinset.card
def rho := ‖G.graph.adjMatrix ℝ‖ / (n:ℝ)
def tail := Real.sqrt (p G - rho G ^ 2)

lemma p_nn : 0 ≤ p G := by unfold p edgeDensity; positivity

lemma top (hn : 0 < n) :
    ∃ i, (adjHermitian G.graph).eigenvalues i = ‖G.graph.adjMatrix ℝ‖ ∧
       (∀ j, (adjHermitian G.graph).eigenvalues j ≤ (adjHermitian G.graph).eigenvalues i) ∧
       2*(G.graph.edgeFinset.card:ℝ) ≤ n * (adjHermitian G.graph).eigenvalues i ∧
       (adjHermitian G.graph).eigenvalues i ≤ n := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,hi,hj,hk⟩ := top_mode G.graph
  refine ⟨i,le_antisymm ((le_abs_self _).trans (spectral_le (adjHermitian G.graph) _)) ?_,hi,hj,hk⟩
  apply perron (adjHermitian G.graph) _ hi
  · exact nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ 2*G.graph.edgeFinset.card).trans hj)
      (by positivity)
  intro i j
  rw [SimpleGraph.adjMatrix_apply]
  split <;> simp

lemma p_le (hn : 0 < n) : p G ≤ rho G := by
  obtain ⟨i,hi,_,hj,_⟩ := top G hn
  rw [hi] at hj
  unfold p edgeDensity rho
  field_simp; linarith

lemma budget_cap (hn : 0 < n) (hb : Within c G) : p G ≤ c := by
  unfold Within at hb
  unfold p edgeDensity
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Cauchy–Schwarz is applied after keeping exactly one leading eigenvalue aside. -/
theorem energy_residual (hn : 0 < n) :
    rho G ^ 2 ≤ p G ∧ yieldEnergy G ≤ 1/Real.sqrt n + tail G := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,hi,_,_,hk⟩ := top G hn
  let l := (adjHermitian G.graph).eigenvalues
  have hh : ∑ j, l j ^ 2 = 2*(G.graph.edgeFinset.card:ℝ) := by
    rw [← trace_graph,trace_pow_spectral (adjHermitian G.graph)]
  let z := (∑ j ∈ univ.erase i, |l j|) / size n
  have hp := size_pos hn
  have hsq : z^2 ≤ p G - rho G ^ 2 := by
    have he := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1:ℝ)) (fun j => |l j|)
    simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sq_abs,Nat.cast_sub hn,Nat.cast_one] at he
    have hb : (∑ j ∈ univ.erase i, |l j|)^2 ≤ n * ∑ j ∈ univ.erase i, l j^2 :=
      he.trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _))
    change l i = _ at hi
    rw [sum_erase_eq_sub (f:=fun j => l j ^ 2) (mem_univ i),hh,hi] at hb
    unfold z size p edgeDensity rho
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith
  refine ⟨sub_nonneg.mp ((sq_nonneg z).trans hsq),?_⟩
  have hh' : z ≤ tail G := Real.le_sqrt_of_sq_le hsq
  apply le_trans _ (add_le_add le_rfl hh')
  change (∑ j, |l j|) / size n ≤ _
  rw [← add_sum_erase _ _ (mem_univ i),add_div]
  apply add_le_add _ le_rfl
  change l i = _ at hi
  change l i ≤ _ at hk
  rw [abs_of_nonneg (hi.symm ▸ norm_nonneg _ : 0 ≤ l i),size]
  field_simp
  exact hk

lemma variance (hn : 0 < n) (d : ℕ) :
    (dev G.graph d / (n:ℝ)^2)^2 ≤
      rho G ^ 2 - p G ^ 2 + (p G - density n d)^2 := by
  have hh := sqsum_mulVec (G.graph.adjMatrix ℝ) 1
  have he : G.graph.adjMatrix ℝ *ᵥ 1 = deg G.graph := by
    ext i; simp only [mulVec,dotProduct,Pi.one_apply,mul_one,sum_row]
  rw [he,show sqsum (1:Fin n → ℝ) = n by simp [sqsum]] at hh
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ))
    (fun i => |deg G.graph i - d|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at hc
  have ht : ∑ i, (deg G.graph i - d)^2 = sqsum (deg G.graph) -
      2*(2*G.graph.edgeFinset.card)*d + n*(d:ℝ)^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← sum_mul,← mul_sum,sum_deg,sqsum]
  rw [ht] at hc
  have hb := hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add (sub_le_sub hh le_rfl) le_rfl) (Nat.cast_nonneg _))
  unfold dev rho p edgeDensity density
  field_simp
  linarith only [hb]

end Budget

end FlatGraphs.Appendix
