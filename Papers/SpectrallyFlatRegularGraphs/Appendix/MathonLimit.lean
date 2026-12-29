import Papers.SpectrallyFlatRegularGraphs.Appendix.MathonGraph
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Sparse

/-! # Every positive integer occurs along flat Mathon covers -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon
open Filter Topology
variable {k n q : ℕ}

lemma beta_exact (hn : 0 < n) (he : n*k+1 = q^2) :
    beta n q = (k:ℝ)+1/n := by
  have ht : (n:ℝ)*k+1 = (q:ℝ)^2 := by exact_mod_cast he
  rw [beta,← ht]
  field_simp

/-- The field sizes depend only on k, the chosen prime, and the index.
Every graph in the sequence is accompanied by its orbit presentation. -/
theorem integer_limit (hk : 0<k) :
    ∃ N Q : ℕ → ℕ, Sparse N Q ∧ Tendsto (fun i => beta (N i) (Q i)) atTop (𝓝 (k:ℝ)) ∧
      ∃ G : ∀ i, Regular (N i) (Q i), (∀ i, N i*k+1=Q i^2 ∧
        Presents k (G i) ∧ radius (G i).graph (Q i) = Real.sqrt (Q i)) ∧
        Tendsto (fun i => (G i).normRatio) atTop (𝓝 1) := by
  obtain ⟨p,hp,hc,ha⟩ := characteristic hk
  let Q := power p k
  choose N G hn he hv hr using realize hk hp hc ha
  have hg (i : ℕ) : i<Q i := by
    have hi : i+k+2<Q i := power_grows hp hk i
    omega
  have hQ : Tendsto Q atTop atTop :=
    tendsto_atTop_mono (fun i => (hg i).le) tendsto_id
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun i => (hn i).le) hQ
  have hb : Tendsto (fun i => beta (N i) (Q i)) atTop (𝓝 (k:ℝ)) := by
    have hu : Tendsto (fun i => 1/(N i:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    have ht := hu.const_add (k:ℝ)
    rw [add_zero] at ht
    exact ht.congr' (Eventually.of_forall fun i =>
      (beta_exact (Nat.zero_lt_of_lt (hn i)) (he i)).symm)
  have hsmall : Tendsto (fun i => (Q i:ℝ)/N i) atTop (𝓝 0) := by
    have ht := hb.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hQ)
    apply ht.congr'
    filter_upwards with i
    have hw : 0<Q i := Nat.zero_lt_of_lt (hg i)
    simp only [Function.comp_apply,beta]
    field_simp
  refine ⟨N,Q,⟨fun i => ⟨hn i,regular_even (G i)⟩,hN,hQ,hsmall⟩,
    hb,G,fun i => ⟨he i,hv i,hr i⟩,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  have hw : 0<Q i := Nat.zero_lt_of_lt (hg i)
  change (1:ℝ) = radius (G i).graph (Q i)/Real.sqrt (Q i)
  rw [show radius (G i).graph (Q i) = Real.sqrt (Q i) from hr i,div_self (by positivity)]

end Mathon

end FlatGraphs.Appendix
