import Papers.SpectrallyFlatRegularGraphs.Appendix.SmallBlocks
import Papers.SpectrallyFlatRegularGraphs.Appendix.BlockOrder
import Papers.SpectrallyFlatRegularGraphs.Appendix.Energy

/-! # Applying the copy construction at the cited block order -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Blocks
open Filter Topology
variable {N D : ℕ → ℕ}

lemma block_density (hd : Tendsto D atTop atTop) :
    Tendsto (fun i => density (v (D i)) (D i)) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => 1/(D i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with i; unfold density; positivity
  filter_upwards [hd.eventually (eventually_gt_atTop 1)] with i hi
  have hp := Nat.zero_lt_of_lt (valid (D i)).1
  rw [density,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← sq]
  exact_mod_cast (square_order hi).1

lemma block_small (hd : Tendsto D atTop atTop)
    (hs : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0)) :
    Tendsto (fun i => (v (D i):ℝ)/N i) atTop (𝓝 0) := by
  have hu := (small_ratio hd hs).2.const_mul 8
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with i; positivity
  filter_upwards [hd.eventually (eventually_gt_atTop 1)] with i hi
  rw [beta,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (square_order hi).2) (Nat.cast_nonneg _)

/-- Applies to any witness at v(d) satisfying the quoted energy estimate.
It neither identifies the witness with a maximizer nor needs the rate for q. -/
theorem at_prescribed_order (h : ∀ i, Valid (N i) (D i)) (hd : Tendsto D atTop atTop)
    (hs : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0))
    (F : ∀ i, Regular (v (D i)) (D i)) (hf : Tendsto (fun i => yieldRoot (F i)) atTop (𝓝 1)) :
    ∃ (G : ∀ i, Regular (N i) (D i)) (m : ℕ → ℕ),
      (∀ i, Repeated (F i) (G i) (m i)) ∧
      Tendsto (fun i => (m i:ℝ)/N i) atTop (𝓝 0) ∧
      Tendsto (fun i => yieldRoot (G i)) atTop (𝓝 1) :=
  transfer h hd hs (fun i => Nat.zero_lt_of_lt (valid (D i)).1) (block_small hd hs) F hf

/-- Independent supply for the illustration, from the regular maximum at
the cited orders. No arithmetic assumption or named family is needed. -/
theorem copies_at_order (h : ∀ i, Valid (N i) (D i)) (hd : Tendsto D atTop atTop)
    (hs : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0)) :
    ∃ (F : ∀ i, Regular (v (D i)) (D i)) (G : ∀ i, Regular (N i) (D i)) (m : ℕ → ℕ),
      Tendsto (fun i => yieldRoot (F i)) atTop (𝓝 1) ∧
      (∀ i, Repeated (F i) (G i) (m i)) ∧
      Tendsto (fun i => (m i:ℝ)/N i) atTop (𝓝 0) ∧
      Tendsto (fun i => yieldRoot (G i)) atTop (𝓝 1) := by
  choose F hf using fun i => attained (valid (D i)).1 (valid (D i)).2
  have ht : Tendsto (fun i => yieldRoot (F i)) atTop (𝓝 1) := by
    simp only [yieldRoot,← hf]
    exact energy_sparse (Eventually.of_forall fun i => valid (D i)) hd (block_density hd)
  obtain ⟨G,m,hm,hr,hg⟩ := at_prescribed_order h hd hs F ht
  exact ⟨F,G,m,ht,hm,hr,hg⟩
end Blocks

end FlatGraphs.Appendix
