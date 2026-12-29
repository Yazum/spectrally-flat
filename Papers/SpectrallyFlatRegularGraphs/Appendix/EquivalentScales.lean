import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Ratios
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Sparse

/-! # Equivalence of the two sparse normalizations -/
noncomputable section
namespace FlatGraphs
open Filter Topology
variable {n d : ℕ → ℕ}

theorem Sparse.equivalent_scales (hs : Sparse n d) (G : ∀ i, Regular (n i) (d i)) :
    Tendsto (fun i => (G i).normRatio) atTop (𝓝 1) ↔
    Tendsto (fun i => (G i).flatRatio) atTop (𝓝 1) := by
  constructor
  · intro h
    have ht := h.div hs.scale_ratio one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [hs.degree.eventually (eventually_gt_atTop 0)] with i hd
    exact div_div_div_cancel_right₀ (by positivity : Real.sqrt (d i) ≠ 0) _ _
  · intro h
    have ht := h.mul hs.scale_ratio
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [hs.scale_ratio.eventually (lt_mem_nhds zero_lt_one)] with i hsc
    have hpos : scale (n i) (d i) ≠ 0 := fun hx =>
      hsc.ne' (by rw [hx,zero_div])
    exact div_mul_div_cancel₀ hpos

end FlatGraphs
