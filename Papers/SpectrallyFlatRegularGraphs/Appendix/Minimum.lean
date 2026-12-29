import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Ratios
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Oracle

/-! # Attainment of an extremum over regular graphs of given order and degree -/
noncomputable section
namespace FlatGraphs.Regular
open Finset
variable {n d : ℕ}

theorem minimum (h : d < n) (hp : Even (n*d)) (f : Regular n d → ℝ) :
    ∃ G, ∀ H, f G ≤ f H := by
  letI := Fintype.ofFinite (Regular n d)
  obtain ⟨G,_,hg⟩ := exists_min_image univ f
    (univ_nonempty_iff.mpr ⟨(Oracle.fallback h hp).asRegular⟩)
  exact ⟨G,fun H => hg H (mem_univ _)⟩

end FlatGraphs.Regular
