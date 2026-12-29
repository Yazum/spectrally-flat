import Papers.SpectrallyFlatRegularGraphs.Appendix.Implication
import Papers.SpectrallyFlatRegularGraphs.Revised.EnergyBudget

/-! # Discharging the budget and the three energy conjectures -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget

/-- At every fixed 0 < c ≤ 1/2 the regular construction already meets the
unrestricted budget. A field routine exists, and this application does not
use a prime in a short interval. -/
theorem conjecture5 : Conjecture5 := by
  intro c hc hu ε heps
  obtain ⟨f⟩ := Strips.engine_exists
  filter_upwards [Revised.energy_under_budget hc hu heps] with n hn
  obtain ⟨d,hd,he,_,_,hw⟩ := hn
  exact ⟨⟨(Revised.regular f hd he).graph⟩,hw f⟩

/-- Nikiforov's Conjecture 3, with both thresholds uniform. -/
theorem conjecture3 : Conjecture3 := five_implies_three conjecture5

/-- (A.2) at all degrees in its range. The bound is one-sided. -/
theorem conjecture4 : Conjecture4 := five_implies_four conjecture5

/-- (A.1) for every sequence of admissible orders and degrees. -/
theorem energy_asymptotic {N D : ℕ → ℕ}
    (h : ∀ᶠ i in atTop, D i < N i ∧ Even (N i*D i))
    (hm : Tendsto (fun i => min (D i) (N i-D i)) atTop atTop) :
    Tendsto (fun i => M (N i) (D i) / Real.sqrt ((N i:ℝ)*D i*(N i-D i:ℝ)))
      atTop (𝓝 1) :=
  both_degrees conjecture5 h hm

theorem energy_sparse {N D : ℕ → ℕ}
    (h : ∀ᶠ i in atTop, D i < N i ∧ Even (N i*D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (fun i => M (N i) (D i) / (N i*Real.sqrt (D i))) atTop (𝓝 1) :=
  sparse_root conjecture5 h hd hp

end FlatGraphs.Appendix
