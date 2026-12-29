import Papers.SpectrallyFlatRegularGraphs.Revised.EnergyBudget
import Papers.SpectrallyFlatRegularGraphs.Revised.IntegerCriterion
import Papers.SpectrallyFlatRegularGraphs.Revised.RepairGap

/-!
# Spectral Flatness in Regular Graphs

Use `open FlatGraphs.Revised` for the main statements.

* `local_graph` relates the output to every ordered rectangle count and neighbor lookup.
* `theorem1_dense`, `theorem1_global` and `theorem1_low` separate the three rates.
* `theorem1` also records the bounds on charged operations.
* `necessity` and `theorem2` give the sparse implications and the full integer criterion.
* `corollary3` and `energy_under_budget` give the moment and energy results.

The prime input `FlatGraphs.OrbitPlane.ThornerZaman` is explicit where used.
See `ProofGuide.md` for the numbered lemmas and the scope of the cost bounds.
-/
