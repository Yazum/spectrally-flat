import Papers.SpectrallyFlatRegularGraphs.Appendix
import Lean

/-!
This check file is separate from the proof library. Inspect the statements first.
The axiom and dependency checks below run on the compiled library, including
auxiliary and generated constants.
-/

open FlatGraphs.Revised

-- Assumptions and conventions.
#print FlatGraphs.OrbitPlane.remainder
#print FlatGraphs.OrbitPlane.progression
#print FlatGraphs.OrbitPlane.weight
#print FlatGraphs.OrbitPlane.ThornerZaman
#print FlatGraphs.OrbitPlane.Supply
#check FlatGraphs.OrbitPlane.ThornerZaman.supply
#print FlatGraphs.OrbitPlane.FieldRoutine
#print FlatGraphs.OrbitPlane.Modulus
#print FlatGraphs.Strips.Quad.Tower
#print FlatGraphs.Strips.Engine
#check FlatGraphs.Strips.engine_exists
#print FlatGraphs.Regular
#print FlatGraphs.centered
#print FlatGraphs.radius
#print FlatGraphs.scale
#check FlatGraphs.square_sum
#check FlatGraphs.radius_bound
#check FlatGraphs.radius_le_iff

-- Construction, queries and error bounds.
#print FlatGraphs.Strips.high
#print FlatGraphs.Revised.source
#print output
#print reader
#print Reader.Paths
#print Reader.cold
#print Local
#print Bounds
#print compact
#print globalBand
#print lowBand
#print lowRate
#print FlatGraphs.OrbitPlane.penalty
#print decay
#check same_output
#check empty_graph
#check full_graph
#check local_graph
#check stable_low
#check stable_high
#check high_queries
#check dense_queries
#check cold_queries
#check theorem1_dense
#check theorem1_global
#check theorem1_low
#check theorem1

-- Representative steps of Lemmas 4–10 and Proposition 11.
#check FlatGraphs.Triangle.Valid.regularize
#check FlatGraphs.Triangle.Valid.rational_access
#check FlatGraphs.OrbitPlane.Cayley.Plan.selected
#check FlatGraphs.OrbitPlane.Cayley.Stage.firstOrbit
#check FlatGraphs.OrbitPlane.Cayley.Scheme.full_board_norm
#check FlatGraphs.OrbitPlane.Cayley.Scheme.count_pairs
#check FlatGraphs.OrbitPlane.Cayley.Scheme.absolute_rates
#check FlatGraphs.OrbitPlane.Cayley.Scheme.read_eq
#check FlatGraphs.OrbitPlane.Cayley.uniform_small

-- Representative steps of Lemmas 12–18, including both proof variations.
#check FlatGraphs.Strips.Input.pass_eventually
#check FlatGraphs.Strips.Sheet.lists
#check FlatGraphs.Strips.Trial.lists_price
#check FlatGraphs.Strips.Board.solve_eq
#check FlatGraphs.Strips.Trial.whole_price
#check FlatGraphs.Strips.Trial.extra_price
#check FlatGraphs.Strips.Weyl.Frame.square
#check FlatGraphs.Strips.Chain.Carry.signed_total
#check FlatGraphs.Strips.Strip.Rate.adjust_real
#check FlatGraphs.Strips.Sheet.Valid.weighted
#check FlatGraphs.Strips.Trial.improved

-- Counter costs, including the initial search.
#check FlatGraphs.OrbitPlane.Cayley.actual_steps
#check FlatGraphs.OrbitPlane.Cayley.Init.bound
#check FlatGraphs.Strips.Input.bounds
#check FlatGraphs.Strips.Board.solve_le
#check FlatGraphs.Strips.Trial.receipt
#check FlatGraphs.Revised.Reader.Paths.bisect

-- Sparse parameters and the two different existence assertions.
#print FlatGraphs.Sparse
#print FlatGraphs.AttainsRadius
#print FlatGraphs.AttainsFourth
#print FlatGraphs.IntegerCondition
#print FlatGraphs.penalty
#print FlatGraphs.cycleHom
#print FlatGraphs.Revised.series
#print PositiveIntegerLimits
#check labelled_four
#check necessity
#check mixed
#check theorem2

-- Dense consequences.
#print FlatGraphs.Regular.moment
#print FlatGraphs.Regular.momentRatio
#print FlatGraphs.Regular.excess
#print FlatGraphs.Regular.excessRatio
#print FlatGraphs.Window.minRatio
#print FlatGraphs.graphEnergy
#print FlatGraphs.Regular.energyRatio
#print FlatGraphs.Sized
#print FlatGraphs.edgeDensity
#print FlatGraphs.edgeScale
#print FlatGraphs.Sized.energyRatio
#print FlatGraphs.Revised.edgeBand
#print Quantitative
#check FlatGraphs.Window.labelled
#check FlatGraphs.Window.simultaneous
#check corollary3
#check energy_under_budget

#print axioms FlatGraphs.OrbitPlane.ThornerZaman.supply
#print axioms same_output
#print axioms local_graph
#print axioms high_queries
#print axioms dense_queries
#print axioms cold_queries
#print axioms theorem1_dense
#print axioms theorem1_global
#print axioms theorem1_low
#print axioms theorem1
#print axioms necessity
#print axioms theorem2
#print axioms corollary3
#print axioms energy_under_budget

-- Definitions for Appendix A and the comparisons in §1.
#print FlatGraphs.Appendix.M
#print FlatGraphs.Appendix.Phi
#print FlatGraphs.Appendix.Brick
#print FlatGraphs.Appendix.Budget.AnyGraph
#print FlatGraphs.Appendix.Budget.Within
#print FlatGraphs.Appendix.Budget.AtBudget
#print FlatGraphs.Appendix.Budget.Conjecture5
#print FlatGraphs.Appendix.Conjecture3
#print FlatGraphs.Appendix.Conjecture4
#print FlatGraphs.Appendix.RMS.value
#print FlatGraphs.Appendix.RandomReg.admissible
#print FlatGraphs.Appendix.RandomReg.grows
#print FlatGraphs.Appendix.RandomReg.deviation
#print FlatGraphs.Appendix.RandomReg.Sarid
#print FlatGraphs.Appendix.RandomReg.He

-- The energy questions, including the actual graphs and the boundary at d = n − 1.
#check FlatGraphs.Appendix.conjecture5
#print axioms FlatGraphs.Appendix.conjecture5
#check FlatGraphs.Appendix.question14
#print axioms FlatGraphs.Appendix.question14
#check FlatGraphs.Appendix.Witnesses.fourteen
#print axioms FlatGraphs.Appendix.Witnesses.fourteen
#check FlatGraphs.Appendix.conjecture3
#print axioms FlatGraphs.Appendix.conjecture3
#check FlatGraphs.Appendix.Witnesses.three
#print axioms FlatGraphs.Appendix.Witnesses.three
#check FlatGraphs.Appendix.conjecture4
#print axioms FlatGraphs.Appendix.conjecture4
#check FlatGraphs.Appendix.Witnesses.four
#print axioms FlatGraphs.Appendix.Witnesses.four
#check FlatGraphs.Appendix.energy_asymptotic
#print axioms FlatGraphs.Appendix.energy_asymptotic
#check FlatGraphs.Appendix.energy_sparse
#print axioms FlatGraphs.Appendix.energy_sparse
#check FlatGraphs.Appendix.complete_limits
#print axioms FlatGraphs.Appendix.complete_limits

-- A.1 and A.2. Regularization, block sizes, uniformity and mixtures.
#check FlatGraphs.Appendix.attained
#print axioms FlatGraphs.Appendix.attained
#check FlatGraphs.Appendix.max_upper
#print axioms FlatGraphs.Appendix.max_upper
#check FlatGraphs.Appendix.max_blocks
#print axioms FlatGraphs.Appendix.max_blocks
#check FlatGraphs.Appendix.complement_cost
#print axioms FlatGraphs.Appendix.complement_cost
#check FlatGraphs.Appendix.Budget.size_eq
#print axioms FlatGraphs.Appendix.Budget.size_eq
#check FlatGraphs.Appendix.Budget.energy_residual
#print axioms FlatGraphs.Appendix.Budget.energy_residual
#check FlatGraphs.Appendix.Budget.variance
#print axioms FlatGraphs.Appendix.Budget.variance
#check FlatGraphs.Appendix.Budget.densities
#print axioms FlatGraphs.Appendix.Budget.densities
#check FlatGraphs.Appendix.Budget.deviation
#print axioms FlatGraphs.Appendix.Budget.deviation
#check FlatGraphs.Appendix.Edit.regularize
#print axioms FlatGraphs.Appendix.Edit.regularize
#check FlatGraphs.Appendix.fixed_small
#print axioms FlatGraphs.Appendix.fixed_small
#check FlatGraphs.Appendix.fixed
#print axioms FlatGraphs.Appendix.fixed
#check FlatGraphs.Appendix.fixed_root
#print axioms FlatGraphs.Appendix.fixed_root
#check FlatGraphs.Appendix.fixed_relative
#print axioms FlatGraphs.Appendix.fixed_relative
#check FlatGraphs.Appendix.Parts.block_witness
#print axioms FlatGraphs.Appendix.Parts.block_witness
#check FlatGraphs.Appendix.Parts.uniform_parts
#print axioms FlatGraphs.Appendix.Parts.uniform_parts
#check FlatGraphs.Appendix.Parts.union_limit
#print axioms FlatGraphs.Appendix.Parts.union_limit
#check FlatGraphs.Appendix.Parts.witness
#print axioms FlatGraphs.Appendix.Parts.witness
#check FlatGraphs.Appendix.sparse_root
#print axioms FlatGraphs.Appendix.sparse_root
#check FlatGraphs.Appendix.sparse_relative
#print axioms FlatGraphs.Appendix.sparse_relative
#check FlatGraphs.Appendix.near_top
#print axioms FlatGraphs.Appendix.near_top
#check FlatGraphs.Appendix.both_degrees
#print axioms FlatGraphs.Appendix.both_degrees
#check FlatGraphs.Appendix.five_implies_three
#print axioms FlatGraphs.Appendix.five_implies_three

-- A.3. Defect, field lift, both signs of the residual and fixed-degree witnesses.
#check FlatGraphs.Appendix.Cube.signed_rows
#print axioms FlatGraphs.Appendix.Cube.signed_rows
#check FlatGraphs.Appendix.Cube.lift_singular
#print axioms FlatGraphs.Appendix.Cube.lift_singular
#check FlatGraphs.Appendix.Cube.blocks
#print axioms FlatGraphs.Appendix.Cube.blocks
#check FlatGraphs.Appendix.Cube.unsigned
#print axioms FlatGraphs.Appendix.Cube.unsigned
#check FlatGraphs.Appendix.Factors.retained_average
#print axioms FlatGraphs.Appendix.Factors.retained_average
#check FlatGraphs.Appendix.Factors.retained_estimate
#print axioms FlatGraphs.Appendix.Factors.retained_estimate
#check FlatGraphs.Appendix.Factors.convexity
#print axioms FlatGraphs.Appendix.Factors.convexity
#check FlatGraphs.Appendix.Raise.tensor_frame
#print axioms FlatGraphs.Appendix.Raise.tensor_frame
#check FlatGraphs.Appendix.Raise.polynomial
#print axioms FlatGraphs.Appendix.Raise.polynomial
#check FlatGraphs.Appendix.Raise.singular
#print axioms FlatGraphs.Appendix.Raise.singular
#check FlatGraphs.Appendix.Raise.mean_modulus
#print axioms FlatGraphs.Appendix.Raise.mean_modulus
#check FlatGraphs.Appendix.Raise.raised
#print axioms FlatGraphs.Appendix.Raise.raised
#check FlatGraphs.Appendix.Raise.short_increase
#print axioms FlatGraphs.Appendix.Raise.short_increase
#check FlatGraphs.Appendix.Raise.long_increase
#print axioms FlatGraphs.Appendix.Raise.long_increase
#check FlatGraphs.Appendix.Endpoint.small
#print axioms FlatGraphs.Appendix.Endpoint.small
#check FlatGraphs.Appendix.Endpoint.large
#print axioms FlatGraphs.Appendix.Endpoint.large
#check FlatGraphs.Appendix.Endpoint.four
#print axioms FlatGraphs.Appendix.Endpoint.four
#check FlatGraphs.Appendix.Endpoint.strict
#print axioms FlatGraphs.Appendix.Endpoint.strict
#check FlatGraphs.Appendix.Endpoint.actual
#print axioms FlatGraphs.Appendix.Endpoint.actual
#check FlatGraphs.Appendix.schedule_all
#print axioms FlatGraphs.Appendix.schedule_all
#check FlatGraphs.Appendix.to_brick
#print axioms FlatGraphs.Appendix.to_brick
#check FlatGraphs.Appendix.degree_shift
#print axioms FlatGraphs.Appendix.degree_shift
#check FlatGraphs.Appendix.shifted_graph
#print axioms FlatGraphs.Appendix.shifted_graph
#check FlatGraphs.Appendix.complement_exact
#print axioms FlatGraphs.Appendix.complement_exact
#check FlatGraphs.Appendix.Brick.fixed_bound
#print axioms FlatGraphs.Appendix.Brick.fixed_bound
#check FlatGraphs.Appendix.five_implies_four
#print axioms FlatGraphs.Appendix.five_implies_four
#check FlatGraphs.Appendix.Witnesses.four_of_five
#print axioms FlatGraphs.Appendix.Witnesses.four_of_five

-- Denominators, finite fourth moments and integer codegrees.
#check FlatGraphs.Appendix.Stated.singleton
#print axioms FlatGraphs.Appendix.Stated.singleton
#check FlatGraphs.Appendix.Stated.scale_eq
#print axioms FlatGraphs.Appendix.Stated.scale_eq
#check FlatGraphs.Appendix.Stated.complement
#print axioms FlatGraphs.Appendix.Stated.complement
#check FlatGraphs.Appendix.Stated.global_ratio
#print axioms FlatGraphs.Appendix.Stated.global_ratio
#check FlatGraphs.Appendix.Stated.low_natural_log
#print axioms FlatGraphs.Appendix.Stated.low_natural_log
#check FlatGraphs.Appendix.RMS.equality
#print axioms FlatGraphs.Appendix.RMS.equality
#check FlatGraphs.Appendix.RMS.transfer
#print axioms FlatGraphs.Appendix.RMS.transfer
#check FlatGraphs.Appendix.RMS.concentration
#print axioms FlatGraphs.Appendix.RMS.concentration
#check FlatGraphs.Appendix.RMS.above
#print axioms FlatGraphs.Appendix.RMS.above
#check FlatGraphs.Appendix.Four.sandwich
#print axioms FlatGraphs.Appendix.Four.sandwich
#check FlatGraphs.Appendix.Four.frobenius
#print axioms FlatGraphs.Appendix.Four.frobenius
#check FlatGraphs.Appendix.Four.normalized
#print axioms FlatGraphs.Appendix.Four.normalized
#check FlatGraphs.Appendix.Four.ordered
#print axioms FlatGraphs.Appendix.Four.ordered
#check FlatGraphs.Appendix.Four.relative_gap
#print axioms FlatGraphs.Appendix.Four.relative_gap
#check FlatGraphs.Appendix.Four.mean_asymptotic
#print axioms FlatGraphs.Appendix.Four.mean_asymptotic
#check FlatGraphs.Appendix.Four.variance_min
#print axioms FlatGraphs.Appendix.Four.variance_min
#check FlatGraphs.Appendix.Four.attainable
#print axioms FlatGraphs.Appendix.Four.attainable
#check FlatGraphs.Appendix.TwiceSquare.parameters
#print axioms FlatGraphs.Appendix.TwiceSquare.parameters
#check FlatGraphs.Appendix.TwiceSquare.possible
#print axioms FlatGraphs.Appendix.TwiceSquare.possible
#check FlatGraphs.Appendix.TwiceSquare.obstruction
#print axioms FlatGraphs.Appendix.TwiceSquare.obstruction

-- Mathon covers and the example with small blocks.
#check FlatGraphs.Appendix.Mathon.in_field
#print axioms FlatGraphs.Appendix.Mathon.in_field
#check FlatGraphs.Appendix.Mathon.orbit_invariant
#print axioms FlatGraphs.Appendix.Mathon.orbit_invariant
#check FlatGraphs.Appendix.Mathon.cover_square
#print axioms FlatGraphs.Appendix.Mathon.cover_square
#check FlatGraphs.Appendix.Mathon.constant_fibers
#print axioms FlatGraphs.Appendix.Mathon.constant_fibers
#check FlatGraphs.Appendix.Mathon.zero_fibers
#print axioms FlatGraphs.Appendix.Mathon.zero_fibers
#check FlatGraphs.Appendix.Mathon.exact_radius
#print axioms FlatGraphs.Appendix.Mathon.exact_radius
#check FlatGraphs.Appendix.Mathon.realize
#print axioms FlatGraphs.Appendix.Mathon.realize
#check FlatGraphs.Appendix.Mathon.integer_limit
#print axioms FlatGraphs.Appendix.Mathon.integer_limit
#check FlatGraphs.Appendix.Mathon.flat
#print axioms FlatGraphs.Appendix.Mathon.flat
#check FlatGraphs.Appendix.Blocks.square_order
#print axioms FlatGraphs.Appendix.Blocks.square_order
#check FlatGraphs.Appendix.Blocks.at_prescribed_order
#print axioms FlatGraphs.Appendix.Blocks.at_prescribed_order
#check FlatGraphs.Appendix.Blocks.copies_at_order
#print axioms FlatGraphs.Appendix.Blocks.copies_at_order
#check FlatGraphs.Appendix.Blocks.least_ratio
#print axioms FlatGraphs.Appendix.Blocks.least_ratio
#check FlatGraphs.Appendix.Blocks.precise_order
#print axioms FlatGraphs.Appendix.Blocks.precise_order

-- Plane graphs, cosets and worked examples.
#check FlatGraphs.Appendix.Net.net_radius
#print axioms FlatGraphs.Appendix.Net.net_radius
#check FlatGraphs.Appendix.Net.at_size
#print axioms FlatGraphs.Appendix.Net.at_size
#check FlatGraphs.Appendix.Net.plane_sequence
#print axioms FlatGraphs.Appendix.Net.plane_sequence
#check FlatGraphs.Appendix.Net.half
#print axioms FlatGraphs.Appendix.Net.half
#check FlatGraphs.Appendix.Net.strict
#print axioms FlatGraphs.Appendix.Net.strict
#check FlatGraphs.Appendix.Cosets.full
#print axioms FlatGraphs.Appendix.Cosets.full
#check FlatGraphs.Appendix.Cosets.canonical
#print axioms FlatGraphs.Appendix.Cosets.canonical
#check FlatGraphs.Appendix.Cosets.degree
#print axioms FlatGraphs.Appendix.Cosets.degree
#check FlatGraphs.Appendix.Cosets.example_five
#print axioms FlatGraphs.Appendix.Cosets.example_five
#check FlatGraphs.Appendix.Cosets.two_degrees
#print axioms FlatGraphs.Appendix.Cosets.two_degrees
#check FlatGraphs.Appendix.Examples.thirteen
#print axioms FlatGraphs.Appendix.Examples.thirteen
#check FlatGraphs.Appendix.Examples.desired
#print axioms FlatGraphs.Appendix.Examples.desired

-- Consequences of stated families and the comparison with random regular graphs.
#check FlatGraphs.Appendix.RMS.symplectic
#print axioms FlatGraphs.Appendix.RMS.symplectic
#check FlatGraphs.Appendix.RMS.ahrens_szekeres
#print axioms FlatGraphs.Appendix.RMS.ahrens_szekeres
#check FlatGraphs.Appendix.RMS.haemers_xiang
#print axioms FlatGraphs.Appendix.RMS.haemers_xiang
#check FlatGraphs.Appendix.RMS.paley_peisert
#print axioms FlatGraphs.Appendix.RMS.paley_peisert
#check FlatGraphs.Appendix.RandomReg.symmetric_probability
#print axioms FlatGraphs.Appendix.RandomReg.symmetric_probability
#check FlatGraphs.Appendix.RandomReg.shifted
#print axioms FlatGraphs.Appendix.RandomReg.shifted
#check FlatGraphs.Appendix.RandomReg.flip_error
#print axioms FlatGraphs.Appendix.RandomReg.flip_error
#check FlatGraphs.Appendix.RandomReg.compare
#print axioms FlatGraphs.Appendix.RandomReg.compare
#check FlatGraphs.Appendix.RandomReg.edge_bound
#print axioms FlatGraphs.Appendix.RandomReg.edge_bound
#check FlatGraphs.Appendix.RandomReg.overlap
#print axioms FlatGraphs.Appendix.RandomReg.overlap
#check FlatGraphs.Appendix.RandomReg.factor_two
#print axioms FlatGraphs.Appendix.RandomReg.factor_two

open Lean in
set_option maxHeartbeats 900000000 in
run_cmd do
  let env ← getEnv
  let main := `Papers.SpectrallyFlatRegularGraphs.Revised
  let supp := `Papers.SpectrallyFlatRegularGraphs.Appendix
  let mut newModules := 0
  let mut newNames : NameSet := {}
  let mut localNames : NameSet := {}
  let mut modules := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if main.isPrefixOf m || supp.isPrefixOf m then
      modules := modules + 1
      if supp.isPrefixOf m then newModules := newModules+1
      for c in md.constants do
        if supp.isPrefixOf m then newNames := newNames.insert c.name
        if c.isAxiom || c.isUnsafe then
          throwError "unexpected declaration {c.name}"
        localNames := localNames.insert c.name
    else if (`Papers).isPrefixOf m then
      throwError "unexpected paper module {m}"
  unless modules == 243 do throwError "unexpected library size {modules}"
  unless newModules == 96 do throwError "unexpected number of appendix modules {newModules}"
  logInfo m!"Scanned {modules} modules with {localNames.toList.length} constants including {newModules} appendix modules with {newNames.toList.length} constants."
  -- Only names in the library can lead back to a library definition.
  -- Follow both statements and values, including proofs.
  let mut users : NameMap (Array Name) := {}
  let mut axioms : NameSet := {}
  for n in localNames do
    let some ci := env.find? n | throwError "missing constant {n}"
    for a in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "unexpected axiom {a} used by {n}"
      axioms := axioms.insert a
    let mut deps := ci.getUsedConstantsAsSet
    for d in ci.type.getUsedConstants do deps := deps.insert d
    if let some v := ci.value? true then
      for d in v.getUsedConstants do deps := deps.insert d
    for d in deps do
      if localNames.contains d then
        users := users.insert d ((users.find? d).getD #[] |>.push n)

  let reachable (root : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut stack := #[root]
    seen := seen.insert root
    while !stack.isEmpty do
      let d := stack.back!
      stack := stack.pop
      for c in (users.find? d).getD #[] do
        unless seen.contains c do
          seen := seen.insert c
          stack := stack.push c
    return seen

  -- An explicit theorem hypothesis cannot be detected by printing axioms.
  let prime := ``FlatGraphs.OrbitPlane.ThornerZaman
  let nonempty := ``FlatGraphs.Strips.engine_exists
  let analytic := reachable prime
  let byExistence := reachable nonempty
  let independent := #[``FlatGraphs.Revised.same_output,
    ``FlatGraphs.Revised.empty_graph,
    ``FlatGraphs.Revised.full_graph,
    ``FlatGraphs.Revised.local_graph,
    ``FlatGraphs.Revised.stable_high,
    ``FlatGraphs.Revised.high_queries,
    ``FlatGraphs.Revised.dense_queries,
    ``FlatGraphs.Revised.theorem1_dense,
    ``FlatGraphs.Revised.labelled_four,
    ``FlatGraphs.Revised.necessity,
    ``FlatGraphs.Revised.cluster_test,
    ``FlatGraphs.Revised.corollary3,
    ``FlatGraphs.Revised.energy_under_budget,
    ``FlatGraphs.Revised.repair_max,
    ``FlatGraphs.radius_le_iff,
    ``FlatGraphs.square_sum,
    ``FlatGraphs.radius_bound,
    ``FlatGraphs.Window.labelled,
    ``FlatGraphs.Triangle.Valid.regularize,
    ``FlatGraphs.OrbitPlane.Cayley.Stage.firstOrbit,
    ``FlatGraphs.OrbitPlane.Cayley.Scheme.full_board_norm,
    ``FlatGraphs.OrbitPlane.Cayley.Scheme.six,
    ``FlatGraphs.OrbitPlane.Cayley.Scheme.rate9,
    ``FlatGraphs.OrbitPlane.Cayley.Scheme.absolute_rates,
    ``FlatGraphs.OrbitPlane.Cayley.Scheme.read_eq,
    ``FlatGraphs.Strips.Sheet.lists,
    ``FlatGraphs.Strips.Board.solve_eq,
    ``FlatGraphs.Strips.Trial.receipt,
    ``FlatGraphs.Strips.Trial.lists_price,
    ``FlatGraphs.Strips.Trial.whole_price,
    ``FlatGraphs.Strips.Trial.extra_price,
    ``FlatGraphs.Strips.Weyl.Frame.square,
    ``FlatGraphs.Strips.Chain.Carry.signed_total,
    ``FlatGraphs.Strips.Strip.Rate.adjust_real,
    ``FlatGraphs.Strips.Trial.improved]
  let conditional := #[``FlatGraphs.OrbitPlane.ThornerZaman.supply,
    ``FlatGraphs.OrbitPlane.Cayley.Input.first_found,
    ``FlatGraphs.OrbitPlane.Cayley.Plan.selected,
    ``FlatGraphs.OrbitPlane.Cayley.uniform_small,
    ``FlatGraphs.Revised.stable_low,
    ``FlatGraphs.Revised.cold_queries,
    ``FlatGraphs.Revised.theorem1_global,
    ``FlatGraphs.Revised.theorem1_low,
    ``FlatGraphs.Revised.theorem1,
    ``FlatGraphs.Revised.mixed,
    ``FlatGraphs.Revised.theorem2,
    ``FlatGraphs.Appendix.RMS.above,
    ``FlatGraphs.Appendix.TwiceSquare.possible,
    ``FlatGraphs.Appendix.Blocks.precise_order,
    ``FlatGraphs.Appendix.Blocks.least_ratio,
    ``FlatGraphs.Appendix.Stated.low_natural_log,
    ``FlatGraphs.Appendix.Stated.global_ratio]
  let algorithm := #[``FlatGraphs.Revised.output,
    ``FlatGraphs.Revised.reader,
    ``FlatGraphs.Revised.regular,
    ``FlatGraphs.Revised.read_output,
    ``FlatGraphs.Revised.same_output,
    ``FlatGraphs.Revised.local_graph]
  for n in #[prime, nonempty] ++ independent ++ conditional ++ algorithm do
    unless localNames.contains n do throwError "entry missing from the library {n}"
  for n in independent do
    if analytic.contains n then throwError "{n} reaches {prime}"
  for n in conditional do
    unless analytic.contains n do throwError "expected a path from {n} to {prime}"
  for n in algorithm do
    if byExistence.contains n then throwError "{n} uses {nonempty}"

  -- The cited distribution results should occur only in the comparison.
  let hreg := reachable ``FlatGraphs.Appendix.RandomReg.Sarid
  let hedge := reachable ``FlatGraphs.Appendix.RandomReg.He
  let random := ``FlatGraphs.Appendix.RandomReg.factor_two
  unless hreg.contains random && hedge.contains random do throwError "missing comparison input"

  -- Test the implication from Conjecture 5 separately from its application.
  let extraneous := #[``FlatGraphs.Revised.energy_under_budget, ``FlatGraphs.Revised.corollary3,
    ``FlatGraphs.Appendix.conjecture5, ``FlatGraphs.Appendix.conjecture4, ``FlatGraphs.Appendix.conjecture3,
    prime,nonempty,``FlatGraphs.Appendix.RandomReg.Sarid,``FlatGraphs.Appendix.RandomReg.He]
  for x in extraneous do
    let uses := reachable x
    for y in #[``FlatGraphs.Appendix.fixed_small,
    ``FlatGraphs.Appendix.fixed,
    ``FlatGraphs.Appendix.sparse_root,
    ``FlatGraphs.Appendix.five_implies_three,
    ``FlatGraphs.Appendix.five_implies_four,
    ``FlatGraphs.Appendix.Witnesses.four_of_five,
    ``FlatGraphs.Appendix.both_degrees,
    ``FlatGraphs.Appendix.shifted_graph] do
      if uses.contains y then throwError "{y} uses {x}"
  for y in #[``FlatGraphs.Appendix.Witnesses.four,
    ``FlatGraphs.Appendix.Witnesses.three,
    ``FlatGraphs.Appendix.Witnesses.fourteen,
    ``FlatGraphs.Appendix.energy_sparse,
    ``FlatGraphs.Appendix.energy_asymptotic,
    ``FlatGraphs.Appendix.conjecture4,
    ``FlatGraphs.Appendix.conjecture5,
    ``FlatGraphs.Appendix.conjecture3,
    ``FlatGraphs.Appendix.question14] do
    if hreg.contains y || hedge.contains y then throwError "{y} uses background comparison"

  -- These are the only appendix statements allowed to reach the prime estimate.
  let primeUsers := #[``FlatGraphs.Appendix.RMS.above,
    ``FlatGraphs.Appendix.TwiceSquare.possible,
    ``FlatGraphs.Appendix.Blocks.precise_order,
    ``FlatGraphs.Appendix.Blocks.least_ratio,
    ``FlatGraphs.Appendix.Stated.low_natural_log,
    ``FlatGraphs.Appendix.Stated.global_ratio]
  let randomUsers := #[``FlatGraphs.Appendix.RandomReg.Sarid, ``FlatGraphs.Appendix.RandomReg.He,
    ``FlatGraphs.Appendix.RandomReg.smaller_limit, random]
  for y in localNames do
    if newNames.contains y && (analytic.contains y != primeUsers.contains y) then
      throwError "unexpected prime dependency status for {y}"
    if (hreg.contains y || hedge.contains y) != randomUsers.contains y then
      throwError "unexpected distribution dependency status for {y}"

  -- Positive checks distinguish proving an implication from knowing its conclusion.
  let requirePath (premise target : Name) : Lean.Elab.Command.CommandElabM Unit := do
    unless (reachable premise).contains target do
      throwError "expected {target} to use {premise}"
  for n in #[``FlatGraphs.Appendix.Budget.Conjecture5,
      ``FlatGraphs.Appendix.Budget.deviation, ``FlatGraphs.Appendix.Edit.regularize,
      ``FlatGraphs.Appendix.Parts.uniform_parts, ``FlatGraphs.Appendix.sparse_root] do
    requirePath n ``FlatGraphs.Appendix.five_implies_three
    requirePath n ``FlatGraphs.Appendix.five_implies_four
  for n in #[``FlatGraphs.Appendix.both_degrees, ``FlatGraphs.Appendix.near_top,
      ``FlatGraphs.Appendix.Cube.signed_square, ``FlatGraphs.Appendix.Cube.short_field,
      ``FlatGraphs.Appendix.Cube.lift_spectrum, ``FlatGraphs.Appendix.Cube.lift_plateau,
      ``FlatGraphs.Appendix.Factors.retained_average, ``FlatGraphs.Appendix.Raise.long_increase,
      ``FlatGraphs.Appendix.Endpoint.actual, ``FlatGraphs.Appendix.degree_shift,
      ``FlatGraphs.Appendix.shifted_graph, ``FlatGraphs.Appendix.Brick.fixed_loss] do
    requirePath n ``FlatGraphs.Appendix.five_implies_four
  requirePath ``FlatGraphs.Revised.energy_under_budget ``FlatGraphs.Appendix.conjecture5
  requirePath ``FlatGraphs.Appendix.five_implies_three ``FlatGraphs.Appendix.conjecture3
  requirePath ``FlatGraphs.Appendix.five_implies_four ``FlatGraphs.Appendix.conjecture4
  requirePath ``FlatGraphs.Appendix.question14 ``FlatGraphs.Appendix.Witnesses.fourteen
  requirePath ``FlatGraphs.Appendix.Mathon.cover_square ``FlatGraphs.Appendix.Mathon.integer_limit
  requirePath ``FlatGraphs.Appendix.Mathon.exact_radius ``FlatGraphs.Appendix.Mathon.integer_limit

  logInfo "Verified independent proofs of both implications and the applications to energy."
  logInfo m!"Appendix results reaching the prime estimate {primeUsers}"
  logInfo m!"Declarations reaching the distribution estimates {randomUsers}"
  logInfo m!"Checked {modules} modules, {localNames.toList.length} constants. Axioms {axioms.toList}"
  logInfo m!"Independent of {prime} {independent}"
  logInfo m!"Using {prime} {conditional}"
  logInfo m!"Independent of {nonempty} {algorithm}"
