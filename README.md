# Spectral Flatness in Regular Graphs

This Lean certificate covers the six sections and Appendix A of the 42-page text of 29 December 2026 (08:55 UTC). Package version **0.2.0** includes the energy results at prescribed order and degree, the derivations from Conjecture 5 and the examples discussed in the accompanying guides. The graph construction and its query interface retain their earlier declaration names.

* The [proof guide](ProofGuide.md) maps the 18 numbered statements to Lean and describes the proof variations in §5 and the cost accounting in §6.
* The [energy and examples guide](AppendixGuide.md) gives the quantifiers in (A.1)–(A.4), the roles of the different graph witnesses and the inputs to the comparison results.

For order $n$ and degree $d$ the admissibility conditions are $0\le d<n$ and $nd$ even. The graph is simple and labelled by $0,\ldots,n-1$. With $J$ the all-ones matrix, set

$$
\lambda_*=\lVert A-(d/n)J\rVert_{2\to2},\qquad
s=\sqrt{d(1-d/n)},\qquad \kappa=1/8192 .
$$

Exactly one copy of the constant eigenvalue is removed. Other copies of $d$ and the eigenvalue $-d$ count. The exact root mean square of the $n-1$ nonconstant eigenvalues is $s\sqrt{n/(n-1)}$ for $n\ge2$. The relative error estimates below use $s$.

## Build and check

Install Git and [elan](https://github.com/leanprover/elan). Start at the directory containing [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Use **Lean 4.30.0** and **Mathlib v4.30.0** as pinned. The first build needs network access to the public dependencies. Keep the supplied lock file.

```sh
lake exe cache get
lake build
lake env lean Check.lean
lake env leanchecker --fresh -v Papers.SpectrallyFlatRegularGraphs.Appendix
```

The first command fetches the matching public Mathlib cache. The default build compiles the proof library from source. [Check.lean](Check.lean) prints the principal types, representative steps for Lemmas 4–10, Proposition 11 and Lemmas 12–18, the energy and example statements, and the main axiom lists. It checks the axioms of every library constant and tests dependency paths through types and proof terms. The last command rechecks the entry and its imports in a fresh kernel environment. It can take substantially longer than checking the statements alone.

For a memory-constrained build, set the environment variable `LEAN_NUM_THREADS` to `2` before running the commands. On Windows, a short extraction path helps. [Clean build notes](ProofGuide.md#clean-build-notes) give an optional way to fetch the locked dependencies with shallow Git clones.

## Start here

```lean
import Papers.SpectrallyFlatRegularGraphs.Appendix
open FlatGraphs.Revised FlatGraphs.Appendix

#check local_graph
#check theorem1_dense
#check theorem1
#check necessity
#check theorem2
#check corollary3
#check energy_under_budget
#check energy_asymptotic
#check five_implies_four
#check Witnesses.four
#check Witnesses.fourteen
```

The [combined entry](Papers/SpectrallyFlatRegularGraphs/Appendix.lean) imports the [construction and its consequences](Papers/SpectrallyFlatRegularGraphs/Revised.lean). For the construction alone, use `import Papers.SpectrallyFlatRegularGraphs.Revised`. In the table, the last column records dependence on the [short-interval prime estimate](ProofGuide.md#the-prime-input).

| Manuscript | Main declarations in `FlatGraphs.Revised` | Prime estimate |
| --- | --- | --- |
| Theorem 1, graph and exact query answers | [`local_graph`](Papers/SpectrallyFlatRegularGraphs/Revised/LocalGraph.lean#L92), [`same_output`](Papers/SpectrallyFlatRegularGraphs/Revised/LocalGraph.lean#L162) | No |
| Theorem 1(i), relative upper error $O_\delta(n^{-\kappa})$ on every compact density interval | [`theorem1_dense`](Papers/SpectrallyFlatRegularGraphs/Revised/Construction.lean#L331), [`dense_queries`](Papers/SpectrallyFlatRegularGraphs/Revised/Construction.lean#L413) | No |
| Theorem 1(ii), the global and lower-range rates | [`theorem1_global`](Papers/SpectrallyFlatRegularGraphs/Revised/Construction.lean#L338), [`theorem1_low`](Papers/SpectrallyFlatRegularGraphs/Revised/Construction.lean#L351) | Yes |
| Theorem 1(iii), polynomial bounds on the charged operations | [`cold_queries`](Papers/SpectrallyFlatRegularGraphs/Revised/QueryCharges.lean#L125), [`theorem1`](Papers/SpectrallyFlatRegularGraphs/Revised/Construction.lean#L371) for all inputs, [`high_queries`](Papers/SpectrallyFlatRegularGraphs/Revised/Construction.lean#L395) for the binary branch | Only for the uniform bound |
| Theorem 2, (a) ⇒ (b) ⇒ (c) ⇔ (d) | [`necessity`](Papers/SpectrallyFlatRegularGraphs/Revised/IntegerCriterion.lean#L102), [`labelled_four`](Papers/SpectrallyFlatRegularGraphs/Revised/IntegerCriterion.lean#L97) | No |
| Theorem 2, sufficiency and both limits on the specified graph | [`mixed`](Papers/SpectrallyFlatRegularGraphs/Revised/IntegerCriterion.lean#L58), [`theorem2`](Papers/SpectrallyFlatRegularGraphs/Revised/IntegerCriterion.lean#L108) | Yes |
| Corollary 3, real moments, growing cycle lengths and the two energy maxima | [`Quantitative`](Papers/SpectrallyFlatRegularGraphs/Revised/Consequences.lean#L71), [`corollary3`](Papers/SpectrallyFlatRegularGraphs/Revised/Consequences.lean#L91) | No |
| §1.3, application to Nikiforov’s Conjecture 5 | [`energy_under_budget`](Papers/SpectrallyFlatRegularGraphs/Revised/EnergyBudget.lean#L48) | No |

### Energy at prescribed order and degree

The following results are in `FlatGraphs.Appendix`. Write $M(n,d)$ for the maximum energy of an $n$-vertex simple $d$-regular graph. The energy conclusions use no additional mathematical hypotheses. The bound in (A.2) applies even when $n-d$ stays bounded. For example, at $d=n-1$ the ratio in (A.1) tends to two. The graphs used for the lower bounds may differ from the graph queried in Theorem 1.

| Result | Where to start |
| --- | --- |
| §1.3, Nikiforov’s Conjecture 5 and Question 14 | [`conjecture5`](Papers/SpectrallyFlatRegularGraphs/Appendix/Energy.lean#L14), [`question14`](Papers/SpectrallyFlatRegularGraphs/Appendix/Question.lean#L43), [`Witnesses.fourteen`](Papers/SpectrallyFlatRegularGraphs/Appendix/Witnesses.lean#L56) |
| (A.1), $M(n,d)\sim\sqrt{nd(n-d)}$ if $\min(d,n-d)\to\infty$ | [`energy_asymptotic`](Papers/SpectrallyFlatRegularGraphs/Appendix/Energy.lean#L28), [`complete_limits`](Papers/SpectrallyFlatRegularGraphs/Appendix/Complete.lean#L31) |
| Conjecture 3, one pair of thresholds for each $\varepsilon>0$ | [`conjecture3`](Papers/SpectrallyFlatRegularGraphs/Appendix/Energy.lean#L22), [`Witnesses.three`](Papers/SpectrallyFlatRegularGraphs/Appendix/Witnesses.lean#L12) |
| (A.2), Conjecture 4, a uniform lower bound for $\sqrt n<d<n$ | [`conjecture4`](Papers/SpectrallyFlatRegularGraphs/Appendix/Energy.lean#L25), [`Witnesses.four`](Papers/SpectrallyFlatRegularGraphs/Appendix/Witnesses.lean#L33) |
| Direct implications with the general edge budget as antecedent | [`five_implies_three`](Papers/SpectrallyFlatRegularGraphs/Appendix/SparseEnergy.lean#L53), [`five_implies_four`](Papers/SpectrallyFlatRegularGraphs/Appendix/Implication.lean#L68) |
| (A.3)–(A.4), the shifted energy construction | [`shifted_graph`](Papers/SpectrallyFlatRegularGraphs/Appendix/ShiftedGraph.lean#L70), [`degree_shift`](Papers/SpectrallyFlatRegularGraphs/Appendix/ShiftedGraph.lean#L62) |

## Scope and trust

* **Axioms.** The allowed list consists of `propext`, `Classical.choice` and `Quot.sound`. [Check.lean](Check.lean) rejects a library axiom, an unsafe declaration or an axiom dependency outside this list.
* **Primes.** [`OrbitPlane.ThornerZaman`](Papers/SpectrallyFlatRegularGraphs/Revised/Arithmetic/Primes.lean#L25) is an explicit proposition passed to the lemmas that use it. Its proof is external. Lean derives the prime supply, search success and applications. An axiom list on its own cannot show whether a theorem takes an explicit hypothesis.
* **Computations.** Fix the irreducible-polynomial routines of §2.3 once. The proofs work for every choice of the specified kind. Lean checks the selection rules, the graph and its answers, the key search and access counts, and important operand sizes. The [cost discussion](ProofGuide.md#what-the-operation-counts-mean) separates these results from the written bit-time argument in §6. The certificate uses mathematical representations of fields and matrices. It does not include an executable graph generator.
* **Examples.** The [Mathon construction](AppendixGuide.md#mathon-covers) includes its own field, graph and spectrum proofs. The other [comparisons](AppendixGuide.md#families-and-random-graphs) use the quoted parameters or spectral estimates where indicated. In particular, the random graph comparison takes explicit hypotheses from Sarid and He. They occur only in that comparison.
* **Implications.** The check file traces the proofs of the two implications from the general edge budget. It checks that they pass through degree correction and block estimates, and that the proof for Conjecture 4 also uses the fixed-defect construction. It excludes a dependency of these implications on the proof of Conjecture 5 or on Corollary 3.

## Attribution and dependencies

The paper credits Chuandong Xu with initiating and coordinating the research. Its contribution statement attributes the mathematical discoveries, proofs, manuscript and Lean formalization to GPT 6.3 Astra. Chuandong Xu does not claim personal credit for the discoveries or proofs.

The package contains the certificate sources and dependency pins. Lean, Mathlib and their upstream packages are obtained separately and retain [their own licenses](ProofGuide.md#upstream-software). The Lean certificate sources are licensed under the [Apache License 2.0](LICENSE) (`Apache-2.0`).
