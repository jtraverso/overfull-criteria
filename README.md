# Robust expanders in Lean

This package groups seven results used in a larger formalization of the overfull criterion.

| Result | Entry point |
|---|---|
| Robust fixed-size vertex sampling, with parameter ν⁶/2⁶⁰ and failure probability at most 1/n² | `robust_vertex_sampling_explicit` |
| Hamiltonicity of sufficiently large robust outexpanders with linear minimum semidegree | `exists_hamilton_threshold` |
| Vertex-disjoint spanning linkage for prescribed endpoint pairs | `cms_lemma_3_15` |
| Edge-disjoint spanning realizations of layouts in a simple almost regular host, with a robust remainder | `cms_lemma_3_14` |
| Approximate Hamilton packing in a regular robust digraph | `osthus_staden_theorem_1_1_existence` |
| Exact Hamilton decomposition of a regular robust digraph | `kuhn_osthus_directed_decomposition` |
| Exact Hamilton decomposition of an even-regular robust graph | `cms_theorem_5_5` |

The decomposition entries prove existence. The polynomial-time assertions
in the cited papers are outside the scope of the comparator.

`Challenge.lean` states the results using Mathlib and local definitions of
the objects under comparison. `Solution.lean` imports the seven proved
endpoints. Sources and parameter conventions are recorded in
`formalization.yaml`. The Palomar configuration for this package is
`comparator.robust-expanders.json`.

Build the solution with `lake build Solution`. Run
`lake env lean Audit.lean` to inspect the solution axioms.

## Version 2

Version 2 keeps every statement and proof of version 1 and adds new modules with
strengthened ("keep") forms of internal lemmas of the Kühn–Osthus robust decomposition,
for reuse by other packages through a Lake `require`:

| Module | New statements |
|---|---|
| `OverfullWork.KuhnOsthusLemma97Keep` | `kuhn_osthus_lemma_9_7_of_prepared_rounds_keep`, `kuhn_osthus_lemma_11_2_from_prepared_chord_rounds_keep`: the `i`-th Hamilton cycle contains every arc of the `i`-th prepared path system |
| `OverfullWork.KuhnOsthusChordPreparationKeep` | `assemble_original_chord_round_keep`, `exists_prepared_chord_systems_keep`, `prepare_original_chord_round_keep`, `prepare_chord_systems_from_interval_cells_keep`, `prepare_chord_systems_from_wound_factors_keep`: each prepared system contains its original exceptional path system |
| `OverfullWork.KuhnOsthusJointAbsorptionKeep` | `kuhn_osthus_joint_absorption_reserve_keep`: prepared systems as input, with containment conclusions |
| `OverfullWork.KuhnOsthusParityPacketKeep` | `parityPieceOrder` and four `…_keep` parity-packet lemmas with block identities |
| `OverfullWork.KuhnOsthusParityReserveKeep`, `OverfullWork.KuhnOsthusParityCommonKeep` | parity reserves whose absorption blocks are whole interval pieces |
| `OverfullWork.KuhnOsthusPhysicalReservesKeep` | `kuhn_osthus_lemma_11_2_from_physical_reserves_keep`: injective piece assignment and parity blocks |
| `OverfullWork.KuhnOsthusPrescribedEndpointInterval` | `…_of_endpoints` forms of the two original-interval lemmas, with prescribed exceptional endpoints |

These lemmas are not compared statements; `Audit.lean` prints their axioms.
