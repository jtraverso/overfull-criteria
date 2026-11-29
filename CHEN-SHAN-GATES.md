# Chen–Shan formalization gates

This ledger tracks the remaining proof milestones for [*An Asymptotically Sharp Form of the Overfull Conjecture*](https://arxiv.org/abs/2611.32763). The main target is Theorem 1.1, the overfull criterion for sufficiently large graphs with maximum degree at least `(1/4 + ε)n`, for every fixed positive `ε`. Section 6 is tracked separately because its sharpness construction is independent of the proof of Theorem 1.1.

The seven entries are proof milestones. A Lean theorem that assumes an intermediate certificate counts as a verified component. A gate closes when the corresponding construction supplies its required certificates under the paper's hypotheses.

| Gate | Paper | Verified components and remaining work |
| --- | --- | --- |
| CS1 | [§5.1.3, transfer and normalization](https://arxiv.org/pdf/2611.32763#page=50) | The reduced-graph equalization now identifies every new cell member with an actual incoming transfer. Insertions and transfers supply the rounded destination tests via [the arrival lemma](OverfullWork/ChenShanFinalDestinationTests.lean). Two-sided coarse degree tests also descend to the initial product cells. It remains to instantiate the insertion, transfer, and coarse cleaning tests, along with their size and loss budgets, on the concrete partitions. |
| CS2 | [§5.1.3, spanning bi-setup and boundary](https://arxiv.org/pdf/2611.32763#page=51) | The [reserve geometry](OverfullWork/ChenShanOrientedRefinementGeometry.lean) supplies BST2, BST3, BST5, BST7 and BST8 under explicit input bounds. Assemble it with the spanning labelled partition, Hamilton cycle and walk, the visit indexing for BST1, BST4 and BST6, and the boundary estimates. |
| CS3 | [§§5.1.1, 5.1.2 and 5.1.4, exceptional matchings](https://arxiv.org/pdf/2611.32763#page=52) | [Palette matching assembly](OverfullWork/ChenShanPaletteAssembly514.lean) is available from completed selection or sampled bounds. Connect the reserve setup and boundary exclusions to those inputs across both palette families. |
| CS4 | [§5.1.5, bipartite factorization](https://arxiv.org/pdf/2611.32763#page=53) | [Special factor assembly](OverfullWork/ChenShanSpecialFactorAssembly.lean) and the absorber components cover intermediate certificates. Apply them to CS2 and CS3 and close Proposition 5.2 and Theorem 5.1. |
| CS5 | [§§5.2–5.5, ordinary cores](https://arxiv.org/pdf/2611.32763#page=58) | The repo has conditional completion and reserve lemmas. Connect bounded-exceptional-set factorization, the reduction of the exceptional set, the multi-core cases, and the auxiliary extension through Theorem 5.31 to Theorem 2.2. |
| CS6 | [§4, mixed cores](https://arxiv.org/pdf/2611.32763#page=28) and [§2, main theorem](https://arxiv.org/pdf/2611.32763#page=5) | Close the remaining mixed-core steps and Theorem 2.1 using Theorem 2.2. Combine the two coloring theorems with the critical-graph reduction and robust partition cases. Audit the quantified order threshold, then derive Theorem 1.1 and its stated corollaries. |
| CS7 | [§6, sharpness](https://arxiv.org/pdf/2611.32763#page=76) | Formalize and audit the explicit connected Class 2 examples in Proposition 6.1 and Corollary 6.2. This gate can proceed independently of CS1–CS6. |

Registration and submission checks are outside this count.
