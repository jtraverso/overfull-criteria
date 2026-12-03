module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import OverfullWork.ChenShanSharpnessDefinitions

@[expose] public section

/-! The asymptotic Overfull Theorem and its sharpness in Chen–Shan, arXiv:2611.32763v1. -/

open Finset
open scoped Classical
universe u

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def EdgeColorable (n : ℕ) : Prop := G.lineGraph.Colorable n

def HasOverfullSubgraph : Prop :=
  ∃ s : Finset V, G.maxDegree * (s.card / 2) <
    (G.edgeFinset.filter (fun e => e.toFinset ⊆ s)).card

end SimpleGraph

namespace OverfullWork.ChenShan

/-- **Theorem 1.1.** For each fixed δ > 0, every sufficiently large simple graph
on n vertices with maximum degree Δ at least (1/4 + δ)n has a proper edge coloring
with Δ colors if and only if it has no overfull subgraph. An overfull witness is
a vertex set S that spans more than Δ times floor(|S|/2) edges, where Δ is the
maximum degree of the whole graph. The order threshold may depend on δ. -/
theorem chen_shan_eventually_quarter_overfull (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
      (1/4+δ)*(Fintype.card V : ℝ) ≤ G.maxDegree →
      (G.EdgeColorable G.maxDegree ↔ ¬G.HasOverfullSubgraph) := by
  sorry

end OverfullWork.ChenShan

namespace OverfullWork.ChenShan.PetersenSharpness

open SimpleGraph

/-- **Proposition 6.1.** For each odd integer k ≥ 3, the explicit graph
constructed from four k-vertex cliques and five additional vertices is
connected, has 4k + 5 vertices and 2k(k + 1) edges, and has maximum degree k.
It has no overfull subgraph, but its chromatic index is exactly k + 1. -/
theorem proposition61_sharpness (k : ℕ) (hk : 3 ≤ k) (hOdd : Odd k) :
    Fintype.card (SharpnessVertex k) = 4*k+5 ∧
    (sharpnessGraph k).Connected ∧ (sharpnessGraph k).maxDegree = k ∧
    (sharpnessGraph k).edgeFinset.card = 2*k*(k+1) ∧
    ¬ (sharpnessGraph k).HasOverfullSubgraph ∧
    ¬ (sharpnessGraph k).EdgeColorable k ∧ (sharpnessGraph k).EdgeColorable (k+1) := by
  sorry

/-- **Corollary 6.2.** For each real c < 1/4 and each order threshold N,
there is a connected simple graph on at least N vertices with maximum degree
Δ at least c times its order, no overfull subgraph, and chromatic index Δ + 1.
Thus no fixed coefficient below 1/4 suffices in the asymptotic theorem. -/
theorem corollary62_sharpness (c : ℝ) (hc : c < 1/4) (N : ℕ) :
    ∃ (k : ℕ) (G : SimpleGraph (SharpnessVertex k)) (_ : DecidableRel G.Adj),
      N ≤ Fintype.card (SharpnessVertex k) ∧ c*(Fintype.card (SharpnessVertex k):ℝ) ≤ k ∧
      G.Connected ∧ G.maxDegree = k ∧ ¬G.HasOverfullSubgraph ∧
      ¬G.EdgeColorable k ∧ G.EdgeColorable (k+1) := by
  sorry

end OverfullWork.ChenShan.PetersenSharpness
