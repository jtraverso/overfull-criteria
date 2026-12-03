module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

@[expose] public section

/-! The asymptotic Overfull Theorem and its sharpness in Chen–Shan, arXiv:2611.32763v1. -/

open Finset
section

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

end

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph

/-- The indices in each of the two pentagons, and the ends of the five spokes. -/
abbrev Pent := Fin 5

/-- Clique vertices are indexed by the clique and their place in it.
The five right-hand vertices form the central pentagon. -/
abbrev SharpnessVertex (k : ℕ) := (Fin 4 × Fin k) ⊕ Pent

/-- The sparse link from the second vertex of a clique to the first
vertex of the next clique. -/
def forwardLink {k : ℕ} (x y : Fin 4 × Fin k) : Prop :=
  x.1.val+1 = y.1.val ∧ x.2.val = 1 ∧ y.2.val = 0

/-- The center adjacent to general vertices of a clique. Center zero
has no clique attached to it. -/
def cliqueCenter (i : Fin 4) : Pent := ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩

/-- Adjacency in the simple graph of Proposition 6.1. -/
def sharpnessAdj {k : ℕ} : SharpnessVertex k → SharpnessVertex k → Prop
  | .inl x, .inl y =>
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ forwardLink x y ∨ forwardLink y x
  | .inl x, .inr w => cliqueCenter x.1 = w ∧ 2 ≤ x.2.val
  | .inr w, .inl x => cliqueCenter x.1 = w ∧ 2 ≤ x.2.val
  | .inr w, .inr w' => w' = w+2 ∨ w = w'+2

instance sharpnessAdjDecidable {k : ℕ} : DecidableRel (@sharpnessAdj k) := by
  rintro (x | x) (y | y) <;> unfold sharpnessAdj forwardLink <;> infer_instance

theorem sharpnessAdj_symmetric (k : ℕ) : Symmetric (@sharpnessAdj k) := by
  rintro (x | x) (y | y) h
  · rcases h with h | h | h
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · exact h
  · exact h
  · exact h.symm

theorem pent_ne_add_two : ∀ w : Pent, w ≠ w+2 := by decide

theorem sharpnessAdj_irreflexive (k : ℕ) : ∀ x : SharpnessVertex k, ¬ sharpnessAdj x x := by
  rintro (x | x) h
  · rcases h with h | h | h
    · exact h.2 rfl
    · exact (Nat.succ_ne_self _ h.1).elim
    · exact (Nat.succ_ne_self _ h.1).elim
  · exact h.elim (pent_ne_add_two x) (pent_ne_add_two x)

def sharpnessGraph (k : ℕ) : SimpleGraph (SharpnessVertex k) where
  Adj := sharpnessAdj
  symm := ⟨sharpnessAdj_symmetric k⟩
  loopless := ⟨sharpnessAdj_irreflexive k⟩

instance sharpnessGraphDecidable {k : ℕ} : DecidableRel (sharpnessGraph k).Adj :=
  sharpnessAdjDecidable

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
