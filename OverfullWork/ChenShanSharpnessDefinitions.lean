module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

@[expose] public section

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

end OverfullWork.ChenShan.PetersenSharpness
