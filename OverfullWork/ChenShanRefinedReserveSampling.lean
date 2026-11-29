module

public import OverfullWork.ChenShanProductRefinementUniformity
public import OverfullWork.ChenShanSpecialReserveGeometry
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

namespace ProductRefinement

variable {V J K : Type*} [Fintype J] [Fintype K] {P : Finset V} {m : ℕ}

/-- The coarse cluster and the two sets of projected cells required
in the bi-setup. -/
noncomputable def scaleCell (R : ProductRefinement (J := J) (K := K) P m) :
    Option (J ⊕ K) → Finset V
  | none => P
  | some (.inl j) => R.row j
  | some (.inr k) => R.column k

theorem size_le_scaleCell [Nonempty J] [Nonempty K]
    (R : ProductRefinement (J := J) (K := K) P m) (s : Option (J ⊕ K)) :
    m ≤ (R.scaleCell s).card := by
  have hJ := Fintype.card_pos (α := J)
  have hK := Fintype.card_pos (α := K)
  cases s with
  | none =>
    rw [scaleCell,R.parent_card]
    simpa using Nat.mul_le_mul_right m
      (Nat.succ_le_of_lt (Nat.mul_pos hJ hK))
  | some s =>
    cases s with
    | inl j =>
      rw [scaleCell,R.row_card]
      simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hK)
    | inr k =>
      rw [scaleCell,R.column_card]
      simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hJ)

theorem row_card_relation (R : ProductRefinement (J := J) (K := K) P m) (j : J) :
    P.card = Fintype.card J*(R.row j).card := by
  rw [R.parent_card,R.row_card,Nat.mul_assoc]

theorem column_card_relation (R : ProductRefinement (J := J) (K := K) P m) (k : K) :
    P.card = Fintype.card K*(R.column k).card := by
  rw [R.parent_card,R.column_card,Nat.mul_comm (Fintype.card J),Nat.mul_assoc]

end ProductRefinement

/-- A single labeling preserves the two uniform projections of every
product refinement, as well as the regular pairs and superregular
pairs between the coarse clusters and projected cells. -/
theorem exists_refined_special_reserves {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty J] [Nonempty K]
    (τ ε₀ ε δ d₀ : ℝ) (hτ : 0 < τ) (hε₀ : 0 ≤ ε₀) (hε : 0 < ε)
    (hεOrder : ε₀ ≤ ε) (hεOne : ε ≤ 1) (hδ : 0 < δ)
    (hTol : ∀ i, 2*δ+specialReserveRate i*ε₀ ≤ ε)
    (hError : (2+ε₀)*δ ≤ (ε-ε₀)*ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [LinearOrder V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (P : I → Finset V) (m : ℕ)
        (F : ∀ i, ProductRefinement (J := J) (K := K) (P i) m),
      τ*Fintype.card V ≤ (m:ℝ) →
      (∀ i j, UniformProfileCell (outProfile (retainedDigraph G)) (P i) ((F i).row j)
          (Fintype.card J) ε₀ ∧
        UniformProfileCell (inProfile (retainedDigraph G)) (P i) ((F i).row j)
          (Fintype.card J) ε₀) →
      (∀ i k, UniformProfileCell (outProfile (retainedDigraph G)) (P i) ((F i).column k)
          (Fintype.card K) ε₀ ∧
        UniformProfileCell (inProfile (retainedDigraph G)) (P i) ((F i).column k)
          (Fintype.card K) ε₀) →
      let cells (p : I × Option (J ⊕ K)) := (F p.1).scaleCell p.2
      ∃ w : Sym2 V → Fin 5 × Bool,
        (∀ a i j, UniformProfileCell (outProfile (sampledSpecialReserves G w a))
          (P i) ((F i).row j) (Fintype.card J) ε ∧
          UniformProfileCell (inProfile (sampledSpecialReserves G w a))
            (P i) ((F i).row j) (Fintype.card J) ε) ∧
        (∀ a i k, UniformProfileCell (outProfile (sampledSpecialReserves G w a))
          (P i) ((F i).column k) (Fintype.card K) ε ∧
          UniformProfileCell (inProfile (sampledSpecialReserves G w a))
            (P i) ((F i).column k) (Fintype.card K) ε) ∧
        (∀ a i j d, Disjoint (cells i) (cells j) →
          IsUniform (retainedDigraph G) ε₀ (cells i) (cells j) →
          d ≤ density (retainedDigraph G) (cells i) (cells j) →
          d₀+δ ≤ specialReserveRate a*d →
          IsUniform (sampledSpecialReserves G w a) ε (cells i) (cells j) ∧
            d₀ ≤ density (sampledSpecialReserves G w a) (cells i) (cells j)) ∧
        (∀ a i j d, Disjoint (cells i) (cells j) →
          IsSuperregularPair (retainedDigraph G) ε₀ d (cells i) (cells j) →
          d₀ ≤ specialReserveRate a*d → specialReserveRate a*d ≤ 1 →
          IsLowerSuperregularPair (sampledSpecialReserves G w a) ε d₀ (cells i) (cells j)) := by
  obtain ⟨N,hN⟩ := exists_sampledSpecialReserves_preserving_geometry
    (I := I × Option (J ⊕ K)) τ ε₀ ε δ d₀ hτ hε₀ hε hεOrder hεOne hδ hTol hError
  refine ⟨N,?_⟩
  intro V _ _ hn G P m F hm hBaseRow hBaseCol cells
  have hCells (p : I × Option (J ⊕ K)) :
      τ*Fintype.card V ≤ ((cells p).card:ℝ) :=
    hm.trans (by exact_mod_cast (F p.1).size_le_scaleCell p.2)
  obtain ⟨w,hReg,hSuper,hOut,hIn⟩ := hN hn G cells hCells
  refine ⟨w,?_,?_,hReg,hSuper⟩
  · intro a i j
    exact ⟨hOut a (i,none) (i,some (.inl j)) _ Fintype.card_pos ((F i).row_card_relation j)
      (hBaseRow i j).1,
      hIn a (i,none) (i,some (.inl j)) _ Fintype.card_pos ((F i).row_card_relation j)
      (hBaseRow i j).2⟩
  · intro a i k
    exact ⟨hOut a (i,none) (i,some (.inr k)) _ Fintype.card_pos ((F i).column_card_relation k)
      (hBaseCol i k).1,
      hIn a (i,none) (i,some (.inr k)) _ Fintype.card_pos ((F i).column_card_relation k)
      (hBaseCol i k).2⟩

end OverfullWork.ChenShan
