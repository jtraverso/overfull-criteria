module

public import OverfullWork.RegularPairNeighbourhood
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

/-- Regularity supplies at least half of the source subcluster as
eligible movers for a transfer arc. The tests range over the fixed
copies and refinement cells at the destination. Each test can use
its own degree threshold, including the margin for later changes. -/
theorem transfer_eligible_vertices_of_regular_tests {V J : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hA : A.Nonempty) (J₀ : Finset J)
    (U W : J → Finset V) (threshold : J → ℕ) (ρ : J → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hBudget : (J₀.card:ℝ)*ε ≤ 1/2)
    (hU : ∀ j ∈ J₀, (U j).Nonempty)
    (hW : ∀ j ∈ J₀, W j ⊆ U j)
    (hSize : ∀ j ∈ J₀, ((U j).card:ℝ)*ε ≤ (W j).card)
    (hRegular : ∀ j ∈ J₀, G.IsUniform ε (U j) A)
    (hDensity : ∀ j ∈ J₀, ρ j ≤ (G.edgeDensity (U j) A:ℝ))
    (hDegree : ∀ j ∈ J₀, (threshold j:ℝ) ≤ (ρ j-ε)*(W j).card) :
    ∃ B : Finset V, B ⊆ A ∧ A.card ≤ 2*B.card ∧
      ∀ v ∈ B, ∀ j ∈ J₀, threshold j ≤ PrunedCore.neighboursIn G (W j) v := by
  let bad (j : J) := A.filter (fun v => PrunedCore.neighboursIn G (W j) v < threshold j)
  let gone := J₀.biUnion bad
  have hGone : gone ⊆ A := by
    intro v hv
    obtain ⟨j,_,hvj⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hvj).1
  have hBad (j : J) (hj : j ∈ J₀) : ((bad j).card:ℝ) ≤ (A.card:ℝ)*ε :=
    (RegularPairNeighbourhood.few_low_neighbours G hε (hU j hj) hA
      (hRegular j hj) (hDensity j hj) (hW j hj) (hSize j hj)
      (threshold j) (hDegree j hj)).le
  have hCount : (gone.card:ℝ) ≤ (J₀.card:ℝ)*((A.card:ℝ)*ε) := by
    calc
      _ ≤ ∑ j ∈ J₀, ((bad j).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := J₀) (t := bad))
      _ ≤ ∑ _j ∈ J₀, (A.card:ℝ)*ε := sum_le_sum hBad
      _ = _ := by simp
  have hMul := mul_le_mul_of_nonneg_right hBudget (Nat.cast_nonneg (α := ℝ) A.card)
  have hHalf : 2*gone.card ≤ A.card := by
    have h : (2:ℝ)*gone.card ≤ A.card := by nlinarith only [hCount,hMul]
    exact_mod_cast h
  let B := A \ gone
  have hCard : B.card+gone.card = A.card := card_sdiff_add_card_eq_card hGone
  refine ⟨B,sdiff_subset,by omega,?_⟩
  intro v hv j hj
  by_contra hn
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨j,hj,
    mem_filter.mpr ⟨(mem_sdiff.mp hv).1,Nat.lt_of_not_ge hn⟩⟩)

end OverfullWork.ChenShan
