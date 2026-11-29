module

public import OverfullWork.ChenShanRefinementCutDensity
public import OverfullWork.ChenShanRetainedNormalization
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

private theorem centered_degree_of_indexed_cells {I V : Type*} [Fintype I]
    (G : SimpleGraph V) (A : I → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (v : V) {d η : ℝ}
    (hDegree : ∀ i, |(((A i).filter (G.Adj v)).card:ℝ)-d*(A i).card| ≤ η*(A i).card) :
    |(((univ.biUnion A).filter (G.Adj v)).card:ℝ)-d*(univ.biUnion A).card| ≤
      η*(univ.biUnion A).card := by
  have hCard : ((univ.biUnion A).card:ℝ) = ∑ i, ((A i).card:ℝ) := by
    rw [card_biUnion (fun i _ j _ h => hDis h),Nat.cast_sum]
  have hDeg : (((univ.biUnion A).filter (G.Adj v)).card:ℝ) =
      ∑ i, (((A i).filter (G.Adj v)).card:ℝ) := by
    rw [filter_biUnion,card_biUnion
      (fun i _ j _ h => (hDis h).mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_sum]
  rw [hDeg,hCard,mul_sum,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hDegree i)

/-- A union of product cells on either side is a superregular retained
pair once local rectangular errors and local degree errors pay the
displayed budget. This applies to two coarse clusters on the cycle,
or two rows of the common refinement on the refined walk. -/
theorem projected_pair_superregular_of_product_cell_bounds {I J V : Type*}
    [Fintype I] [Fintype J] [Fintype V]
    (G R : SimpleGraph V) (A : I → Finset V) (B : J → Finset V)
    (hDisA : Pairwise (fun i i' => Disjoint (A i) (A i')))
    (hDisB : Pairwise (fun j j' => Disjoint (B j) (B j')))
    {ε₀ ε β δ θ η ρ d : ℝ} (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hdρ : d ≤ ρ) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hDegreeBudget : η ≤ ε) (hBudget : 2*(δ+2*θ/ε+ε₀+β) < ε)
    (hHostReg : IsUniform (retainedDigraph G) ε₀ (univ.biUnion A) (univ.biUnion B))
    (hHostDensity : |density (retainedDigraph G) (univ.biUnion A) (univ.biUnion B)-ρ| ≤ β)
    (hLocal : ∀ i j, ∀ S ⊆ A i, ∀ T ⊆ B j,
      θ*((A i).card:ℝ) ≤ S.card → θ*((B j).card:ℝ) ≤ T.card →
      |density (retainedDigraph R) S T-(d/ρ)*density (retainedDigraph G) S T| ≤ δ)
    (hOut : ∀ x ∈ univ.biUnion A, ∀ j,
      |(((B j).filter (R.Adj x)).card:ℝ)-d*(B j).card| ≤ η*(B j).card)
    (hIn : ∀ y ∈ univ.biUnion B, ∀ i,
      |(((A i).filter (R.Adj y)).card:ℝ)-d*(A i).card| ≤ η*(A i).card) :
    IsSuperregularPair (retainedDigraph R) ε d (univ.biUnion A) (univ.biUnion B) := by
  apply normalized_product_pair_superregular G R (univ.biUnion A) (univ.biUnion B)
    hε hεOne hεOrder hρ hd hdρ hBudget hHostReg hHostDensity
  · intro X hX Y hY hXLarge hYLarge
    exact density_discrepancy_of_partition_rectangles (retainedDigraph G) (retainedDigraph R)
      A B hDisA hDisB (div_nonneg hd hρ.le) ((div_le_one hρ).mpr hdρ) hδ hθ hε hLocal
      X Y hX hY hXLarge hYLarge
  · intro x hx
    exact (centered_degree_of_indexed_cells R B hDisB x (hOut x hx)).trans
      (mul_le_mul_of_nonneg_right hDegreeBudget (Nat.cast_nonneg _))
  · intro y hy
    exact (centered_degree_of_indexed_cells R A hDisA y (hIn y hy)).trans
      (mul_le_mul_of_nonneg_right hDegreeBudget (Nat.cast_nonneg _))

end OverfullWork.ChenShan
