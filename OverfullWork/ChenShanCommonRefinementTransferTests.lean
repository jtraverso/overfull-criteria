module

public import OverfullWork.ChenShanTransferDestinations
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

variable {V J : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The destination tests indexed by a copy, a walk visit, and the
second refinement index. Each lower-degree threshold includes the
loss allowance for its own product cell and the rounded future quota. -/
noncomputable def commonRefinementTransferTests [Fintype J] {l k : ℕ}
    (A : Finset V) (parent : J → Finset V)
    (cell : J × Fin l × Fin k → Finset V)
    (size loss : J × Fin l × Fin k → ℕ)
    (ρ : J → ℝ) (ε d : ℝ) (hε : 0 < ε) (hd : 0 ≤ d)
    (hBudget : ((Fintype.card J*l*k : ℕ):ℝ)*ε ≤ 1/2)
    (hP : ∀ j, (parent j).Nonempty)
    (hSub : ∀ p, cell p ⊆ parent p.1)
    (hCell : ∀ p, ((parent p.1).card:ℝ)*ε ≤ (cell p).card)
    (hReg : ∀ j, G.IsUniform ε (parent j) A)
    (hDensity : ∀ j, ρ j ≤ (G.edgeDensity (parent j) A:ℝ))
    (hPay : ∀ p, d*size p+loss p+1 ≤ (ρ p.1-ε)*(cell p).card) :
    TransferDestinationTests (J := J × Fin l × Fin k) G A where
  indices := univ
  parent p := parent p.1
  target := cell
  threshold p := ⌈d*size p+loss p⌉₊
  density p := ρ p.1
  error := ε
  error_pos := hε
  budget := by
    simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using hBudget
  parent_nonempty p _ := hP p.1
  target_subset p _ := hSub p
  target_size p _ := hCell p
  regular p _ := hReg p.1
  density_lower p _ := hDensity p.1
  degree_margin p _ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ d*size p+loss p)).le.trans (hPay p)

/-- Read the rounded degree test of a vertex returned by the
destination-eligibility construction. -/
theorem rounded_destination_test_of_mem_eligible
    {A : Finset V} (tests : TransferDestinationTests (J := J) G A)
    {j : J} (hj : j ∈ tests.indices) {x : V} (hx : x ∈ tests.eligible)
    (old final : Finset V) (loss : ℕ) (d : ℝ)
    (hTarget : tests.target j = old)
    (hThreshold : ⌈d*final.card+loss⌉₊ ≤ tests.threshold j) :
    ⌈d*final.card+loss⌉₊ ≤ (old.filter (G.Adj x)).card := by
  have hx' : x ∈ A.filter (fun v =>
      ∀ p ∈ tests.indices, tests.threshold p ≤ PrunedCore.neighboursIn G (tests.target p) v) := hx
  have hDegree := hThreshold.trans ((mem_filter.mp hx').2 j hj)
  rw [hTarget,RobustExpansion.neighboursIn_eq_filter_card] at hDegree
  exact hDegree

/-- A vertex meeting its product-cell test still has enough original
neighbors after that cell is adjusted. The allowance pays for all
original vertices lost from that cell. -/
theorem original_neighbor_capacity_of_rounded_test
    (old final original : Finset V) (v : V) (loss : ℕ) (d : ℝ)
    (hOriginal : original ⊆ old) (hLoss : (old \ original).card ≤ loss)
    (hTest : ⌈d*final.card+loss⌉₊ ≤ PrunedCore.neighboursIn G old v) :
    d*final.card ≤ (PrunedCore.neighboursIn G original v:ℝ) := by
  let N : Finset V := univ.filter (G.Adj v)
  have hProfile (T : Finset V) : profileCount T N = PrunedCore.neighboursIn G T v := by
    rw [RobustExpansion.neighboursIn_eq_filter_card,profileCount]
    congr 2
    ext w
    simp only [N,mem_filter,mem_inter,mem_univ,true_and]
  have hDifference := profile_count_dist_le old original N
  rw [sdiff_eq_empty_iff_subset.mpr hOriginal,card_empty,max_eq_left (Nat.zero_le _)] at hDifference
  have hLossR : (((old \ original).card : ℕ):ℝ) ≤ loss := by exact_mod_cast hLoss
  have hTestR : (⌈d*final.card+loss⌉₊ : ℝ) ≤ PrunedCore.neighboursIn G old v := by
    exact_mod_cast hTest
  have hPay := (Nat.le_ceil (d*final.card+loss)).trans hTestR
  change |profileCount old N-profileCount original N| ≤ _ at hDifference
  rw [hProfile,hProfile] at hDifference
  linarith only [hPay,(abs_le.mp hDifference).2,hLossR]

end OverfullWork.ChenShan
