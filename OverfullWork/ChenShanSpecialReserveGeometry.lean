module

public import OverfullWork.ChenShanSpecialReserveDiscrepancies
public import OverfullWork.ChenShanSpecialReserveTransfer
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

/-- One assignment works at every listed scale. The lower bound τ on
relative cell size converts the ambient errors to the local degree and
density tolerances. -/
theorem exists_sampledSpecialReserves_cell_discrepancies {I : Type*} [Fintype I]
    (τ ε δ : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hδ : 0 < δ)
    (cellsMax : ℕ := Fintype.card I) (hCellsMax : Fintype.card I ≤ cellsMax := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V] [LinearOrder V], specialSamplingOrder cellsMax τ ε δ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (A : I → Finset V),
      (∀ j, τ*Fintype.card V ≤ ((A j).card : ℝ)) →
      ∃ w : Sym2 V → Fin 5 × Bool,
        (∀ i j v, |profileCount (A j) (outProfile (sampledSpecialReserves G w i) v) -
          specialReserveRate i * profileCount (A j) (outProfile (retainedDigraph G) v)| ≤
          δ*(A j).card) ∧
        (∀ i j v, |profileCount (A j) (inProfile (sampledSpecialReserves G w i) v) -
          specialReserveRate i * profileCount (A j) (inProfile (retainedDigraph G) v)| ≤
          δ*(A j).card) ∧
        (∀ i j k, Disjoint (A j) (A k) →
          ∀ X ⊆ A j, ∀ Y ⊆ A k, ((A j).card : ℝ)*ε ≤ X.card →
            ((A k).card : ℝ)*ε ≤ Y.card →
          |density (sampledSpecialReserves G w i) X Y -
            specialReserveRate i * density (retainedDigraph G) X Y| ≤ δ) := by
  let η : ℝ := min 1 (min (δ*τ) (δ*(τ*ε)^2))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη₂ : η ≤ 2 := (min_le_left _ _).trans (by norm_num)
  intro V _ _ hn G A hCells
  have hN := exists_sampledSpecialReserves_profile_cut_discrepancies
    (I := I) η hη hη₂ cellsMax hCellsMax (V := V)
  obtain ⟨w,hOut,hIn,hCut⟩ := hN hn G A
  let n : ℝ := Fintype.card V
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hDegree (j : I) : η*n ≤ δ*(A j).card := by
    calc
      _ ≤ (δ*τ)*n := mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) hn₀
      _ = δ*(τ*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCells j) hδ.le
  refine ⟨w,fun i j v => (hOut i j v).le.trans (hDegree j),
    fun i j v => (hIn i j v).le.trans (hDegree j),?_⟩
  intro i j k hjk X hX Y hY hx hy
  apply scaled_density_of_incidence_discrepancy _ _ _ _ hδ.le
  have hLower (j : I) (S : Finset V) (hS : ((A j).card : ℝ)*ε ≤ S.card) :
      (τ*ε)*n ≤ (S.card : ℝ) := by
    calc
      _ = (τ*n)*ε := by ring
      _ ≤ ((A j).card : ℝ)*ε := mul_le_mul_of_nonneg_right (hCells j) hε.le
      _ ≤ _ := hS
  have hArea := mul_le_mul (hLower j X hx) (hLower k Y hy)
    (show 0 ≤ (τ*ε)*n by positivity) (Nat.cast_nonneg _)
  calc
    _ ≤ η*n^2 := (hCut i X Y (hjk.mono hX hY)).le
    _ ≤ (δ*(τ*ε)^2)*n^2 := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg n)
    _ = δ*(((τ*ε)*n)*((τ*ε)*n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hArea hδ.le


private theorem specialReserveRate_pos (i : Fin 5) : 0 < specialReserveRate i := by
  unfold specialReserveRate
  split_ifs <;> norm_num

/-- The labeling stage of §5.1.3 starting from normalized retained
pairs and refinements. A single assignment preserves all listed
regular and superregular pairs and both directions of refinement
uniformity. The hypotheses on the rates are uniform over the five
reserves. -/
theorem exists_sampledSpecialReserves_preserving_geometry {I : Type*} [Fintype I]
    (τ ε₀ ε δ d₀ : ℝ) (hτ : 0 < τ) (hε₀ : 0 ≤ ε₀) (hε : 0 < ε)
    (hεOrder : ε₀ ≤ ε) (hεOne : ε ≤ 1) (hδ : 0 < δ)
    (hTol : ∀ i, 2*δ+specialReserveRate i*ε₀ ≤ ε)
    (hError : (2+ε₀)*δ ≤ (ε-ε₀)*ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [LinearOrder V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (A : I → Finset V),
      (∀ j, τ*Fintype.card V ≤ ((A j).card : ℝ)) →
      ∃ w : Sym2 V → Fin 5 × Bool,
        (∀ i j k d, Disjoint (A j) (A k) →
          IsUniform (retainedDigraph G) ε₀ (A j) (A k) →
          d ≤ density (retainedDigraph G) (A j) (A k) →
          d₀+δ ≤ specialReserveRate i*d →
          IsUniform (sampledSpecialReserves G w i) ε (A j) (A k) ∧
            d₀ ≤ density (sampledSpecialReserves G w i) (A j) (A k)) ∧
        (∀ i j k d, Disjoint (A j) (A k) →
          IsSuperregularPair (retainedDigraph G) ε₀ d (A j) (A k) →
          d₀ ≤ specialReserveRate i*d → specialReserveRate i*d ≤ 1 →
          IsLowerSuperregularPair (sampledSpecialReserves G w i) ε d₀ (A j) (A k)) ∧
        (∀ i j k ℓ, 0 < ℓ → (A j).card = ℓ*(A k).card →
          UniformProfileCell (outProfile (retainedDigraph G)) (A j) (A k) ℓ ε₀ →
          UniformProfileCell (outProfile (sampledSpecialReserves G w i)) (A j) (A k) ℓ ε) ∧
        (∀ i j k ℓ, 0 < ℓ → (A j).card = ℓ*(A k).card →
          UniformProfileCell (inProfile (retainedDigraph G)) (A j) (A k) ℓ ε₀ →
          UniformProfileCell (inProfile (sampledSpecialReserves G w i)) (A j) (A k) ℓ ε) := by
  refine ⟨specialSamplingOrder (Fintype.card I) τ ε δ,?_⟩
  intro V _ _ hn G A hCells
  have hN := exists_sampledSpecialReserves_cell_discrepancies
    (I := I) τ ε δ hτ hε hδ (V := V)
  obtain ⟨w,hOut,hIn,hRect⟩ := hN hn G A hCells
  have hThreshold (i : Fin 5) : specialReserveRate i*ε₀+δ ≤ ε := by
    linarith only [hTol i,hδ]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i j k d hDis hBase hDensity hFloor
    exact uniform_and_density_of_scaled_discrepancies _ _ _ _ (specialReserveRate_pos i)
      hεOrder hεOne (hTol i) hFloor hBase hDensity (hRect i j k hDis)
  · intro i j k d hDis hBase hFloor hOne
    exact lowerSuperregularPair_of_scaled_discrepancies _ _ _ _ _ _ _ _ _ _
      (specialReserveRate_pos i) hδ.le hεOrder hεOne (hTol i) hFloor hOne hBase
      (hRect i j k hDis) (fun v _ => hOut i k v) (fun v _ => hIn i j v)
  · intro i j k ℓ hℓ hSize hBase
    exact uniformProfileCell_of_scaled_discrepancies _ _ _ _ hℓ hSize
      (specialReserveRate_pos i) hε₀ hεOrder (hThreshold i) hError hBase
      (hOut i j) (hOut i k)
  · intro i j k ℓ hℓ hSize hBase
    exact uniformProfileCell_of_scaled_discrepancies _ _ _ _ hℓ hSize
      (specialReserveRate_pos i) hε₀ hεOrder (hThreshold i) hError hBase
      (hIn i j) (hIn i k)

end OverfullWork.ChenShan
