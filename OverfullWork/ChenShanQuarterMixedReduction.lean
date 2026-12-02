module

public import OverfullWork.ChenShanQuarterStructuralTrim
public import OverfullWork.ChenShanQuarterOrdinaryTransfer

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- Conditional on the ordinary coloring input of Theorem 2.2 at the
dyadic scales, the purely ordinary configurations contradict
criticality. A remaining critical counterexample must have exactly
one bipartite part and at most one ordinary part. -/
theorem exists_quarter_critical_mixed_reduction
    (θ τ : ℝ) (ξ : ℕ → ℝ) (n₀ : ℕ → ℕ)
    (hθ : 0 < θ) (hθOne : θ ≤ 1) (hτ : 0 < τ) (hτCap : τ ≤ 1/2)
    (hξ : ∀ j, 0 < ξ j) (hn₀ : ∀ j, 0 < n₀ j)
    (hColour : ∀ j q : ℕ, (q = 1 ∨ q = 2 ∨ q = 3) →
      OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/4) (quarterDyadic τ (j+1)/2)
        (2*τ) (ξ j) (n₀ j)) :
    ∃ (ζ : ℝ) (N : ℕ), 0 < ζ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        max N 1 ≤ Fintype.card V → Overfull.IsDeltaCritical G →
        (1/4+2*θ)*(Fintype.card V:ℝ) ≤ G.maxDegree → ¬ G.HasOverfullSubgraph →
        let X := (univ : Finset V).filter
          (fun v => (G.degree v:ℝ)+ζ*Fintype.card V < G.maxDegree)
        let F := G.induce ((X : Set V)ᶜ)
        ∃ (ρ ν : ℝ) (j : ℕ) (P : RobustPartition F F.minDegree ρ ν τ),
          P.bipartite.card = 1 ∧ P.labels.card ≤ 2 ∧
          (X.card:ℝ) ≤ ρ*Fintype.card V ∧
          (G.maxDegree:ℝ)-ρ*Fintype.card V ≤ F.minDegree ∧
          1 ≤ ρ*Fintype.card V ∧ 0 < ρ ∧ ρ ≤ (θ/100)^3 ∧
          ρ < ν/100 ∧ ν ≤ τ ∧ quarterDyadic τ (j+1) < ν ∧
          16*Real.sqrt ρ ≤ ξ j ∧ n₀ j ≤ Fintype.card ↥((X : Set V)ᶜ) := by
  obtain ⟨ζ,N,hζ,hTrim⟩ := exists_quarter_structural_trim.{u} θ τ ξ n₀ hθ hτ hξ hn₀
  refine ⟨ζ,N,hζ,?_⟩
  intro V _ _ G _ hn hCritical hDense hNo X F
  obtain ⟨ρ,ν,j,P,hX,hDegree,hMass,hρ,hCap,hρν,hντ,hBand,hBudget,hOrder,hCase⟩ :=
    hTrim G hn hCritical hDense
  have hPos : Nonempty ↥((X : Set V)ᶜ) := Fintype.card_pos_iff.mp ((hn₀ j).trans_le hOrder)
  by_cases hPure : P.bipartite = ∅
  · have hq : P.labels.card = 1 ∨ P.labels.card = 2 ∨ P.labels.card = 3 := by
      simpa only [hPure,card_empty,Nat.sub_zero,Nat.zero_ne_one,and_true,and_false,
        or_false,false_or] using hCase
    have hCount : P.labels.card ≤ 3 := by omega
    obtain ⟨U,Z,a,hP,hE⟩ := quarter_transfer_ordinary_partition G X G.maxDegree
      hθ hθOne hρ hCap hρν hντ hτCap hDense hX hMass hBudget hPos hDegree P hPure hCount
    have hRobust : OrdinaryCorePartition G G.maxDegree a (1/4) (quarterDyadic τ (j+1)/2) (2*τ) U Z :=
      { hP with robust := fun i => expandsInside_mono_margin G (by linarith only [hBand]) (hP.robust i) }
    have hAmbient : n₀ j ≤ Fintype.card V :=
      hOrder.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    have hDensity₀ : (1/4:ℝ)*(Fintype.card V:ℝ) ≤ G.maxDegree := by
      nlinarith only [hDense,mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
    have hNo' : ¬(MultiGraph.ofSimpleGraph G).HasOverfullSubset G.maxDegree := by
      rintro ⟨S,hS⟩
      rw [← OddCutDeficit.internalEdges_eq_multigraph] at hS
      exact hNo ⟨S,hS⟩
    exact (hCritical.2.1 (hColour j P.labels.card hq G U Z G.maxDegree a
      (Fintype.card_coe P.labels) hAmbient hDensity₀ G.degree_le_maxDegree hNo' hRobust hE)).elim
  · have hBip : P.bipartite.card ≠ 0 := fun h => hPure (card_eq_zero.mp h)
    have hLabels : P.bipartite.card ≤ P.labels.card :=
      (card_le_univ P.bipartite).trans_eq (Fintype.card_coe P.labels)
    have hOne : P.bipartite.card = 1 := by omega
    have hTwo : P.labels.card ≤ 2 := by omega
    exact ⟨ρ,ν,j,P,hOne,hTwo,hX,hDegree,hMass,hρ,hCap,hρν,hντ,hBand,hBudget,hOrder⟩

end OverfullWork.ChenShan
