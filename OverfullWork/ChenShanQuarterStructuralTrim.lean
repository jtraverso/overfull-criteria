module

public import OverfullWork.ChenShanQuarterCriticalReduction
public import OverfullWork.ChenShanQuarterCoreCount
public import OverfullWork.ChenShanQuarterScales

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- The partition step of Proposition 2.6. The deletion threshold and
order cutoff are fixed before the critical graph. The returned partition
provides both one of the configurations (2.4) and the scales required
for that configuration. -/
theorem exists_quarter_structural_trim (θ τ : ℝ) (ξ : ℕ → ℝ) (n₀ : ℕ → ℕ)
    (hθ : 0 < θ) (hτ : 0 < τ) (hξ : ∀ j, 0 < ξ j) (hn₀ : ∀ j, 0 < n₀ j) :
    ∃ (ζ : ℝ) (N : ℕ), 0 < ζ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        max N 1 ≤ Fintype.card V → Overfull.IsDeltaCritical G →
        (1/4+2*θ)*(Fintype.card V:ℝ) ≤ G.maxDegree →
        let U := (univ : Finset V).filter
          (fun v => (G.degree v:ℝ)+ζ*Fintype.card V < G.maxDegree)
        let F := G.induce ((U : Set V)ᶜ)
        ∃ (ρ ν : ℝ) (j : ℕ) (P : RobustPartition F F.minDegree ρ ν τ),
          (U.card:ℝ) ≤ ρ*Fintype.card V ∧
          (G.maxDegree:ℝ)-ρ*Fintype.card V ≤ F.minDegree ∧
          1 ≤ ρ*Fintype.card V ∧
          0 < ρ ∧ ρ ≤ (θ/100)^3 ∧ ρ < ν/100 ∧ ν ≤ τ ∧
          quarterDyadic τ (j+1) < ν ∧
          16*Real.sqrt ρ ≤ ξ j ∧ n₀ j ≤ Fintype.card ↥((U : Set V)ᶜ) ∧
          let l := P.bipartite.card
          let q := P.labels.card-l
          (q = 1 ∧ l = 0) ∨ (q = 2 ∧ l = 0) ∨ (q = 0 ∧ l = 1) ∨
            (q = 3 ∧ l = 0) ∨ (q = 1 ∧ l = 1) := by
  obtain ⟨f, _, hf, hBudget⟩ := exists_quarter_partition_budget θ τ ξ n₀ hθ hτ hξ hn₀
  obtain ⟨κ, N₀, hκ, hN₀, hPartition⟩ := exists_robustPartition_almost_regular.{u}
    (1/4+θ) τ f (by positivity) hτ (fun x hx _ => hf x hx)
  let γ := min κ (1/(N₀:ℝ))
  have hγ : 0 < γ := lt_min hκ (one_div_pos.mpr (by exact_mod_cast hN₀))
  obtain ⟨ζ, N, hζ, hTrim⟩ :=
    exists_quarter_almost_regular_trim_with_losses.{u} θ γ N₀ hθ hγ
  refine ⟨ζ, N, hζ, ?_⟩
  intro V _ _ G _ hn hCritical hDelta U F
  have hTrimmed := hTrim G ((le_max_left _ _).trans hn) hCritical hDelta
  change N₀ ≤ Fintype.card ↥((U : Set V)ᶜ) ∧
    Fintype.card ↥((U : Set V)ᶜ) ≤ Fintype.card V ∧
    (1/4+θ)*(Fintype.card V:ℝ) ≤ F.minDegree ∧
    (F.maxDegree:ℝ) ≤ F.minDegree+γ*Fintype.card ↥((U : Set V)ᶜ) ∧
    (U.card:ℝ) ≤ γ*Fintype.card V ∧
    (G.maxDegree:ℝ)-γ*Fintype.card V ≤ F.minDegree at hTrimmed
  obtain ⟨hLarge,hOrder,hDense,hGap,hDeleted,hLost⟩ := hTrimmed
  let _ : Nonempty ↥((U : Set V)ᶜ) := Fintype.card_pos_iff.mp (hN₀.trans_le hLarge)
  have hSmaller : (1/4+θ)*(Fintype.card ↥((U : Set V)ᶜ):ℝ) ≤ F.minDegree := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1/4+θ)).trans hDense
    exact_mod_cast hOrder
  obtain ⟨ρ,ν,hρ,hρν,hντ,hρf,hfρ,⟨P⟩⟩ := hPartition F F.minDegree hLarge
    rfl (fun v => by
      have hDegree : (F.degree v:ℝ) ≤ F.maxDegree := by exact_mod_cast F.degree_le_maxDegree v
      exact hDegree.trans (hGap.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_left κ (1/(N₀:ℝ))) (Nat.cast_nonneg _))))) hSmaller
  have hPos : 0 < ρ := (one_div_pos.mpr (by exact_mod_cast hN₀)).trans_le hρ
  obtain ⟨j,hBand,hθCut,hRobust,hError,hTime⟩ := hBudget ρ ν N₀ hN₀ hPos.le
    (hPos.trans_le hρν) hρν hντ hρf hfρ
  have hγρ : γ ≤ ρ := (min_le_right _ _).trans hρ
  have hScale := mul_le_mul_of_nonneg_right hγρ (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have hSize : 1 ≤ ρ*(Fintype.card V:ℝ) := by
    have hN₀R : (0:ℝ) < N₀ := by exact_mod_cast hN₀
    have h₁ := (div_le_iff₀ hN₀R).mp hρ
    have h₂ : (N₀:ℝ) ≤ Fintype.card V := by exact_mod_cast hLarge.trans hOrder
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hPos.le)
  exact ⟨ρ,ν,j,P,hDeleted.trans hScale,(sub_le_sub_left hScale _).trans hLost,hSize,hPos,hθCut,hRobust,hντ,hBand,hError,hTime.trans hLarge,
    quarter_core_configurations F P hθ hPos.le hθCut hOrder hDense⟩

end OverfullWork.ChenShan
