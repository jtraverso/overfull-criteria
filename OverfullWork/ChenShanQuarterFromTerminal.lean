module

public import OverfullWork.ChenShanMixedCoreColouring

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

universe u

/-- The only remaining coloring input for the asymptotic theorem is
the regular three- and four-core case of Theorem 5.31 at the two
densities used by the auxiliary completions. -/
theorem eventually_quarter_overfull_of_regular_core_factorization
    (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) (hτSmall : τ < 1/384)
    (hTerminal : ∀ (d ν : ℝ) (q : ℕ), (d = 1/8 ∨ d = 1/16) →
      0 < ν → (q = 3 ∨ q = 4) →
      ∃ ε N, 0 < ε ∧ OrdinaryCoreColouringAt.{u} (· = ·) q d ν (2*τ) ε N) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
      (1/4+δ)*(Fintype.card V:ℝ) ≤ G.maxDegree →
      (G.EdgeColorable G.maxDegree ↔ ¬G.HasOverfullSubgraph) := by
  let θ := min (δ/2) 1
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθOne : θ ≤ 1 := min_le_right _ _
  have hMargin : 2*θ ≤ δ := by
    have h : θ ≤ δ/2 := min_le_left _ _
    linarith only [h]
  let b (j : ℕ) := quarterDyadic τ (j+1)/2
  have hb (j : ℕ) : 0 < b j := by dsimp [b,quarterDyadic]; positivity
  have hOrd (j : ℕ) : ∃ ε N, 0 < ε ∧ ∀ q : ℕ, (q = 1 ∨ q = 2 ∨ q = 3) →
      OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/4) (b j) (2*τ) ε N := by
    apply theorem22_of_regular_core_factorization (by norm_num) (by norm_num) (hb j)
      (by positivity) (by linarith only [hτSmall])
    intro d ν q hd hν hq
    refine hTerminal d ν q (hd.imp ?_ ?_) hν hq <;> norm_num
  have hHalf (w : ℝ) (hw : 0 < w) : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ q : ℕ, (q = 2 ∨ q = 3) → OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/8) w (2*τ) ε N := by
    have hApply (q : ℕ) (hq : q = 2 ∨ q = 3) : ∃ ε N, 0 < ε ∧
        OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/8) w (2*τ) ε N := by
      apply ordinary_core_colouring_of_completion q (by norm_num) (by norm_num) hw
        (by positivity) (by linarith only [hτSmall]) (· = ·) (fun _ => rfl)
      intro w' hw' _
      exact hTerminal _ w' (q+1) (Or.inr (by norm_num)) hw'
        (by rcases hq with rfl | rfl <;> decide)
    obtain ⟨ε₂,N₂,hε₂,h₂⟩ := hApply 2 (Or.inl rfl)
    obtain ⟨ε₃,N₃,hε₃,h₃⟩ := hApply 3 (Or.inr rfl)
    refine ⟨min ε₂ ε₃,lt_min hε₂ hε₃,max N₂ N₃,?_⟩
    intro q hq V I _ _ _ G _ U Z k a hq' hn hk hD hNo hP hε
    rcases hq with rfl | rfl
    · exact h₂ G U Z k a hq' ((le_max_left _ _).trans hn) hk hD hNo hP
        (hε.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
    · exact h₃ G U Z k a hq' ((le_max_right _ _).trans hn) hk hD hNo hP
        (hε.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hMixed (j : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      MixedCoreColouringAt.{u} (b j) (2*τ) (θ/4) ε N :=
    mixed_core_colourings_of_ordinary (b j) (2*τ) (θ/4) (hb j)
      (by positivity) (by linarith only [hτSmall]) (by positivity) (fun w hw _ => hHalf w hw)
  choose εo No hεo hO using hOrd
  choose εm hεm Nm hM using hMixed
  let ξ j := min (εo j) (εm j)
  let n₀ j := max 1 (max (No j) (Nm j))
  have hξ (j : ℕ) : 0 < ξ j := lt_min (hεo j) (hεm j)
  have hn₀ (j : ℕ) : 0 < n₀ j := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hO' (j q : ℕ) (hq : q = 1 ∨ q = 2 ∨ q = 3) :
      OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/4) (b j) (2*τ) (ξ j) (n₀ j) := by
    intro V I _ _ _ G _ U Z k a hq' hn hk hD hNo hP hError
    have hN := ((le_max_left (No j) (Nm j)).trans (le_max_right 1 _)).trans hn
    exact hO j q hq G U Z k a hq' hN hk hD hNo hP
      (hError.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  have hM' (j : ℕ) : MixedCoreColouringAt.{u} (b j) (2*τ) (θ/4) (ξ j) (n₀ j) := by
    intro V _ _ G _ k a A B U Z hn hk hD hUpper hNo hP hError
    have hN := ((le_max_right (No j) (Nm j)).trans (le_max_right 1 _)).trans hn
    exact hM j G k a A B U Z hN hk hD hUpper hNo hP
      (hError.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  obtain ⟨N,hN⟩ := quarter_overfull_of_core_colourings.{u} θ τ ξ n₀ hθ hθOne hτ
    (by linarith only [hτSmall]) hξ hn₀ hO' hM'
  refine ⟨N,?_⟩
  intro V _ _ G _ hn hDense
  apply hN G hn
  have h : (1/4:ℝ)+2*θ ≤ 1/4+δ := by linarith only [hMargin]
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hDense

end OverfullWork.ChenShan
