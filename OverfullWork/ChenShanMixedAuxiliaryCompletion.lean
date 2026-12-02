module

public import OverfullWork.ChenShanQuarterMixedTransfer
public import OverfullWork.ChenShanMultigraphCompletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Deficiency bound in the first step of §4.7. Every vertex outside
the exceptional set already has degree at least (k-a). -/
theorem mixed_core_deficit_le_exceptional
    (G : SimpleGraph V) [DecidableRel G.Adj] {k a : ℕ} {ν τ η : ℝ}
    {A B U Z : Finset V} (hPart : MixedCorePartition G k a ν τ η A B U Z) :
    ∑ v, (k-G.degree v) ≤ Fintype.card V*a+k*Z.card := by
  have hOutside (v : V) (hv : v ∉ Z) : k-a ≤ G.degree v := by
    have huv : v ∈ A ∪ B ∪ U := by
      apply of_not_not
      intro hv'
      exact hv (hPart.exceptions.symm ▸ mem_compl.mpr hv')
    have hBound (S : Finset V) : neighboursIn G S v ≤ G.degree v := by
      rw [neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
      apply card_le_card
      intro w hw
      exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
    rcases mem_union.mp huv with hab | hu
    · rcases mem_union.mp hab with ha | hb
      · exact (hPart.left_degree v ha).1.trans (hBound B)
      · exact (hPart.right_degree v hb).1.trans (hBound A)
    · exact (hPart.ordinary_degree v hu).trans (hBound U)
  calc
    _ ≤ ∑ v, (a+if v ∈ Z then k else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hv : v ∈ Z
      · simp only [ite_eq_left hv]
        omega
      · have h := hOutside v hv
        simp only [ite_eq_right hv,add_zero]
        omega
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp [Nat.mul_comm]

/-- The mixed input admits the regular double used in §4.7. The
original graph is induced and the new ordinary core meets the
deficit budget needed for the subsequent replacement. -/
theorem exists_regular_completion_for_mixed_cores
    (τ : ℝ) (hτ : 0 < τ) (hRange : τ < 1/96) :
    ∃ νaux ε : ℝ, 0 < νaux ∧ 0 < ε ∧ ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (A B U Z : Finset V) (k a : ℕ) (ν η : ℝ),
        let n := Fintype.card V
        N ≤ n → (1/4:ℝ)*(n:ℝ) ≤ k → k < n →
        (∀ v, G.degree v ≤ k) → ¬(MultiGraph.ofSimpleGraph G).HasOverfullSubset k →
        MixedCorePartition G k a ν τ η A B U Z → (a:ℝ)+Z.card+1 ≤ ε*n →
        ∃ (R : SimpleGraph (V ⊕ Fin n)) (H : SimpleGraph (Fin n)),
          ∃ _ : DecidableRel H.Adj,
          (∀ x, R.degree x = k) ∧
          (∀ x y, R.Adj (.inl x) (.inl y) ↔ G.Adj x y) ∧
          (∀ x y, R.Adj (.inr x) (.inr y) ↔ H.Adj x y) ∧
          ¬(MultiGraph.ofSimpleGraph R).HasOverfullSubset k ∧
          (∀ x, k-(a+Z.card+1) ≤ H.degree x) ∧ ExpandsInside H νaux τ univ := by
  obtain ⟨νaux,ε,hνaux,hε,N,hComplete⟩ := exists_simple_auxiliary_completion.{u}
    (1/4) τ (by norm_num) (by norm_num) hτ (by linarith only [hRange])
  refine ⟨νaux,ε,hνaux,hε,max N 1,?_⟩
  intro V _ _ G _ A B U Z k a ν η n hN hk hkLt hD hNo hPart hBudget
  have hn : (0:ℝ) < n := by
    exact_mod_cast ((le_max_right N 1).trans hN : 0 < n)
  let s := ∑ v, (k-G.degree v)
  have hs : s ≤ n*(a+Z.card) := by
    have h : s ≤ n*a+k*Z.card := mixed_core_deficit_le_exceptional G hPart
    rw [Nat.mul_add]
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hkLt.le) _)
  have hsReal : (s:ℝ) ≤ (n:ℝ)*((a:ℝ)+Z.card) := by exact_mod_cast hs
  have hSmall : (s:ℝ) ≤ ε*(n:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left hBudget hn.le
    nlinarith only [h,hsReal,hn]
  obtain ⟨R,H,dH,hReg,hLeft,hRight,hRNo,hMin,hExp⟩ :=
    hComplete G k ((le_max_left _ _).trans hN) hk hkLt hD hNo hSmall
  have hLoad : ⌈(s:ℝ)/(n:ℝ)⌉₊ ≤ a+Z.card := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hn).mpr
    simpa only [Nat.cast_add,mul_comm] using hsReal
  refine ⟨R,H,dH,hReg,hLeft,hRight,hRNo,?_,hExp⟩
  intro x
  have h := hMin x
  change k-⌈(s:ℝ)/(n:ℝ)⌉₊ ≤ H.degree x at h
  omega

end OverfullWork.ChenShan
