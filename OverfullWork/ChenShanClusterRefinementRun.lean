module

public import OverfullWork.ChenShanClusterRefinementFrame

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph MultiGraph Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- The last degree in a full phase meets the same global reserve
budget in every one of the four possible phases. -/
theorem cluster_full_phase_degree_budget (j h k₀ : ℕ)
    (hj : j ≤ 3) (hk : k₀ ≤ 4 ^ j * h) :
    k₀ ≤ 256 * (h - 3 * h / 4) := by
  have hPow : (4 : ℕ) ^ j ≤ 64 :=
    Nat.pow_le_pow_right (by decide) hj
  have hDegree : k₀ ≤ 64 * h :=
    hk.trans (Nat.mul_le_mul_right h hPow)
  omega

set_option maxHeartbeats 1300000 in
/-- The outer induction in Proposition 5.24. Each unfinished phase
returns a cut and a way to start from the resulting trimmed cores.
The frame performs the refinement and rules out a fifth phase.
The initial graph loses at most a factor of 256 in degree. -/
theorem exists_cluster_run_through_refinements [Nonempty I]
    (G₀ : SimpleGraph V) (k₀ : ℕ) (U : I → Finset V)
    (hI : Fintype.card I ≤ 4) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hReg : (ofSimpleGraph G₀).IsRegularOfDegree k₀) (hNo : (ofSimpleGraph G₀).NoOddOverfull k₀)
    (Ready Done : ∀ G : SimpleGraph V, ℕ → ClusterRefinementFrame G I k₀ → Prop)
    (hInitial : Ready G₀ k₀ (ClusterRefinementFrame.initial G₀ k₀ U hDis))
    (hPhase : ∀ (G : SimpleGraph V) (h : ℕ) (S : ClusterRefinementFrame G I k₀),
      G ≤ G₀ → h ≤ k₀ → k₀ ≤ 4 ^ S.history.length * h →
      (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h → Ready G h S →
      ∃ (F : SimpleGraph V) (h' : ℕ) (hFG : F ≤ G),
        h' ≤ h ∧ h ≤ 4 * h' ∧ (ofSimpleGraph F).IsRegularOfDegree h' ∧
        (ofSimpleGraph F).NoOddOverfull h' ∧
        (Done F h' (S.restrict hFG) ∨
          ∃ X : Finset V, (∀ i, 2 ≤ (S.core i).card) ∧
            (∑ i, min (ordinaryCoreShore (S.core i) X).card
              (ordinaryCoreShore (S.core i) X)ᶜ.card) ≤ 1 ∧
            (∃ i j, S.index i = S.index j ∧
              ¬ (coreMajorityIn (S.core i) X ↔ coreMajorityIn (S.core j) X)) ∧
            (ofSimpleGraph F).cutSize X ≤ 2 * k₀ ∧
            ∀ T : ClusterRefinementFrame F I k₀,
              T.history.length = S.history.length + 1 →
              (∀ i, T.core i ⊆ S.core i ∧ (T.core i).Nonempty ∧ (S.core i \ T.core i).card ≤ 1) →
              ((univ.biUnion T.core)ᶜ : Finset V).card ≤ ((univ.biUnion S.core)ᶜ : Finset V).card + 1 →
              Ready F h' T)) :
    ∃ (F : SimpleGraph V) (h : ℕ) (T : ClusterRefinementFrame F I k₀),
      F ≤ G₀ ∧ h ≤ k₀ ∧ k₀ ≤ 256 * h ∧ (ofSimpleGraph F).IsRegularOfDegree h ∧
      (ofSimpleGraph F).NoOddOverfull h ∧ T.history.length ≤ 3 ∧ Done F h T := by
  let Complete := ∃ (F : SimpleGraph V) (h : ℕ) (T : ClusterRefinementFrame F I k₀),
    F ≤ G₀ ∧ h ≤ k₀ ∧ k₀ ≤ 256 * h ∧ (ofSimpleGraph F).IsRegularOfDegree h ∧
    (ofSimpleGraph F).NoOddOverfull h ∧ T.history.length ≤ 3 ∧ Done F h T
  have hFinish (fuel : ℕ) : ∀ (G : SimpleGraph V) (h : ℕ) (S : ClusterRefinementFrame G I k₀),
      3 - S.history.length = fuel → G ≤ G₀ → h ≤ k₀ → k₀ ≤ 4 ^ S.history.length * h →
      (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
        Ready G h S → Complete := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro G h S hf hG hDegree hReserve hCurrentReg hCurrentNo hReady
      obtain ⟨F,h',hFG,hle,hfour,hR,hN,hEnd⟩ :=
        hPhase G h S hG hDegree hReserve hCurrentReg hCurrentNo hReady
      have hLength := S.history_length_le_three hI
      have hReserve' : k₀ ≤ 4 ^ (S.history.length + 1) * h' := calc
        _ ≤ 4 ^ S.history.length * h := hReserve
        _ ≤ 4 ^ S.history.length * (4 * h') := Nat.mul_le_mul_left _ hfour
        _ = _ := by rw [pow_succ,mul_assoc]
      rcases hEnd with hDone | ⟨X,hCore,hNear,hSplit,hCut,hRestart⟩
      · have hPower : 4 ^ (S.history.length + 1) ≤ 256 :=
          Nat.pow_le_pow_right (by decide) (show S.history.length + 1 ≤ 4 by omega)
        exact ⟨F,h',S.restrict hFG,hFG.trans hG,hle.trans hDegree,
          hReserve'.trans (Nat.mul_le_mul_right _ hPower),hR,hN,hLength,hDone⟩
      · let SF := S.restrict hFG
        obtain ⟨T,hLen,_,hTrim,hExc⟩ := SF.exists_refinement hI X hCore hNear hSplit hCut
        change T.history.length = S.history.length + 1 at hLen
        have hBound := T.history_length_le_three hI
        have hFuel : 3 - T.history.length < fuel := by omega
        rw [← hLen] at hReserve'
        exact ih _ hFuel F h' T rfl (hFG.trans hG) (hle.trans hDegree) hReserve' hR hN
          (hRestart T hLen hTrim hExc)
  exact hFinish 3 G₀ k₀ (ClusterRefinementFrame.initial G₀ k₀ U hDis) rfl le_rfl le_rfl
    (by simp [ClusterRefinementFrame.initial]) hReg hNo hInitial

end OverfullWork.ChenShan
