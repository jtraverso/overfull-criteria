module

public import OverfullWork.ChenShanExceptionalStar
public import OverfullWork.ChenShanClusterPhaseHandoff

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

set_option maxHeartbeats 1500000 in
/-- The adaptive form of Lemma 5.25. The reserve histories are advanced
together, and each omission is charged to a deleted exterior edge. -/
theorem lemma525_with_adaptive_prefixes
    (G : SimpleGraph V) (U : I → Finset V) (h a t : ℕ) (ε ν ν' τ : ℝ)
    (hI : Fintype.card I ≤ 4) (hh : 1 < h) (ha : 10 * a ≤ h - 1)
    (hν : ν' ≤ ν) (hν' : 0 ≤ ν') (hτ : τ ≤ 1 / 2)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h) (hNo : (ofSimpleGraph G).NoOddOverfull h)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hSlack : ∀ i, 1 ≤ (ν - ν') * (U i).card)
    (hRange : ∀ i, τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10)
    (hScale : ∀ i, ((h - 1 : ℕ) : ℝ) < (ν' * (U i).card)^2)
    (v : V) (hv : ∀ i, v ∉ U i) (P : Sym2 V → Prop) (hStar : ∀ e, P e → v ∈ e)
    (hSize : 11 * 2^(t+4) < (G.edgeFinset.filter P).card)
    (H R : ∀ i, SimpleGraph ↥(U i)) (q s : ℕ) (hs : s < q)
    (systems : ∀ i, OrdinaryReservePrefixSystem (H i) (R i) ε ν τ q)
    (hState : ClusterAdaptivePhaseState U H R ε ν τ q s a systems G)
    (hBudget : ∀ i, (2 * (t + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * Fintype.card ↥(U i))
    (hRoom : ∀ i, (a : ℝ) + 1 ≤ ε * Fintype.card ↥(U i)) :
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ w, ∃! u, N.Adj w u) ∧
      (N.edgeFinset.filter P).Nonempty ∧
      (ofSimpleGraph (G \ N)).IsRegularOfDegree (h - 1) ∧
      (ofSimpleGraph (G \ N)).NoOddOverfull (h - 1) ∧
      ClusterAdaptivePhaseState U H R ε ν τ q (s+1) a systems (G \ N) := by
  have hData := hState.core_expansion_and_exterior hs.le
  obtain ⟨history,hValid,hResidual,hLoad⟩ := hState
  have hMin (i : I) (x : ↥(U i)) : h - a ≤ (G.induce (U i : Set V)).degree x := by
    have hEq := cluster_core_degree_add_exterior G (U i) x
    have he : G.degree x.val = h := (degree_ofSimpleGraph G x.val).symm.trans (hReg x.val)
    rw [he] at hEq
    have hBound := (hData i).2 x
    have hMin' := Nat.sub_le_of_le_add (hEq.symm.le.trans (Nat.add_le_add_left hBound _))
    convert hMin' using 1
  have hRoom' (i : I) (x : ↥(U i)) :
      (((univ.filter fun j => x ∈ (history i).omitted j).card : ℕ) : ℝ) + 1 ≤ ε * Fintype.card ↥(U i) := by
    have hCount := (Nat.le_add_right _ _).trans (hLoad i x)
    exact (add_le_add_left (by exact_mod_cast hCount) 1).trans (hRoom i)
  have hComplete := cluster_adaptive_core_completion (ofSimpleGraph G) U hDis H R ε ν τ q s
    (t + t + (Fintype.card I - 1)) hs systems history hValid hResidual hBudget hRoom'
  obtain ⟨N,hNG,hPerfect,hHit,hRegN,hNoN,hAdvance⟩ :=
    lemma525_with_core_completion G U h a t ν ν' τ hI hh ha hν hν' hτ hReg hNo hDis hExc
      hMin (fun i => (hData i).1) hSlack hRange hScale v hv P hStar hSize _ hComplete
  obtain ⟨K,hK,_,hRemain,hLoadNext⟩ :=
    cluster_adaptive_advance_preserves_omission_budget G N hNG U H R ε ν τ q s systems
      history (fun _ => a) hLoad hAdvance
  have hEq := ofSimpleGraph_sdiff_eq_subtract G N
  refine ⟨N,hNG,hPerfect,hHit,hEq.symm ▸ hRegN,hEq.symm ▸ hNoN,K,hK,?_,?_⟩
  · intro i
    have he := hRemain i
    rw [← hEq] at he
    convert he using 1
    congr!
  · intro i x
    convert hLoadNext i x using 4
    all_goals congr!

end OverfullWork.ChenShan
