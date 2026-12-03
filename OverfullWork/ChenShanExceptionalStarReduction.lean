module

public import OverfullWork.ChenShanExceptionalStarAdaptive

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

/-- The total number of remaining edges in the stars selected for
the deletion phase of Proposition 5.26. -/
noncomputable def exceptionalStarMass (Z : Finset V) (P : V → Sym2 V → Prop)
    (G : SimpleGraph V) : ℕ :=
  ∑ v ∈ Z, (G.edgeFinset.filter (P v)).card

/-- A round hitting a selected star strictly reduces the total mass
even if an edge belongs to several selected stars. -/
theorem exceptional_star_mass_lt_after_hit (Z : Finset V) (P : V → Sym2 V → Prop)
    (G N : SimpleGraph V) (hNG : N ≤ G) (v : V) (hv : v ∈ Z)
    (hHit : (N.edgeFinset.filter (P v)).Nonempty) :
    exceptionalStarMass Z P (G \ N) < exceptionalStarMass Z P G := by
  have hSub (w : V) : ((G \ N).edgeFinset.filter (P w)) ⊆ G.edgeFinset.filter (P w) :=
    filter_subset_filter _ (edgeFinset_mono (fun _ _ h => h.1))
  have hLt : ((G \ N).edgeFinset.filter (P v)).card < (G.edgeFinset.filter (P v)).card := by
    obtain ⟨e,he⟩ := hHit
    obtain ⟨heN,heP⟩ := mem_filter.mp he
    apply card_lt_card
    refine (ssubset_iff_of_subset (hSub v)).mpr ⟨e,mem_filter.mpr ⟨edgeFinset_mono hNG heN,heP⟩,?_⟩
    intro h
    have heG := (mem_filter.mp h).1
    rw [edgeFinset_sdiff] at heG
    exact (mem_sdiff.mp heG).2 heN
  have hSum : ∑ w ∈ Z, ((G \ N).edgeFinset.filter (P w)).card <
      ∑ w ∈ Z, (G.edgeFinset.filter (P w)).card :=
    sum_lt_sum (fun w _ => card_le_card (hSub w)) ⟨v,hv,hLt⟩
  unfold exceptionalStarMass
  convert hSum using 2
  congr!

set_option maxHeartbeats 1500000 in
/-- Execute the deletion phase of Proposition 5.26 on fixed enlarged
cores. The initial star mass bounds the number of rounds. All rounds
use the same reserve systems and the output still has no odd overfull set. -/
theorem exists_exceptional_star_reduction
    (G₀ : SimpleGraph V) (U : I → Finset V) (Z : Finset V) (P : V → Sym2 V → Prop)
    (h₀ a t Q : ℕ) (ε ν ν' τ : ℝ)
    (hI : Fintype.card I ≤ 4) (hν : ν' ≤ ν) (hν' : 0 ≤ ν') (hτ : τ ≤ 1/2)
    (hReg : (ofSimpleGraph G₀).IsRegularOfDegree h₀) (hNo : (ofSimpleGraph G₀).NoOddOverfull h₀)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hZ : ∀ v ∈ Z, ∀ i, v ∉ U i) (hStar : ∀ v ∈ Z, ∀ e, P v e → v ∈ e)
    (hMass : exceptionalStarMass Z P G₀ ≤ Q)
    (hQ : Q ≤ h₀ / 4)
    (hSlack : ∀ i, 1 ≤ (ν - ν') * (U i).card)
    (hGeometry : ∀ p < Q, 1 < h₀ - p ∧ 10 * a ≤ h₀ - p - 1 ∧
      ∀ i, τ * (U i).card ≤ ((h₀ - p - 1 : ℕ) : ℝ) / 10 ∧
        ((h₀ - p - 1 : ℕ) : ℝ) < (ν' * (U i).card)^2)
    (H R : ∀ i, SimpleGraph ↥(U i)) (q s : ℕ) (hs : s + Q ≤ q)
    (systems : ∀ i, OrdinaryReservePrefixSystem (H i) (R i) ε ν τ q)
    (hState : ClusterAdaptivePhaseState U H R ε ν τ q s a systems G₀)
    (hBudget : ∀ i, (2 * (t + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * Fintype.card ↥(U i))
    (hRoom : ∀ i, (a : ℝ) + 1 ≤ ε * Fintype.card ↥(U i)) :
    ∃ (F : SimpleGraph V) (p : ℕ), F ≤ G₀ ∧ p ≤ Q ∧
      p + exceptionalStarMass Z P F ≤ Q ∧ 3 * h₀ ≤ 4 * (h₀ - p) ∧
      Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F ∧
      (ofSimpleGraph F).IsRegularOfDegree (h₀ - p) ∧ (ofSimpleGraph F).NoOddOverfull (h₀ - p) ∧
      ClusterAdaptivePhaseState U H R ε ν τ q (s+p) a systems F ∧
      ∀ v ∈ Z, (F.edgeFinset.filter (P v)).card ≤ 11 * 2^(t+4) := by
  let Done := ∃ (F : SimpleGraph V) (p : ℕ), F ≤ G₀ ∧ p ≤ Q ∧
    p + exceptionalStarMass Z P F ≤ Q ∧ 3 * h₀ ≤ 4 * (h₀ - p) ∧
    Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F ∧
    (ofSimpleGraph F).IsRegularOfDegree (h₀ - p) ∧ (ofSimpleGraph F).NoOddOverfull (h₀ - p) ∧
    ClusterAdaptivePhaseState U H R ε ν τ q (s+p) a systems F ∧
    ∀ v ∈ Z, (F.edgeFinset.filter (P v)).card ≤ 11 * 2^(t+4)
  have hRun (fuel : ℕ) : ∀ (F : SimpleGraph V) (p : ℕ), Q - p = fuel →
      F ≤ G₀ → p + exceptionalStarMass Z P F ≤ Q →
      Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F →
      (ofSimpleGraph F).IsRegularOfDegree (h₀ - p) → (ofSimpleGraph F).NoOddOverfull (h₀ - p) →
      ClusterAdaptivePhaseState U H R ε ν τ q (s+p) a systems F → Done := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro F p hFuel hFG hMassF hTrace hRegF hNoF hStateF
      by_cases hDone : ∀ v ∈ Z, (F.edgeFinset.filter (P v)).card ≤ 11 * 2^(t+4)
      · refine ⟨F,p,hFG,by omega,hMassF,by omega,hTrace,hRegF,hNoF,hStateF,hDone⟩
      · push Not at hDone
        obtain ⟨v,hv,hBig⟩ := hDone
        have he : (F.edgeFinset.filter (P v)).card ≤ exceptionalStarMass Z P F :=
          single_le_sum (fun w _ => Nat.zero_le ((F.edgeFinset.filter (P w)).card)) hv
        have hp : p < Q := by omega
        obtain ⟨hPos,ha,hGeo⟩ := hGeometry p hp
        obtain ⟨N,hNF,hN,hHit,hRegN,hNoN,hStateN⟩ := lemma525_with_adaptive_prefixes F U
          (h₀-p) a t ε ν ν' τ hI hPos ha hν hν' hτ hRegF hNoF hDis hExc
          hSlack (fun i => (hGeo i).1) (fun i => (hGeo i).2) v (hZ v hv) (P v) (hStar v hv) hBig
          H R q (s+p) (by omega) systems hStateF hBudget hRoom
        have hLess := exceptional_star_mass_lt_after_hit Z P F N hNF v hv hHit
        have hTraceN := hTrace.tail (show ClusterPerfectMatchingDeletion F (F \ N) from ⟨N,hNF,hN,rfl⟩)
        have hDegree : h₀ - p - 1 = h₀ - (p+1) := by omega
        rw [hDegree] at hRegN hNoN
        exact ih _ (by omega) (F \ N) (p+1) rfl
          ((show F \ N ≤ F from fun _ _ he => he.1).trans hFG)
          (by omega) hTraceN (by convert hRegN using 1; congr!) (by convert hNoN using 1; congr!)
          (by simpa only [Nat.add_assoc] using hStateN)
  exact hRun Q G₀ 0 (Nat.sub_zero _) le_rfl (by simpa using hMass) .refl
    (by simpa using hReg) (by simpa using hNo) (by simpa using hState)

end OverfullWork.ChenShan
