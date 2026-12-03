module

public import OverfullWork.ChenShanClusterPhaseMargins

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies KLOS
open scoped Classical

variable {V I : Type*} [Fintype V]

noncomputable local instance (priority := high) adaptivePhaseDecAdj (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

/-- The histories and the combined omission and exterior-degree
budget at a fixed-core phase state. -/
def ClusterAdaptivePhaseState (U : I → Finset V)
    (H A : ∀ i, SimpleGraph ↥(U i)) (ε ν τ : ℝ) (q s a : ℕ)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν τ q) (F : SimpleGraph V) : Prop :=
  ∃ history : ∀ i, OrdinaryMatchingHistory (H i) s,
    (∀ i, (P i).Valid s (history i)) ∧
    (∀ i, H i \ (history i).used ≤ (ofSimpleGraph F).supportGraph.induce (U i : Set V)) ∧
    ∀ i (v : ↥(U i)),
      (univ.filter (fun j => v ∈ (history i).omitted j)).card +
        (F.neighborFinset v.val \ U i).card ≤ a

/-- One deletion in the spanning perfect-matching sequence. -/
def ClusterPerfectMatchingDeletion (G F : SimpleGraph V) : Prop :=
  ∃ M : SimpleGraph V, M ≤ G ∧ (∀ v, ∃! w, M.Adj v w) ∧ F = G \ M

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
/-- Run a fixed-core phase of Proposition 5.24 with the adaptive
form of Lemma 5.23. Every surviving graph before the next refining
cut satisfies the required one-step margins. -/
theorem exists_cluster_adaptive_phase_run {J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (G : SimpleGraph V) (U : I → Finset V) (index : I → J) (label : V → Option J)
    (E : Finset V) (chosen : E → I) (M : ℕ → SimpleGraph V)
    (h₀ k₀ a t t₀ d : ℕ) (κ β ε ν τ : ℝ)
    (H A : ∀ i, SimpleGraph ↥(U i)) (q s : ℕ)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν τ q)
    (hReady : ClusterAdaptivePhaseState U H A ε ν τ q s a P G)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h₀) (hNo : (ofSimpleGraph G).NoOddOverfull h₀) :
    let n := Fintype.card V
    let q₀ := 4096 * (t₀ + 6)
    let b₀ := 2 * (t + t₀ + q₀ + 30)
    let c₁ := 2 * q₀ + 4 * 135720
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
    s + d ≤ q → d ≤ 3 * h₀ / 4 → h₀ ≤ k₀ → k₀ ≤ n → k₀ ≤ 256 * (h₀ - d) →
    256 * (44 * 2^(t₀ + 4)) < k₀ → 10240 * t₀ ≤ k₀ → 5120 * a ≤ k₀ → 2560 * b₀ ≤ k₀ →
    0 < β → 0 < ν → 0 ≤ τ → τ ≤ 1 / 2 → 5120 * τ ≤ κ →
    κ * n ≤ k₀ → 2 * (n : ℝ) < (ν / 2 * (β * n))^2 →
    (∀ i, β * n ≤ (U i).card) →
    (∀ i, (2 * (q₀ + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * Fintype.card ↥(U i)) →
    (∀ i, ((a : ℝ) + 1) ≤ ε * Fintype.card ↥(U i)) →
    (univ.filter (fun v => label v = none)).card ≤ t₀ →
    (clusterIntergraph G label).edgeFinset.card ≤ 6 * k₀ →
    (∀ v, label v ≠ none → (∀ i, v ∉ U i) → 1024000 * (clusterIntergraph G label).degree v ≤ k₀) →
    E ⊆ (univ.biUnion U)ᶜ → (Pairwise fun i j => Disjoint (U i) (U j)) →
    (∀ i v, v ∈ U i → label v = some (index i)) → ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
    (∀ p < d, M p ≤ clusterPhaseGraph G U index E label chosen ∧ ∀ v, (M p).degree v ≤ 1) →
    ∃ (p : ℕ) (F : SimpleGraph V), p ≤ d ∧ F ≤ G ∧ h₀ ≤ 4 * (h₀ - p) ∧
      (ofSimpleGraph F).IsRegularOfDegree (h₀ - p) ∧ (ofSimpleGraph F).NoOddOverfull (h₀ - p) ∧
      ClusterAdaptivePhaseState U H A ε ν τ q (s + p) a P F ∧
      Relation.ReflTransGen ClusterPerfectMatchingDeletion G F ∧
      (∀ i < p, ((M i ⊓ F).edgeFinset).card ≤ c₁) ∧
      (p = d ∨ ClusterRefiningCut F U index (h₀ - p) b₀) := by
  intro n q₀ b₀ c₁ hI hJ hq hd hk₀ hkn hReserve hSampling hMarks hError hCut
    hβ hν hτ₀ hτ hRange hκ hOrder hCoreLower hBudget hRoom hMarked hInter hExceptional
    hE hDis hGroup hExc hClasses
  let Ready (p : ℕ) (F : SimpleGraph V) := ClusterAdaptivePhaseState U H A ε ν τ q (s + p) a P F ∧
    Relation.ReflTransGen ClusterPerfectMatchingDeletion G F
  have hInitial : Ready 0 G := ⟨by simpa only [Nat.add_zero] using hReady,.refl⟩
  have hNext (p : ℕ) (hp : p < d) (F : SimpleGraph V) (hFG : F ≤ G)
      (hFR : (ofSimpleGraph F).IsRegularOfDegree (h₀ - p))
      (hFN : (ofSimpleGraph F).NoOddOverfull (h₀ - p))
      (hFReady : Ready p F) (hNoCut : ¬ ClusterRefiningCut F U index (h₀ - p) b₀) :
      ∃ L : SimpleGraph V, L ≤ F ∧ Ready (p + 1) L ∧ ((M p ⊓ L).edgeFinset).card ≤ c₁ ∧
        (ofSimpleGraph L).IsRegularOfDegree (h₀ - (p+1)) ∧
        (ofSimpleGraph L).NoOddOverfull (h₀ - (p+1)) := by
    let h := h₀ - p
    let R := M p ⊓ F
    have hReserve' : k₀ ≤ 256 * h :=
      hReserve.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hp.le _))
    obtain ⟨hLarge,ha,hError',hMarks',hb⟩ :=
      cluster_phase_natural_margins k₀ h a t t₀ hReserve' hSampling hMarks hError hCut
    obtain ⟨⟨history,hValid,hResidual,hLoad⟩,hDeleted⟩ := hFReady
    have hExterior (i : I) (v : V) (hv : v ∈ U i) : (F.neighborFinset v \ U i).card ≤ a :=
      (Nat.le_add_left _ _).trans (hLoad i ⟨v,hv⟩)
    have hFDegree (v : V) : F.degree v = h := (degree_ofSimpleGraph F v).symm.trans (hFR v)
    have hMin (i : I) (v : ↥(U i)) : h - a ≤ (F.induce (U i : Set V)).degree v := by
      have he : (F.induce (U i : Set V)).degree v + (F.neighborFinset v.val \ U i).card = h := by
        have he' := cluster_core_degree_add_exterior F (U i) v
        rw [hFDegree] at he'
        convert he' using 3
      exact Nat.sub_le_of_le_add (he.symm.le.trans (Nat.add_le_add_left (hExterior i v.val v.property) _))
    have hRoom' (i : I) (v : ↥(U i)) :
        (((univ.filter fun j => v ∈ (history i).omitted j).card : ℕ) : ℝ) + 1 ≤ ε * Fintype.card ↥(U i) := by
      have hCount := (Nat.le_add_right _ _).trans (hLoad i v)
      have hCountR : (((univ.filter fun j => v ∈ (history i).omitted j).card : ℕ) : ℝ) ≤ a := by
        exact_mod_cast hCount
      exact (add_le_add_left hCountR _).trans (hRoom i)
    have hInterLe : clusterIntergraph F label ≤ clusterIntergraph G label :=
      fun _ _ he => ⟨hFG he.1,he.2⟩
    have hInter' : (F.edgeFinset.filter fun e =>
        label (endpoints e).1 ≠ none ∧ label (endpoints e).2 ≠ none ∧
        label (endpoints e).1 ≠ label (endpoints e).2).card ≤ 6 * k₀ := by
      rw [← cluster_intergraph_edgeFinset]
      exact (card_le_card (edgeFinset_mono hInterLe)).trans hInter
    have hBoundary := cluster_boundary_margin_of_phase_budgets F U label index k₀ h a t₀
      hReserve' hError' hMarks' hMarked hGroup hExterior (fun v hv hOut =>
        (Nat.mul_le_mul_left _ ((clusterIntergraph F label).degree_le_of_le hInterLe)).trans
          (hExceptional v hv hOut))
    obtain ⟨hRF,hR,hRGroup,hAcross⟩ := cluster_phase_class_residual_hypotheses G F (M p)
      U index E label chosen hE hGroup (hClasses p hp).1 (hClasses p hp).2
    have hCore (i : I) :
        2 * t + 4 + 2 * q₀ < (U i).card ∧ (∀ v, h - a ≤ (F.induce (U i : Set V)).degree v) ∧
        τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10 ∧ (h : ℝ) + b₀ < (ν / 2 * (U i).card)^2 := by
      have hkpos : 0 < k₀ := Nat.zero_lt_of_lt hSampling
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hkpos.trans_le hkn
      have hOrderPos : 0 < (U i).card := by exact_mod_cast (mul_pos hβ hnpos).trans_le (hCoreLower i)
      have : Nonempty ↥(U i) := (Fintype.card_pos_iff).mp (by simpa only [Fintype.card_coe] using hOrderPos)
      have hOrder' := cluster_phase_core_order_margin (F.induce (U i : Set V))
        h a t t₀ (hMin i) hError' hb
      have hhpow : 0 < (2 : ℕ)^(t₀+4) := by positivity
      have hTwo : 2 ≤ h :=
        (by decide : 2 ≤ 44 * 1).trans
          ((Nat.mul_le_mul_left 44 (Nat.succ_le_of_lt hhpow)).trans hLarge.le)
      have hGeom := cluster_phase_real_margins n k₀ h b₀ (U i).card κ β ν τ hβ hν hκ hReserve'
        hTwo ((Nat.sub_le h₀ p).trans (hk₀.trans hkn))
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans hb)
        (hCoreLower i) (card_le_univ _) hRange hτ₀ hOrder
      have hCard : Fintype.card (↑(U i) : Set V) = (U i).card :=
        Fintype.card_of_finset' (U i) (fun _ => Iff.rfl)
      rw [hCard] at hOrder'
      exact ⟨hOrder',hMin i,hGeom⟩
    obtain ⟨N,hNG,hPerfect,hLoss,hAdvance,hRegNext,hNoNext⟩ :=
      lemma523_with_adaptive_prefixes F R label U index h k₀ a t t₀ ν τ ε hν hτ H A q (s+p)
        (by omega) P history hValid hResidual hI hJ hLarge ((Nat.sub_le _ _).trans hk₀)
        (hReserve'.trans (by omega)) ha hb hFR hFN hMarked hInter' hRF hR hRGroup hAcross
        hDis hGroup hExc hBoundary (cluster_majority_agreement_of_no_refining_cut F U index h b₀ hNoCut)
        hCore hBudget hRoom'
    obtain ⟨K,hK,_,hRemain,hLoadNext⟩ :=
      cluster_adaptive_advance_preserves_omission_budget F N hNG U H A ε ν τ q (s+p) P
        history (fun _ => a) hLoad hAdvance
    let L := F \ N
    have hEq : ofSimpleGraph L = (ofSimpleGraph F).subtractCopies (ofSimpleGraph N) :=
      ofSimpleGraph_sdiff_eq_subtract F N
    have hNew : ClusterAdaptivePhaseState U H A ε ν τ q (s + (p + 1)) a P L := by
      rw [← Nat.add_assoc]
      refine ⟨K,hK,?_,?_⟩
      · intro i
        have he := hRemain i
        rw [← hEq] at he
        convert he using 1
      · intro i v
        convert hLoadNext i v using 4
        all_goals congr!
    have h' : h - 1 = h₀ - (p+1) := by dsimp [h]; omega
    have hLoss' : ((M p ⊓ F).edgeFinset \ N.edgeFinset).card ≤ c₁ := by
      convert hLoss using 3
      all_goals congr!
    have hTrace : Ready (p + 1) L := ⟨hNew,hDeleted.tail ⟨N,hNG,hPerfect,rfl⟩⟩
    refine ⟨L,(fun _ _ he => he.1),hTrace,?_,?_,?_⟩
    · have hEdges : (M p ⊓ L).edgeFinset = (M p ⊓ F).edgeFinset \ N.edgeFinset := by
        convert cluster_class_after_matching_deletion (M p) F N using 1
      have he := hLoss'
      rw [← hEdges] at he
      convert he using 2
      all_goals congr!
    · rw [h',← hEq] at hRegNext
      convert hRegNext using 1
    · rw [h',← hEq] at hNoNext
      convert hNoNext using 1

  obtain ⟨p,F,hpd,hFG,hFR,hFN,hValid,hPrev,hEnd⟩ :=
    exists_cluster_phase_run G U index h₀ b₀ d c₁ M hReg hNo Ready hInitial hNext
  exact ⟨p,F,hpd,hFG,cluster_phase_degree_reserve h₀ p (h₀-p) (hpd.trans hd)
    (Nat.sub_add_cancel (by omega)),hFR,hFN,hValid.1,hValid.2,hPrev,hEnd⟩

end OverfullWork.ChenShan
