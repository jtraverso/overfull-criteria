module

public import OverfullWork.ChenShanClusterRestartSchedule

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2400 in
/-- Construct the phase palette and run Lemma 5.23. If the palette is
exhausted, charge all unassigned edges. Otherwise return a cut with
the original frame labels and preserve the reserve for refinement. -/
theorem ClusterRefinementFrame.run_phase {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4)
    (h a t t₀ N₀ : ℕ) (ht₀ : 40960020 ≤ t₀) (κ β ε ν σ : ℝ) (hβ : 0 < β) (hν : 0 < ν)
    (hσ : 0 ≤ σ) (hσHalf : σ ≤ 1 / 2) (hRange : 5120 * σ ≤ κ)
    (hDensity : κ * Fintype.card V ≤ k₀) (hOrder : k₀ ≤ Fintype.card V)
    (hh : h ≤ k₀) (hRetained : k₀ ≤ 4 ^ S.history.length * h)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h) (hNo : (ofSimpleGraph G).NoOddOverfull h)
    (hCore : ∀ i, β * Fintype.card V ≤ (S.core i).card)
    (hExc : ((univ.biUnion S.core)ᶜ : Finset V).card ≤ t)
    (hBudget : ∀ i, ClusterUniformPhaseBudget β ν ε σ t₀ N₀
      (Fintype.card V) k₀ a t (S.core i).card)
    (H A : ∀ i, SimpleGraph ↥(S.core i))
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν σ (3 * h / 4))
    (hReady : ClusterAdaptivePhaseState S.core H A ε ν σ (3 * h / 4) 0 a P G) :
    let q₀ := 4096 * (t₀ + 6)
    let b₀ := 2 * (t + t₀ + q₀ + 30)
    let c₁ := 2 * q₀ + 4 * 135720
    let d := 3 * h / 4
    ∃ (p : ℕ) (F : SimpleGraph V), p ≤ d ∧ F ≤ G ∧ h ≤ 4 * (h - p) ∧
      (ofSimpleGraph F).IsRegularOfDegree (h - p) ∧ (ofSimpleGraph F).NoOddOverfull (h - p) ∧
      ClusterAdaptivePhaseState S.core H A ε ν σ d p a P F ∧
      Relation.ReflTransGen ClusterPerfectMatchingDeletion G F ∧
      ((p = d ∧ ∃ assign : ↥((univ.biUnion S.core)ᶜ : Finset V) → I,
        (clusterUnassignedEdges F S.core assign).card ≤ (256 * (c₁ + 6 + t₀)) * (h - p)) ∨
        ClusterRefiningCut F S.core S.index (h - p) b₀) := by
  intro q₀ b₀ c₁ d
  let i₀ : I := Classical.choice inferInstance
  have B := hBudget i₀
  have hFinalDegree := cluster_full_phase_degree_budget S.history.length h k₀
    (S.history_length_le_three hI) hRetained
  have hGlobalDegree : k₀ ≤ 256 * h :=
    hFinalDegree.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  obtain ⟨hLarge,_,ha,hMarkedSize,hb⟩ := cluster_phase_natural_margins k₀ h a t t₀
    hGlobalDegree B.sampling B.marked B.exterior B.cut
  have hDegree (v : V) : G.degree v = h := (degree_ofSimpleGraph G v).symm.trans (hReg v)
  have hExterior (i : I) (v : V) (hv : v ∈ S.core i) :
      (G.neighborFinset v \ S.core i).card ≤ a :=
    (hReady.core_expansion_and_exterior (Nat.zero_le _) i).2 ⟨v,hv⟩
  have hOutside := cluster_boundary_margin_of_phase_budgets G S.core (clusterLabelsAfter S.history)
    S.index k₀ h a t₀ hGlobalDegree ha hMarkedSize ((S.marked_budget hI).trans ht₀) S.group_of_core
    hExterior S.exceptional_threshold
  have hExcSmall : 10 * t ≤ h := by omega
  have hhPos : 0 < h := Nat.zero_lt_of_lt hLarge
  obtain ⟨label,index,hJ,hVal,hGroup,_,hNone,hInterGraph⟩ :=
    S.exists_occupied_reindexing hI h t hhPos hExcSmall hDegree hExc
      (by intro v hv; convert hOutside v hv using 2; congr!)
  have hMark : (univ.filter (fun v => label v = none)).card ≤ t₀ := by
    have he : (univ.filter (fun v => label v = none)) =
        univ.filter (fun v => clusterLabelsAfter S.history v = none) := by
      ext v
      simp only [mem_filter,hNone v]
    rw [he]
    exact (S.marked_budget hI).trans ht₀
  have hExceptional (v : V) (hv : label v ≠ none) (hout : ∀ i, v ∉ S.core i) :
      1024000 * (clusterIntergraph G label).degree v ≤ k₀ := by
    have he := S.exceptional_threshold v ((hNone v).not.mp hv) hout
    convert he using 2
    have hDegreeEq := congrArg (fun Q : SimpleGraph V => Q.degree v) hInterGraph
    convert hDegreeEq using 1
  have hOutside' := cluster_boundary_margin_of_phase_budgets G S.core label index
    k₀ h a t₀ hGlobalDegree ha hMarkedSize hMark hGroup hExterior hExceptional
  let E : Finset V := ((univ.biUnion S.core)ᶜ : Finset V).filter (fun v => label v ≠ none)
  have hE : E ⊆ (univ.biUnion S.core)ᶜ := filter_subset _ _
  have hElabels (v : V) (hv : v ∈ E) : ∃ i, label v = some (index i) := by
    apply cluster_unmarked_has_core G S.core index label h t hhPos hExcSmall hDegree hGroup hExc
    · intro w hw
      convert hOutside' w hw using 2
    · exact (mem_filter.mp hv).2
  have hDisE (i : I) : Disjoint E (S.core i) := by
    refine disjoint_left.mpr (fun v hv hvi => ?_)
    exact (mem_compl.mp (hE hv)) (mem_biUnion.mpr ⟨i,mem_univ _,hvi⟩)
  have hCoreNbr (i : I) (v : V) (hv : v ∈ S.core i) :
      h - 3 * h / 4 ≤ (G.neighborFinset v ∩ S.core i).card := by
    have he := card_inter_add_card_sdiff (G.neighborFinset v) (S.core i)
    rw [card_neighborFinset_eq_degree,hDegree] at he
    have hExt := hExterior i v hv
    omega
  obtain ⟨chosen,M,_,hClasses,hCover⟩ := exists_numbered_cluster_phase_classes
    G S.core index E label hElabels hI h (fun v => (hDegree v).le) hDisE S.disjoint_cores hCoreNbr
  have hBudget' (i : I) :
      (2 * (q₀ + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * Fintype.card ↥(S.core i) := by
    have hi : Fintype.card I - 1 ≤ 3 := by omega
    rw [Fintype.card_coe]
    exact le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.add_le_add_left hi (q₀+t)))
      (hBudget i).omission
  have hRoom (i : I) : (a : ℝ) + 1 ≤ ε * Fintype.card ↥(S.core i) := by
    rw [Fintype.card_coe]
    exact (hBudget i).room
  have hInter : (clusterIntergraph G label).edgeFinset.card ≤ 6 * k₀ := by
    rw [hInterGraph]
    exact S.intercluster_budget hI
  obtain ⟨p,F,hp,hFG,hRemain,hFReg,hFNo,hState,hDeleted,hLoss,hEnd⟩ :=
    exists_cluster_adaptive_phase_run G S.core index label E chosen M h k₀ a t t₀ d
      κ β ε ν σ H A d 0 P hReady hReg hNo hI hJ (by simp) le_rfl hh hOrder hFinalDegree
      B.sampling B.marked B.exterior B.cut hβ hν hσ hσHalf hRange hDensity B.cut_scale
      hCore hBudget' hRoom hMark hInter hExceptional hE S.disjoint_cores hGroup hExc hClasses
  refine ⟨p,F,hp,hFG,hRemain,hFReg,hFNo,by simpa only [Nat.zero_add] using hState,hDeleted,?_⟩
  rcases hEnd with hDone | ⟨X,hOdd,hSize,i,j,hEq,hSplit⟩
  · refine Or.inl ⟨hDone,clusterFinalAssignment (univ.biUnion S.core)ᶜ label chosen,?_⟩
    have hDeg : ∀ v, F.degree v ≤ k₀ := fun v =>
      ((degree_ofSimpleGraph F v).symm.trans (hFReg v)).le.trans ((Nat.sub_le _ _).trans hh)
    have hIF : clusterIntergraph F label ≤ clusterIntergraph G label := fun _ _ he => ⟨hFG he.1,he.2⟩
    have hIFcount := (card_le_card (edgeFinset_mono hIF)).trans hInter
    have hR : k₀ ≤ 256 * (h - p) :=
      hFinalDegree.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hp _))
    have hd : d ≤ k₀ := by dsimp [d]; omega
    exact cluster_completed_phase_incidence_cover G F hFG S.core index label hGroup
      k₀ (h-p) t₀ d c₁ hDeg hMark hIFcount hR hd chosen M hCover
      (fun i hi => hLoss i (hDone.symm ▸ hi))
  · exact Or.inr ⟨X,hOdd,hSize,i,j,(hVal i).symm.trans ((congrArg Subtype.val hEq).trans (hVal j)),hSplit⟩

end OverfullWork.ChenShan
