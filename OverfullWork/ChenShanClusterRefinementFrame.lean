module

public import OverfullWork.ChenShanClusterRefiningStep
public import OverfullWork.ChenShanOccupiedClusterLabels

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- The data preserved between phases of Proposition 5.24.
Previously recorded cuts and marks remain bounded in the current
graph, even when matchings have been deleted since recording them. -/
structure ClusterRefinementFrame (G : SimpleGraph V) (I : Type*) [Fintype I] (k₀ : ℕ) where
  core : I → Finset V
  index : I → List Bool
  history : List (Finset V × Finset V)
  disjoint_cores : Pairwise fun i j => Disjoint (core i) (core j)
  group_of_core : ∀ i v, v ∈ core i → clusterLabelsAfter history v = some (index i)
  group_count : history.length + 1 ≤ (univ.image index).card
  cut_budget : ∀ p ∈ history, (ofSimpleGraph G).cutSize p.1 ≤ 2 * k₀
  marking_budget : ∀ p ∈ history, p.2.card ≤ 12 * 1024000 + 1
  exceptional_threshold : ∀ v, clusterLabelsAfter history v ≠ none → (∀ i, v ∉ core i) →
    1024000 * (clusterIntergraph G (clusterLabelsAfter history)).degree v ≤ k₀

namespace ClusterRefinementFrame

/-- Initially every vertex has the empty label and one group is
occupied by all cores. -/
noncomputable def initial [Nonempty I]
    (G : SimpleGraph V) (k₀ : ℕ) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) :
    ClusterRefinementFrame G I k₀ where
  core := U
  index := fun _ => []
  history := []
  disjoint_cores := hDis
  group_of_core := fun _ _ _ => rfl
  group_count := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨[],mem_image_of_mem _ (mem_univ i)⟩)
  cut_budget := by simp
  marking_budget := by simp
  exceptional_threshold := by
    intro v _ _
    have hz : (clusterIntergraph G (clusterLabelsAfter [])).neighborFinset v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact ((mem_neighborFinset (clusterIntergraph G (clusterLabelsAfter [])) v w).mp hw).2.2.2 rfl
    rw [← card_neighborFinset_eq_degree,hz,card_empty,mul_zero]
    exact Nat.zero_le _

/-- Deleting edges between refinements preserves every budget
of the current frame. -/
noncomputable def restrict {G F : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hFG : F ≤ G) : ClusterRefinementFrame F I k₀ where
  core := S.core
  index := S.index
  history := S.history
  disjoint_cores := S.disjoint_cores
  group_of_core := S.group_of_core
  group_count := S.group_count
  cut_budget := fun p hp => (cluster_recorded_cut_mono F G hFG p.1).trans (S.cut_budget p hp)
  marking_budget := S.marking_budget
  exceptional_threshold := by
    intro v hv hOut
    have hSub : clusterIntergraph F (clusterLabelsAfter S.history) ≤
        clusterIntergraph G (clusterLabelsAfter S.history) := fun _ _ he => ⟨hFG he.1,he.2⟩
    exact (Nat.mul_le_mul_left _ ((clusterIntergraph F (clusterLabelsAfter S.history)).degree_le_of_le hSub)).trans
      (S.exceptional_threshold v hv hOut)

theorem history_length_le_three {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4) : S.history.length ≤ 3 := by
  have hUpper : (univ.image S.index).card ≤ Fintype.card I := card_image_le.trans_eq card_univ
  have hLower := S.group_count
  omega

theorem intercluster_budget {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4) :
    (clusterIntergraph G (clusterLabelsAfter S.history)).edgeFinset.card ≤ 6 * k₀ :=
  cluster_intergraph_card_le_six G S.history k₀ (S.history_length_le_three hI)
    (fun p hp => ⟨G,le_rfl,S.cut_budget p hp⟩)

theorem marked_budget {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4) :
    (univ.filter (fun v => clusterLabelsAfter S.history v = none)).card ≤ 40960020 :=
  cluster_total_marked_le_t₀ S.history (S.history_length_le_three hI) S.marking_budget

set_option maxHeartbeats 1300000 in
/-- Update the frame using one refining cut. The number of groups
strictly increases and the number of vertices outside all cores
grows by at most one. -/
theorem exists_refinement {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4) (X : Finset V)
    (hCore : ∀ i, 2 ≤ (S.core i).card)
    (hNear : (∑ i, min (ordinaryCoreShore (S.core i) X).card
      (ordinaryCoreShore (S.core i) X)ᶜ.card) ≤ 1)
    (hSplit : ∃ i j, S.index i = S.index j ∧
      ¬ (coreMajorityIn (S.core i) X ↔ coreMajorityIn (S.core j) X))
    (hCut : (ofSimpleGraph G).cutSize X ≤ 2 * k₀) :
    ∃ T : ClusterRefinementFrame G I k₀,
      T.history.length = S.history.length + 1 ∧
      (univ.image S.index).card < (univ.image T.index).card ∧
      (∀ i, T.core i ⊆ S.core i ∧ (T.core i).Nonempty ∧ (S.core i \ T.core i).card ≤ 1) ∧
      ((univ.biUnion T.core)ᶜ : Finset V).card ≤ ((univ.biUnion S.core)ᶜ : Finset V).card + 1 := by
  obtain ⟨marks,hCount,_,hGrowth,hW,hTrim,hLabels,hCuts,hMark,_,_,hThreshold⟩ :=
    exists_cluster_refinement_of_cut G S.core S.index S.history X k₀ hI S.group_count S.disjoint_cores
      S.group_of_core hCore hNear hSplit S.cut_budget hCut S.marking_budget
  let U (i : I) := S.core i \ coreMinority (S.core i) X
  let W := univ.biUnion (fun i => coreMinority (S.core i) X)
  let T : ClusterRefinementFrame G I k₀ :=
    { core := U
      index := fun i => decide (coreMajorityIn (S.core i) X) :: S.index i
      history := (X,marks) :: S.history
      disjoint_cores := fun i j hij => (S.disjoint_cores hij).mono sdiff_subset sdiff_subset
      group_of_core := hLabels
      group_count := hCount
      cut_budget := hCuts
      marking_budget := hMark
      exceptional_threshold := hThreshold }
  have hOutside : ((univ.biUnion U)ᶜ : Finset V) ⊆ (univ.biUnion S.core)ᶜ ∪ W := by
    intro v hv
    by_cases h : v ∈ (univ.biUnion S.core)ᶜ
    · exact mem_union_left _ h
    · have he : v ∈ univ.biUnion S.core := not_not.mp (mem_compl.not.mp h)
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      have hMinor : v ∈ coreMinority (S.core i) X := by
        by_contra hn
        exact (mem_compl.mp hv) (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,hn⟩⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hMinor⟩)
  exact ⟨T,rfl,hGrowth,hTrim,
    (card_le_card hOutside).trans ((card_union_le _ _).trans (Nat.add_le_add_left hW _))⟩

/-- Apply the core localization lemma to a phase interruption.
The current degree and cut budget also bound the new recorded cut
by twice the starting degree. -/
theorem phase_cut_geometry {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀)
    (h a b : ℕ) (hh : 0 < h) (hk₀ : h ≤ k₀) (ha : 10 * a ≤ h) (hb : 10 * b ≤ h)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1 / 2)
    (hMin : ∀ i v, h - a ≤ (G.induce (S.core i : Set V)).degree v)
    (hExp : ∀ i, KLOS.ExpandsInside (G.induce (S.core i : Set V)) ν τ univ)
    (hRange : ∀ i, τ * (S.core i).card ≤ (h : ℝ) / 10)
    (hScale : ∀ i, (h : ℝ) + b < (ν * (S.core i).card)^2)
    (hCut : ClusterRefiningCut G S.core S.index h b) :
    ∃ X : Finset V,
      (∑ i, min (ordinaryCoreShore (S.core i) X).card
        (ordinaryCoreShore (S.core i) X)ᶜ.card) ≤ 1 ∧
      (∃ i j, S.index i = S.index j ∧
        ¬ (coreMajorityIn (S.core i) X ↔ coreMajorityIn (S.core j) X)) ∧
      (ofSimpleGraph G).cutSize X ≤ 2 * k₀ := by
  obtain ⟨X,_,hSmall,hSplit⟩ := hCut
  have hNear := ordinary_core_cut_localization (ofSimpleGraph G) univ S.core
    (fun i => G.induce (S.core i : Set V)) (fun i _ j _ he => S.disjoint_cores he)
    (fun i _ x y hxy => by
      change 0 < (if s(x.val,y.val) ∈ G.edgeSet then 1 else 0)
      have he : s(x.val,y.val) ∈ G.edgeSet := (mem_edgeSet (G := G)).mpr hxy
      simp [he])
    h a b hh ha hb ν τ hν hτ (fun i _ v => by convert hMin i v using 2)
    (fun i _ => by convert hExp i using 1)
    (fun i _ => hRange i) (fun i _ => hScale i) X hSmall
  have hb' : b ≤ h := (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans hb
  exact ⟨X,hNear,hSplit,hSmall.trans (by omega)⟩

/-- Apply the core localization lemma to a phase interruption.
The current degree and cut budget also bound the new recorded cut
by twice the starting degree. -/
theorem exists_refinement_at_phase_cut {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4)
    (h a b : ℕ) (hh : 0 < h) (hk₀ : h ≤ k₀) (ha : 10 * a ≤ h) (hb : 10 * b ≤ h)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1 / 2)
    (hCore : ∀ i, 2 ≤ (S.core i).card)
    (hMin : ∀ i v, h - a ≤ (G.induce (S.core i : Set V)).degree v)
    (hExp : ∀ i, KLOS.ExpandsInside (G.induce (S.core i : Set V)) ν τ univ)
    (hRange : ∀ i, τ * (S.core i).card ≤ (h : ℝ) / 10)
    (hScale : ∀ i, (h : ℝ) + b < (ν * (S.core i).card)^2)
    (hCut : ClusterRefiningCut G S.core S.index h b) :
    ∃ T : ClusterRefinementFrame G I k₀,
      T.history.length = S.history.length + 1 ∧
      (univ.image S.index).card < (univ.image T.index).card ∧
      (∀ i, T.core i ⊆ S.core i ∧ (T.core i).Nonempty ∧ (S.core i \ T.core i).card ≤ 1) ∧
      ((univ.biUnion T.core)ᶜ : Finset V).card ≤ ((univ.biUnion S.core)ᶜ : Finset V).card + 1 := by
  obtain ⟨X,hNear,hSplit,hSize⟩ := S.phase_cut_geometry h a b hh hk₀ ha hb ν τ
    hν hτ hMin hExp hRange hScale hCut
  exact S.exists_refinement hI X hCore hNear hSplit hSize

/-- Reindex the frame by the finite set of occupied core labels.
Every unmarked vertex belongs to a group with a core, so this
preserves the intercluster graph and every core label. -/
theorem exists_occupied_reindexing {G : SimpleGraph V} {k₀ : ℕ}
    (S : ClusterRefinementFrame G I k₀) (hI : Fintype.card I ≤ 4)
    (h t : ℕ) (hh : 0 < h) (ht : 10 * t ≤ h)
    (hDegree : ∀ v, G.degree v = h) (hExc : ((univ.biUnion S.core)ᶜ : Finset V).card ≤ t)
    (hOutside : ∀ v, clusterLabelsAfter S.history v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => clusterLabelsAfter S.history w ≠ clusterLabelsAfter S.history v),
        (ofSimpleGraph G).mult s(v,w)) ≤ h) :
    let occupied := @Finset.image I (List Bool) (Classical.decEq _) S.index univ
    ∃ label : V → Option ↥occupied, ∃ index : I → ↥occupied,
      Fintype.card ↥occupied ≤ 4 ∧
      (∀ i, (index i).val = S.index i) ∧
      (∀ i v, v ∈ S.core i → label v = some (index i)) ∧
      (∀ x y, label x = label y ↔ clusterLabelsAfter S.history x = clusterLabelsAfter S.history y) ∧
      (∀ v, label v = none ↔ clusterLabelsAfter S.history v = none) ∧
      clusterIntergraph G label = clusterIntergraph G (clusterLabelsAfter S.history) := by
  dsimp only
  let old := clusterLabelsAfter S.history
  let label (v : V) := reindexOccupiedCluster S.index (old v)
  let index (i : I) : ↥(@Finset.image I (List Bool) (Classical.decEq _) S.index univ) :=
    ⟨S.index i,@mem_image_of_mem I (List Bool) (Classical.decEq _) univ S.index i (mem_univ i)⟩
  have hOcc (v : V) (hv : old v ≠ none) : ∃ i, old v = some (S.index i) := by
    apply cluster_unmarked_has_core G S.core S.index old h t hh ht hDegree S.group_of_core hExc _ v hv
    intro w hw
    convert hOutside w hw using 2
    congr!
  have hSame := reindex_occupied_cluster_eq_iff S.index old hOcc
  have hNone := reindex_occupied_cluster_none_iff S.index old hOcc
  refine ⟨label,index,(occupied_cluster_label_count S.index).trans hI,fun _ => rfl,
    ?_,hSame,hNone,?_⟩
  · intro i v hv
    have h := S.group_of_core i v hv
    change old v = some (S.index i) at h
    change reindexOccupiedCluster S.index (old v) = _
    rw [h,reindex_occupied_cluster_some]
  · ext x y
    change G.Adj x y ∧ label x ≠ none ∧ label y ≠ none ∧ label x ≠ label y ↔
      G.Adj x y ∧ old x ≠ none ∧ old y ≠ none ∧ old x ≠ old y
    exact and_congr_right' (and_congr (hNone x).not (and_congr (hNone y).not (hSame x y).not))

end ClusterRefinementFrame
end OverfullWork.ChenShan
