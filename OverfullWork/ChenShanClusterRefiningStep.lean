module

public import OverfullWork.ChenShanClusterPhaseRestart
public import OverfullWork.ChenShanClusterFinalCoverage

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V]

/-- Recording the new shore at the front of the label strictly
increases the number of occupied groups if an old group is split. -/
theorem cluster_list_group_count_increases [Fintype I]
    (index : I → List Bool) (side : I → Bool)
    (hSplit : ∃ i j, index i = index j ∧ side i ≠ side j) :
    (univ.image index).card < (univ.image (fun i => side i :: index i)).card := by
  let f (p : List Bool × Bool) := p.2 :: p.1
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (List.cons.inj h).2 (List.cons.inj h).1
  have he : (univ.image (fun i => (index i,side i))).image f =
      univ.image (fun i => side i :: index i) := by
    rw [image_image]
    rfl
  rw [← he,card_image_of_injective _ hf]
  convert cluster_core_group_count_increases index side hSplit using 1
  all_goals congr!

omit [Fintype V] in
/-- Adding marks to the same split can only remove intercluster
edges. The group labels of surviving vertices agree before and
after the extra marking. -/
theorem cluster_intergraph_refine_more_marks (G : SimpleGraph V) (label : V → Option (List Bool))
    (X W Z : Finset V) :
    clusterIntergraph G (refineClusterLabels label X (Z ∪ W)) ≤
      clusterIntergraph G (refineClusterLabels label X W) := by
  intro x y hxy
  obtain ⟨he,hx,hy,hne⟩ := hxy
  have hNotX : x ∉ Z ∪ W := fun hx' => hx (by simp [refineClusterLabels,hx'])
  have hNotY : y ∉ Z ∪ W := fun hy' => hy (by simp [refineClusterLabels,hy'])
  simp only [mem_union,not_or] at hNotX hNotY
  have heX : refineClusterLabels label X (Z ∪ W) x = refineClusterLabels label X W x := by
    simp [refineClusterLabels,hNotX.1,hNotX.2]
  have heY : refineClusterLabels label X (Z ∪ W) y = refineClusterLabels label X W y := by
    simp [refineClusterLabels,hNotY.1,hNotY.2]
  rw [heX] at hx
  rw [heY] at hy
  rw [heX,heY] at hne
  exact ⟨he,hx,hy,hne⟩

set_option maxHeartbeats 1200000 in
/-- The actual refinement in Proposition 5.24. First move the
minority core vertex, if present, then mark the exceptional
vertices exceeding the paper's intercluster threshold. The new
state satisfies the marking and intercluster budgets. -/
theorem exists_cluster_refinement_of_cut [Fintype I]
    (G : SimpleGraph V) (U : I → Finset V) (index : I → List Bool)
    (history : List (Finset V × Finset V)) (X : Finset V) (k₀ : ℕ)
    (hI : Fintype.card I ≤ 4)
    (hCount : history.length + 1 ≤ (univ.image index).card)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hLabels : ∀ i v, v ∈ U i → clusterLabelsAfter history v = some (index i))
    (hCore : ∀ i, 2 ≤ (U i).card)
    (hNear : (∑ i, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hSplit : ∃ i j, index i = index j ∧ ¬ (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X))
    (hCuts : ∀ p ∈ history, (ofSimpleGraph G).cutSize p.1 ≤ 2 * k₀)
    (hNewCut : (ofSimpleGraph G).cutSize X ≤ 2 * k₀)
    (hOldMarks : ∀ p ∈ history, p.2.card ≤ 12 * 1024000 + 1) :
    let W := univ.biUnion (fun i => coreMinority (U i) X)
    let U' (i : I) := U i \ coreMinority (U i) X
    let index' (i : I) := decide (coreMajorityIn (U i) X) :: index i
    ∃ marks : Finset V,
      let next := (X,marks) :: history
      next.length + 1 ≤ (univ.image index').card ∧ next.length ≤ 3 ∧
      (univ.image index).card < (univ.image index').card ∧ W.card ≤ 1 ∧
      (∀ i, U' i ⊆ U i ∧ (U' i).Nonempty ∧ ((U i) \ (U' i)).card ≤ 1) ∧
      (∀ i v, v ∈ U' i → clusterLabelsAfter next v = some (index' i)) ∧
      (∀ p ∈ next, (ofSimpleGraph G).cutSize p.1 ≤ 2 * k₀) ∧
      (∀ p ∈ next, p.2.card ≤ 12 * 1024000 + 1) ∧
      (clusterIntergraph G (clusterLabelsAfter next)).edgeFinset.card ≤ 6 * k₀ ∧
      (univ.filter (fun v => clusterLabelsAfter next v = none)).card ≤ 40960020 ∧
      ∀ v, clusterLabelsAfter next v ≠ none → (∀ i, v ∉ U' i) →
        1024000 * (clusterIntergraph G (clusterLabelsAfter next)).degree v ≤ k₀ := by
  intro W U' index'
  let label := clusterLabelsAfter history
  let mid := (X,W) :: history
  let Z := ((univ.biUnion U)ᶜ : Finset V).filter fun v =>
    k₀ < 1024000 * (clusterIntergraph G (clusterLabelsAfter mid)).degree v
  let next := (X,Z ∪ W) :: history
  have hGrowth : (univ.image index).card < (univ.image index').card := by
    apply cluster_list_group_count_increases index (fun i => decide (coreMajorityIn (U i) X))
    obtain ⟨i,j,hij,hDiff⟩ := hSplit
    refine ⟨i,j,hij,?_⟩
    intro h
    exact hDiff (by simpa only [decide_eq_decide] using h)
  have hCount' : next.length + 1 ≤ (univ.image index').card := by
    have hh : next.length = history.length + 1 := rfl
    omega
  have hLength : next.length ≤ 3 := by
    have hUpper : (univ.image index').card ≤ Fintype.card I := card_image_le.trans_eq card_univ
    omega
  have hAway (i : I) : Disjoint Z (U i) := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    exact (mem_compl.mp (mem_filter.mp hv).1) (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  obtain ⟨hW,hTrim⟩ := cluster_trim_cores_at_refining_cut U X Z label index hDis hAway hLabels hCore hNear
  have hCuts' (A : Finset V) (p : Finset V × Finset V) (hp : p ∈ (X,A) :: history) :
      (ofSimpleGraph G).cutSize p.1 ≤ 2 * k₀ := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hNewCut
    · exact hCuts p hp'
  have hMid : (clusterIntergraph G (clusterLabelsAfter mid)).edgeFinset.card ≤ 6 * k₀ :=
    cluster_intergraph_card_le_six G mid k₀ hLength (fun p hp => ⟨G,le_rfl,hCuts' W p hp⟩)
  have hZ : Z.card ≤ 12 * 1024000 := by
    apply le_trans (card_le_card (show Z ⊆ univ.filter _ from ?_))
      (cluster_marks_per_refinement G (clusterLabelsAfter mid) k₀ hMid)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hMark (p : Finset V × Finset V) (hp : p ∈ next) : p.2.card ≤ 12 * 1024000 + 1 := by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (card_union_le _ _).trans (Nat.add_le_add hZ hW)
    · exact hOldMarks p hp'
  have hMono : clusterIntergraph G (clusterLabelsAfter next) ≤ clusterIntergraph G (clusterLabelsAfter mid) :=
    cluster_intergraph_refine_more_marks G label X W Z
  refine ⟨Z ∪ W,hCount',hLength,hGrowth,hW,?_,fun i v hv => (hTrim i).2 v hv,hCuts' (Z ∪ W),hMark,
    (card_le_card (edgeFinset_mono hMono)).trans hMid,cluster_total_marked_le_t₀ next hLength hMark,?_⟩
  · intro i
    refine ⟨sdiff_subset,(hTrim i).1,?_⟩
    have hRemoved : U i \ U' i ⊆ W := by
      intro v hv
      obtain ⟨hvU,hvOut⟩ := mem_sdiff.mp hv
      have hvMinor : v ∈ coreMinority (U i) X := by
        by_contra hn
        exact hvOut (mem_sdiff.mpr ⟨hvU,hn⟩)
      exact mem_biUnion.mpr ⟨i,mem_univ _,hvMinor⟩
    exact (card_le_card hRemoved).trans hW
  · intro v hv hvOut
    have hvMark : v ∉ Z ∪ W := fun h => hv ((cluster_unlabelled_iff_marked next v).mpr
      ⟨(X,Z ∪ W),List.mem_cons_self,h⟩)
    have hvOld : v ∈ ((univ.biUnion U)ᶜ : Finset V) := by
      apply mem_compl.mpr
      intro hu
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
      by_cases hm : v ∈ coreMinority (U i) X
      · exact hvMark (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hm⟩))
      · exact hvOut i (mem_sdiff.mpr ⟨hi,hm⟩)
    have hvThreshold : 1024000 * (clusterIntergraph G (clusterLabelsAfter mid)).degree v ≤ k₀ :=
      not_lt.mp (fun h => hvMark (mem_union_left _ (mem_filter.mpr ⟨hvOld,h⟩)))
    exact (Nat.mul_le_mul_left _ ((clusterIntergraph G (clusterLabelsAfter next)).degree_le_of_le
      hMono)).trans hvThreshold

end OverfullWork.ChenShan
