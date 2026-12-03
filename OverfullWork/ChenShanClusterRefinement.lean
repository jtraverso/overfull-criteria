module

public import OverfullWork.ChenShanLemma523
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V I J : Type*} [Fintype V]

/-- Reserve left by a phase after processing at most three quarters
of its starting degree in colour classes. -/
theorem cluster_phase_degree_reserve (h p h' : ℕ)
    (hp : p ≤ 3 * h / 4) (hDegree : h' + p = h) : h ≤ 4 * h' := by omega

/-- The reserve multiplies across phases, even if some phases end
at a refinement before all their colours were processed. -/
theorem cluster_phase_degree_reserve_iterate (k₀ : ℕ) (d : ℕ → ℕ)
    (hInit : d 0 = k₀) (r : ℕ)
    (hStep : ∀ i < r, d i ≤ 4 * d (i + 1)) :
    k₀ ≤ 4^r * d r := by
  induction r with
  | zero => simp [hInit]
  | succ r ih =>
    calc
      _ ≤ 4^r * d r := ih (fun i hi => hStep i (by omega))
      _ ≤ 4^r * (4 * d (r+1)) := Nat.mul_le_mul_left _ (hStep r (by omega))
      _ = _ := by rw [pow_succ,mul_assoc]

/-- Four phases give the degree reserve in Proposition 5.24. -/
theorem cluster_four_phase_degree_reserve (k₀ : ℕ) (d : ℕ → ℕ) (hInit : d 0 = k₀)
    (r : ℕ) (hr : r ≤ 4) (hStep : ∀ i < r, d i ≤ 4 * d (i + 1)) :
    k₀ ≤ 256 * d r :=
  (cluster_phase_degree_reserve_iterate k₀ d hInit r hStep).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr))

/-- Splitting a group that has cores on both shores strictly
increases the number of occupied core labels. -/
theorem cluster_core_group_count_increases [Fintype I] (index : I → J) (side : I → Bool)
    (hSplit : ∃ i j, index i = index j ∧ side i ≠ side j) :
    (univ.image index).card < (univ.image (fun i => (index i,side i))).card := by
  let A : Finset (J × Bool) := univ.image (fun i => (index i,side i))
  have hImage : A.image Prod.fst = univ.image index := by simp [A,image_image,Function.comp_def]
  have hle : (A.image Prod.fst).card ≤ A.card := card_image_le
  apply lt_of_le_of_ne (by rwa [hImage] at hle)
  intro he
  have hEq : (A.image Prod.fst).card = A.card := (congrArg Finset.card hImage).trans he
  have hinj : Set.InjOn Prod.fst (A : Set (J × Bool)) := card_image_iff.mp hEq
  obtain ⟨i,j,hi,hj⟩ := hSplit
  have hij : (index i,side i) = (index j,side j) :=
    hinj (mem_image_of_mem _ (mem_univ i)) (mem_image_of_mem _ (mem_univ j)) hi
  exact hj (congrArg Prod.snd hij)

/-- With at most four occupied core groups, at most three steps
can strictly increase their number. -/
theorem cluster_group_refinements_le_three (groups : ℕ → ℕ) (r : ℕ)
    (hInit : 1 ≤ groups 0) (hFinal : groups r ≤ 4)
    (hStep : ∀ i < r, groups i < groups (i + 1)) : r ≤ 3 := by
  have hLower (i : ℕ) (hi : i ≤ r) : groups 0 + i ≤ groups i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hp := ih (by omega)
      have hs := hStep i (by omega)
      omega
  have h := hLower r le_rfl
  omega

/-- Keep the old group as a suffix and record the new shore at the
front. Marked vertices have no group and cannot become unmarked. -/
noncomputable def refineClusterLabels (label : V → Option (List Bool)) (X Z : Finset V) :
    V → Option (List Bool) :=
  fun v => if v ∈ Z then none else (label v).map (fun l => decide (v ∈ X) :: l)

/-- A history records each refining cut and the vertices marked at
that refinement, with the most recent refinement first. -/
noncomputable def clusterLabelsAfter : List (Finset V × Finset V) → V → Option (List Bool)
  | [] => fun _ => some []
  | (X,Z) :: history => refineClusterLabels (clusterLabelsAfter history) X Z

omit [Fintype V] in
/-- Distinct surviving groups must have been separated by a cut
recorded in the refinement history. -/
theorem cluster_labels_separated_by_recorded_cut (history : List (Finset V × Finset V))
    (x y : V) (hx : clusterLabelsAfter history x ≠ none) (hy : clusterLabelsAfter history y ≠ none)
    (hDifferent : clusterLabelsAfter history x ≠ clusterLabelsAfter history y) :
    ∃ p ∈ history, (x ∈ p.1 ∧ y ∉ p.1) ∨ (y ∈ p.1 ∧ x ∉ p.1) := by
  induction history with
  | nil => exact (hDifferent rfl).elim
  | cons p history ih =>
    have hxZ : x ∉ p.2 := fun hz => hx (by simp [clusterLabelsAfter,refineClusterLabels,hz])
    have hyZ : y ∉ p.2 := fun hz => hy (by simp [clusterLabelsAfter,refineClusterLabels,hz])
    have hxOld : clusterLabelsAfter history x ≠ none :=
      fun h => hx (by simp [clusterLabelsAfter,refineClusterLabels,hxZ,h])
    have hyOld : clusterLabelsAfter history y ≠ none :=
      fun h => hy (by simp [clusterLabelsAfter,refineClusterLabels,hyZ,h])
    by_cases hOld : clusterLabelsAfter history x = clusterLabelsAfter history y
    · refine ⟨p,List.mem_cons_self,?_⟩
      by_cases hxX : x ∈ p.1 <;> by_cases hyX : y ∈ p.1
      · exact (hDifferent (by simp [clusterLabelsAfter,refineClusterLabels,hxZ,hyZ,hxX,hyX,hOld])).elim
      · exact Or.inl ⟨hxX,hyX⟩
      · exact Or.inr ⟨hyX,hxX⟩
      · exact (hDifferent (by simp [clusterLabelsAfter,refineClusterLabels,hxZ,hyZ,hxX,hyX,hOld])).elim
    · obtain ⟨q,hq,hCut⟩ := ih hxOld hyOld hOld
      exact ⟨q,List.mem_cons_of_mem _ hq,hCut⟩

set_option maxHeartbeats 750000 in
/-- Refine the groups at a cut covered by Lemma 3.17. Removing
the minority shore moves at most one vertex in total, keeps every
core nonempty, and assigns each trimmed core its majority label. -/
theorem cluster_trim_cores_at_refining_cut [Fintype I]
    (U : I → Finset V) (X Z : Finset V) (label : V → Option (List Bool))
    (index : I → List Bool) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hAway : ∀ i, Disjoint Z (U i))
    (hGroup : ∀ i v, v ∈ U i → label v = some (index i))
    (hCore : ∀ i, 2 ≤ (U i).card)
    (hNear : (∑ i, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1) :
    let W := univ.biUnion (fun i => coreMinority (U i) X)
    let U' (i : I) := U i \ coreMinority (U i) X
    W.card ≤ 1 ∧
      ∀ i, (U' i).Nonempty ∧ (∀ v ∈ U' i,
        refineClusterLabels label X (Z ∪ W) v = some (decide (coreMajorityIn (U i) X) :: index i)) := by
  intro W U'
  have hSum : (∑ i, (coreMinority (U i) X).card) ≤ 1 := by
    simp_rw [core_minority_card]
    exact hNear
  have hMinor (i : I) : coreMinority (U i) X ⊆ U i := by
    by_cases h : coreMajorityIn (U i) X
    · simpa only [coreMinority,ite_eq_left h] using (sdiff_subset : U i \ X ⊆ U i)
    · simpa only [coreMinority,ite_eq_right h] using (inter_subset_left : U i ∩ X ⊆ U i)
  refine ⟨card_biUnion_le.trans hSum,fun i => ⟨?_,?_⟩⟩
  · apply card_pos.mp
    have hOne := (single_le_sum (fun i _ => Nat.zero_le (coreMinority (U i) X).card) (mem_univ i)).trans hSum
    change 0 < (U i \ coreMinority (U i) X).card
    rw [card_sdiff_of_subset (hMinor i)]
    have hi := hCore i
    omega
  · intro v hv
    obtain ⟨hvU,hvNot⟩ := mem_sdiff.mp hv
    have hvZ : v ∉ Z := fun hz => Finset.disjoint_left.mp (hAway i) hz hvU
    have hvW : v ∉ W := by
      intro hw
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hw
      by_cases hij : i = j
      · exact hvNot (hij.symm ▸ hj)
      · exact Finset.disjoint_left.mp (hDis hij) hvU (hMinor j hj)
    have hSide : (v ∈ X) ↔ coreMajorityIn (U i) X := by
      by_cases h : coreMajorityIn (U i) X
      · refine iff_of_true ?_ h
        by_contra hn
        exact hvNot (by simp [coreMinority,h,hvU,hn])
      · exact iff_of_false (fun hm => hvNot (by simp [coreMinority,h,hvU,hm])) h
    have hBit : decide (v ∈ X) = decide (coreMajorityIn (U i) X) := by simp [hSide]
    simp [refineClusterLabels,hvZ,hvW,hGroup i v hvU,hBit]

/-- The unmarked intercluster edges, in the orientation-independent
representation used for the sampling budget. -/
def clusterIntergraph (G : SimpleGraph V) (label : V → Option J) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ label x ≠ none ∧ label y ≠ none ∧ label x ≠ label y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.2 rfl⟩

theorem cluster_intergraph_edgeFinset (G : SimpleGraph V) (label : V → Option J) :
    (clusterIntergraph G label).edgeFinset =
      G.edgeFinset.filter (fun e => label (endpoints e).1 ≠ none ∧
        label (endpoints e).2 ≠ none ∧ label (endpoints e).1 ≠ label (endpoints e).2) := by
  ext e
  simp only [mem_edgeFinset,mem_filter]
  have he (H : SimpleGraph V) : e ∈ H.edgeSet ↔ H.Adj (endpoints e).1 (endpoints e).2 := by
    have hh := mem_edgeSet (G := H) (v := (endpoints e).1) (w := (endpoints e).2)
    rw [endpoints_eq e] at hh
    exact hh
  rw [he (clusterIntergraph G label),he G]
  rfl

/-- Every intercluster edge is paid for by at least one earlier
cut. The budget is evaluated in the final subgraph. -/
theorem cluster_intergraph_card_le_refinement_cuts (G : SimpleGraph V)
    (history : List (Finset V × Finset V)) (k₀ : ℕ)
    (hCut : ∀ p ∈ history, (ofSimpleGraph G).cutSize p.1 ≤ 2 * k₀) :
    (clusterIntergraph G (clusterLabelsAfter history)).edgeFinset.card ≤ history.length * (2 * k₀) := by
  let H := clusterIntergraph G (clusterLabelsAfter history)
  let C (p : Finset V × Finset V) := G.edgeFinset.filter (boundaryCrosses p.1)
  have hSub : H.edgeFinset ⊆ history.toFinset.biUnion C := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hh : H.Adj x y := (mem_edgeSet (G := H)).mp (mem_edgeFinset.mp he)
      obtain ⟨hAdj,hx,hy,hne⟩ := hh
      obtain ⟨p,hp,hCut⟩ := cluster_labels_separated_by_recorded_cut history x y hx hy hne
      refine mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,mem_filter.mpr ⟨?_,?_⟩⟩
      · exact mem_edgeFinset.mpr ((mem_edgeSet (G := G)).mpr hAdj)
      · rcases hCut with ⟨hx,hy⟩ | ⟨hy,hx⟩
        · exact ⟨⟨x,by simp,hx⟩,⟨y,by simp,hy⟩⟩
        · exact ⟨⟨y,by simp,hy⟩,⟨x,by simp,hx⟩⟩
  calc
    _ ≤ (history.toFinset.biUnion C).card := card_le_card hSub
    _ ≤ ∑ p ∈ history.toFinset, (C p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ history.toFinset, 2 * k₀ :=
      sum_le_sum (fun p hp => (boundary_matching_cut_eq G p.1).trans_le (hCut p (List.mem_toFinset.mp hp)))
    _ ≤ _ := by simpa only [sum_const_nat] using Nat.mul_le_mul_right (2*k₀) history.toFinset_card_le

/-- The cut of a subgraph spends no more edges than did the same
cut when it was recorded. -/
theorem cluster_recorded_cut_mono (G H : SimpleGraph V) (hGH : G ≤ H) (X : Finset V) :
    (ofSimpleGraph G).cutSize X ≤ (ofSimpleGraph H).cutSize X := by
  rw [← boundary_matching_cut_eq,← boundary_matching_cut_eq]
  exact card_le_card (filter_subset_filter _ (edgeFinset_mono hGH))

/-- Three refinements contribute at most six times the starting
degree in intercluster edges. -/
theorem cluster_intergraph_card_le_six (G : SimpleGraph V)
    (history : List (Finset V × Finset V)) (k₀ : ℕ) (hLength : history.length ≤ 3)
    (hCut : ∀ p ∈ history, ∃ H : SimpleGraph V, G ≤ H ∧ (ofSimpleGraph H).cutSize p.1 ≤ 2 * k₀) :
    (clusterIntergraph G (clusterLabelsAfter history)).edgeFinset.card ≤ 6 * k₀ := by
  refine (cluster_intergraph_card_le_refinement_cuts G history k₀ (fun p hp => ?_)).trans ?_
  · obtain ⟨H,hGH,hH⟩ := hCut p hp
    exact (cluster_recorded_cut_mono G H hGH p.1).trans hH
  · calc
      _ ≤ 3 * (2 * k₀) := Nat.mul_le_mul_right _ hLength
      _ = _ := by omega

/-- The handshaking lemma limits the number of vertices newly
marked for excessive intercluster degree. -/
theorem cluster_high_interdegree_count (G : SimpleGraph V) (label : V → Option J)
    (k₀ d : ℕ) (hEdges : (clusterIntergraph G label).edgeFinset.card ≤ 6 * k₀) :
    d * (univ.filter (fun v => d ≤ (clusterIntergraph G label).degree v)).card ≤ 12 * k₀ := by
  let H := clusterIntergraph G label
  let Z := univ.filter (fun v => d ≤ H.degree v)
  calc
    _ = ∑ _v ∈ Z, d := by simp [Z,H,mul_comm]
    _ ≤ ∑ v ∈ Z, H.degree v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
    _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    _ ≤ _ := by change H.edgeFinset.card ≤ 6 * k₀ at hEdges; omega

/-- The threshold in (5.21) marks at most `12 / θ` vertices
at a refinement, before accounting for a moved core vertex. -/
theorem cluster_marks_per_refinement (G : SimpleGraph V) (label : V → Option J)
    (k₀ : ℕ) (hEdges : (clusterIntergraph G label).edgeFinset.card ≤ 6 * k₀) :
    (univ.filter (fun v => k₀ < 1024000 * (clusterIntergraph G label).degree v)).card ≤ 12 * 1024000 := by
  let d := k₀ / 1024000 + 1
  have hFilter : (univ.filter (fun v => k₀ < 1024000 * (clusterIntergraph G label).degree v)) =
      univ.filter (fun v => d ≤ (clusterIntergraph G label).degree v) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,d]
    omega
  rw [hFilter]
  have hCount := cluster_high_interdegree_count G label k₀ d hEdges
  have hd : k₀ < 1024000 * d := by dsimp [d]; omega
  by_contra! h
  have hExcess := Nat.mul_le_mul_left d (show 12 * 1024000 ≤ _ from h.le)
  have hBound : d * (12 * 1024000) ≤ 12 * k₀ := hExcess.trans hCount
  omega

omit [Fintype V] in
/-- Marking is permanent. The exceptional set of unlabelled
vertices is precisely the union of all the marked sets. -/
theorem cluster_unlabelled_iff_marked (history : List (Finset V × Finset V)) (v : V) :
    clusterLabelsAfter history v = none ↔ ∃ p ∈ history, v ∈ p.2 := by
  induction history with
  | nil => simp [clusterLabelsAfter]
  | cons p history ih =>
    by_cases hv : v ∈ p.2
    · exact iff_of_true (by simp [clusterLabelsAfter,refineClusterLabels,hv]) ⟨p,List.mem_cons_self,hv⟩
    · simp [clusterLabelsAfter,refineClusterLabels,hv,ih]

/-- The marked vertices in three refinements fit the paper's
threshold `t₀ = 40960020`, allowing one moved core vertex per cut. -/
theorem cluster_total_marked_le_t₀ (history : List (Finset V × Finset V))
    (hLength : history.length ≤ 3) (hMark : ∀ p ∈ history, p.2.card ≤ 12 * 1024000 + 1) :
    (univ.filter (fun v => clusterLabelsAfter history v = none)).card ≤ 40960020 := by
  have hEq : (univ.filter (fun v => clusterLabelsAfter history v = none)) = history.toFinset.biUnion Prod.snd := by
    ext v
    simp [cluster_unlabelled_iff_marked,mem_biUnion]
  calc
    _ = (history.toFinset.biUnion Prod.snd).card := congrArg Finset.card hEq
    _ ≤ ∑ p ∈ history.toFinset, p.2.card := card_biUnion_le
    _ ≤ ∑ _p ∈ history.toFinset, (12 * 1024000 + 1) :=
      sum_le_sum (fun p hp => hMark p (List.mem_toFinset.mp hp))
    _ ≤ 40960020 := by
      have h := history.toFinset_card_le
      simp only [sum_const_nat]
      omega

/-- In Proposition 5.24 the surviving unassigned incidences are
charged to processed colours, intercluster edges, or marked vertices. -/
theorem cluster_final_incidence_budget {E : Type*}
    (remaining between marked : Finset E) (failed : Finset (Finset E))
    (k₀ h c₁ t₀ : ℕ) (hReserve : k₀ ≤ 256 * h)
    (hCover : remaining ⊆ failed.biUnion id ∪ between ∪ marked)
    (hFailed : failed.card ≤ 4 * k₀) (hLoss : ∀ A ∈ failed, A.card ≤ c₁)
    (hBetween : between.card ≤ 6 * k₀) (hMarked : marked.card ≤ t₀ * k₀) :
    remaining.card ≤ (256 * (4 * c₁ + 6 + t₀)) * h := by
  have hBad : (failed.biUnion id).card ≤ (4 * k₀) * c₁ := calc
    _ ≤ ∑ A ∈ failed, A.card := card_biUnion_le
    _ ≤ ∑ _A ∈ failed, c₁ := sum_le_sum hLoss
    _ = failed.card * c₁ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hFailed
  calc
    _ ≤ (failed.biUnion id ∪ between ∪ marked).card := card_le_card hCover
    _ ≤ ((failed.biUnion id).card + between.card) + marked.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (4 * k₀) * c₁ + 6 * k₀ + t₀ * k₀ :=
      Nat.add_le_add (Nat.add_le_add hBad hBetween) hMarked
    _ = (4 * c₁ + 6 + t₀) * k₀ := by ring
    _ ≤ (4 * c₁ + 6 + t₀) * (256 * h) := Nat.mul_le_mul_left _ hReserve
    _ = _ := by ring

end OverfullWork.ChenShan
