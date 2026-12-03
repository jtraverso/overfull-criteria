module

public import OverfullWork.ChenShanClusterRefinement
public import OverfullWork.BipartiteFactorization
public import OverfullWork.ChenShanOrdinaryCompletionInput

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I J : Type*} [Fintype V] [Fintype I]

/-- Any unmarked vertex of a positive-degree residual belongs
to a group with a core, provided its boundary and the exceptional
set fit the cut margins of Lemma 5.23. -/
theorem cluster_unmarked_has_core (G : SimpleGraph V) (U : I → Finset V) (index : I → J)
    (label : V → Option J) (h t : ℕ) (hh : 0 < h) (ht : 10 * t ≤ h)
    (hDegree : ∀ v, G.degree v = h) (hGroup : ∀ i v, v ∈ U i → label v = some (index i))
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hBoundary : ∀ v, label v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => label w ≠ label v), (ofSimpleGraph G).mult s(v,w)) ≤ h)
    (v : V) (hv : label v ≠ none) : ∃ i, label v = some (index i) := by
  cases hLabel : label v with
  | none => exact (hv hLabel).elim
  | some j =>
    by_contra! hn
    have hEmpty : (⋃ i : {i : I // index i = j}, (U i.val : Set V)) = ∅ := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_empty_iff_false,iff_false]
      rintro ⟨i,_⟩
      exact hn i.val (congrArg some i.property.symm)
    have hCount := cluster_degree_le_core_neighbors_add_boundary G label U index hGroup j v
    rw [hEmpty,Set.inter_empty,Set.ncard_empty,hDegree] at hCount
    have hOut := hBoundary v hv
    rw [hLabel] at hOut
    omega

/-- Each exceptional vertex with a core in its group can choose one
of maximum neighbour count within that group. -/
theorem exists_cluster_maximum_neighbour_core (G : SimpleGraph V) (U : I → Finset V)
    (index : I → J) (E : Finset V) (label : V → Option J)
    (hNonempty : ∀ v ∈ E, ∃ i, label v = some (index i)) :
    ∃ chosen : E → I, ∀ v : E, label v.val = some (index (chosen v)) ∧
      ∀ i, label v.val = some (index i) →
        (G.neighborFinset v.val ∩ U i).card ≤ (G.neighborFinset v.val ∩ U (chosen v)).card := by
  have hLocal (v : E) : ∃ j, label v.val = some (index j) ∧
      ∀ i, label v.val = some (index i) →
        (G.neighborFinset v.val ∩ U i).card ≤ (G.neighborFinset v.val ∩ U j).card := by
    let choices := univ.filter (fun i => label v.val = some (index i))
    obtain ⟨i,hi⟩ := hNonempty v.val v.property
    obtain ⟨j,hj,hMax⟩ := exists_max_image choices
      (fun j => (G.neighborFinset v.val ∩ U j).card) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨j,(mem_filter.mp hj).2,fun i hi => hMax i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  choose chosen hChosen using hLocal
  exact ⟨chosen,hChosen⟩

set_option maxHeartbeats 1000000 in
/-- A phase processes the exceptional-to-core edges outside the
selected core within each group. They fit a palette of size
`⌊3h/4⌋` when there are at most four cores. -/
theorem cluster_phase_bipartite_palette (G R : SimpleGraph V) (U : I → Finset V)
    (index : I → J) (E : Finset V) (label : V → Option J) (chosen : E → I)
    (hI : Fintype.card I ≤ 4) (h : ℕ) (hG : ∀ v, G.degree v ≤ h)
    (hRG : R ≤ G) (hDis : ∀ i, Disjoint E (U i))
    (hCorePair : Pairwise fun i j => Disjoint (U i) (U j))
    (hChoose : ∀ v : E, ∀ i, label v.val = some (index i) →
      (G.neighborFinset v.val ∩ U i).card ≤ (G.neighborFinset v.val ∩ U (chosen v)).card)
    (hAcross : ∀ x y, R.Adj x y →
      (∃ v : E, x = v.val ∧ ∃ i, i ≠ chosen v ∧ y ∈ U i ∧ label x = some (index i)) ∨
      (∃ v : E, y = v.val ∧ ∃ i, i ≠ chosen v ∧ x ∈ U i ∧ label y = some (index i)))
    (hCores : ∀ i v, v ∈ U i → h - 3 * h / 4 ≤ (G.neighborFinset v ∩ U i).card) :
    (∀ v, R.degree v ≤ 3 * h / 4) ∧ Nonempty ((ofSimpleGraph R).EdgeColoring (3 * h / 4)) := by
  have hForwards (x : E) {y : V} (hxy : R.Adj x.val y) :
      ∃ i, i ≠ chosen x ∧ y ∈ U i ∧ label x.val = some (index i) := by
    rcases hAcross _ _ hxy with ⟨v,hv,i,hi,hu,hl⟩ | ⟨v,_,i,_,hu,_⟩
    · have he : x = v := Subtype.ext hv
      exact ⟨i,he.symm ▸ hi,hu,hl⟩
    · exact (Finset.disjoint_left.mp (hDis i) x.property hu).elim
  have hRw (x : E) : Disjoint (R.neighborFinset x.val) (G.neighborFinset x.val ∩ U (chosen x)) := by
    apply Finset.disjoint_left.mpr
    intro y hyR hyG
    obtain ⟨i,hi,hyU,_⟩ := hForwards x ((mem_neighborFinset R _ _).mp hyR)
    exact Finset.disjoint_left.mp (hCorePair hi) hyU (mem_inter.mp hyG).2
  have hDeg (x : E) : R.degree x.val ≤ 3 * h / 4 := by
    let T := (univ : Finset I).erase (chosen x)
    let p := (G.neighborFinset x.val ∩ U (chosen x)).card
    let N (i : I) := (R.neighborFinset x.val ∩ U i).filter (fun _ => label x.val = some (index i))
    have hCover : R.neighborFinset x.val ⊆ T.biUnion N := by
      intro y hy
      obtain ⟨i,hi,hu,hl⟩ := hForwards x ((mem_neighborFinset R _ _).mp hy)
      exact mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_filter.mpr ⟨mem_inter.mpr ⟨hy,hu⟩,hl⟩⟩
    have hN (i : I) : (N i).card ≤ p := by
      by_cases hi : label x.val = some (index i)
      · refine (card_le_card (show N i ⊆ G.neighborFinset x.val ∩ U i from ?_)).trans (hChoose x i hi)
        intro y hy
        obtain ⟨hyR,hyU⟩ := mem_inter.mp (mem_filter.mp hy).1
        exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (hRG ((mem_neighborFinset R _ _).mp hyR)),hyU⟩
      · simp [N,hi]
    have hT : T.card ≤ 3 := by rw [card_erase_of_mem (mem_univ (chosen x)),card_univ]; omega
    have hOut : R.degree x.val ≤ 3 * p := calc
      _ = (R.neighborFinset x.val).card := (card_neighborFinset_eq_degree R _).symm
      _ ≤ (T.biUnion N).card := card_le_card hCover
      _ ≤ ∑ i ∈ T, (N i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ T, p := sum_le_sum (fun i _ => hN i)
      _ = T.card * p := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hT
    have hUnion : R.neighborFinset x.val ∪ (G.neighborFinset x.val ∩ U (chosen x)) ⊆ G.neighborFinset x.val :=
      union_subset (fun _ hy => (mem_neighborFinset G _ _).mpr (hRG ((mem_neighborFinset R _ _).mp hy)))
        inter_subset_left
    have hTotal := card_le_card hUnion
    rw [card_union_of_disjoint (hRw x),card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hTotal
    have ht := (show R.degree x.val + p ≤ G.degree x.val from hTotal).trans (hG x.val)
    omega
  have hDegree (x : V) : R.degree x ≤ 3 * h / 4 := by
    by_cases hx : x ∈ E
    · exact hDeg ⟨x,hx⟩
    by_cases hU : ∃ i, x ∈ U i
    · obtain ⟨i,hi⟩ := hU
      have hCoreDis : Disjoint (R.neighborFinset x) (G.neighborFinset x ∩ U i) := by
        apply Finset.disjoint_left.mpr
        intro y hyR hyU
        rcases hAcross x y ((mem_neighborFinset R _ _).mp hyR) with ⟨v,hv,_⟩ | ⟨v,hv,_⟩
        · exact hx (hv.symm ▸ v.property)
        · exact Finset.disjoint_left.mp (hDis i) (hv.symm ▸ v.property) (mem_inter.mp hyU).2
      have hCover : R.neighborFinset x ∪ (G.neighborFinset x ∩ U i) ⊆ G.neighborFinset x :=
        union_subset (fun _ hy => (mem_neighborFinset G _ _).mpr (hRG ((mem_neighborFinset R _ _).mp hy)))
          inter_subset_left
      have ht := card_le_card hCover
      rw [card_union_of_disjoint hCoreDis,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at ht
      have hc := hCores i x hi
      have hg := hG x
      omega
    · let hNull : IsEmpty (R.neighborSet x) := ⟨by
        intro y
        rcases hAcross x y.val y.property with ⟨v,hv,_⟩ | ⟨_,_,i,_,hi,_⟩
        · exact hx (hv.symm ▸ v.property)
        · exact hU ⟨i,hi⟩⟩
      have hz : R.neighborFinset x = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy =>
        isEmptyElim (⟨y,(mem_neighborFinset R _ _).mp hy⟩ : R.neighborSet x))
      rw [← card_neighborFinset_eq_degree,hz,card_empty]
      exact Nat.zero_le _
  have hB : (ofSimpleGraph R).IsBipartiteOn E := by
    intro x y hxy
    by_cases he : s(x,y) ∈ R.edgeSet
    · rcases hAcross x y ((mem_edgeSet (G := R)).mp he) with ⟨v,hv,i,_,hi,_⟩ | ⟨v,hv,i,_,hi,_⟩
      · exact (Finset.disjoint_left.mp (hDis i) (hxy.mp (hv.symm ▸ v.property)) hi).elim
      · exact (Finset.disjoint_left.mp (hDis i) (hxy.mpr (hv.symm ▸ v.property)) hi).elim
    · simp [ofSimpleGraph,he]
  exact ⟨hDegree,exists_edgeColoring_of_bipartite (ofSimpleGraph R) E (3 * h / 4) hB
    (fun v => (degree_ofSimpleGraph R v).trans_le (hDegree v))⟩

/-- The subgraph of exceptional-to-core edges to be processed at
the start of a phase, using the chosen core for each exceptional vertex. -/
def clusterPhaseGraph (G : SimpleGraph V) (U : I → Finset V) (index : I → J)
    (E : Finset V) (label : V → Option J) (chosen : E → I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    ((∃ v : E, x = v.val ∧ ∃ i, i ≠ chosen v ∧ y ∈ U i ∧ label x = some (index i)) ∨
     (∃ v : E, y = v.val ∧ ∃ i, i ≠ chosen v ∧ x ∈ U i ∧ label y = some (index i)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Construct the starting palette from the phase graph and a
maximum-neighbour assignment in each occupied group. -/
theorem exists_cluster_phase_palette (G : SimpleGraph V) (U : I → Finset V)
    (index : I → J) (E : Finset V) (label : V → Option J)
    (hNonempty : ∀ v ∈ E, ∃ i, label v = some (index i))
    (hI : Fintype.card I ≤ 4) (h : ℕ) (hG : ∀ v, G.degree v ≤ h)
    (hDis : ∀ i, Disjoint E (U i)) (hCorePair : Pairwise fun i j => Disjoint (U i) (U j))
    (hCores : ∀ i v, v ∈ U i → h - 3 * h / 4 ≤ (G.neighborFinset v ∩ U i).card) :
    ∃ chosen : E → I, (∀ v : E, label v.val = some (index (chosen v))) ∧
      Nonempty ((ofSimpleGraph (clusterPhaseGraph G U index E label chosen)).EdgeColoring (3 * h / 4)) := by
  obtain ⟨chosen,hChosen⟩ := exists_cluster_maximum_neighbour_core G U index E label hNonempty
  let R := clusterPhaseGraph G U index E label chosen
  exact ⟨chosen,fun v => (hChosen v).1,(cluster_phase_bipartite_palette G R U index E label chosen
    hI h hG (fun _ _ hxy => hxy.1) hDis hCorePair (fun v => (hChosen v).2)
    (fun _ _ hxy => hxy.2) hCores).2⟩

/-- The phase palette consists of disjoint actual matchings of the
phase graph. Their union contains every edge to be processed. -/
theorem cluster_palette_matching_classes (R : SimpleGraph V) (d : ℕ)
    (C : (ofSimpleGraph R).EdgeColoring d) :
    ∃ M : Fin d → SimpleGraph V, (Pairwise fun i j => Disjoint (M i) (M j)) ∧
      (∀ i, M i ≤ R) ∧ (∀ i v, (M i).degree v ≤ 1) ∧
      ∀ x y, R.Adj x y → ∃ i, (M i).Adj x y := by
  obtain ⟨hPair,hSub,_,hDegree⟩ :=
    ordinary_internal_matchings (R := (⊥ : SimpleGraph V)) C disjoint_bot_right
  refine ⟨fun i => (C.colourGraph i).supportGraph,hPair,hSub,?_,?_⟩
  · intro i v
    exact (hDegree i v).trans_le (C.colourGraph_degree_le_one i v)
  · intro x y hxy
    have hSum := C.sum_col s(x,y)
    change (∑ i, C.col s(x,y) i) = if s(x,y) ∈ R.edgeSet then 1 else 0 at hSum
    rw [ite_eq_left ((mem_edgeSet (G := R)).mpr hxy)] at hSum
    by_contra! hNone
    have hZero : (∑ i, C.col s(x,y) i) = 0 := sum_eq_zero (fun i _ =>
      Nat.eq_zero_of_not_pos (hNone i))
    omega

omit [Fintype I] in
/-- A processed colour contributes at most the loss allowed by
Lemma 5.23. Later deletions can only reduce that contribution. -/
theorem cluster_processed_colours_remaining_le
    (F : SimpleGraph V) (P : Finset I) (M G N : I → SimpleGraph V) (c₁ : ℕ)
    (hFinal : ∀ i ∈ P, F ≤ G i \ N i)
    (hLoss : ∀ i ∈ P, (((M i ⊓ G i).edgeFinset) \ (N i).edgeFinset).card ≤ c₁) :
    (F.edgeFinset ∩ P.biUnion (fun i => (M i).edgeFinset)).card ≤ P.card * c₁ := by
  let A (i : I) := (M i ⊓ G i).edgeFinset \ (N i).edgeFinset
  have hSub : F.edgeFinset ∩ P.biUnion (fun i => (M i).edgeFinset) ⊆ P.biUnion A := by
    intro e he
    obtain ⟨heF,heP⟩ := mem_inter.mp he
    obtain ⟨i,hi,heM⟩ := mem_biUnion.mp heP
    have heGN := edgeFinset_mono (hFinal i hi) heF
    rw [edgeFinset_sdiff] at heGN
    obtain ⟨heG,heN⟩ := mem_sdiff.mp heGN
    refine mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨?_,heN⟩⟩
    rw [edgeFinset_inf]
    exact mem_inter.mpr ⟨heM,heG⟩
  calc
    _ ≤ (P.biUnion A).card := card_le_card hSub
    _ ≤ ∑ i ∈ P, (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ P, c₁ := sum_le_sum hLoss
    _ = _ := by simp

/-- Number the actual matching classes of a phase by the initial
segment below ⌊3h/4⌋. These are the two palette hypotheses used
by the phase iteration and its final incidence count. -/
theorem exists_numbered_cluster_phase_classes
    (G : SimpleGraph V) (U : I → Finset V) (index : I → J) (E : Finset V) (label : V → Option J)
    (hNonempty : ∀ v ∈ E, ∃ i, label v = some (index i))
    (hI : Fintype.card I ≤ 4) (h : ℕ) (hG : ∀ v, G.degree v ≤ h)
    (hDis : ∀ i, Disjoint E (U i)) (hCorePair : Pairwise fun i j => Disjoint (U i) (U j))
    (hCores : ∀ i v, v ∈ U i → h - 3 * h / 4 ≤ (G.neighborFinset v ∩ U i).card) :
    ∃ chosen : E → I, ∃ M : ℕ → SimpleGraph V,
      (∀ v : E, label v.val = some (index (chosen v))) ∧
      (∀ i < 3 * h / 4, M i ≤ clusterPhaseGraph G U index E label chosen ∧ ∀ v, (M i).degree v ≤ 1) ∧
      ∀ x y, (clusterPhaseGraph G U index E label chosen).Adj x y → ∃ i < 3 * h / 4, (M i).Adj x y := by
  obtain ⟨chosen,hChoice,⟨C⟩⟩ :=
    exists_cluster_phase_palette G U index E label hNonempty hI h hG hDis hCorePair hCores
  let d := 3 * h / 4
  obtain ⟨M,_,hSub,hDegree,hCover⟩ :=
    cluster_palette_matching_classes (clusterPhaseGraph G U index E label chosen) d C
  let out (i : ℕ) := if hi : i < d then M ⟨i,hi⟩ else ⊥
  refine ⟨chosen,out,hChoice,?_,?_⟩
  · intro i hi
    have he : out i = M ⟨i,hi⟩ := dite_eq_left hi
    refine ⟨?_,fun v => ?_⟩
    · rw [he]
      exact hSub ⟨i,hi⟩
    · have hg := hDegree ⟨i,hi⟩ v
      convert hg using 2
  · intro x y he
    obtain ⟨i,hi⟩ := hCover x y he
    refine ⟨i.val,i.isLt,?_⟩
    rw [show out i.val = M i from dite_eq_left i.isLt]
    exact hi

end OverfullWork.ChenShan
