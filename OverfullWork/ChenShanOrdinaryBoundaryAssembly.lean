module

public import OverfullWork.ChenShanOrdinaryJoinRealization
public import OverfullWork.ChenShanBoundaryMatchingAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V I Z : Type*} [Fintype V] [Fintype I] [Fintype Z] [Nonempty I]

noncomputable local instance (priority := high) ordinaryBoundaryLabelDecidableEq (A B : Type*) :
    DecidableEq (Sym2 (A ⊕ B)) := Classical.decEq _

/-- The two labels determine an exterior bundle uniquely. -/
def ordinaryPatternBundleLabel : OrdinaryPatternBundle I Z → Sym2 (I ⊕ Z)
  | .inl (z,i) => s(Sum.inr z,Sum.inl i)
  | .inr b => Sym2.map Sum.inl b.val

omit [Fintype V] [Fintype I] [Fintype Z] [Nonempty I] in
theorem ordinary_pattern_bundle_label_injective :
    Function.Injective (ordinaryPatternBundleLabel (I := I) (Z := Z)) := by
  intro b b' h
  rcases b with ⟨z,i⟩ | ⟨e,he⟩
  · rcases b' with ⟨z',i'⟩ | ⟨e',he'⟩
    · simpa [ordinaryPatternBundleLabel,Sym2.eq_iff] using h
    · induction e' using Sym2.inductionOn with
      | hf x y => simp [ordinaryPatternBundleLabel,Sym2.eq_iff] at h
  · rcases b' with ⟨z',i'⟩ | ⟨e',he'⟩
    · induction e using Sym2.inductionOn with
      | hf x y => simp [ordinaryPatternBundleLabel,Sym2.eq_iff] at h
    · exact congrArg Sum.inr (Subtype.ext
        (Sym2.map.injective (show Function.Injective (Sum.inl : I → I ⊕ Z) from Sum.inl_injective) h))

theorem ordinary_pattern_bundle_edge_label (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (b : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)) {e : Sym2 V}
    (he : e ∈ ordinaryPatternBundleEdges G U b) :
    Sym2.map (ordinaryCutLabel U) e = ordinaryPatternBundleLabel b := by
  rcases b with ⟨z,i⟩ | b
  · obtain ⟨w,hw,rfl⟩ := mem_map.mp he
    have hCore := (mem_inter.mp hw).2
    change Sym2.map (ordinaryCutLabel U) s(z.val,w) = _
    rw [Sym2.map_mk,ordinary_cut_label_of_exception U z.property,
      ordinary_cut_label_of_core U hDis i hCore]
    rfl
  · obtain ⟨_,hCore,hPair⟩ := mem_filter.mp he
    induction e using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hCore x (by simp))
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hCore y (by simp))
      rw [Sym2.map_mk,ordinary_cut_label_of_core U hDis i hi,
        ordinary_cut_label_of_core U hDis j hj]
      rw [Sym2.map_mk,ordinaryQuotient_part U hDis i hi,ordinaryQuotient_part U hDis j hj] at hPair
      change s(Sum.inl i,Sum.inl j) = Sym2.map Sum.inl b.val
      rw [← hPair,Sym2.map_mk]

theorem ordinary_pattern_bundle_edges_disjoint (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise (fun b b' => Disjoint (ordinaryPatternBundleEdges G U b) (ordinaryPatternBundleEdges G U b')) := by
  intro b b' hne
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact hne (ordinary_pattern_bundle_label_injective
    ((ordinary_pattern_bundle_edge_label G U hDis b he).symm.trans
      (ordinary_pattern_bundle_edge_label G U hDis b' he')))

theorem ordinary_pattern_bundle_edges_subset (G : SimpleGraph V) (U : I → Finset V)
    (b : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)) :
    ordinaryPatternBundleEdges G U b ⊆ G.edgeFinset := by
  intro e he
  rcases b with ⟨z,i⟩ | b
  · obtain ⟨v,hv,rfl⟩ := mem_map.mp he
    exact mem_edgeFinset.mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hv).1)
  · exact (mem_filter.mp he).1

omit [Fintype V] in
private theorem incident_endpoints_iff (e : Sym2 V) (v : V) :
    Incident endpoints e v ↔ v ∈ e := by
  conv_rhs => rw [← endpoints_eq e,Sym2.mem_iff]
  simp only [Incident,eq_comm]

set_option maxHeartbeats 800000 in
/-- Assemble all the exterior edges of each selected color. Every requested
bundle contributes exactly one edge to that color. -/
theorem exists_selected_ordinary_boundary_matchings (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (t a : ℕ) (ha : 1 ≤ a)
    (ht : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hOutside : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (hJoins : ∀ p, 0 < count p → p.joiningPairs.card ≤ 3) (η : ℝ)
    (hDemand : ∀ b, patternDemand ordinaryPatternUses (fun p => count p) b ≤
      (1 - η) * (ordinaryPatternBundleEdges G U b).card)
    (hMargin : ∀ b p, 0 < count p → ordinaryPatternUses b p = true →
      (t + 8 : ℝ) * a ≤ η * (ordinaryPatternBundleEdges G U b).card) :
    ∃ A : OrdinaryPatternColor count → Finset (Sym2 V),
      (∀ c, A c ⊆ univ.biUnion (ordinaryPatternBundleEdges G U)) ∧
      (∀ c v, (quotientIncidences endpoints (A c) v).card ≤ 1) ∧
      (Pairwise fun c c' => Disjoint (A c) (A c')) ∧
      (∀ c b, ((A c) ∩ ordinaryPatternBundleEdges G U b).card =
        if ordinaryPatternUses b c.1 = true then 1 else 0) := by
  obtain ⟨join,exc,_,hJoin,hExc,hMixed⟩ :=
    exists_selected_ordinary_boundary_edges G U hDis t a ha ht hOutside count hJoins η hDemand hMargin
  let Z : Finset V := (univ.biUnion U)ᶜ
  let J := OrdinaryPatternBundle I ↥Z
  let colors : J → Finset (OrdinaryPatternColor count) := ordinaryPatternBundleColors count
  let copies : J → Finset (Sym2 V) := ordinaryPatternBundleEdges G U
  let place (b : J) : ↥(colors b) ↪ ↥(copies b) := by
    rcases b with ⟨z,i⟩ | b
    · let lift : ↥(G.neighborFinset z.val ∩ U i) ↪ ↥(copies (.inl (z,i))) :=
        ⟨fun w => ⟨s(z.val,w.val),mem_map.mpr ⟨w.val,w.property,rfl⟩⟩,
          fun _ _ he => Subtype.ext ((Sym2.mkEmbedding z.val).injective (congrArg Subtype.val he))⟩
      exact (exc (z,i)).trans lift
    · exact join b
  have hOrd (i : I) {v : V} (hv : v ∈ U i) : v ∉ Z :=
    fun h => (mem_compl.mp h) (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
  have hJoinCore (b : {p : Sym2 I // ¬p.IsDiag}) (c : ↥(colors (.inr b))) {v : V}
      (hv : v ∈ (join b c).val) : v ∉ Z :=
    fun h => (mem_compl.mp h) ((mem_filter.mp (join b c).property).2.1 v hv)
  have hSeparate (b b' : J) (c : OrdinaryPatternColor count)
      (hc : c ∈ colors b) (hc' : c ∈ colors b') (hne : b ≠ b') (v : V) :
      Incident endpoints (place b ⟨c,hc⟩).val v →
        ¬ Incident endpoints (place b' ⟨c,hc'⟩).val v := by
    rw [incident_endpoints_iff,incident_endpoints_iff]
    rcases b with ⟨z,i⟩ | b <;> rcases b' with ⟨z',i'⟩ | b'
    · let w := exc (z,i) ⟨c,hc⟩
      let w' := exc (z',i') ⟨c,hc'⟩
      change v ∈ s(z.val,w.val) → v ∉ s(z'.val,w'.val)
      simp only [Sym2.mem_iff]
      have hw := (mem_inter.mp w.property).2
      have hw' := (mem_inter.mp w'.property).2
      have ha₁ : c.1.assignedCore z = i :=
        (of_decide_eq_true (mem_filter.mp hc).2 : ¬ c.1.paired z ∧ c.1.assignedCore z = i).2
      have ha₂ : c.1.assignedCore z' = i' :=
        (of_decide_eq_true (mem_filter.mp hc').2 : ¬ c.1.paired z' ∧ c.1.assignedCore z' = i').2
      have hz : z.val ≠ z'.val := by
        intro he
        have hz' : z = z' := Subtype.ext he
        have hi : i = i' := ha₁.symm.trans ((congrArg c.1.assignedCore hz').trans ha₂)
        exact hne (congrArg Sum.inl (Prod.ext hz' hi))
      have hww : w.val ≠ w'.val :=
        hExc (z,i) (z',i') ⟨c,hc⟩ ⟨c,hc'⟩ (fun h => hne (congrArg Sum.inl h)) rfl
      intro hv hv'
      rcases hv with h | h <;> rcases hv' with h' | h'
      · exact hz (h.symm.trans h')
      · exact hOrd i' hw' (h.symm.trans h' ▸ z.property)
      · exact hOrd i hw (h'.symm.trans h ▸ z'.property)
      · exact hww (h.symm.trans h')
    · let w := exc (z,i) ⟨c,hc⟩
      change v ∈ s(z.val,w.val) → v ∉ (join b' ⟨c,hc'⟩).val
      rw [Sym2.mem_iff]
      rintro (rfl | rfl) hv
      · exact hJoinCore b' ⟨c,hc'⟩ hv z.property
      · exact hMixed (z,i) b' ⟨c,hc⟩ ⟨c,hc'⟩ rfl (Sym2.mem_toFinset.mpr hv)
    · let w := exc (z',i') ⟨c,hc'⟩
      change v ∈ (join b ⟨c,hc⟩).val → v ∉ s(z'.val,w.val)
      rw [Sym2.mem_iff]
      rintro hv (rfl | rfl)
      · exact hJoinCore b ⟨c,hc⟩ hv z'.property
      · exact hMixed (z',i') b ⟨c,hc'⟩ ⟨c,hc⟩ rfl (Sym2.mem_toFinset.mpr hv)
    · intro hv hv'
      exact Finset.disjoint_left.mp
        (hJoin b b' ⟨c,hc⟩ ⟨c,hc'⟩ (fun he => hne (congrArg Sum.inr he)) rfl)
        (Sym2.mem_toFinset.mpr hv) (Sym2.mem_toFinset.mpr hv')
  obtain ⟨A,hSub,hMatch,hPair,hCount⟩ :=
    assemble_boundary_placements (univ : Finset J) colors copies endpoints (fun _ => ∅)
      (fun b => place b.val) (by intro c v; simp [quotientIncidences]) (by simp) (by simp)
      (fun b _ b' _ hne => ordinary_pattern_bundle_edges_disjoint G U hDis hne)
      (fun _ _ _ he => (notMem_empty _ he).elim)
      (fun b b' c hc hc' hne v => hSeparate b.val b'.val c hc hc'
        (fun he => hne (Subtype.ext he)) v)
  refine ⟨A,fun c => by simpa using (hSub c).2,hMatch,hPair,?_⟩
  intro c b
  have hc (c' : OrdinaryPatternColor count) : c' ∈ colors b ↔ ordinaryPatternUses b c'.1 = true := by
    simp [colors,ordinaryPatternBundleColors]
  by_cases h : ordinaryPatternUses b c.1 = true
  · simpa only [ite_eq_left h,ite_eq_left ((hc c).mpr h)] using hCount c b (mem_univ b)
  · simpa only [ite_eq_right h,ite_eq_right (fun k => h ((hc c).mp k))] using hCount c b (mem_univ b)

omit [Fintype V] [Nonempty I] in
theorem ordinary_pattern_used_bundle_image (p : OrdinaryBoundaryPattern I Z)
    (hEmpty : p.internalPairs = ∅) :
    (univ.filter (fun b => ordinaryPatternUses b p = true)).image ordinaryPatternBundleLabel =
      p.cutEdges := by
  have hUnpaired (z : Z) : ¬ p.paired z := by simp [OrdinaryBoundaryPattern.paired,hEmpty]
  ext e
  simp only [OrdinaryBoundaryPattern.cutEdges,hEmpty,image_empty,empty_union,
    mem_image,mem_filter,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨b,hb,rfl⟩
    rcases b with ⟨z,i⟩ | b
    · have he : ¬ p.paired z ∧ p.assignedCore z = i := of_decide_eq_true hb
      exact Or.inl ⟨z,he.1,by simp [ordinaryPatternBundleLabel,he.2]⟩
    · exact Or.inr ⟨b,of_decide_eq_true hb,rfl⟩
  · rintro (⟨z,hn,rfl⟩ | ⟨b,hb,rfl⟩)
    · exact ⟨.inl (z,p.assignedCore z),decide_eq_true ⟨hn,rfl⟩,rfl⟩
    · exact ⟨.inr b,decide_eq_true hb,rfl⟩

private theorem crossing_projection_iff (U : I → Finset V)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) (e : Sym2 V) :
    CopyCrosses (ordinaryPatternWholeCut U S) (endpoints e) ↔
      boundaryCrosses S (Sym2.map (ordinaryCutLabel U) e) := by
  conv_rhs => rw [← endpoints_eq e,Sym2.map_mk,boundary_crosses_mk]
  simp only [CopyCrosses,ordinaryPatternWholeCut,mem_filter,mem_univ,true_and]

/-- Assembling the chosen bundles realizes exactly the whole-cut statistic
used in (5.24), including when a cut separates exceptional singletons. -/
theorem ordinary_boundary_matching_whole_cut_count (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (p : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (hEmpty : p.internalPairs = ∅)
    (A : Finset (Sym2 V)) (hA : A ⊆ univ.biUnion (ordinaryPatternBundleEdges G U))
    (hCount : ∀ b, (A ∩ ordinaryPatternBundleEdges G U b).card =
      if ordinaryPatternUses b p = true then 1 else 0)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) :
    (crossingCopies endpoints A (ordinaryPatternWholeCut U S)).card = p.cutCrossings S := by
  let J := OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)
  let B := ordinaryPatternBundleEdges G U
  let cross (e : Sym2 V) := CopyCrosses (ordinaryPatternWholeCut U S) (endpoints e)
  let crossBundle (b : J) := boundaryCrosses S (ordinaryPatternBundleLabel b)
  have hCover : A ⊆ @Union.union (Finset (Sym2 V)) (@Finset.instUnion _ (Classical.decEq _))
      ∅ (@Finset.biUnion J (Sym2 V) (Classical.decEq _) univ B) := by
    intro e he
    obtain ⟨b,hb,heB⟩ := mem_biUnion.mp (hA he)
    letI : DecidableEq (Sym2 V) := Classical.decEq _
    have he' : e ∈ (univ : Finset J).biUnion B := mem_biUnion.mpr ⟨b,hb,heB⟩
    exact mem_union_right (∅ : Finset (Sym2 V)) he'
  have hCount' (b : J) :
      (@Inter.inter (Finset (Sym2 V)) (@Finset.instInter _ (Classical.decEq _)) A (B b)).card =
        @ite ℕ (ordinaryPatternUses b p = true) (Classical.propDecidable _) 1 0 := by
    have hI : @Inter.inter (Finset (Sym2 V)) (@Finset.instInter _ (Classical.decEq _)) A (B b) =
        A ∩ ordinaryPatternBundleEdges G U b := by
      ext e
      simp only [mem_inter,B]
    rw [hI,hCount]
    by_cases hb : ordinaryPatternUses b p = true <;> simp [hb]
  have hCross := boundary_matching_cut_count (univ : Finset J) B ∅ A cross crossBundle
    (fun b => ordinaryPatternUses b p = true) (empty_subset _) hCover
    (by simp) (fun b _ b' _ hne => ordinary_pattern_bundle_edges_disjoint G U hDis hne)
    (fun b _ e he => by
      change cross e ↔ boundaryCrosses S (ordinaryPatternBundleLabel b)
      rw [← ordinary_pattern_bundle_edge_label G U hDis b he]
      exact crossing_projection_iff U S e)
    (fun b _ => hCount' b)
  let active : Finset J := univ.filter (fun b => ordinaryPatternUses b p = true ∧ crossBundle b)
  have himage : active.image ordinaryPatternBundleLabel = p.cutEdges.filter (boundaryCrosses S) := by
    ext e
    rw [← ordinary_pattern_used_bundle_image p hEmpty]
    simp only [active,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨b,⟨hb,hc⟩,rfl⟩
      exact ⟨⟨b,hb,rfl⟩,hc⟩
    · rintro ⟨⟨b,hb,rfl⟩,hc⟩
      exact ⟨b,⟨hb,hc⟩,rfl⟩
  have hc : active.card = p.cutCrossings S := by
    unfold OrdinaryBoundaryPattern.cutCrossings
    rw [← himage,card_image_of_injective _ ordinary_pattern_bundle_label_injective]
  change (A.filter cross).card = _
  rw [hCross,filter_empty,card_empty,zero_add]
  rw [Finset.filter_congr_decidable (univ : Finset J)
    (fun b => ordinaryPatternUses b p = true ∧ crossBundle b) _]
  exact hc

omit [Fintype I] [Fintype Z] [Nonempty I] in
private theorem ordinary_bundle_label_not_diag (b : OrdinaryPatternBundle I Z) :
    ¬ (ordinaryPatternBundleLabel b).IsDiag := by
  rcases b with ⟨z,i⟩ | b
  · simp [ordinaryPatternBundleLabel]
  · exact fun he => b.property ((Sym2.isDiag_map Sum.inl_injective).mp he)

/-- Every chosen exterior edge has at most one endpoint in each core. -/
theorem ordinary_boundary_edge_no_core_internal (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I)
    {e : Sym2 V} (he : e ∈ univ.biUnion (ordinaryPatternBundleEdges G U)) :
    ¬ ((endpoints e).1 ∈ U i ∧ (endpoints e).2 ∈ U i) := by
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp he
  intro h
  have he := ordinary_pattern_bundle_edge_label G U hDis b hb
  conv_lhs at he => rw [← endpoints_eq e,Sym2.map_mk,
    ordinary_cut_label_of_core U hDis i h.1,ordinary_cut_label_of_core U hDis i h.2]
  exact ordinary_bundle_label_not_diag b (he ▸ by simp)

theorem ordinary_pattern_whole_cut_singleton (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) :
    ordinaryPatternWholeCut U {Sum.inl i} = U i := by
  ext v
  simp only [ordinaryPatternWholeCut,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro h
    have hOrd : v ∈ univ.biUnion U := by
      by_contra hn
      rw [ordinary_cut_label_of_exception U (mem_compl.mpr hn)] at h
      contradiction
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hOrd
    rw [ordinary_cut_label_of_core U hDis j hj] at h
    exact Sum.inl.inj h ▸ hj
  · exact ordinary_cut_label_of_core U hDis i

noncomputable def ordinaryBoundaryCovered (A : Finset (Sym2 V)) (W : Finset V) : Finset V :=
  W.filter (fun v => ∃ e ∈ A, Incident endpoints e v)

/-- A realizing matching has the same uncovered parity inside a core as
the original compressed matching, and covers at most the number of
exceptional vertices plus the number of joins there. -/
theorem ordinary_boundary_covered_parity_and_size (G M : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (p : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (hEmpty : p.internalPairs = ∅)
    (C : CompressedOrdinaryMatching M U) (hM : ∀ v, ∃! w, M.Adj v w)
    (hPat : C.pattern = p)
    (A : Finset (Sym2 V)) (hA : A ⊆ univ.biUnion (ordinaryPatternBundleEdges G U))
    (hMatch : ∀ v, (quotientIncidences endpoints A v).card ≤ 1)
    (hCount : ∀ b, (A ∩ ordinaryPatternBundleEdges G U b).card =
      if ordinaryPatternUses b p = true then 1 else 0)
    (i : I) :
    Even (U i \ ordinaryBoundaryCovered A (U i)).card ∧
      (ordinaryBoundaryCovered A (U i)).card ≤ ((univ.biUnion U)ᶜ : Finset V).card + p.joiningPairs.card := by
  have hCore := ordinary_pattern_whole_cut_singleton U hDis i
  have hCut := ordinary_boundary_matching_whole_cut_count G U hDis p hEmpty A hA hCount {Sum.inl i}
  rw [hCore] at hCut
  have hCovered := boundary_matching_core_card_eq_crossing A endpoints (U i) hMatch
    (fun _ he => ordinary_boundary_edge_no_core_internal G U hDis i (hA he))
  change (ordinaryBoundaryCovered A (U i)).card = _ at hCovered
  rw [hCut] at hCovered
  have hParity := C.pattern_cut_crossings_parity hDis hM {Sum.inl i}
  rw [hPat,hCore,← hCovered] at hParity
  have hSum := card_sdiff_add_card_eq_card (filter_subset (fun v => ∃ e ∈ A, Incident endpoints e v) (U i))
  change (U i \ ordinaryBoundaryCovered A (U i)).card +
    (ordinaryBoundaryCovered A (U i)).card = _ at hSum
  refine ⟨Nat.even_iff.mpr (by omega),?_⟩
  rw [hCovered]
  apply (card_filter_le _ _).trans
  simp only [OrdinaryBoundaryPattern.cutEdges,hEmpty,image_empty,empty_union]
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ card_image_le
  exact card_image_le.trans ((card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_coe _)))

/-- The load of a core vertex is at most its exterior degree since
distinct colors use distinct physical edges. -/
theorem ordinary_boundary_covered_load {D : Type*} [Fintype D]
    (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (A : D → Finset (Sym2 V))
    (hA : ∀ c, A c ⊆ univ.biUnion (ordinaryPatternBundleEdges G U))
    (hPair : Pairwise fun c c' => Disjoint (A c) (A c'))
    (i : I) (v : V) (hv : v ∈ U i) :
    (univ.filter (fun c => v ∈ ordinaryBoundaryCovered (A c) (U i))).card ≤
      (G.neighborFinset v \ U i).card := by
  let available := univ.biUnion (ordinaryPatternBundleEdges G U)
  have hSet : (univ.filter (fun c => v ∈ ordinaryBoundaryCovered (A c) (U i))) =
      (univ.filter (fun c => (quotientIncidences endpoints (A c) v).Nonempty)) := by
    ext c
    simp [ordinaryBoundaryCovered,hv,quotientIncidences,Finset.Nonempty]
  rw [hSet]
  refine (boundary_matching_vertex_load univ A available endpoints v (fun c _ => hA c)
    (fun _ _ _ _ hne => hPair hne)).trans ?_
  have hSub : quotientIncidences endpoints available v ⊆
      (G.neighborFinset v \ U i).map (Sym2.mkEmbedding v) := by
    intro e he
    obtain ⟨he,hInc⟩ := mem_filter.mp he
    have hNot := ordinary_boundary_edge_no_core_internal G U hDis i he
    have hEdge : e ∈ G.edgeFinset := by
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp he
      exact ordinary_pattern_bundle_edges_subset G U b hb
    have hEnds := endpoints_eq e
    obtain h | h := hInc
    · rw [h] at hEnds
      have hAdj := mem_edgeFinset.mp (hEnds.symm ▸ hEdge : s(v,(endpoints e).2) ∈ G.edgeFinset)
      have hOutside : (endpoints e).2 ∉ U i := fun hm => hNot ⟨h.symm ▸ hv,hm⟩
      exact mem_map.mpr ⟨(endpoints e).2,mem_sdiff.mpr
        ⟨(mem_neighborFinset _ _ _).mpr hAdj,hOutside⟩,hEnds⟩
    · rw [h] at hEnds
      have hAdj := (mem_edgeFinset.mp (hEnds.symm ▸ hEdge : s((endpoints e).1,v) ∈ G.edgeFinset)).symm
      have hOutside : (endpoints e).1 ∉ U i := fun hm => hNot ⟨hm,h.symm ▸ hv⟩
      exact mem_map.mpr ⟨(endpoints e).1,mem_sdiff.mpr
        ⟨(mem_neighborFinset _ _ _).mpr hAdj,hOutside⟩,Sym2.eq_swap.trans hEnds⟩
  exact (card_le_card hSub).trans_eq (card_map _)

theorem ordinary_boundary_covers_exception (G : SimpleGraph V) (U : I → Finset V)
    (p : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (hEmpty : p.internalPairs = ∅)
    (A : Finset (Sym2 V))
    (hCount : ∀ b, (A ∩ ordinaryPatternBundleEdges G U b).card =
      if ordinaryPatternUses b p = true then 1 else 0)
    (z : ↥((univ.biUnion U)ᶜ : Finset V)) :
    (quotientIncidences endpoints A z.val).Nonempty := by
  let b : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V) := .inl (z,p.assignedCore z)
  have h : ordinaryPatternUses b p = true := by
    simp [b,ordinaryPatternUses,OrdinaryBoundaryPattern.paired,hEmpty]
  have hn : (A ∩ ordinaryPatternBundleEdges G U b).Nonempty :=
    card_pos.mp (by rw [hCount b,ite_eq_left h]; decide)
  obtain ⟨e,he⟩ := hn
  obtain ⟨heA,heB⟩ := mem_inter.mp he
  obtain ⟨w,_,rfl⟩ := mem_map.mp heB
  exact ⟨_,mem_filter.mpr ⟨heA,(incident_endpoints_iff _ _).mpr (by simp)⟩⟩

/-- The simultaneous exterior matchings satisfy the per-color and
per-vertex conditions needed to apply Lemma 3.22 in each ordinary core. -/
theorem exists_ordinary_boundary_completion_data {J : Type*}
    (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (t a : ℕ) (ha : 1 ≤ a)
    (ht : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hOutside : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (M : J → SimpleGraph V) (C : ∀ j, CompressedOrdinaryMatching (M j) U)
    (hM : ∀ j v, ∃! w, (M j).Adj v w)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (hEmpty : ∀ p, 0 < count p → p.internalPairs = ∅)
    (hJoins : ∀ p, 0 < count p → p.joiningPairs.card ≤ 3)
    (hFound : ∀ p, 0 < count p → ∃ j, (C j).pattern = p) (η : ℝ)
    (hDemand : ∀ b, patternDemand ordinaryPatternUses (fun p => count p) b ≤
      (1 - η) * (ordinaryPatternBundleEdges G U b).card)
    (hMargin : ∀ b p, 0 < count p → ordinaryPatternUses b p = true →
      (t + 8 : ℝ) * a ≤ η * (ordinaryPatternBundleEdges G U b).card) :
    ∃ A : OrdinaryPatternColor count → Finset (Sym2 V),
      (∀ c, A c ⊆ univ.biUnion (ordinaryPatternBundleEdges G U)) ∧
      (∀ c v, (quotientIncidences endpoints (A c) v).card ≤ 1) ∧
      (Pairwise fun c c' => Disjoint (A c) (A c')) ∧
      (∀ c b, ((A c) ∩ ordinaryPatternBundleEdges G U b).card =
        if ordinaryPatternUses b c.1 = true then 1 else 0) ∧
      (∀ c (z : ↥((univ.biUnion U)ᶜ : Finset V)), (quotientIncidences endpoints (A c) z.val).Nonempty) ∧
      (∀ c S, (crossingCopies endpoints (A c) (ordinaryPatternWholeCut U S)).card = c.1.cutCrossings S) ∧
      (∀ c i, Even (U i \ ordinaryBoundaryCovered (A c) (U i)).card ∧
        (ordinaryBoundaryCovered (A c) (U i)).card ≤ t + 3) ∧
      (∀ i v, v ∈ U i →
        (univ.filter (fun c => v ∈ ordinaryBoundaryCovered (A c) (U i))).card ≤ a) := by
  obtain ⟨A,hA,hMatch,hPair,hCount⟩ :=
    exists_selected_ordinary_boundary_matchings G U hDis t a ha ht hOutside count hJoins η hDemand hMargin
  have hPos (c : OrdinaryPatternColor count) : 0 < count c.1 := Nat.zero_lt_of_lt c.2.isLt
  refine ⟨A,hA,hMatch,hPair,hCount,?_,?_,?_,?_⟩
  · intro c z
    exact ordinary_boundary_covers_exception G U c.1 (hEmpty c.1 (hPos c)) (A c) (hCount c) z
  · intro c S
    exact ordinary_boundary_matching_whole_cut_count G U hDis c.1 (hEmpty c.1 (hPos c))
      (A c) (hA c) (hCount c) S
  · intro c i
    obtain ⟨j,hj⟩ := hFound c.1 (hPos c)
    obtain ⟨hEven,hSize⟩ := ordinary_boundary_covered_parity_and_size G (M j) U hDis c.1
      (hEmpty c.1 (hPos c)) (C j) (hM j) hj (A c) (hA c) (hMatch c) (hCount c) i
    exact ⟨hEven,hSize.trans (Nat.add_le_add ht (hJoins c.1 (hPos c)))⟩
  · intro i v hv
    exact (ordinary_boundary_covered_load G U hDis A hA hPair i v hv).trans (hOutside i v hv)

/-- Only the requests for a bundle consume its edges. This leaves the
reserved capacity available for absorption after core completion. -/
theorem ordinary_boundary_matching_bundle_reserve (G : SimpleGraph V) (U : I → Finset V)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (A : OrdinaryPatternColor count → Finset (Sym2 V))
    (hPair : Pairwise fun c c' => Disjoint (A c) (A c'))
    (hCount : ∀ c b, ((A c) ∩ ordinaryPatternBundleEdges G U b).card =
      if ordinaryPatternUses b c.1 = true then 1 else 0)
    (b : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)) (r : ℕ)
    (hReserve : (r : ℝ) + patternDemand ordinaryPatternUses (fun p => count p) b ≤
      (ordinaryPatternBundleEdges G U b).card) :
    r ≤ (ordinaryPatternBundleEdges G U b \ univ.biUnion A).card := by
  let B := ordinaryPatternBundleEdges G U b
  have hUnion : B ∩ univ.biUnion A = univ.biUnion (fun c => A c ∩ B) := by
    ext e
    simp only [mem_inter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨he,c,hc⟩
      exact ⟨c,hc,he⟩
    · rintro ⟨c,hc,he⟩
      exact ⟨he,c,hc⟩
  have hDis : ((univ : Finset (OrdinaryPatternColor count)) : Set (OrdinaryPatternColor count)).PairwiseDisjoint
      (fun c => A c ∩ B) := by
    intro c _ c' _ hne
    exact (hPair hne).mono inter_subset_left inter_subset_left
  have hRemoved : (B ∩ univ.biUnion A).card = (ordinaryPatternBundleColors count b).card := by
    rw [hUnion,card_biUnion hDis,ordinaryPatternBundleColors,card_filter]
    apply sum_congr rfl
    intro c _
    rw [hCount]
  rw [← ordinary_pattern_bundle_colors_card] at hReserve
  have hb : r + (ordinaryPatternBundleColors count b).card ≤ B.card := by exact_mod_cast hReserve
  have hPart := card_sdiff_add_card_inter B (univ.biUnion A)
  change r ≤ (B \ univ.biUnion A).card
  omega

end OverfullWork.ChenShan
