module

public import OverfullWork.ChenShanOrdinaryPatternForest
public import OverfullWork.ChenShanExceptionalStar

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V I Z : Type*} [Fintype V] [Fintype I] [Nonempty I]
noncomputable local instance (priority := high) ordinaryCutEdgeDecidableEq (A B : Type*) :
    DecidableEq (Sym2 (A ⊕ B)) := Classical.decEq _

/-- A pattern marks an exceptional vertex as paired exactly when one
of its exceptional pairs is incident to that vertex. -/
def OrdinaryBoundaryPattern.paired (p : OrdinaryBoundaryPattern I Z) (z : Z) : Prop :=
  ∃ e ∈ p.internalPairs, z ∈ e.val

/-- The encoded graph has one label per core and one per exceptional
vertex. The three pattern fields give its three kinds of edges. -/
noncomputable def OrdinaryBoundaryPattern.cutEdges [Fintype Z]
    (p : OrdinaryBoundaryPattern I Z) : Finset (Sym2 (I ⊕ Z)) :=
  (p.internalPairs.image (fun e => Sym2.map Sum.inr e.val)) ∪
    ((univ.filter (fun z => ¬ p.paired z)).image (fun z => s(Sum.inr z,Sum.inl (p.assignedCore z)))) ∪
    (p.joiningPairs.image (fun e => Sym2.map Sum.inl e.val))

noncomputable def OrdinaryBoundaryPattern.cutCrossings [Fintype Z]
    (p : OrdinaryBoundaryPattern I Z) (S : Finset (I ⊕ Z)) : ℕ :=
  (p.cutEdges.filter (boundaryCrosses S)).card

/-- Collapse each core to its label while keeping each exceptional
vertex as its own label. -/
noncomputable def ordinaryCutLabel (U : I → Finset V) (v : V) :
    I ⊕ ↥((univ.biUnion U)ᶜ : Finset V) :=
  if hv : v ∈ ((univ.biUnion U)ᶜ : Finset V) then Sum.inr ⟨v,hv⟩
  else Sum.inl ((ordinaryQuotient U).part v)

noncomputable def ordinaryPatternWholeCut (U : I → Finset V)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) : Finset V :=
  univ.filter (fun v => ordinaryCutLabel U v ∈ S)

theorem ordinary_cut_label_of_core (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) {v : V} (hv : v ∈ U i) :
    ordinaryCutLabel U v = Sum.inl i := by
  have hn : v ∉ ((univ.biUnion U)ᶜ : Finset V) :=
    fun he => (mem_compl.mp he) (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
  simp only [ordinaryCutLabel,dite_eq_right hn,ordinaryQuotient_part U hDis i hv]

theorem ordinary_cut_label_of_exception (U : I → Finset V) {v : V}
    (hv : v ∈ ((univ.biUnion U)ᶜ : Finset V)) :
    ordinaryCutLabel U v = Sum.inr ⟨v,hv⟩ :=
  dite_eq_left hv

private theorem boundary_crosses_mk {W : Type*} (S : Finset W) (x y : W) :
    boundaryCrosses S s(x,y) ↔ CopyCrosses S (x,y) := by
  simp only [boundaryCrosses,CopyCrosses,Sym2.mem_iff]
  have he (P : W → Prop) : (∃ v, (v = x ∨ v = y) ∧ P v) ↔ P x ∨ P y := by
    constructor
    · rintro ⟨v,hv,h⟩
      rcases hv with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨x,Or.inl rfl,h⟩
      · exact ⟨y,Or.inr rfl,h⟩
  rw [he,he]
  tauto

namespace CompressedOrdinaryMatching

variable {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)

omit [Fintype V] in
private theorem edge_of_copy (e : Copies (ofSimpleGraph M)) : e.1 ∈ M.edgeSet := by
  by_contra h
  have he := e.2.isLt
  change e.2.val < (ofSimpleGraph M).mult e.1 at he
  simp [ofSimpleGraph,h] at he

omit [Fintype V] in
private theorem copy_of_edge {e : Sym2 V} (he : e ∈ M.edgeSet) :
    ∃ a : Copies (ofSimpleGraph M), a.1 = e :=
  ⟨⟨e,⟨0,by simp [ofSimpleGraph,he]⟩⟩,rfl⟩

omit [Nonempty I] in
private theorem fixed_copy_of_exception_on_edge (e : Copies (ofSimpleGraph M))
    {v : V} (hv : v ∈ ((univ.biUnion U)ᶜ : Finset V)) (he : v ∈ e.1) :
    e ∈ ordinaryBoundaryFixedCopies M U := by
  rw [← endpoints_eq e.1,Sym2.mem_iff] at he
  exact mem_filter.mpr ⟨mem_univ _,he.elim
    (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr (h ▸ hv))⟩

theorem paired_iff_has_exceptional_partner (z : ↥((univ.biUnion U)ᶜ : Finset V)) :
    C.pattern.paired z ↔ ∃ w ∈ ((univ.biUnion U)ᶜ : Finset V), M.Adj z.val w := by
  constructor
  · rintro ⟨⟨e,hn⟩,he,hz⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : M.Adj x.val y.val := by
        have h := (mem_filter.mp he).2
        exact h
      rcases Sym2.mem_iff.mp hz with h | h
      · exact ⟨y.val,y.property,h ▸ hxy⟩
      · exact ⟨x.val,x.property,h ▸ hxy.symm⟩
  · rintro ⟨w,hw,h⟩
    let z' : ↥((univ.biUnion U)ᶜ : Finset V) := ⟨w,hw⟩
    have hne : z ≠ z' := fun he => h.ne (congrArg Subtype.val he)
    exact ⟨⟨s(z,z'),by simpa using hne⟩,
      mem_filter.mpr ⟨mem_univ _,show (M.induce _).Adj z z' from h⟩,by simp⟩

private theorem assigned_core_of_matching_partner (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hM : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((univ.biUnion U)ᶜ : Finset V)) (i : I) (w : V) (hw : w ∈ U i)
    (hAdj : M.Adj z.val w) :
    ¬ C.pattern.paired z ∧ C.pattern.assignedCore z = i := by
  obtain ⟨u,_,hUnique⟩ := hM z.val
  have hUnpaired : ¬ C.pattern.paired z := by
    intro he
    obtain ⟨v,hv,hv'⟩ := (C.paired_iff_has_exceptional_partner z).mp he
    have heq := (hUnique w hAdj).trans (hUnique v hv').symm
    exact (mem_compl.mp hv) (mem_biUnion.mpr ⟨i,mem_univ _,heq ▸ hw⟩)
  refine ⟨hUnpaired,?_⟩
  obtain ⟨v,hv,hadj⟩ := C.exception_in_assigned_core hM z (by
    intro y hy he
    exact hUnpaired ((C.paired_iff_has_exceptional_partner z).mpr ⟨y,hy,he⟩))
  have heq := (hUnique v hadj).trans (hUnique w hAdj).symm
  by_contra hn
  exact Finset.disjoint_left.mp (hDis hn) hv (heq.symm ▸ hw)

private theorem ordinary_cut_map_of_join (e : Copies (ofSimpleGraph M))
    (he : e ∉ ordinaryBoundaryFixedCopies M U) :
    Sym2.map (ordinaryCutLabel U) e.1 =
      Sym2.map Sum.inl s((ordinaryBoundaryQuotientEnds M U e).1,(ordinaryBoundaryQuotientEnds M U e).2) := by
  have hLeft : (ends (ofSimpleGraph M) e).1 ∉ ((univ.biUnion U)ᶜ : Finset V) := fun h =>
    he (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
  have hRight : (ends (ofSimpleGraph M) e).2 ∉ ((univ.biUnion U)ᶜ : Finset V) := fun h =>
    he (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
  conv_lhs => rw [← endpoints_eq e.1,Sym2.map_mk]
  have hL : ordinaryCutLabel U (endpoints e.1).1 =
      Sum.inl (ordinaryBoundaryQuotientEnds M U e).1 := dite_eq_right hLeft
  have hR : ordinaryCutLabel U (endpoints e.1).2 =
      Sum.inl (ordinaryBoundaryQuotientEnds M U e).2 := dite_eq_right hRight
  rw [hL,hR,Sym2.map_mk]

private theorem mapped_exceptional_edge_mem_pattern
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ v, ∃! w, M.Adj v w)
    (x y : V) (hx : x ∈ ((univ.biUnion U)ᶜ : Finset V)) (hxy : M.Adj x y) :
    Sym2.map (ordinaryCutLabel U) s(x,y) ∈ C.pattern.cutEdges := by
  let X : ↥((univ.biUnion U)ᶜ : Finset V) := ⟨x,hx⟩
  rw [Sym2.map_mk,ordinary_cut_label_of_exception U hx]
  by_cases hy : y ∈ ((univ.biUnion U)ᶜ : Finset V)
  · let Y : ↥((univ.biUnion U)ᶜ : Finset V) := ⟨y,hy⟩
    have hne : X ≠ Y := fun he => hxy.ne (congrArg Subtype.val he)
    let p : {e : Sym2 ↥((univ.biUnion U)ᶜ : Finset V) // ¬e.IsDiag} :=
      ⟨s(X,Y),by simpa using hne⟩
    rw [ordinary_cut_label_of_exception U hy]
    apply mem_union_left
    apply mem_union_left
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,show (M.induce _).Adj X Y from hxy⟩,rfl⟩
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (not_not.mp (mem_compl.not.mp hy))
    obtain ⟨hPair,hAssign⟩ := C.assigned_core_of_matching_partner hDis hM X i y hi hxy
    rw [ordinary_cut_label_of_core U hDis i hi]
    apply mem_union_left
    apply mem_union_right
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,hPair⟩,congrArg (fun j => s(Sum.inr X,Sum.inl j)) hAssign⟩

/-- The three encoded edge families are exactly the projection of
the compressed matching's physical copies. -/
theorem pattern_cut_edges_eq_image
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ v, ∃! w, M.Adj v w) :
    C.copies.image (fun e => Sym2.map (ordinaryCutLabel U) e.1) = C.pattern.cutEdges := by
  ext f
  constructor
  · intro hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    by_cases hk : e ∈ ordinaryBoundaryFixedCopies M U
    · have hk' := (mem_filter.mp hk).2
      have ha : M.Adj (endpoints e.1).1 (endpoints e.1).2 := by
        rw [← mem_edgeSet,endpoints_eq]
        exact edge_of_copy e
      rcases hk' with hl | hr
      · rw [← endpoints_eq e.1]
        exact C.mapped_exceptional_edge_mem_pattern hDis hM _ _ hl ha
      · rw [← endpoints_eq e.1,Sym2.eq_swap]
        exact C.mapped_exceptional_edge_mem_pattern hDis hM _ _ hr ha.symm
    · let ep := ordinaryBoundaryQuotientEnds M U e
      let p : {e : Sym2 I // ¬e.IsDiag} := ⟨s(ep.1,ep.2),by
        simpa using C.joining_loopless e (mem_sdiff.mpr ⟨he,hk⟩)⟩
      apply mem_union_right
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,e,mem_sdiff.mpr ⟨he,hk⟩,rfl⟩,
        (ordinary_cut_map_of_join e hk).symm⟩
  · intro hf
    rcases mem_union.mp hf with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨⟨p,hp⟩,he,rfl⟩ := mem_image.mp h
        induction p using Sym2.inductionOn with
        | hf x y =>
          have hAdj : M.Adj x.val y.val := (mem_filter.mp he).2
          obtain ⟨e,heq⟩ := copy_of_edge ((mem_edgeSet (G := M)).mpr hAdj)
          have hk := fixed_copy_of_exception_on_edge (U := U) e x.property (by simp [heq])
          exact mem_image.mpr ⟨e,C.fixed hk,by
            rw [heq,Sym2.map_mk,ordinary_cut_label_of_exception U x.property,
              ordinary_cut_label_of_exception U y.property,Sym2.map_mk]⟩
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        have hUnpaired := (mem_filter.mp hz).2
        obtain ⟨w,hw,hAdj⟩ := C.exception_in_assigned_core hM z (by
          intro y hy hAdj'
          exact hUnpaired ((C.paired_iff_has_exceptional_partner z).mpr ⟨y,hy,hAdj'⟩))
        obtain ⟨e,heq⟩ := copy_of_edge ((mem_edgeSet (G := M)).mpr hAdj)
        have hk := fixed_copy_of_exception_on_edge (U := U) e z.property (by simp [heq])
        exact mem_image.mpr ⟨e,C.fixed hk,by
          rw [heq,Sym2.map_mk,ordinary_cut_label_of_exception U z.property,
            ordinary_cut_label_of_core U hDis _ hw]⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨e,⟨he,hEq⟩,_⟩ := C.joining_pair_unique_copy p hp
      exact mem_image.mpr ⟨e,(mem_sdiff.mp he).1,
        (ordinary_cut_map_of_join e (mem_sdiff.mp he).2).trans (congrArg (Sym2.map Sum.inl) hEq)⟩

private theorem ordinary_cut_label_eq_exception (U : I → Finset V) (x : V)
    (z : ↥((univ.biUnion U)ᶜ : Finset V)) (h : ordinaryCutLabel U x = Sum.inr z) :
    x = z.val := by
  by_cases hx : x ∈ ((univ.biUnion U)ᶜ : Finset V)
  · rw [ordinary_cut_label_of_exception U hx] at h
    exact congrArg Subtype.val (Sum.inr.inj h)
  · have he : ordinaryCutLabel U x = Sum.inl ((ordinaryQuotient U).part x) := dite_eq_right hx
    rw [he] at h
    cases h

/-- Compression is faithful after projection. At an exceptional label
the physical matching supplies only one incident copy, and between
core labels the forest has only one copy per unordered pair. -/
theorem pattern_cut_projection_injective :
    Set.InjOn (fun e : Copies (ofSimpleGraph M) => Sym2.map (ordinaryCutLabel U) e.1) ↑C.copies := by
  have hException (e : Copies (ofSimpleGraph M)) (he : e ∈ C.copies)
      (f : Copies (ofSimpleGraph M)) (hf : f ∈ C.copies)
      (x : V) (hx : x ∈ ((univ.biUnion U)ᶜ : Finset V)) (hxE : x ∈ e.1)
      (heq : Sym2.map (ordinaryCutLabel U) e.1 = Sym2.map (ordinaryCutLabel U) f.1) :
      e = f := by
    let z : ↥((univ.biUnion U)ᶜ : Finset V) := ⟨x,hx⟩
    have hvE : Sum.inr z ∈ Sym2.map (ordinaryCutLabel U) e.1 :=
      Sym2.mem_map.mpr ⟨x,hxE,ordinary_cut_label_of_exception U hx⟩
    obtain ⟨y,hy,hyLabel⟩ := Sym2.mem_map.mp (heq ▸ hvE)
    have hyx := ordinary_cut_label_eq_exception U y z hyLabel
    have hvF : x ∈ f.1 := by
      change z.val ∈ f.1
      rwa [← hyx]
    rw [← endpoints_eq e.1,Sym2.mem_iff] at hxE
    rw [← endpoints_eq f.1,Sym2.mem_iff] at hvF
    apply card_le_one.mp (C.incidence_le_one x) e ?_ f ?_
    · exact mem_filter.mpr ⟨he,hxE.elim (fun hl => Or.inl hl.symm) (fun hr => Or.inr hr.symm)⟩
    · exact mem_filter.mpr ⟨hf,hvF.elim (fun hl => Or.inl hl.symm) (fun hr => Or.inr hr.symm)⟩
  have hEndpoints (e : Copies (ofSimpleGraph M)) :
      (ends (ofSimpleGraph M) e).1 ∈ e.1 ∧ (ends (ofSimpleGraph M) e).2 ∈ e.1 := by
    change (endpoints e.1).1 ∈ e.1 ∧ (endpoints e.1).2 ∈ e.1
    let x := (endpoints e.1).1
    let y := (endpoints e.1).2
    have he : s(x,y) = e.1 := endpoints_eq e.1
    exact ⟨(congrArg (fun f : Sym2 V => x ∈ f) he).mp (Sym2.mem_mk_left x y),
      (congrArg (fun f : Sym2 V => y ∈ f) he).mp (Sym2.mem_mk_right x y)⟩
  intro e he f hf hEq
  change Sym2.map (ordinaryCutLabel U) e.1 = Sym2.map (ordinaryCutLabel U) f.1 at hEq
  by_cases heK : e ∈ ordinaryBoundaryFixedCopies M U
  · obtain ⟨_,hk⟩ := mem_filter.mp heK
    exact hk.elim (fun hl => hException e he f hf _ hl (hEndpoints e).1 hEq)
      (fun hr => hException e he f hf _ hr (hEndpoints e).2 hEq)
  by_cases hfK : f ∈ ordinaryBoundaryFixedCopies M U
  · obtain ⟨_,hk⟩ := mem_filter.mp hfK
    exact hk.elim (fun hl => (hException f hf e he _ hl (hEndpoints f).1 hEq.symm).symm)
      (fun hr => (hException f hf e he _ hr (hEndpoints f).2 hEq.symm).symm)
  rw [ordinary_cut_map_of_join e heK,ordinary_cut_map_of_join f hfK,Sym2.map_mk,Sym2.map_mk] at hEq
  refine C.joining_injective (mem_sdiff.mpr ⟨he,heK⟩) (mem_sdiff.mpr ⟨hf,hfK⟩) ?_
  rcases Sym2.eq_iff.mp hEq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Sum.inl.inj h₁,Sum.inl.inj h₂⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Sum.inl.inj h₁,Sum.inl.inj h₂⟩)

private theorem ordinary_cut_crosses_iff (U : I → Finset V)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) (e : Copies (ofSimpleGraph M)) :
    boundaryCrosses S (Sym2.map (ordinaryCutLabel U) e.1) ↔
      CopyCrosses (ordinaryPatternWholeCut U S) (ends (ofSimpleGraph M) e) := by
  conv_lhs => rw [← endpoints_eq e.1,Sym2.map_mk,boundary_crosses_mk]
  simp [CopyCrosses,ordinaryPatternWholeCut]
  rfl

/-- The cut statistic is exactly the number of physical compressed
copies crossing the corresponding whole cut. -/
theorem pattern_cut_crossings_eq_copy_card
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ v, ∃! w, M.Adj v w)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) :
    C.pattern.cutCrossings S =
      (crossingCopies (ends (ofSimpleGraph M)) C.copies (ordinaryPatternWholeCut U S)).card := by
  let F := crossingCopies (ends (ofSimpleGraph M)) C.copies (ordinaryPatternWholeCut U S)
  let project (e : Copies (ofSimpleGraph M)) := Sym2.map (ordinaryCutLabel U) e.1
  have he : F.image project = C.pattern.cutEdges.filter (boundaryCrosses S) := by
    rw [← C.pattern_cut_edges_eq_image hDis hM]
    ext p
    constructor
    · intro hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      obtain ⟨he,hCross⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,(ordinary_cut_crosses_iff U S e).mpr hCross⟩
    · intro hp
      obtain ⟨hp,hCross⟩ := mem_filter.mp hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(ordinary_cut_crosses_iff U S e).mp hCross⟩,rfl⟩
  unfold OrdinaryBoundaryPattern.cutCrossings
  rw [← he]
  exact card_image_of_injOn (C.pattern_cut_projection_injective.mono
    (fun _ he => (mem_filter.mp he).1))

/-- The compressed statistic never exceeds the crossing count of
its original perfect matching. -/
theorem pattern_cut_crossings_le_matching_cut
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ v, ∃! w, M.Adj v w)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) :
    C.pattern.cutCrossings S ≤ (ofSimpleGraph M).cutSize (ordinaryPatternWholeCut U S) := by
  rw [C.pattern_cut_crossings_eq_copy_card hDis hM,← original_cut_copy_card]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

/-- A whole-cut statistic retains the parity of the original vertex
shore. The uncovered vertices lie in whole cores and occur in even
numbers within each such core. -/
theorem pattern_cut_crossings_parity
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ v, ∃! w, M.Adj v w)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) :
    C.pattern.cutCrossings S % 2 = (ordinaryPatternWholeCut U S).card % 2 := by
  let g := ofSimpleGraph M
  let X := ordinaryPatternWholeCut U S
  let K := boundaryColorVertices g C.copies
  let A := univ.filter (fun i => Sum.inl i ∈ S)
  have hX (v : V) : v ∈ X ↔ ordinaryCutLabel U v ∈ S := by
    simp [X,ordinaryPatternWholeCut]
  have hUncovered : X \ K = A.biUnion (fun i => U i \ K) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hx,hk⟩ := mem_sdiff.mp hv
      have hz : v ∈ univ.biUnion U := by
        by_contra hn
        exact hk (C.covers_exceptional v (mem_compl.mpr hn))
      obtain ⟨i,_,hv⟩ := mem_biUnion.mp hz
      have hs := (hX v).mp hx
      rw [ordinary_cut_label_of_core U hDis i hv] at hs
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hs⟩,mem_sdiff.mpr ⟨hv,hk⟩⟩
    · intro hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      obtain ⟨hu,hk⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(hX v).mpr (by
        rw [ordinary_cut_label_of_core U hDis i hu]
        exact (mem_filter.mp hi).2),hk⟩
  have hEven : Even (X \ K).card := by
    rw [hUncovered,card_biUnion]
    · choose half hHalf using C.even_uncovered
      refine ⟨∑ i ∈ A, half i,?_⟩
      simp only [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => hHalf i)
    · intro i _ j _ hne
      exact (hDis hne).mono sdiff_subset sdiff_subset
  have hParity := boundary_color_shore_parity g C.copies X C.incidence_le_one
  have hCard := card_sdiff_add_card_inter X K
  change C.pattern.cutCrossings S % 2 = X.card % 2
  rw [C.pattern_cut_crossings_eq_copy_card hDis hM,← hCard,Nat.add_mod,Nat.even_iff.mp hEven,
    zero_add,Nat.mod_mod]
  exact hParity.symm

end CompressedOrdinaryMatching

section WeightedCuts

variable {J : Type*} [Fintype J]

/-- Equation (5.24). Weighted crossing counts of the patterns are
bounded by the original cut, since compression only removes copies. -/
theorem ordinary_pattern_weighted_cut_le (G : MultiGraph V) (U : I → Finset V)
    (M : J → SimpleGraph V) (C : ∀ j, CompressedOrdinaryMatching (M j) U) (w : J → ℝ)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ j v, ∃! u, (M j).Adj v u)
    (hw : ∀ j, 0 ≤ w j)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then w j else 0) = G.mult e)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) :
    (∑ p, ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p * (p.cutCrossings S : ℝ)) ≤
      (G.cutSize (ordinaryPatternWholeCut U S) : ℝ) := by
  rw [ordinary_boundary_pattern_weighted_statistic,
    ← matching_marginals_give_cut_sum G M w hMarg (ordinaryPatternWholeCut U S)]
  apply sum_le_sum
  intro j _
  rw [boundary_matching_cut_eq]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast (C j).pattern_cut_crossings_le_matching_cut hDis (hM j) S) (hw j)

/-- Every positive-weight pattern crosses each odd whole shore. -/
theorem ordinary_positive_pattern_crosses_odd_whole_cut (U : I → Finset V)
    (M : J → SimpleGraph V) (C : ∀ j, CompressedOrdinaryMatching (M j) U) (w : J → ℝ)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ j v, ∃! u, (M j).Adj v u)
    (S : Finset (I ⊕ ↥((univ.biUnion U)ᶜ : Finset V))) (hOdd : Odd (ordinaryPatternWholeCut U S).card)
    (p : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V))
    (hp : 0 < ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p) :
    1 ≤ p.cutCrossings S := by
  have hReal : ∃ j, (C j).pattern = p := by
    by_contra! h
    simp [ordinaryBoundaryPatternWeight,h] at hp
  obtain ⟨j,rfl⟩ := hReal
  have he := (C j).pattern_cut_crossings_parity hDis (hM j) S
  exact (Nat.odd_iff.mpr (he.trans (Nat.odd_iff.mp hOdd))).pos

end WeightedCuts


end OverfullWork.ChenShan
