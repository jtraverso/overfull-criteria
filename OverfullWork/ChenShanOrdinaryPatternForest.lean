module

public import OverfullWork.ChenShanOrdinaryPatternCapacity

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V I Z : Type*} [Fintype V] [Fintype I] [Nonempty I]

/-- The simple graph on the core labels encoded by the joining pairs. -/
noncomputable def OrdinaryBoundaryPattern.joinGraph (p : OrdinaryBoundaryPattern I Z) : SimpleGraph I :=
  fromEdgeSet (Subtype.val '' (p.joiningPairs : Set {e : Sym2 I // ¬e.IsDiag}))

theorem CompressedOrdinaryMatching.pattern_join_graph
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U) :
    C.pattern.joinGraph =
      quotientCopySupport (ordinaryBoundaryQuotientEnds M U)
        (C.copies \ ordinaryBoundaryFixedCopies M U) := by
  ext x y
  change ((∃ p ∈ C.pattern.joiningPairs, p.val = s(x,y)) ∧ x ≠ y) ↔
    ((∃ e ∈ C.copies \ ordinaryBoundaryFixedCopies M U,
      s((ordinaryBoundaryQuotientEnds M U e).1,(ordinaryBoundaryQuotientEnds M U e).2) = s(x,y)) ∧ x ≠ y)
  constructor
  · rintro ⟨⟨p,hp,rfl'⟩,hne⟩
    obtain ⟨e,he,he'⟩ := (mem_filter.mp hp).2
    exact ⟨⟨e,he,he'.trans rfl'⟩,hne⟩
  · rintro ⟨⟨e,he,hEq⟩,hne⟩
    let p : {e : Sym2 I // ¬e.IsDiag} := ⟨s(x,y),by simpa using hne⟩
    exact ⟨⟨p,mem_filter.mpr ⟨mem_univ _,e,he,hEq⟩,rfl⟩,hne⟩

theorem CompressedOrdinaryMatching.pattern_join_graph_acyclic
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U) :
    C.pattern.joinGraph.IsAcyclic := by
  rw [C.pattern_join_graph]
  exact C.joining_acyclic

theorem CompressedOrdinaryMatching.pattern_join_pairs_card
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U) :
    C.pattern.joiningPairs.card = (C.copies \ ordinaryBoundaryFixedCopies M U).card := by
  let X := C.copies \ ordinaryBoundaryFixedCopies M U
  let proj (e : ↥X) : {p : Sym2 I // ¬p.IsDiag} :=
    ⟨s((ordinaryBoundaryQuotientEnds M U e.val).1,(ordinaryBoundaryQuotientEnds M U e.val).2),
      by simpa using C.joining_loopless e.val e.property⟩
  let emb : ↥X ↪ {p : Sym2 I // ¬p.IsDiag} :=
    ⟨proj,fun e f he => Subtype.ext
      (C.joining_injective e.property f.property (congrArg Subtype.val he))⟩
  have hEq : (univ : Finset ↥X).map emb = C.pattern.joiningPairs := by
    ext p
    constructor
    · intro hp
      obtain ⟨e,_,rfl⟩ := mem_map.mp hp
      exact mem_filter.mpr ⟨mem_univ _,e.val,e.property,rfl⟩
    · intro hp
      obtain ⟨e,he,hPair⟩ := (mem_filter.mp hp).2
      exact mem_map.mpr ⟨⟨e,he⟩,mem_univ _,Subtype.ext hPair⟩
  rw [← hEq,card_map,card_univ,Fintype.card_coe]

theorem CompressedOrdinaryMatching.pattern_join_graph_card_le
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U) :
    C.pattern.joinGraph.edgeFinset.card ≤ Fintype.card I - 1 := by
  have hSub : C.pattern.joinGraph.edgeFinset ⊆ C.pattern.joiningPairs.image Subtype.val := by
    intro e he
    have he' := mem_edgeFinset.mp he
    change e ∈ (fromEdgeSet (Subtype.val '' (C.pattern.joiningPairs : Set {p : Sym2 I // ¬p.IsDiag}))).edgeSet at he'
    rw [edgeSet_fromEdgeSet] at he'
    obtain ⟨p,hp,rfl⟩ := he'.1
    exact mem_image.mpr ⟨p,hp,rfl⟩
  exact (card_le_card hSub).trans (card_image_le.trans (C.pattern_join_pairs_card.trans_le C.joining_card_le))

omit [Fintype V] [Nonempty I] in
/-- A loopless joining graph on four labels with at most three edges
and all four degrees odd is a perfect matching or a three-edge star. -/
theorem ordinary_joining_graph_matching_or_star (F : SimpleGraph I)
    (hI : Fintype.card I = 4) (hEdges : F.edgeFinset.card ≤ 3)
    (hOdd : ∀ i, Odd (F.degree i)) :
    (∀ i, ∃! j, F.Adj i j) ∨
      ∃ center, ∀ x y, F.Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center) := by
  by_cases hOne : ∀ i, F.degree i = 1
  · exact Or.inl (fun i => degree_eq_one_iff_existsUnique_adj.mp (hOne i))
  · push Not at hOne
    obtain ⟨i,hi⟩ := hOne
    have hLess := F.degree_lt_card_verts i
    rw [hI] at hLess
    have hThree : F.degree i = 3 := by
      have hO := Nat.odd_iff.mp (hOdd i)
      omega
    have hNbr : F.neighborFinset i = univ.erase i := by
      apply eq_of_subset_of_card_le
      · intro v hv
        exact mem_erase.mpr ⟨((mem_neighborFinset F i v).mp hv).ne.symm,mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ i),card_univ,hI,card_neighborFinset_eq_degree,hThree]
    have hInc : F.incidenceFinset i = F.edgeFinset := by
      apply eq_of_subset_of_card_le
      · intro e he
        exact mem_edgeFinset.mpr (mem_incidenceFinset.mp he).1
      · rwa [card_incidenceFinset_eq_degree,hThree]
    refine Or.inr ⟨i,fun x y => ?_⟩
    constructor
    · intro hxy
      have he : s(x,y) ∈ F.edgeFinset := mem_edgeFinset.mpr hxy
      rw [← hInc] at he
      have hv := (mem_incidenceFinset.mp he).2
      exact ⟨hxy.ne,by simpa [Sym2.mem_iff,eq_comm] using hv⟩
    · rintro ⟨hne,hx | hy⟩
      · subst x
        exact (mem_neighborFinset F i y).mp (hNbr.symm ▸ mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
      · subst y
        exact ((mem_neighborFinset F i x).mp (hNbr.symm ▸ mem_erase.mpr ⟨hne,mem_univ _⟩)).symm

omit [Nonempty I] in
/-- Recover the degree of the support from the labeled copies when
there are no loops or duplicate pairs. -/
theorem quotient_copy_support_degree_eq_incidence {E : Type*} (ends : E → I × I)
    (C : Finset E) (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2)
    (hInj : Set.InjOn (fun e => s((ends e).1,(ends e).2)) ↑C) (i : I) :
    (quotientCopySupport ends C).degree i = (quotientIncidences ends C i).card := by
  let f (e : E) := s((ends e).1,(ends e).2)
  let R := quotientCopySupport ends C
  have hEq : R.incidenceFinset i = (quotientIncidences ends C i).image f := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hi⟩ := mem_incidenceFinset.mp he
      change e ∈ (fromEdgeSet {p | ∃ e ∈ C, f e = p}).edgeSet at he
      rw [edgeSet_fromEdgeSet] at he
      obtain ⟨a,ha,rfl⟩ := he.1
      have hInc : Incident ends a i := by simpa [f,Sym2.mem_iff,Incident,eq_comm] using hi
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hInc⟩,rfl⟩
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      obtain ⟨ha,hInc⟩ := mem_filter.mp ha
      apply mem_incidenceFinset.mpr
      refine ⟨?_,by simpa [f,Sym2.mem_iff,Incident,eq_comm] using hInc⟩
      change f a ∈ (fromEdgeSet {p | ∃ e ∈ C, f e = p}).edgeSet
      rw [edgeSet_fromEdgeSet]
      exact ⟨⟨a,ha,rfl⟩,by simpa [f] using hLoop a ha⟩
  rw [← card_incidenceFinset_eq_degree R i,hEq]
  apply card_image_of_injOn
  exact hInj.mono (by intro e he; exact (mem_filter.mp he).1)

namespace CompressedOrdinaryMatching

/-- Assign every exceptional vertex according to the pattern and
leave vertices of the original cores in place. -/
noncomputable def patternPart {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) (v : V) : I :=
  if h : v ∈ ((univ.biUnion U)ᶜ : Finset V) then C.pattern.assignedCore ⟨v,h⟩
  else (ordinaryQuotient U).part v

/-- Enlarged parts prescribed by the pattern. -/
noncomputable def patternCore {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) (i : I) : Finset V :=
  univ.filter (fun v => C.patternPart v = i)

theorem pattern_part_of_core {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) (v : V) (hv : v ∈ U i) :
    C.patternPart v = i := by
  have hOut : v ∉ ((univ.biUnion U)ᶜ : Finset V) :=
    fun he => (mem_compl.mp he) (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
  exact (dite_eq_right hOut).trans (ordinaryQuotient_part U hDis i hv)

set_option maxHeartbeats 1400000 in
/-- Joining-degree parity equals the order parity of the core enlarged
according to the pattern. This is the parity used in the four-odd-core
conclusion of Lemma 5.27. -/
theorem pattern_join_degree_parity
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hPerfect : ∀ x, ∃! y, M.Adj x y) (hEmpty : C.pattern.internalPairs = ∅) (i : I) :
    C.pattern.joinGraph.degree i % 2 = (C.patternCore i).card % 2 := by
  let g := ofSimpleGraph M
  let Z : Finset V := (univ.biUnion U)ᶜ
  let K := ordinaryBoundaryFixedCopies M U
  let X := C.patternCore i
  have hX (v : V) : v ∈ X ↔ C.patternPart v = i := by simp [X,patternCore]
  have hUncovered : X \ boundaryColorVertices g C.copies =
      U i \ boundaryColorVertices g C.copies := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      have hz : v ∉ Z := fun hz => hn (C.covers_exceptional v hz)
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (not_not.mp (mem_compl.not.mp hz))
      have he := (C.pattern_part_of_core hDis j v hj).symm.trans ((hX v).mp hv)
      exact mem_sdiff.mpr ⟨he ▸ hj,hn⟩
    · intro hv
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(hX v).mpr (C.pattern_part_of_core hDis i v hu),hn⟩
  have hAdj (e : Copies g) : M.Adj (ends g e).1 (ends g e).2 := by
    rw [← mem_edgeSet]
    change s((endpoints e.1).1,(endpoints e.1).2) ∈ M.edgeSet
    rw [endpoints_eq]
    by_contra he
    have hi := e.2.isLt
    change e.2.val < (ofSimpleGraph M).mult e.1 at hi
    simp [ofSimpleGraph,he] at hi
  have hSame (x y : V) (hx : x ∈ Z) (hxy : M.Adj x y) : C.patternPart x = C.patternPart y := by
    let z : ↥Z := ⟨x,hx⟩
    obtain ⟨w,hw,hzw⟩ := C.exception_in_assigned_core hPerfect z
      (C.internal_pairs_empty_implies_exception_outside hEmpty z)
    obtain ⟨u,hu,hUnique⟩ := hPerfect x
    have hyw : y = w := (hUnique y hxy).trans (hUnique w hzw).symm
    rw [hyw,C.pattern_part_of_core hDis (C.pattern.assignedCore z) w hw]
    exact dite_eq_left hx
  have hCuts : crossingCopies (ends g) C.copies X =
      quotientIncidences (ordinaryBoundaryQuotientEnds M U) (C.copies \ K) i := by
    ext e
    by_cases heF : e ∈ C.copies
    · by_cases heK : e ∈ K
      · have heK' := (mem_filter.mp heK).2
        have hParts := heK'.elim (fun hx => hSame _ _ hx (hAdj e))
          (fun hy => (hSame _ _ hy (hAdj e).symm).symm)
        simp only [crossingCopies,quotientIncidences,mem_filter,mem_sdiff,heK,not_true,and_false,
          false_and,iff_false,heF,true_and,CopyCrosses,hX]
        rw [hParts]
        tauto
      · have hNotLeft : (ends g e).1 ∉ Z := fun hl =>
          heK (mem_filter.mpr ⟨mem_univ _,Or.inl hl⟩)
        have hNotRight : (ends g e).2 ∉ Z := fun hr =>
          heK (mem_filter.mpr ⟨mem_univ _,Or.inr hr⟩)
        have hLoop := C.joining_loopless e (mem_sdiff.mpr ⟨heF,heK⟩)
        have hLeft : C.patternPart (ends g e).1 = (ordinaryBoundaryQuotientEnds M U e).1 :=
          dite_eq_right hNotLeft
        have hRight : C.patternPart (ends g e).2 = (ordinaryBoundaryQuotientEnds M U e).2 :=
          dite_eq_right hNotRight
        have he : e ∈ C.copies \ K := mem_sdiff.mpr ⟨heF,heK⟩
        rw [show e ∈ quotientIncidences (ordinaryBoundaryQuotientEnds M U) (C.copies \ K) i ↔
          e ∈ C.copies \ K ∧ Incident (ordinaryBoundaryQuotientEnds M U) e i from mem_filter]
        simp only [crossingCopies,mem_filter,heF,he,true_and,CopyCrosses,hX,hLeft,hRight,Incident]
        constructor
        · exact fun h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
        · intro h
          exact h.elim (fun hl => Or.inl ⟨hl,fun hr => hLoop (hl.trans hr.symm)⟩)
            (fun hr => Or.inr ⟨hr,fun hl => hLoop (hl.trans hr.symm)⟩)
    · simp [crossingCopies,quotientIncidences,heF]
  have hPart := card_sdiff_add_card_inter X (boundaryColorVertices g C.copies)
  rw [hUncovered] at hPart
  have hEven := Nat.even_iff.mp (C.even_uncovered i)
  have hParity := boundary_color_shore_parity g C.copies X C.incidence_le_one
  rw [hCuts] at hParity
  rw [C.pattern_join_graph,quotient_copy_support_degree_eq_incidence _ _
    C.joining_loopless C.joining_injective]
  change (quotientIncidences (ordinaryBoundaryQuotientEnds M U) (C.copies \ K) i).card % 2 = X.card % 2
  change (U i \ boundaryColorVertices g C.copies).card % 2 = 0 at hEven
  rw [← hPart,Nat.add_mod,hEven,zero_add,Nat.mod_mod]
  exact hParity.symm

/-- The realized joining forest in the four-odd-core case of (5.23). -/
theorem pattern_join_matching_or_star {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hPerfect : ∀ x, ∃! y, M.Adj x y) (hEmpty : C.pattern.internalPairs = ∅)
    (hI : Fintype.card I = 4) (hOdd : ∀ i, Odd (C.patternCore i).card) :
    (∀ i, ∃! j, C.pattern.joinGraph.Adj i j) ∨
      ∃ center, ∀ x y, C.pattern.joinGraph.Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center) := by
  apply ordinary_joining_graph_matching_or_star C.pattern.joinGraph hI
  · have he := C.pattern_join_graph_card_le
    rwa [hI] at he
  · intro i
    exact Nat.odd_iff.mpr ((C.pattern_join_degree_parity hDis hPerfect hEmpty i).trans
      (Nat.odd_iff.mp (hOdd i)))

end CompressedOrdinaryMatching

end OverfullWork.ChenShan
