module

public import OverfullWork.ChenShanProposition530Glue
public import OverfullWork.ChenShanLemma529Final

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l
variable {V : Type u} {Q : Type l} [Fintype V]

/-- Use the indexed copies of a simple graph for the actual edges in a
given family. Each supported pair has exactly one indexed copy. -/
noncomputable def lemma530SimpleCopies (G : SimpleGraph V) (T : Finset (Sym2 V)) :
    Finset (Copies (MultiGraph.ofSimpleGraph G)) :=
  univ.filter (fun e => e.1 ∈ T)

private theorem lemma530_simple_filter_card (G : SimpleGraph V) (T : Finset (Sym2 V))
    (hT : T ⊆ G.edgeFinset) (p : Sym2 V → Prop) [DecidablePred p] :
    ((lemma530SimpleCopies G T).filter (fun e => p e.1)).card = (T.filter p).card := by
  apply card_bij (fun e _ => e.1)
  · intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩
  · rintro ⟨x,i⟩ _ ⟨y,j⟩ _ h
    change x = y at h
    subst y
    have hm : (MultiGraph.ofSimpleGraph G).mult x ≤ 1 := by
      change (if x ∈ G.edgeSet then 1 else 0) ≤ 1
      split <;> omega
    have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [he]
  · intro x hx
    have hE := mem_edgeFinset.mp (hT (mem_filter.mp hx).1)
    let e : Copies (MultiGraph.ofSimpleGraph G) :=
      ⟨x,⟨0,by simp [MultiGraph.ofSimpleGraph,hE]⟩⟩
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).1⟩,
      (mem_filter.mp hx).2⟩,rfl⟩

private theorem lemma530_simple_copy_match (G : SimpleGraph V) (T : Finset (Sym2 V))
    (hT : T ⊆ G.edgeFinset) (hM : ∀ v, (T.filter (fun x => v ∈ x)).card ≤ 1) :
    ∀ v, (quotientIncidences (ends (MultiGraph.ofSimpleGraph G)) (lemma530SimpleCopies G T) v).card ≤ 1 := by
  intro v
  have he : quotientIncidences (ends (MultiGraph.ofSimpleGraph G)) (lemma530SimpleCopies G T) v =
      (lemma530SimpleCopies G T).filter (fun e => v ∈ e.1) := by
    ext e
    simp only [quotientIncidences,mem_filter,incident_iff]
  rw [he]
  exact (lemma530_simple_filter_card G T hT (fun x => v ∈ x)).trans_le (hM v)

private theorem lemma530_star_incidence [Fintype Q] {E : Type*} (ep : E → Q × Q)
    (A : Finset E) (hQ : Fintype.card Q = 4)
    (hLoop : ∀ e ∈ A, (ep e).1 ≠ (ep e).2)
    (hInj : Set.InjOn (fun e => s((ep e).1,(ep e).2)) ↑A)
    (hShape : (∀ q, ∃! r, (quotientCopySupport ep A).Adj q r) ∨
      ∃ c, ∀ q r, (quotientCopySupport ep A).Adj q r ↔ q ≠ r ∧ (q = c ∨ r = c)) :
    (∀ q, (quotientIncidences ep A q).card = 1) ∨
      ∃ c, ∀ q, (quotientIncidences ep A q).card = if q = c then 3 else 1 := by
  let K := quotientCopySupport ep A
  rcases hShape with h | ⟨c,hc⟩
  · exact Or.inl (fun q => (quotient_copy_support_degree_eq_incidence ep A hLoop hInj q).symm.trans
      (degree_eq_one_iff_existsUnique_adj.mpr (h q)))
  · refine Or.inr ⟨c,?_⟩
    intro q
    rw [← quotient_copy_support_degree_eq_incidence ep A hLoop hInj q]
    by_cases h : q = c
    · subst q
      rw [ite_eq_left rfl]
      have he : K.neighborFinset c = univ.erase c := by
        ext z
        simp [K,mem_neighborFinset,hc,ne_comm]
      change K.degree c = 3
      rw [← card_neighborFinset_eq_degree,he,card_erase_of_mem (mem_univ _),card_univ,hQ]
    · rw [ite_eq_right h]
      apply degree_eq_one_iff_existsUnique_adj.mpr
      exact ⟨c,(hc q c).mpr ⟨h,Or.inr rfl⟩,fun z hz => ((hc q z).mp hz).2.resolve_left h⟩

/-- The numerical forms of the two possible forest shapes. -/
def Lemma530ForestDegrees {E : Type*} (ep : E → Q × Q) (A : Finset E) : Prop :=
  (∀ q, (quotientIncidences ep A q).card = 1) ∨
    ∃ c, ∀ q, (quotientIncidences ep A q).card = if q = c then 3 else 1

omit [Fintype V] in
/-- A matching or a star on four parts contains at most three
joining copies. -/
theorem lemma530_forest_copy_bound {E : Type*} [Fintype Q]
    (ep : E → Q × Q) (A : Finset E) (hOrder : Fintype.card Q = 4)
    (hLoop : ∀ e ∈ A, (ep e).1 ≠ (ep e).2)
    (hShape : Lemma530ForestDegrees ep A) : A.card ≤ 3 := by
  have hSum := shore_incidence_count_eq ep A univ hLoop
  have hEmpty : crossingCopies ep A univ = ∅ := by
    ext e
    simp [crossingCopies,CopyCrosses]
  simp only [mem_univ,true_and,filter_true_of_mem (fun _ _ => True.intro),hEmpty,card_empty,add_zero]
    at hSum
  rcases hShape with hOne | ⟨q,hThree⟩
  · simp [hOne,hOrder] at hSum
    omega
  · rw [← sum_erase_add _ _ (mem_univ q)] at hSum
    have hOther : ∑ i ∈ (univ : Finset Q).erase q, (quotientIncidences ep A i).card = 3 := by
      calc
        _ = ∑ _i ∈ (univ : Finset Q).erase q, (1 : ℕ) := by
          apply sum_congr rfl
          intro i hi
          rw [hThree,ite_eq_right (mem_erase.mp hi).1]
        _ = 3 := by simp [hOrder]
    rw [hOther,hThree,ite_eq_left rfl] at hSum
    omega

/-- Lift the two families of Lemma 5.29 into the indexed copies used
by the completion theorem. -/
theorem lemma530_four_odd_lift_partition [Fintype Q] (P : QuotientParts V Q)
    (G : SimpleGraph V) (h : ℕ) (hOrder : Fintype.card Q = 4)
    (hPart : HasLemma529Partition G P.part h) :
    let R := MultiGraph.ofSimpleGraph G
    let ep := fun e => (P.part (ends R e).1,P.part (ends R e).2)
    ∃ (l : ℕ) (A : Fin h → Finset (Copies R)) (U : Fin l → Finset (Copies R)),
      (∀ c, A c ⊆ P.real R ∧ (∀ v, (quotientIncidences (ends R) (A c) v).card ≤ 1) ∧
        Lemma530ForestDegrees ep (A c) ∧ (A c).card ≤ 4) ∧
      (∀ i, U i ⊆ P.real R ∧ (U i).Nonempty ∧
        (∀ v, (quotientIncidences (ends R) (U i) v).card ≤ 1) ∧
        (∀ q, (quotientIncidences ep (U i) q).card % 2 = 0) ∧ (U i).card ≤ 4) ∧
      (∀ e ∈ P.real R, ∃! i : Fin h ⊕ Fin l, e ∈ Sum.elim A U i) := by
  intro R ep
  obtain ⟨l,M,S,hM,hS,hCover⟩ := hPart
  let p := fun e : Sym2 V => (P.part (endpoints e).1,P.part (endpoints e).2)
  let join := G.edgeFinset.filter (fun e => (p e).1 ≠ (p e).2)
  let A := fun c => lemma530SimpleCopies G (M c)
  let U := fun i => lemma530SimpleCopies G (S i)
  have hMem (T : Finset (Sym2 V)) (e : Copies R) :
      e ∈ lemma530SimpleCopies G T ↔ e.1 ∈ T := by simp [lemma530SimpleCopies]
  have hR (e : Copies R) : e ∈ P.real R ↔ e.1 ∈ join := by
    have hEdge : e.1 ∈ G.edgeFinset := by
      apply mem_edgeFinset.mpr
      by_contra h
      have hz : R.mult e.1 = 0 := by simp [R,MultiGraph.ofSimpleGraph,h]
      exact Nat.not_lt_zero _ (e.2.isLt.trans_le hz.le)
    rw [P.mem_real_iff]
    simp [join,hEdge,p,ends]
  have hInc (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) (q : Q) :
      (quotientIncidences ep (lemma530SimpleCopies G T) q).card =
        (quotientIncidences p T q).card := lemma530_simple_filter_card G T hT (Incident p · q)
  have hCard (T : Finset (Sym2 V)) (hT : T ⊆ G.edgeFinset) :
      (lemma530SimpleCopies G T).card = T.card := by
    simpa only [filter_true] using
      lemma530_simple_filter_card G T hT (fun _ => True)
  refine ⟨l,A,U,?_,?_,?_⟩
  · intro c
    obtain ⟨hReal,hMatch,hInj,hShape⟩ := hM c
    have hT := hReal.trans (filter_subset _ _)
    have hLoop : ∀ e ∈ M c, (p e).1 ≠ (p e).2 := fun e he => (mem_filter.mp (hReal he)).2
    have hD := lemma530_star_incidence p (M c) hOrder hLoop hInj hShape
    have hSize := lemma530_forest_copy_bound p (M c) hOrder hLoop hD
    refine ⟨fun e he => (hR e).mpr (hReal ((hMem _ e).mp he)),
      lemma530_simple_copy_match G _ hT hMatch,?_,(hCard _ hT).le.trans (hSize.trans (by decide))⟩
    rcases hD with hOne | ⟨q,hThree⟩
    · exact Or.inl (fun q => (hInc _ hT q).trans (hOne q))
    · exact Or.inr ⟨q,fun i => (hInc _ hT i).trans (hThree i)⟩
  · intro i
    obtain ⟨hReal,hMatch,hCircuit,hSize⟩ := hS i
    have hT := hReal.trans (filter_subset _ _)
    refine ⟨fun e he => (hR e).mpr (hReal ((hMem _ e).mp he)), ?_,
      lemma530_simple_copy_match G _ hT hMatch,?_,(hCard _ hT).le.trans hSize⟩
    · exact card_pos.mp (by rw [hCard _ hT]; exact card_pos.mpr hCircuit.1)
    · intro q
      rw [hInc _ hT]
      exact Nat.even_iff.mp (hCircuit.evenIncidences q)
  · intro e he
    have hEq (i : Fin h ⊕ Fin l) : e ∈ Sum.elim A U i ↔ e.1 ∈ Sum.elim M S i := by
      cases i <;> exact hMem _ e
    obtain ⟨i,hi,hu⟩ := hCover e.1 ((hR e).mp he)
    exact ⟨i,(hEq i).mpr hi,fun j hj => hu j ((hEq j).mp hj)⟩

/-- Boundary palette before completing the initial colors in the
four-odd-part case. The other colors keep their original forests. -/
def HasLemma530FourOddBoundaryPalette (P : QuotientParts V Q) (G : MultiGraph V)
    (h a r : ℕ) : Prop :=
  let ep := fun e => (P.part (ends G e).1,P.part (ends G e).2)
  ∃ (H : Fin r → Finset (Copies G)) (L : Fin (h-r) → Finset (Copies G)),
    (∀ c, H c ⊆ P.real G ∧ (∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
      (∀ q, (quotientIncidences ep (H c) q).card % 2 = 1) ∧
      (boundaryColorVertices G (H c)).card ≤ 8 + 16 * (Fintype.card V * a / r + 1)) ∧
    (∀ c, L c ⊆ P.real G ∧ (∀ v, (quotientIncidences (ends G) (L c) v).card ≤ 1) ∧
      Lemma530ForestDegrees ep (L c)) ∧
    (Pairwise fun c d => Disjoint (H c) (H d)) ∧
    (Pairwise fun c d => Disjoint (L c) (L d)) ∧
    (∀ c d, Disjoint (H c) (L d)) ∧
    (∀ v, (univ.filter (fun c => v ∈ boundaryColorVertices G (H c))).card ≤ a) ∧
    univ.biUnion H ∪ univ.biUnion L = P.real G

set_option maxHeartbeats 650000 in
/-- Select r forest colors and distribute all surplus circuits over
them. Retain the exact physical copies of each unselected forest. -/
theorem exists_lemma530_four_odd_boundary_palette [Fintype Q] (P : QuotientParts V Q)
    (G : SimpleGraph V) (h a r : ℕ) (hOrder : Fintype.card Q = 4)
    (hPart : HasLemma529Partition G P.part h) (hRoom : 16*a < r) (hr : r ≤ h)
    (hExterior : ∀ q v, v ∈ P.shore {q} →
      crossingIncidence (MultiGraph.ofSimpleGraph G) (P.shore {q}) v ≤ a) :
    HasLemma530FourOddBoundaryPalette P (MultiGraph.ofSimpleGraph G) h a r := by
  let R := MultiGraph.ofSimpleGraph G
  obtain ⟨l,A,U,hA,hU,hUnique⟩ := lemma530_four_odd_lift_partition P G h hOrder hPart
  have hDisA : Pairwise fun c d => Disjoint (A c) (A d) := by
    intro c d hn
    apply Finset.disjoint_left.mpr
    intro e hc hd
    exact hn (Sum.inl.inj ((hUnique e ((hA c).1 hc)).unique
      (show e ∈ Sum.elim A U (.inl c) from hc) (show e ∈ Sum.elim A U (.inl d) from hd)))
  have hDisU : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hn
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact hn (Sum.inr.inj ((hUnique e ((hU i).1 hi)).unique
      (show e ∈ Sum.elim A U (.inr i) from hi) (show e ∈ Sum.elim A U (.inr j) from hj)))
  have hCross (i : Fin l) (c : Fin h) : Disjoint (U i) (A c) := by
    apply Finset.disjoint_left.mpr
    intro e hi hc
    have he := (hUnique e ((hU i).1 hi)).unique
      (show e ∈ Sum.elim A U (.inr i) from hi) (show e ∈ Sum.elim A U (.inl c) from hc)
    cases he
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (show r ≤ (univ : Finset (Fin h)).card by simpa)
  let T' : Finset (Fin h) := univ \ T
  have hT' : T'.card = h-r := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hT]
  let items : Finset (Fin l) := univ
  let vU := fun i => boundaryColorVertices R (U i)
  let vA := fun c => boundaryColorVertices R (A c)
  have hLoad (v : V) : (items.filter (fun i => v ∈ vU i)).card +
      (T.filter (fun c => v ∈ vA c)).card ≤ a := by
    let q := P.part v
    have hv : v ∈ P.shore {q} := by simp [QuotientParts.shore,q]
    have hSum := boundary_matching_exterior_load R (P.shore {q}) (T.disjSum items)
      (Sum.elim A U) v hv (by
        intro i _ e he
        cases i with
        | inl c => exact lemma530_ends_in_shore P R q e ((hA c).1 he)
        | inr c => exact lemma530_ends_in_shore P R q e ((hU c).1 he))
      (by
        intro i _ j _ hn
        cases i with
        | inl c =>
          cases j with
          | inl d => exact hDisA (fun he => hn (congrArg Sum.inl he))
          | inr d => exact (hCross d c).symm
        | inr c =>
          cases j with
          | inl d => exact hCross c d
          | inr d => exact hDisU (fun he => hn (congrArg Sum.inr he)))
    have hFilter : ((T.disjSum items).filter
        (fun i => v ∈ boundaryColorVertices R (Sum.elim A U i))) =
        (T.filter (fun i => v ∈ vA i)).disjSum (items.filter (fun i => v ∈ vU i)) := by
      ext i
      cases i <;> simp [vA,vU]
    rw [hFilter,card_disjSum,add_comm] at hSum
    exact hSum.trans (hExterior q v hv)
  have hItems : items.card ≤ Fintype.card V * a := by
    apply lemma530_card_of_vertex_load items vU a
    · intro i _
      obtain ⟨x,hx⟩ := (hU i).2.1
      exact ⟨(ends R x).1,(mem_boundaryColorVertices R (U i) _).mpr
        ⟨x,mem_filter.mpr ⟨hx,Or.inl rfl⟩⟩⟩
    · intro v
      exact (Nat.le_add_right _ _).trans (hLoad v)
  let cap := 2*(items.card/r+1)
  obtain ⟨f,hF,hDiff,hCap⟩ := exists_surplus_palette_assignment_of_vertex_budget items T vU vA 8 a cap
    (fun i _ => (boundaryColorVertices_card_le R (U i)).trans (by have := (hU i).2.2.2.2; omega))
    hLoad (by simpa only [cap,hT] using surplus_palette_room_of_vertex_budget 8 a items.card r (by omega))
  have hInstall := boundary_install_surplus_colors_of_size P R items T T U A f 4 cap
    Subset.rfl (fun i _ => (hU i).2.2.1) (fun c _ => (hA c).2.1)
    (fun i _ => (hU i).2.2.2.2) (fun i _ => (hU i).1)
    (fun i _ => (hU i).2.2.2.1) (fun _ _ _ _ h => hDisU h) (fun _ _ _ _ h => hDisA h)
    (fun i _ c _ => hCross i c) hF hDiff hCap
  extract_lets added D at hInstall
  have hD (c : Fin h) : D c ⊆ P.real R := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact (hA c).1 he
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact (hU i).1 hi
  let eT := (T.equivFinOfCardEq hT).symm
  let eT' := (T'.equivFinOfCardEq hT').symm
  let H (c : Fin r) := D (eT c).val
  let L (c : Fin (h-r)) := A (eT' c).val
  have hHDis : Pairwise fun c d => Disjoint (H c) (H d) := by
    intro c d hn
    exact hInstall.2.1 _ (eT c).property _ (eT d).property
      (fun he => hn (eT.injective (Subtype.ext he)))
  refine ⟨H,L,?_,fun c => ⟨(hA (eT' c).val).1,(hA (eT' c).val).2.1,(hA (eT' c).val).2.2.1⟩,
    hHDis,?_,?_,?_,?_⟩
  · intro c
    let j := (eT c).val
    have hj := (eT c).property
    refine ⟨hD j,hInstall.1 j hj,?_,?_⟩
    · intro q
      have hp := hInstall.2.2.2.1 j hj q
      change (quotientIncidences _ (D j ∩ P.real R) q).card % 2 =
        (quotientIncidences _ (A j ∩ P.real R) q).card % 2 at hp
      rw [inter_eq_left.mpr (hD j),inter_eq_left.mpr (hA j).1] at hp
      rcases (hA j).2.2.1 with h | ⟨z,h⟩
      · exact hp.trans (by rw [h q])
      · exact hp.trans (by rw [h q]; split <;> decide)
    · have hFoot := hInstall.2.2.1 j
      change (boundaryColorVertices R (H c)).card ≤ _ at hFoot
      have hBase := (boundaryColorVertices_card_le R (A j)).trans
        (show 2*(A j).card ≤ 8 by have := (hA j).2.2.2; omega)
      have hDiv := Nat.div_le_div_right hItems (c := r)
      dsimp only [cap] at hFoot
      change (boundaryColorVertices R (H c)).card ≤ _
      omega
  · intro c d hd
    exact hDisA (fun he => hd (eT'.injective (Subtype.ext he)))
  · intro c d
    apply Finset.disjoint_left.mpr
    intro e he hd
    rcases mem_union.mp he with he | he
    · have hNe : (eT c).val ≠ (eT' d).val :=
        fun h => (mem_sdiff.mp (eT' d).property).2 (h ▸ (eT c).property)
      exact Finset.disjoint_left.mp (hDisA hNe) he hd
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact Finset.disjoint_left.mp (hCross i (eT' d).val) hi hd
  · intro v
    let q := P.part v
    have hv : v ∈ P.shore {q} := by simp [QuotientParts.shore,q]
    exact (boundary_matching_exterior_load R (P.shore {q}) univ H v hv
      (fun c _ e he => lemma530_ends_in_shore P R q e (hD (eT c).val he))
      (fun _ _ _ _ hn => hHDis hn)).trans (hExterior q v hv)
  · have hReindex (I : Finset (Fin h)) (m : ℕ) (e : Fin m ≃ ↥I)
        (J : Fin h → Finset (Copies R)) :
        univ.biUnion (fun c => J (e c).val) = I.biUnion J := by
      ext x
      constructor
      · intro hx
        obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨(e c).val,(e c).property,hc⟩
      · intro hx
        obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨e.symm ⟨i,hi⟩,mem_univ _,by simpa only [Equiv.apply_symm_apply] using hxi⟩
    change (univ.biUnion fun c => D (eT c).val) ∪ (univ.biUnion fun c => A (eT' c).val) = _
    have hInstalled : T.biUnion D = T.biUnion A ∪ items.biUnion U := hInstall.2.2.2.2
    rw [hReindex T r eT D,hReindex T' (h-r) eT' A,hInstalled]
    ext e
    constructor
    · intro he
      rcases mem_union.mp he with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
          exact (hA c).1 hc
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
          exact (hU i).1 hi
      · obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
        exact (hA c).1 hc
    · intro he
      obtain ⟨c,hc,_⟩ := hUnique e he
      cases c with
      | inl c =>
        by_cases hcT : c ∈ T
        · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨c,hcT,hc⟩))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,hcT⟩,hc⟩)
      | inr c => exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩))

noncomputable local instance (priority := high) fourOddCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 650000 in
/-- Complete the selected colors on all four odd parts and preserve
the unselected forest colors exactly at the residual boundary. -/
theorem exists_lemma530_four_odd_completed_palette (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (g : SimpleGraph V) (h a r : ℕ),
      let G := MultiGraph.ofSimpleGraph g
      let S (q : Q) := P.shore {q}
      let K (q : Q) := G.supportGraph.induce (S q : Set V)
      G.IsRegularOfDegree h → (∀ q, Odd (S q).card) →
      HasLemma529Partition g P.part h → Fintype.card Q = 4 → 16*a < r → r ≤ h →
      (∀ q v, v ∈ S q → crossingIncidence G (S q) v ≤ a) →
      (∀ q, N ≤ (S q).card) → (∀ q, α * (S q).card ≤ (h : ℝ)) →
      (∀ q, (r : ℝ) ≤ h - γ * (S q).card) →
      (∀ q v, |((K q).degree v : ℝ) - h| ≤ ε * (S q).card) →
      (∀ q, ExpandsInside (K q) ν τ univ) →
      (∀ q, ((8 + 16 * (Fintype.card V * a / r + 1) : ℕ) : ℝ) ≤ ε * (S q).card) →
      (∀ q, (a : ℝ) ≤ ε * (S q).card) →
      ∃ (H : Fin r → Finset (Copies G)) (L : Fin (h-r) → Finset (Copies G)),
        let left := univ \ univ.biUnion H
        let R := boundaryGraphOfCopies G left
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (Pairwise fun c d => Disjoint (H c) (H d)) ∧
        R.IsRegularOfDegree (h-r) ∧
        (∀ x, x ∈ left ∧ x ∈ P.real G ↔ x ∈ univ.biUnion L) ∧
        (∀ q, ExpandsInside (R.supportGraph.induce (S q : Set V)) ν' σ₀ univ) ∧
        (Pairwise fun c d => Disjoint (L c) (L d)) ∧
        (∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1) ∧
        (∀ c, Lemma530ForestDegrees
          (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c)) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_lemma530_completed_boundary_palette.{u,l} α γ ν τ σ₀
    hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V Q _ _ P g h a r G S K hReg hOdd hPartition hOrder hRoom hr hExterior
    hSize hDensity hReserve hDegree hExpand hBound hBudget
  obtain ⟨F,L,hF,hL,hFDis,hLDis,hCrossDis,hLoad,hUnion⟩ :=
    exists_lemma530_four_odd_boundary_palette P g h a r hOrder hPartition hRoom hr hExterior
  have hParts (c : Fin r) (q : Q) :
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q).card % 2 =
        (S q).card % 2 := (hF c).2.2.1 q |>.trans (Nat.odd_iff.mp (hOdd q)).symm
  obtain ⟨H,hPerfect,hDis,hRegR,hRemain,hExp⟩ := hPack P G h a r _ F hReg
    (fun c => (hF c).1) (fun c => (hF c).2.1) hFDis hParts hLoad (fun c => (hF c).2.2.2)
    hSize hDensity hReserve hDegree hExpand hBound hBudget
  refine ⟨H,L,hPerfect,hDis,hRegR,?_,hExp,hLDis,fun c => (hL c).2.1,fun c => (hL c).2.2⟩
  intro x
  have hCover : x ∈ P.real G ↔ (∃ c, x ∈ F c) ∨ (∃ c, x ∈ L c) := by
    rw [← hUnion]
    simp only [mem_union,mem_biUnion,mem_univ,true_and]
  rw [hRemain]
  constructor
  · intro hx
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hx
    have hL := (hCover.mp hR).resolve_left (fun ⟨c,hc⟩ => hn (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩))
    obtain ⟨c,hc⟩ := hL
    exact mem_biUnion.mpr ⟨c,mem_univ _,hc⟩
  · intro hx
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
    refine mem_sdiff.mpr ⟨hCover.mpr (Or.inr ⟨d,hd⟩),?_⟩
    intro hf
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hf
    exact Finset.disjoint_left.mp (hCrossDis c d) hc hd


/-- For four odd parts, the retained forests either give each part a
tenth of the colors as singletons, or leave fewer than a tenth of the
colors outside the stars at one center. -/
theorem lemma530_four_odd_residual_dichotomy {Q : Type*} (k : ℕ)
    (deg : Fin k → Q → ℕ) (hDeg : ∀ i q, deg i q = 1 ∨ deg i q = 3) :
    (∀ q, k ≤ 10 * ((univ : Finset (Fin k)).filter (fun i => deg i q = 1)).card) ∨
      ∃ q, 9 * k < 10 * ((univ : Finset (Fin k)).filter (fun i => deg i q = 3)).card ∧
        10 * ((univ : Finset (Fin k)).filter (fun i => deg i q ≠ 3)).card < k := by
  by_cases h : ∀ q, k ≤ 10 * ((univ : Finset (Fin k)).filter (fun i => deg i q = 1)).card
  · exact Or.inl h
  push Not at h
  obtain ⟨q,hq⟩ := h
  let S := (univ : Finset (Fin k)).filter (fun i => deg i q = 1)
  let T := (univ : Finset (Fin k)).filter (fun i => deg i q = 3)
  have hST : S = (univ : Finset (Fin k)).filter (fun i => deg i q ≠ 3) := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and]
    rcases hDeg i q with h | h <;> simp [h]
  have hSum : T.card + S.card = k := by
    rw [hST,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  change 10 * S.card < k at hq
  refine Or.inr ⟨q,?_,?_⟩
  · change 9 * k < 10 * T.card
    omega
  · rw [← hST]
    exact hq


/-- On joining copies, incidence at a quotient label is the same as
crossing the boundary of that label's part. -/
theorem lemma530_joining_boundary_eq
    (P : QuotientParts V Q) (G : MultiGraph V) (A : Finset (Copies G))
    (hA : A ⊆ P.real G) (q : Q) :
    crossingCopies (ends G) A (P.shore {q}) =
      quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) A q := by
  ext e
  have hc : CopyCrosses (P.shore {q}) (ends G e) ↔
      (P.part (ends G e).1 = q ∧ P.part (ends G e).2 ≠ q) ∨
        (P.part (ends G e).2 = q ∧ P.part (ends G e).1 ≠ q) := by
    simp [CopyCrosses,QuotientParts.shore]
  constructor
  · intro he
    obtain ⟨heA,heC⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heA,((hc.mp heC).imp And.left And.left)⟩
  · intro he
    obtain ⟨heA,heI⟩ := mem_filter.mp he
    have hn := (P.mem_real_iff G e).mp (hA heA)
    refine mem_filter.mpr ⟨heA,hc.mpr ?_⟩
    rcases heI with h | h
    · exact Or.inl ⟨h,fun he' => hn (h.trans he'.symm)⟩
    · exact Or.inr ⟨h,fun he' => hn (he'.trans h.symm)⟩

/-- Read the four local color palettes on the original joining copies.
In the dominant case, every color outside the exceptional set has the
same star center. -/
theorem lemma530_four_odd_boundary_profiles
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G))
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hShape : ∀ c, Lemma530ForestDegrees
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c)) :
    let B (q : Q) (c : Fin k) := crossingCopies (ends G) (L c) (P.shore {q})
    (∀ q, crossingCopies (ends G) F (P.shore {q}) = univ.biUnion (B q)) ∧
    (∀ q c, (B q c).card = 1 ∨ (B q c).card = 3) ∧
    ((∀ q, k ≤ 10 * (singletonBoundaryColors (B q)).card) ∨
      ∃ q, 9*k < 10 * (tripleBoundaryColors (B q)).card ∧
        10 * (singletonBoundaryColors (B q)).card < k ∧
        ∀ c ∈ tripleBoundaryColors (B q), ∀ i, (B i c).card = if i = q then 3 else 1) := by
  intro B
  have hReal (c : Fin k) : L c ⊆ P.real G := by
    intro e he
    exact ((hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
  have hCases (c : Fin k) :
      (∀ q, (B q c).card = 1) ∨ ∃ q, ∀ i, (B i c).card = if i = q then 3 else 1 := by
    have heq (i : Q) := lemma530_joining_boundary_eq P G (L c) (hReal c) i
    rcases hShape c with h | ⟨q,h⟩
    · exact Or.inl (fun i => (congrArg card (heq i)).trans (h i))
    · exact Or.inr ⟨q,fun i => (congrArg card (heq i)).trans (h i)⟩
  have hDeg (c : Fin k) (q : Q) : (B q c).card = 1 ∨ (B q c).card = 3 := by
    rcases hCases c with h | ⟨i,h⟩
    · exact Or.inl (h q)
    · rw [h q]
      split <;> simp
  refine ⟨?_,fun q c => hDeg c q,?_⟩
  · intro q
    ext e
    constructor
    · intro he
      obtain ⟨heF,heC⟩ := mem_filter.mp he
      have hR : e ∈ P.real G := (P.mem_real_iff G e).mpr (by
        intro heq
        simp [CopyCrosses,QuotientParts.shore,heq] at heC)
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp ((hCover e).mp ⟨heF,hR⟩)
      exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨hc,heC⟩⟩
    · intro he
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
      obtain ⟨heL,heC⟩ := mem_filter.mp hc
      have hF := ((hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,heL⟩)).1
      exact mem_filter.mpr ⟨hF,heC⟩
  · rcases lemma530_four_odd_residual_dichotomy k (fun c q => (B q c).card) hDeg with
      h | ⟨q,hq,hFew⟩
    · exact Or.inl h
    · have hEq : singletonBoundaryColors (B q) =
          (univ : Finset (Fin k)).filter (fun c => (B q c).card ≠ 3) := by
        ext c
        simp only [singletonBoundaryColors,mem_filter,mem_univ,true_and]
        rcases hDeg c q with h | h <;> simp [h]
      refine Or.inr ⟨q,hq,by simpa only [hEq] using hFew,?_⟩
      intro c hc i
      have hc₃ := (mem_filter.mp hc).2
      rcases hCases c with h | ⟨j,h⟩
      · have hz := h q
        omega
      · have hj : q = j := by
          by_contra hn
          have hz := h q
          rw [ite_eq_right hn] at hz
          omega
        simpa only [hj] using h i

set_option maxHeartbeats 550000 in
/-- Local completions extending the same boundary forests give a
factorization after joining their original edge copies. -/
theorem lemma530_glue_four_odd_palettes [Fintype Q]
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G))
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (J : Q → Fin k → Finset (Copies G))
    (hSub : ∀ q c, J q c ⊆ boundaryShoreCopies G F (P.shore {q}))
    (hDeg : ∀ q c v, v ∈ P.shore {q} → (quotientIncidences (ends G) (J q c) v).card = 1)
    (hDis : ∀ q, Pairwise fun c d => Disjoint (J q c) (J q d))
    (hAgree : ∀ q c, crossingCopies (ends G) (J q c) (P.shore {q}) =
      crossingCopies (ends G) (L c) (P.shore {q})) :
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  let T (q : Q) := P.shore {q}
  let H (c : Fin k) := univ.biUnion (fun q => J q c)
  have hPart (v : V) (q : Q) : v ∈ T q ↔ P.part v = q := by simp [T,QuotientParts.shore]
  have hAt (c : Fin k) (e : Copies G) (v : V) (hi : Incident (ends G) e v) :
      e ∈ H c ↔ e ∈ J (P.part v) c := by
    constructor
    · intro he
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp he
      by_cases h : q = P.part v
      · exact h ▸ hq
      have hS := (mem_filter.mp (hSub q c hq)).2
      have hv : v ∉ T q := by
        intro hv
        exact h ((hPart v q).mp hv).symm
      have hc : CopyCrosses (T q) (ends G e) ∧ CopyCrosses (T (P.part v)) (ends G e) := by
        have hOther (w : V) (hw : w ∈ T q) : w ∉ T (P.part v) := by
          intro hw'
          exact h (((hPart w q).mp hw).symm.trans ((hPart w _).mp hw'))
        have hv' : v ∈ T (P.part v) := (hPart v _).mpr rfl
        rcases hi with hi | hi
        · have h₁ : (ends G e).1 ∉ T q := hi.symm ▸ hv
          obtain h₂ := hS.resolve_left h₁
          exact ⟨Or.inr ⟨h₂,h₁⟩,Or.inl ⟨hi.symm ▸ hv',hOther _ h₂⟩⟩
        · have h₂ : (ends G e).2 ∉ T q := hi.symm ▸ hv
          obtain h₁ := hS.resolve_right h₂
          exact ⟨Or.inl ⟨h₁,h₂⟩,Or.inr ⟨hi.symm ▸ hv',hOther _ h₁⟩⟩
      have hFirst : e ∈ crossingCopies (ends G) (J q c) (T q) :=
        mem_filter.mpr ⟨hq,hc.1⟩
      rw [hAgree q c] at hFirst
      have hNext : e ∈ crossingCopies (ends G) (L c) (T (P.part v)) :=
        mem_filter.mpr ⟨(mem_filter.mp hFirst).1,hc.2⟩
      rw [← hAgree (P.part v) c] at hNext
      exact (mem_filter.mp hNext).1
    · intro he
      exact mem_biUnion.mpr ⟨P.part v,mem_univ _,he⟩
  refine lemma530_factor_residual_palette G F k hReg H ?_ ?_ ?_
  · intro c e he
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (hSub q c hq)).1
  · intro c v
    have he : quotientIncidences (ends G) (H c) v =
        quotientIncidences (ends G) (J (P.part v) c) v := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hi⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(hAt c e v hi).mp he,hi⟩
      · intro he
        obtain ⟨he,hi⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(hAt c e v hi).mpr he,hi⟩
    rw [he]
    exact hDeg _ c v ((hPart v _).mpr rfl)
  · intro c d hn
    apply Finset.disjoint_left.mpr
    intro e hc hd
    let v := (ends G e).1
    have hi : Incident (ends G) e v := Or.inl rfl
    exact Finset.disjoint_left.mp (hDis (P.part v) hn) ((hAt c e v hi).mp hc) ((hAt d e v hi).mp hd)

omit [Fintype V] in
theorem lemma530_residual_fibre_card (G : MultiGraph V) (F : Finset (Copies G))
    (p : Sym2 V) :
    Fintype.card {e : ↥F // e.val.1 = p} = (boundaryGraphOfCopies G F).mult p := by
  let C := F.filter (fun e => e.1 = p)
  let e : {e : ↥F // e.val.1 = p} ≃ ↥C :=
    ⟨fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩,
      fun x => ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_filter.mp x.property).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_coe C)

/-- The indices of the residual multigraph identify the original
retained labels, with the same unordered edge on both sides. -/
noncomputable def lemma530ResidualCopyEquiv (G : MultiGraph V) (F : Finset (Copies G)) :
    ↥F ≃ Copies (boundaryGraphOfCopies G F) :=
  (Equiv.sigmaFiberEquiv (fun e : ↥F => e.val.1)).symm.trans
    (Equiv.sigmaCongrRight (fun p => Fintype.equivFinOfCardEq (lemma530_residual_fibre_card G F p)))

omit [Fintype V] in
@[simp] theorem lemma530ResidualCopyEquiv_edge (G : MultiGraph V) (F : Finset (Copies G))
    (e : ↥F) : (lemma530ResidualCopyEquiv G F e).1 = e.val.1 := rfl

omit [Fintype V] in
private theorem lemma530_residual_copy_ends (G : MultiGraph V) (F : Finset (Copies G))
    (x : Copies (boundaryGraphOfCopies G F)) :
    ends (boundaryGraphOfCopies G F) x = ends G ((lemma530ResidualCopyEquiv G F).symm x).val := by
  let e := lemma530ResidualCopyEquiv G F
  have he := congrArg (fun a : Copies (boundaryGraphOfCopies G F) => a.1) (e.apply_symm_apply x)
  rw [lemma530ResidualCopyEquiv_edge] at he
  exact (congrArg endpoints he).symm

private theorem lemma530_residual_reindex_count {Z : Type*}
    (G : MultiGraph V) (F A : Finset (Copies G)) (hA : A ⊆ F)
    (p : V × V → Z × Z) (v : Z) :
    let R := boundaryGraphOfCopies G F
    let e := lemma530ResidualCopyEquiv G F
    let A' := univ.filter (fun x : Copies R => (e.symm x).val ∈ A)
    (quotientIncidences (fun x => p (ends R x)) A' v).card =
      (quotientIncidences (fun x => p (ends G x)) A v).card := by
  intro R e A'
  let g (x : Copies R) : Copies G := (e.symm x).val
  have hEnds (x : Copies R) : ends R x = ends G (g x) := lemma530_residual_copy_ends G F x
  apply card_bij (fun x _ => g x)
  · intro x hx
    obtain ⟨hxA,hxI⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hxA).2,by simpa only [Incident,hEnds] using hxI⟩
  · exact fun x _ y _ he => e.symm.injective (Subtype.ext he)
  · intro y hy
    obtain ⟨hyA,hyI⟩ := mem_filter.mp hy
    let x := e ⟨y,hA hyA⟩
    have hx : g x = y := congrArg Subtype.val (e.symm_apply_apply ⟨y,hA hyA⟩)
    refine ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(show g x ∈ A by rwa [hx])⟩,?_⟩,hx⟩
    simpa only [Incident,hEnds,hx] using hyI

/-- Read the retained forests as copies of the residual multigraph,
preserving their partition of the boundary and all incidence counts. -/
theorem lemma530_four_odd_reindex_residual
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G))
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hMatch : ∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1)
    (hShape : ∀ c, Lemma530ForestDegrees
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c)) :
    let R := boundaryGraphOfCopies G F
    ∃ L' : Fin k → Finset (Copies R),
      (∀ e, e ∈ (univ : Finset (Copies R)) ∧ e ∈ P.real R ↔ e ∈ univ.biUnion L') ∧
      (Pairwise fun c d => Disjoint (L' c) (L' d)) ∧
      (∀ c v, (quotientIncidences (ends R) (L' c) v).card ≤ 1) ∧
      (∀ c, Lemma530ForestDegrees
        (fun e => (P.part (ends R e).1,P.part (ends R e).2)) (L' c)) ∧
      ∀ c q, (quotientIncidences
        (fun e => (P.part (ends R e).1,P.part (ends R e).2)) (L' c) q).card =
        (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card := by
  intro R
  let e := lemma530ResidualCopyEquiv G F
  let g (x : Copies R) : Copies G := (e.symm x).val
  let L' (c : Fin k) := univ.filter (fun x => g x ∈ L c)
  have hEnds (x : Copies R) : ends R x = ends G (g x) := lemma530_residual_copy_ends G F x
  have hReal (x : Copies R) : x ∈ P.real R ↔ g x ∈ P.real G := by
    rw [P.mem_real_iff,P.mem_real_iff,hEnds]
  have hL (c : Fin k) : L c ⊆ F := by
    intro a ha
    exact ((hCover a).mpr (mem_biUnion.mpr ⟨c,mem_univ _,ha⟩)).1
  have hMem (c : Fin k) (x : Copies R) : x ∈ L' c ↔ g x ∈ L c := by
    simp [L']
  refine ⟨L',?_,?_,?_,?_,?_⟩
  · intro x
    simp only [mem_univ,true_and,mem_biUnion,hMem,hReal]
    exact ⟨fun hx => by
      have he := (hCover (g x)).mp ⟨(e.symm x).property,hx⟩
      simpa only [mem_biUnion,mem_univ,true_and] using he,
      fun hx => ((hCover (g x)).mpr (by simpa only [mem_biUnion,mem_univ,true_and] using hx)).2⟩
  · intro c d hn
    exact Finset.disjoint_left.mpr (fun x hc hd =>
      Finset.disjoint_left.mp (hDis hn) ((hMem c x).mp hc) ((hMem d x).mp hd))
  · exact fun c v => (lemma530_residual_reindex_count G F (L c) (hL c) id v).trans_le (hMatch c v)
  · intro c
    let p := fun t : V × V => (P.part t.1,P.part t.2)
    rcases hShape c with h | ⟨q,h⟩
    · exact Or.inl (fun i => (lemma530_residual_reindex_count G F (L c) (hL c) p i).trans (h i))
    · exact Or.inr ⟨q,fun i => (lemma530_residual_reindex_count G F (L c) (hL c) p i).trans (h i)⟩

  · exact fun c q => lemma530_residual_reindex_count G F (L c) (hL c) (fun t => (P.part t.1,P.part t.2)) q

set_option maxHeartbeats 700000 in
/-- In the case with enough singleton colors at each of the four parts,
Lemma 5.28 completes the prescribed local palettes. -/
theorem lemma530_four_odd_balanced_factorization (γ ν σ : ℝ)
    (hγ : 0 < γ) (hν : 0 < ν) (hνσ : ν ≤ σ) (hσ : σ ≤ min (γ/2) (1/2) / 8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G)) (k a : ℕ)
        (L : Fin k → Finset (Copies G)),
        let R := boundaryGraphOfCopies G F
        let S (q : Q) := P.shore {q}
        R.IsRegularOfDegree k →
        (∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L) →
        (Pairwise fun c d => Disjoint (L c) (L d)) →
        (∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1) →
        (∀ c, Lemma530ForestDegrees
          (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c)) →
        (∀ q, N ≤ (S q).card ∧ Odd (S q).card ∧ (a : ℝ) ≤ δ * (S q).card) →
        (∀ q v, k-a ≤ (R.supportGraph.induce (S q : Set V)).degree v) →
        (∀ q, ExpandsInside (R.supportGraph.induce (S q : Set V)) ν σ univ) →
        (∀ q, 10 * γ * (S q).card ≤ (k : ℝ)) →
        (∀ q, k ≤ 10 * (singletonBoundaryColors (fun c =>
          crossingCopies (ends G) (L c) (S q))).card) →
        ∃ C : R.EdgeColoring k, C.IsFactorization := by
  obtain ⟨δ,N,hδ,hComplete⟩ := chen_shan_lemma528.{u} γ ν σ hγ hν hνσ hσ
  refine ⟨δ,N,hδ,?_⟩
  intro V Q _ _ P G F k a L R S hReg hCover hDis hMatch hShape hS hMin hExp hSize hBal
  obtain ⟨L',hCover',hDis',hMatch',hShape',hCount⟩ :=
    lemma530_four_odd_reindex_residual P G F k L hCover hDis hMatch hShape
  let B (q : Q) (c : Fin k) := crossingCopies (ends R) (L' c) (S q)
  obtain ⟨hCut,hDeg,_⟩ :=
    lemma530_four_odd_boundary_profiles P R univ k L' hCover' hShape'
  have hCard (q : Q) (c : Fin k) :
      (B q c).card = (crossingCopies (ends G) (L c) (S q)).card := by
    have hR (e : Copies R) (he : e ∈ L' c) : e ∈ P.real R := by
      exact ((hCover' e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
    have hG (e : Copies G) (he : e ∈ L c) : e ∈ P.real G := by
      exact ((hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
    have heR := congrArg card (lemma530_joining_boundary_eq P R (L' c) hR q)
    have heG := congrArg card (lemma530_joining_boundary_eq P G (L c) hG q)
    exact heR.trans ((hCount c q).trans heG.symm)
  have hMany (q : Q) : γ * (S q).card ≤ (singletonBoundaryColors (B q)).card := by
    have he : singletonBoundaryColors (B q) =
        singletonBoundaryColors (fun c => crossingCopies (ends G) (L c) (S q)) := by
      ext c
      simp only [singletonBoundaryColors,mem_filter,mem_univ,true_and,hCard]
    have hb : (k : ℝ) ≤ 10 * (singletonBoundaryColors (B q)).card := by
      rw [he]
      exact_mod_cast hBal q
    linarith only [hSize q,hb]
  have hJ (q : Q) := hComplete R (S q) k a (B q)
    (hS q).1 (hS q).2.1 (fun v _ => hReg v) (hS q).2.2 (hMin q) (hExp q)
    (fun c => filter_subset_filter _ (subset_univ _))
    (fun c v => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hMatch' c v))
    (fun _ _ hn => (hDis' hn).mono (filter_subset _ _) (filter_subset _ _))
    (hDeg q) (hCut q).symm (hMany q)
  choose J hJSub hJDeg hJDis hJAgree _ using hJ
  have hR : boundaryGraphOfCopies R univ = R :=
    MultiGraph.ext_mult (fun e => edge_fibre_card R e)
  have hReg' : (boundaryGraphOfCopies R univ).IsRegularOfDegree k := hR.symm ▸ hReg
  have hFactor := lemma530_glue_four_odd_palettes P R univ k L' hReg' J hJSub hJDeg hJDis hJAgree
  let Factor (M : MultiGraph V) := ∃ C : M.EdgeColoring k, C.IsFactorization
  exact (congrArg Factor hR).mp hFactor

end OverfullWork.ChenShan
