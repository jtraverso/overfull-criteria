module

public import OverfullWork.ChenShanBoundaryResidualPieces

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem boundary_shore_copy_of_incident (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (e : ↥F) (v : V) (hv : v ∈ S) (hi : Incident (ends G) e.val v) :
    e.val ∈ boundaryShoreCopies G F S :=
  mem_filter.mpr ⟨e.property,hi.elim (fun h => Or.inl (h.symm ▸ hv)) (fun h => Or.inr (h.symm ▸ hv))⟩

omit [Fintype V] in
private theorem boundary_contracted_hub_iff (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (e : ↥(boundaryShoreCopies G F S)) :
    Incident (boundaryContractEnds G S) e.val none ↔ e.val ∈ crossingCopies (ends G) F S := by
  obtain ⟨he,hs⟩ := mem_filter.mp e.property
  have hx : Incident (boundaryContractEnds G S) e.val none ↔ CopyCrosses S (ends G e.val) := by
    simp only [Incident,boundaryContractEnds,boundaryContractVertex_none,CopyCrosses]
    tauto
  exact ⟨fun h => mem_filter.mpr ⟨he,hx.mp h⟩,fun h => hx.mpr (mem_filter.mp h).2⟩

set_option maxHeartbeats 750000 in
/-- Factorizations of the two contracted pieces can be aligned on
each original joining copy. The aligned colors give a perfect
matching on the union of the two shores, with the joining copy
counted once. -/
theorem boundary_glue_contracted_palettes (G : MultiGraph V) (F : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B) (k : ℕ)
    (hSupport : ∀ e ∈ F, (ends G e).1 ∈ A ∪ B ∧ (ends G e).2 ∈ A ∪ B)
    (hReg : ∀ v ∈ A ∪ B, (boundaryGraphOfCopies G F).degree v = k)
    (hCutA : (crossingCopies (ends G) F A).card = k)
    (hCutB : (crossingCopies (ends G) F B).card = k)
    (hColorA : Nonempty ((boundaryContractedPiece G F A).EdgeColoring k))
    (hColorB : Nonempty ((boundaryContractedPiece G F B).EdgeColoring k)) :
    ∃ col : ↥F → Fin k,
      ∀ v ∈ A ∪ B, ∀ i, ∃! e : ↥F, Incident (ends G) e.val v ∧ col e = i := by
  have hPieceReg (S : Finset V) (hS : S ⊆ A ∪ B) (hCut : (crossingCopies (ends G) F S).card = k) :
      (boundaryContractedPiece G F S).IsRegularOfDegree k := by
    intro v
    cases v with
    | none => exact (boundary_contracted_degree_none G F S).trans hCut
    | some v => exact (boundary_contracted_degree_some G F S v).trans (hReg v.val (hS v.property))
  obtain ⟨cA,hPA⟩ := boundary_labelled_perfect_palette
    (fun e : ↥(boundaryShoreCopies G F A) => boundaryContractEnds G A e.val)
    (boundaryShoreCopies_no_loop G F A) k (hPieceReg A subset_union_left hCutA) hColorA
  obtain ⟨cB,hPB⟩ := boundary_labelled_perfect_palette
    (fun e : ↥(boundaryShoreCopies G F B) => boundaryContractEnds G B e.val)
    (boundaryShoreCopies_no_loop G F B) k (hPieceReg B subset_union_right hCutB) hColorB
  let L := crossingCopies (ends G) F A
  have hCross (e : Copies G) (he : e ∈ F) :
      e ∈ L ↔ e ∈ crossingCopies (ends G) F B := by
    have hx := hSupport e he
    have h1 : (ends G e).1 ∈ B ↔ (ends G e).1 ∉ A :=
      ⟨fun hB hA => Finset.disjoint_left.mp hAB hA hB,fun h => (mem_union.mp hx.1).resolve_left h⟩
    have h2 : (ends G e).2 ∈ B ↔ (ends G e).2 ∉ A :=
      ⟨fun hB hA => Finset.disjoint_left.mp hAB hA hB,fun h => (mem_union.mp hx.2).resolve_left h⟩
    have h : CopyCrosses A (ends G e) ↔ CopyCrosses B (ends G e) := by
      simp only [CopyCrosses,h1,h2,not_not]
      tauto
    exact ⟨fun hA => mem_filter.mpr ⟨he,h.mp (mem_filter.mp hA).2⟩,
      fun hB => mem_filter.mpr ⟨he,h.mpr (mem_filter.mp hB).2⟩⟩
  have hCrossShore (S : Finset V) (e : Copies G) (he : e ∈ crossingCopies (ends G) F S) :
      e ∈ boundaryShoreCopies G F S := by
    obtain ⟨heF,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heF,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  let fA (e : ↥L) := cA ⟨e.val,hCrossShore A e.val e.property⟩
  let fB (e : ↥L) := cB ⟨e.val,hCrossShore B e.val ((hCross _ (mem_filter.mp e.property).1).mp e.property)⟩
  have hFibA (i : Fin k) : ∃! e : ↥L, fA e = i := by
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hPA none i
    have heL : e.val ∈ L := (boundary_contracted_hub_iff G F A e).mp heI
    refine ⟨⟨e.val,heL⟩,heC,?_⟩
    intro e' he'
    have hx : e'.val ∈ boundaryShoreCopies G F A := hCrossShore A e'.val e'.property
    exact Subtype.ext (congrArg (fun z : ↥(boundaryShoreCopies G F A) => z.val) (hu ⟨e'.val,hx⟩
      ⟨(boundary_contracted_hub_iff G F A ⟨e'.val,hx⟩).mpr e'.property,he'⟩))
  have hFibB (i : Fin k) : ∃! e : ↥L, fB e = i := by
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hPB none i
    have heL : e.val ∈ L := (hCross _ (mem_filter.mp e.property).1).mpr
      ((boundary_contracted_hub_iff G F B e).mp heI)
    refine ⟨⟨e.val,heL⟩,heC,?_⟩
    intro e' he'
    have heB := (hCross _ (mem_filter.mp e'.property).1).mp e'.property
    have hx := hCrossShore B e'.val heB
    exact Subtype.ext (congrArg (fun z : ↥(boundaryShoreCopies G F B) => z.val) (hu ⟨e'.val,hx⟩
      ⟨(boundary_contracted_hub_iff G F B ⟨e'.val,hx⟩).mpr heB,he'⟩))
  let eqA := Equiv.ofBijective fA ((Function.bijective_iff_existsUnique fA).mpr hFibA)
  let eqB := Equiv.ofBijective fB ((Function.bijective_iff_existsUnique fB).mpr hFibB)
  let π := eqB.symm.trans eqA
  have hAgree (e : ↥L) : π (fB e) = fA e := by
    change eqA (eqB.symm (eqB e)) = eqA e
    rw [eqB.symm_apply_apply]
  have hOther (e : ↥F) (he : e.val ∉ boundaryShoreCopies G F A) :
      e.val ∈ boundaryShoreCopies G F B := by
    have h := hSupport e.val e.property
    have hx : (ends G e.val).1 ∈ B := (mem_union.mp h.1).resolve_left
      (fun hw => he (mem_filter.mpr ⟨e.property,Or.inl hw⟩))
    exact mem_filter.mpr ⟨e.property,Or.inl hx⟩
  let col (e : ↥F) :=
    if he : e.val ∈ boundaryShoreCopies G F A then cA ⟨e.val,he⟩
    else π (cB ⟨e.val,hOther e he⟩)
  have hColA (e : ↥F) (he : e.val ∈ boundaryShoreCopies G F A) : col e = cA ⟨e.val,he⟩ :=
    dite_eq_left he
  have hColB (e : ↥F) (he : e.val ∈ boundaryShoreCopies G F B) : col e = π (cB ⟨e.val,he⟩) := by
    by_cases ha : e.val ∈ boundaryShoreCopies G F A
    · have hb : e.val ∈ L := by
        have hOne := (mem_filter.mp ha).2
        have hTwo := (mem_filter.mp he).2
        have hNeither (v : V) (hA : v ∈ A) (hB : v ∈ B) : False := Finset.disjoint_left.mp hAB hA hB
        have hc : CopyCrosses A (ends G e.val) := by
          unfold CopyCrosses
          rcases hOne with h1 | h1 <;> rcases hTwo with h2 | h2
          · exact (hNeither _ h1 h2).elim
          · exact Or.inl ⟨h1,fun h => hNeither _ h h2⟩
          · exact Or.inr ⟨h1,fun h => hNeither _ h h2⟩
          · exact (hNeither _ h1 h2).elim
        exact mem_filter.mpr ⟨e.property,hc⟩
      exact (hColA e ha).trans (hAgree ⟨e.val,hb⟩).symm
    · exact dite_eq_right ha
  refine ⟨col,?_⟩
  intro v hv i
  rcases mem_union.mp hv with hA | hB
  · let w : ↥A := ⟨v,hA⟩
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hPA (some w) i
    let e' : ↥F := ⟨e.val,(mem_filter.mp e.property).1⟩
    refine ⟨e',⟨(boundaryContractEnds_some G A e.val w).mp heI,
      (hColA e' e.property).trans heC⟩,?_⟩
    rintro z ⟨hzI,hzC⟩
    have hzA := boundary_shore_copy_of_incident G F A z v hA hzI
    exact Subtype.ext (congrArg (fun x : ↥(boundaryShoreCopies G F A) => x.val) (hu ⟨z.val,hzA⟩
      ⟨(boundaryContractEnds_some G A z.val w).mpr hzI,(hColA z hzA).symm.trans hzC⟩))
  · let w : ↥B := ⟨v,hB⟩
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hPB (some w) (π.symm i)
    let e' : ↥F := ⟨e.val,(mem_filter.mp e.property).1⟩
    refine ⟨e',⟨(boundaryContractEnds_some G B e.val w).mp heI,
      (hColB e' e.property).trans ((congrArg π heC).trans (π.apply_symm_apply i))⟩,?_⟩
    rintro z ⟨hzI,hzC⟩
    have hzB := boundary_shore_copy_of_incident G F B z v hB hzI
    have hzE : π (cB ⟨z.val,hzB⟩) = π (π.symm i) :=
      (hColB z hzB).symm.trans (hzC.trans (π.apply_symm_apply i).symm)
    exact Subtype.ext (congrArg (fun x : ↥(boundaryShoreCopies G F B) => x.val) (hu ⟨z.val,hzB⟩
      ⟨(boundaryContractEnds_some G B z.val w).mpr hzI,π.injective hzE⟩))

end OverfullWork.ChenShan
