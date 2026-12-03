module

public import OverfullWork.ChenShanBoundaryLabelledPieces

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The contracted piece retains every original copy touching the
shore. Copies wholly outside the shore are discarded. -/
noncomputable def boundaryShoreCopies (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) :
    Finset (Copies G) :=
  F.filter (fun e => (ends G e).1 ∈ S ∨ (ends G e).2 ∈ S)

noncomputable def boundaryContractVertex (S : Finset V) (v : V) : Option ↥S :=
  if h : v ∈ S then some ⟨v,h⟩ else none

omit [Fintype V] in
theorem boundaryContractVertex_some (S : Finset V) (v : V) (w : ↥S) :
    boundaryContractVertex S v = some w ↔ v = w.val := by
  by_cases hv : v ∈ S
  · simp [boundaryContractVertex,hv,Subtype.ext_iff]
  · simp [boundaryContractVertex,hv,show v ≠ w.val from fun he => hv (he.symm ▸ w.property)]

omit [Fintype V] in
theorem boundaryContractVertex_none (S : Finset V) (v : V) :
    boundaryContractVertex S v = none ↔ v ∉ S := by
  by_cases hv : v ∈ S <;> simp [boundaryContractVertex,hv]

noncomputable def boundaryContractEnds (G : MultiGraph V) (S : Finset V) (e : Copies G) :
    Option ↥S × Option ↥S :=
  (boundaryContractVertex S (ends G e).1,boundaryContractVertex S (ends G e).2)

omit [Fintype V] in
theorem boundaryContractEnds_some (G : MultiGraph V) (S : Finset V) (e : Copies G) (w : ↥S) :
    Incident (boundaryContractEnds G S) e (some w) ↔ Incident (ends G) e w.val := by
  simp only [Incident,boundaryContractEnds,boundaryContractVertex_some]

omit [Fintype V] in
theorem boundaryShoreCopies_no_loop (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (e : ↥(boundaryShoreCopies G F S)) :
    (boundaryContractEnds G S e.val).1 ≠ (boundaryContractEnds G S e.val).2 := by
  obtain ⟨_,he⟩ := mem_filter.mp e.property
  intro h
  change boundaryContractVertex S (ends G e.val).1 = boundaryContractVertex S (ends G e.val).2 at h
  rcases he with h1 | h2
  · have h' : boundaryContractVertex S (ends G e.val).2 = some ⟨(ends G e.val).1,h1⟩ :=
      h.symm.trans (dite_eq_left h1)
    exact MultiGraph.GeneralCopies.loopless G e.val ((boundaryContractVertex_some _ _ _).mp h').symm
  · have h' : boundaryContractVertex S (ends G e.val).1 = some ⟨(ends G e.val).2,h2⟩ :=
      h.trans (dite_eq_left h2)
    exact MultiGraph.GeneralCopies.loopless G e.val ((boundaryContractVertex_some _ _ _).mp h')

/-- The contraction with one vertex for the opposite shore. Its edge
labels are the retained original copies, including the joining copies
at the contracted vertex. -/
noncomputable def boundaryContractedPiece (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) :
    MultiGraph (Option ↥S) :=
  boundaryLabelledGraph (fun e : ↥(boundaryShoreCopies G F S) => boundaryContractEnds G S e.val)
    (boundaryShoreCopies_no_loop G F S)

theorem boundary_contracted_degree_some (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (v : ↥S) :
    (boundaryContractedPiece G F S).degree (some v) = (boundaryGraphOfCopies G F).degree v.val := by
  rw [boundaryContractedPiece,boundary_labelled_graph_degree,boundary_graph_of_copies_degree]
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨heF,_⟩ := mem_filter.mp e.property
    exact mem_filter.mpr ⟨heF,(boundaryContractEnds_some G S e.val v).mp (mem_filter.mp he).2⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heF,heV⟩ := mem_filter.mp he
    have heS : e ∈ boundaryShoreCopies G F S :=
      mem_filter.mpr ⟨heF,heV.elim (fun h => Or.inl (h.symm ▸ v.property))
        (fun h => Or.inr (h.symm ▸ v.property))⟩
    exact ⟨⟨e,heS⟩,mem_filter.mpr ⟨mem_univ _,(boundaryContractEnds_some G S e v).mpr heV⟩,rfl⟩

theorem boundary_contracted_degree_none (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) :
    (boundaryContractedPiece G F S).degree none = (crossingCopies (ends G) F S).card := by
  rw [boundaryContractedPiece,boundary_labelled_graph_degree]
  have hI (e : Copies G) :
      Incident (boundaryContractEnds G S) e none ↔ (ends G e).1 ∉ S ∨ (ends G e).2 ∉ S := by
    simp only [Incident,boundaryContractEnds,boundaryContractVertex_none]
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨heF,heS⟩ := mem_filter.mp e.property
    have h := (hI e.val).mp (mem_filter.mp he).2
    have hCross : CopyCrosses S (ends G e.val) := by unfold CopyCrosses; tauto
    exact mem_filter.mpr ⟨heF,hCross⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heF,heC⟩ := mem_filter.mp he
    have heS : e ∈ boundaryShoreCopies G F S :=
      mem_filter.mpr ⟨heF,heC.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    exact ⟨⟨e,heS⟩,mem_filter.mpr ⟨mem_univ _,
      (hI e).mpr (heC.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))⟩,rfl⟩

/-- A shore whose cut has size equal to the residual degree gives a
regular contracted piece, including at the new vertex. -/
theorem boundary_contracted_regular (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (k : ℕ) (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hCut : (crossingCopies (ends G) F S).card = k) :
    (boundaryContractedPiece G F S).IsRegularOfDegree k := by
  intro v
  cases v with
  | none => exact (boundary_contracted_degree_none G F S).trans hCut
  | some v => exact (boundary_contracted_degree_some G F S v).trans (hReg v.val)

/-- Copies of an isolated piece, with both endpoints in the piece. -/
noncomputable def boundaryInternalCopies (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) :
    Finset (Copies G) :=
  F.filter (fun e => (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S)

noncomputable def boundaryInternalEnds (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (e : ↥(boundaryInternalCopies G F S)) : ↥S × ↥S :=
  (⟨(ends G e.val).1,(mem_filter.mp e.property).2.1⟩,
    ⟨(ends G e.val).2,(mem_filter.mp e.property).2.2⟩)

omit [Fintype V] in
theorem boundaryInternalEnds_incident (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (e : ↥(boundaryInternalCopies G F S)) (v : ↥S) :
    Incident (boundaryInternalEnds G F S) e v ↔ Incident (ends G) e.val v.val := by
  simp only [Incident,boundaryInternalEnds,Subtype.ext_iff]

/-- The restriction to the vertex type of an isolated piece. -/
noncomputable def boundaryIsolatedPiece (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) :
    MultiGraph ↥S :=
  boundaryLabelledGraph (boundaryInternalEnds G F S)
    (fun e h => MultiGraph.GeneralCopies.loopless G e.val (congrArg Subtype.val h))

theorem boundary_isolated_degree (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (hClosed : ∀ e ∈ F, (ends G e).1 ∈ S ↔ (ends G e).2 ∈ S) (v : ↥S) :
    (boundaryIsolatedPiece G F S).degree v = (boundaryGraphOfCopies G F).degree v.val := by
  rw [boundaryIsolatedPiece,boundary_labelled_graph_degree,boundary_graph_of_copies_degree]
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp e.property).1,
      (boundaryInternalEnds_incident G F S e v).mp (mem_filter.mp he).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heF,heV⟩ := mem_filter.mp he
    have heS : (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S := by
      rcases heV with h | h
      · exact ⟨h.symm ▸ v.property,(hClosed e heF).mp (h.symm ▸ v.property)⟩
      · exact ⟨(hClosed e heF).mpr (h.symm ▸ v.property),h.symm ▸ v.property⟩
    let e' : ↥(boundaryInternalCopies G F S) := ⟨e,mem_filter.mpr ⟨heF,heS⟩⟩
    exact ⟨e',mem_filter.mpr ⟨mem_univ _,(boundaryInternalEnds_incident G F S e' v).mpr heV⟩,rfl⟩

theorem boundary_isolated_regular (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (k : ℕ) (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hClosed : ∀ e ∈ F, (ends G e).1 ∈ S ↔ (ends G e).2 ∈ S) :
    (boundaryIsolatedPiece G F S).IsRegularOfDegree k :=
  fun v => (boundary_isolated_degree G F S hClosed v).trans (hReg v.val)

end OverfullWork.ChenShan
