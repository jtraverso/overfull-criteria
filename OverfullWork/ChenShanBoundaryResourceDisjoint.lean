module

public import OverfullWork.ChenShanBoundaryResources

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

private def boundaryResourceKey {Z : Type*} : BoundaryResource Z → Sym2 (Bool ⊕ Z)
  | .inl none => s(Sum.inl false,Sum.inl true)
  | .inl (some p) => Sym2.map Sum.inr p.val
  | .inr (z,b) => s(Sum.inr z,Sum.inl b)

private theorem boundaryResourceKey_injective {Z : Type*} :
    Function.Injective (boundaryResourceKey (Z := Z)) := by
  rintro (p | ⟨z,b⟩) (q | ⟨w,d⟩) h
  · cases p with
    | none =>
      cases q with
      | none => rfl
      | some q =>
        rcases q with ⟨e,he⟩
        induction e using Sym2.inductionOn with
        | hf x y => simp [boundaryResourceKey] at h
    | some p =>
      cases q with
      | none =>
        rcases p with ⟨e,he⟩
        induction e using Sym2.inductionOn with
        | hf x y => simp [boundaryResourceKey] at h
      | some q =>
        have he : p.val = q.val := Sym2.map.injective Sum.inr_injective h
        exact congrArg (fun p => Sum.inl (some p)) (Subtype.ext he)
  · cases p with
    | none => simp [boundaryResourceKey] at h
    | some p =>
      rcases p with ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | hf x y => simp [boundaryResourceKey] at h
  · cases q with
    | none => simp [boundaryResourceKey] at h
    | some q =>
      rcases q with ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | hf x y => simp [boundaryResourceKey] at h
  · simpa [boundaryResourceKey] using h

variable {V : Type*} [Fintype V]

private noncomputable def boundaryVertexTag (A B : Finset V) (v : V) :
    Bool ⊕ ↥((A ∪ B)ᶜ : Finset V) :=
  if hA : v ∈ A then .inl false else if hB : v ∈ B then .inl true
  else .inr ⟨v,mem_compl.mpr (fun h => (mem_union.mp h).elim hA hB)⟩

private theorem boundaryResourceEdges_tag (A B : Finset V) (hAB : Disjoint A B)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) (e : Sym2 V)
    (he : e ∈ boundaryResourceEdges A B j) :
    Sym2.map (boundaryVertexTag A B) e = boundaryResourceKey j := by
  have hA (v : V) (hv : v ∈ A) : boundaryVertexTag A B v = .inl false := by
    simp [boundaryVertexTag,hv]
  have hB (v : V) (hv : v ∈ B) : boundaryVertexTag A B v = .inl true := by
    have hn : v ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hv
    simp [boundaryVertexTag,hn,hv]
  have hZ (v : ↥((A ∪ B)ᶜ : Finset V)) : boundaryVertexTag A B v.val = .inr v := by
    have hn := mem_compl.mp v.property
    have ha : v.val ∉ A := fun h => hn (mem_union_left _ h)
    have hb : v.val ∉ B := fun h => hn (mem_union_right _ h)
    simp [boundaryVertexTag,ha,hb]
  rcases j with (p | ⟨z,b⟩)
  · cases p with
    | none =>
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp he
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      simp [boundaryResourceKey,hA x hx,hB y hy]
    | some p =>
      have h : e = Sym2.map Subtype.val p.val := mem_singleton.mp he
      rw [h]
      rcases p with ⟨e',he'⟩
      induction e' using Sym2.inductionOn with
      | hf x y => simp [boundaryResourceKey,hZ]
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    cases b
    · exact by simp [boundaryResourceKey,hZ,hA w hw]
    · exact by simp [boundaryResourceKey,hZ,hB w hw]

/-- Each support edge belongs to a unique boundary resource. Thus pools
of actual copies with different resource indices are disjoint. -/
theorem boundary_resource_edges_disjoint (A B : Finset V) (hAB : Disjoint A B)
    {j j' : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)} (hne : j ≠ j') :
    Disjoint (boundaryResourceEdges A B j) (boundaryResourceEdges A B j') := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact hne (boundaryResourceKey_injective
    ((boundaryResourceEdges_tag A B hAB j e he).symm.trans (boundaryResourceEdges_tag A B hAB j' e he')))

theorem boundary_resource_copies_disjoint (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    {j j' : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)} (hne : j ≠ j') :
    Disjoint (boundaryResourceCopies G A B j) (boundaryResourceCopies G A B j') := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact Finset.disjoint_left.mp (boundary_resource_edges_disjoint A B hAB hne)
    (mem_filter.mp he).2 (mem_filter.mp he').2

/-- A boundary copy never has both endpoints in the same core. -/
theorem boundary_resource_copy_avoids_core_interiors (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) (e : Copies G)
    (he : e ∈ boundaryResourceCopies G A B j) :
    (¬ ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A)) ∧
      (¬ ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B)) := by
  have hKey := boundaryResourceEdges_tag A B hAB j e.1 (mem_filter.mp he).2
  have hDiag : ¬ (boundaryResourceKey j).IsDiag := by
    rcases j with ((_|p)|⟨z,b⟩)
    · simp [boundaryResourceKey]
    · exact fun h => p.property ((Sym2.isDiag_map Sum.inr_injective).mp h)
    · simp [boundaryResourceKey]
  apply And.intro
  · rintro ⟨hx,hy⟩
    apply hDiag
    rw [← hKey,← endpoints_eq e.1,Sym2.map_mk]
    change (s(boundaryVertexTag A B (ends G e).1,boundaryVertexTag A B (ends G e).2)).IsDiag
    simp [boundaryVertexTag,hx,hy]
  · rintro ⟨hx,hy⟩
    apply hDiag
    have hnx : (ends G e).1 ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hx
    have hny : (ends G e).2 ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hy
    rw [← hKey,← endpoints_eq e.1,Sym2.map_mk]
    change (s(boundaryVertexTag A B (ends G e).1,boundaryVertexTag A B (ends G e).2)).IsDiag
    simp [boundaryVertexTag,hnx,hny,hx,hy]

/-- In a vertex-to-core bundle, orient the copy toward the core
independently of the ordering chosen for its original endpoints. -/
noncomputable def boundaryCoreEndpoint (G : MultiGraph V) (A B : Finset V) (e : Copies G) : V :=
  if (ends G e).1 ∈ A ∪ B then (ends G e).1 else (ends G e).2

theorem boundary_bundle_copy_shape (G : MultiGraph V) (A B : Finset V)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (b : Bool) (e : Copies G)
    (he : e ∈ boundaryResourceCopies G A B (.inr (z,b))) :
    boundaryCoreEndpoint G A B e ∈ (if b then B else A) ∧
    (ends G e = (z.val,boundaryCoreEndpoint G A B e) ∨
      ends G e = (boundaryCoreEndpoint G A B e,z.val)) := by
  obtain ⟨v,hv,heq⟩ := mem_image.mp (mem_filter.mp he).2
  have hz : z.val ∉ A ∪ B := mem_compl.mp z.property
  have hvU : v ∈ A ∪ B := by
    cases b
    · exact mem_union_left _ hv
    · exact mem_union_right _ hv
  have hPair : ends G e = (z.val,v) ∨ ends G e = (v,z.val) :=
    Sym2.mk_eq_mk_iff.mp ((endpoints_eq e.1).trans heq.symm)
  rcases hPair with h | h
  · have hEnd : boundaryCoreEndpoint G A B e = v := by simp [boundaryCoreEndpoint,h,hz]
    rw [hEnd]
    exact ⟨hv,Or.inl h⟩
  · have hEnd : boundaryCoreEndpoint G A B e = v := by simp [boundaryCoreEndpoint,h,hvU]
    rw [hEnd]
    exact ⟨hv,Or.inr h⟩

/-- The exterior incidence bound of a core controls every one of
its endpoint fibers in a vertex-to-core bundle. -/
theorem boundary_bundle_endpoint_count (G : MultiGraph V) (A B : Finset V)
    (a : ℕ) (z : ↥((A ∪ B)ᶜ : Finset V)) (b : Bool) (v : V)
    (hOutside : ∀ w ∈ (if b then B else A), crossingIncidence G (if b then B else A) w ≤ a) :
    ((boundaryResourceCopies G A B (.inr (z,b))).filter
      (fun e => boundaryCoreEndpoint G A B e = v)).card ≤ a := by
  let S := if b then B else A
  by_cases hv : v ∈ S
  · have hSub : (boundaryResourceCopies G A B (.inr (z,b))).filter
        (fun e => boundaryCoreEndpoint G A B e = v) ⊆
        quotientIncidences (ends G) (crossingCopies (ends G) univ S) v := by
      intro e he
      obtain ⟨heC,heV⟩ := mem_filter.mp he
      obtain ⟨_,hShape⟩ := boundary_bundle_copy_shape G A B z b e heC
      have hZ : z.val ∉ S := by
        have hn := mem_compl.mp z.property
        cases b
        · exact fun h => hn (mem_union_left _ h)
        · exact fun h => hn (mem_union_right _ h)
      have hShape' : ends G e = (z.val,v) ∨ ends G e = (v,z.val) := by
        simpa only [heV] using hShape
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rcases hShape' with h | h <;> simp [CopyCrosses,h,hZ,hv]
      · rcases hShape' with h | h <;> simp [ShannonColouring.Incident,h]
    exact (card_le_card hSub).trans ((original_cut_incidence_copy_card G S v).trans_le (hOutside v hv))
  · have hEmpty : (boundaryResourceCopies G A B (.inr (z,b))).filter
        (fun e => boundaryCoreEndpoint G A B e = v) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he h
      exact hv (h ▸ (boundary_bundle_copy_shape G A B z b e he).1)
    simp [hEmpty]

end OverfullWork.ChenShan
