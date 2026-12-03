module

public import OverfullWork.ChenShanBoundaryCompletionInput

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable local instance boundaryGlueCopyDecidableEq (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

omit [Fintype V] in
private theorem boundary_incidence_union_card (G : MultiGraph V)
    {F H : Finset (Copies G)} (hDis : Disjoint F H) (v : V) :
    (quotientIncidences (ends G) (F ∪ H) v).card =
    (quotientIncidences (ends G) F v).card + (quotientIncidences (ends G) H v).card := by
  have hEq : quotientIncidences (ends G) (F ∪ H) v =
      quotientIncidences (ends G) F v ∪ quotientIncidences (ends G) H v := by
    ext e
    simp only [quotientIncidences,mem_filter,mem_union]
    tauto
  rw [hEq,card_union_of_disjoint]
  exact disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right (filter_subset _ _) hDis)

/-- Internal copies realizing the omitted-set requests extend the
exterior colors to edge-disjoint perfect matchings of the multigraph. -/
theorem boundary_completed_colors_of_exceptional_coverage {C : Type*} (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (F : C → Finset (Copies G)) (internal : Bool → C → Finset (Copies G))
    (hExterior : ∀ (d : Bool) c e, e ∈ F c →
      ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A)))
    (hExceptional : ∀ c v, v ∈ ((A ∪ B)ᶜ : Finset V) →
      (quotientIncidences (ends G) (F c) v).card = 1)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (hWithin : ∀ (d : Bool) c e, e ∈ internal d c →
      (ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A))
    (hInternalDegree : ∀ (d : Bool) c v, v ∈ (if d then B else A) →
      (quotientIncidences (ends G) (internal d c) v).card =
        if ∃ e ∈ F c, Incident (ends G) e v then 0 else 1)
    (hInternalDis : ∀ d c c', c ≠ c' → Disjoint (internal d c) (internal d c')) :
    let complete (c : C) := F c ∪ internal false c ∪ internal true c
    (∀ c v, (quotientIncidences (ends G) (complete c) v).card = 1) ∧
    (∀ c c', c ≠ c' → Disjoint (complete c) (complete c')) := by
  intro complete
  have hOutside (c c' : C) (d : Bool) : Disjoint (F c) (internal d c') := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hExterior d c e he (hWithin d c' e he')
  have hSeparate (c c' : C) : Disjoint (internal false c) (internal true c') := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp hAB (hWithin false c e he).1 (hWithin true c' e he').1
  have hZero (c : C) (d : Bool) (v : V) (hv : v ∉ (if d then B else A)) :
      (quotientIncidences (ends G) (internal d c) v).card = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e he h
    obtain ⟨hx,hy⟩ := hWithin d c e he
    exact h.elim (fun h₁ => hv (h₁ ▸ hx)) (fun h₂ => hv (h₂ ▸ hy))
  constructor
  · intro c v
    have hF := hMatch c v
    have hNonempty : (quotientIncidences (ends G) (F c) v).Nonempty ↔
        ∃ e ∈ F c, Incident (ends G) e v := by
      simp only [Finset.Nonempty,quotientIncidences,mem_filter]
    have hDegree (p : ∃ e ∈ F c, Incident (ends G) e v) :
        (quotientIncidences (ends G) (F c) v).card = 1 :=
      le_antisymm hF (card_pos.mpr (hNonempty.mpr p))
    have hDegreeZero (p : ¬ ∃ e ∈ F c, Incident (ends G) e v) :
        (quotientIncidences (ends G) (F c) v).card = 0 :=
      Nat.eq_zero_of_not_pos (fun h => p (hNonempty.mp (card_pos.mp h)))
    change (quotientIncidences (ends G) (F c ∪ internal false c ∪ internal true c) v).card = 1
    rw [boundary_incidence_union_card G (disjoint_union_left.mpr ⟨hOutside c c true,hSeparate c c⟩),
      boundary_incidence_union_card G (hOutside c c false)]
    by_cases hA : v ∈ A
    · have hnB : v ∉ B := fun hB => Finset.disjoint_left.mp hAB hA hB
      rw [hZero c true v hnB,hInternalDegree false c v hA]
      by_cases h : ∃ e ∈ F c, Incident (ends G) e v
      · rw [hDegree h,ite_eq_left h]
      · rw [hDegreeZero h,ite_eq_right h]
    · by_cases hB : v ∈ B
      · rw [hZero c false v hA,hInternalDegree true c v hB]
        by_cases h : ∃ e ∈ F c, Incident (ends G) e v
        · rw [hDegree h,ite_eq_left h]
        · rw [hDegreeZero h,ite_eq_right h]
      · have hv : v ∈ ((A ∪ B)ᶜ : Finset V) := mem_compl.mpr (fun h => (mem_union.mp h).elim hA hB)
        rw [hZero c false v hA,hZero c true v hB,
          hExceptional c v hv]
  · intro c c' hne
    change Disjoint (F c ∪ internal false c ∪ internal true c)
      (F c' ∪ internal false c' ∪ internal true c')
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
    · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨hDis c c' hne,hOutside c c' false⟩,hOutside c c' true⟩
    · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨(hOutside c' c false).symm,hInternalDis false c c' hne⟩,hSeparate c c'⟩
    · exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨(hOutside c' c true).symm,(hSeparate c' c).symm⟩,hInternalDis true c c' hne⟩

/-- Internal copies realizing the omitted-set requests extend the
exterior colors to edge-disjoint perfect matchings of the multigraph. -/
theorem concrete_boundary_completed_colors {C : Type*} (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (P : C → BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (F : C → Finset (Copies G)) (internal : Bool → C → Finset (Copies G))
    (hSub : ∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j (P c) = true then 1 else 0)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (hWithin : ∀ (d : Bool) c e, e ∈ internal d c →
      (ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A))
    (hInternalDegree : ∀ (d : Bool) c v, v ∈ (if d then B else A) →
      (quotientIncidences (ends G) (internal d c) v).card =
        if ∃ e ∈ F c, Incident (ends G) e v then 0 else 1)
    (hInternalDis : ∀ d c c', c ≠ c' → Disjoint (internal d c) (internal d c')) :
    let complete (c : C) := F c ∪ internal false c ∪ internal true c
    (∀ c v, (quotientIncidences (ends G) (complete c) v).card = 1) ∧
    (∀ c c', c ≠ c' → Disjoint (complete c) (complete c')) := by
  apply boundary_completed_colors_of_exceptional_coverage G A B hAB F internal
    ?_ ?_ hMatch hDis hWithin hInternalDegree hInternalDis
  · intro d c e he
    obtain ⟨j,hj⟩ := hSub c e he
    have h := boundary_resource_copy_avoids_core_interiors G A B hAB j e hj
    cases d
    · exact h.1
    · exact h.2
  · intro c v hv
    obtain ⟨e,he,hi⟩ := concrete_boundary_matching_covers_exception G A B (P c) (F c) (hCount c) ⟨v,hv⟩
    exact le_antisymm (hMatch c v) (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hi⟩⟩)

end OverfullWork.ChenShan
