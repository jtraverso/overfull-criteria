module

public import OverfullWork.ChenShanBoundaryContractionGlue

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem boundary_closed_of_crossing_empty (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (h : crossingCopies (ends G) F S = ∅) :
    ∀ e ∈ F, (ends G e).1 ∈ S ↔ (ends G e).2 ∈ S := by
  intro e he
  constructor
  · intro h1
    by_contra! h2
    exact notMem_empty e (h ▸ (mem_filter.mpr ⟨he,Or.inl ⟨h1,h2⟩⟩ :
      e ∈ crossingCopies (ends G) F S))
  · intro h2
    by_contra! h1
    exact notMem_empty e (h ▸ (mem_filter.mpr ⟨he,Or.inr ⟨h2,h1⟩⟩ :
      e ∈ crossingCopies (ends G) F S))

/-- The crossing copies left by Step 3 are the entire cut of each
ordinary part and leave every exceptional pair isolated. -/
theorem distinguished_boundary_residual_cuts (G : MultiGraph V) (F L : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (hLeft : F ∩ (distinguishedBoundaryQuotient A B p).real G = L)
    (hBetween : ∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) :
    let P := distinguishedBoundaryQuotient A B p
    (∀ d : Bool, crossingCopies (ends G) F (P.shore {if d then P.join.2 else P.join.1}) = L) ∧
    (∀ j : ↥p.internalPairs, crossingCopies (ends G) F (P.shore {.inr j}) = ∅) := by
  intro P
  have hA (v : V) (hv : v ∈ A) : P.part v = P.join.1 :=
    distinguished_boundary_part_first A B p hv
  have hB (v : V) (hv : v ∈ B) : P.part v = P.join.2 := by
    change distinguishedBoundaryPart A B p v = _
    simpa [P,distinguishedBoundaryQuotient,show B.Nonempty from ⟨v,hv⟩] using
      distinguished_boundary_part_second A B hAB p hv
  constructor
  · intro d
    rw [boundary_crossing_copies_of_quotient_shore,hLeft]
    apply subset_antisymm (filter_subset _ _)
    intro e he
    apply mem_filter.mpr
    refine ⟨he,?_⟩
    rcases hBetween e he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> cases d
    · exact Or.inl (hA _ ha)
    · exact Or.inr (hB _ hb)
    · exact Or.inr (hA _ ha)
    · exact Or.inl (hB _ hb)
  · intro j
    rw [boundary_crossing_copies_of_quotient_shore,hLeft]
    apply filter_eq_empty_iff.mpr
    intro e he hi
    have hNot (v : V) (h : v ∈ A ∪ B) : P.part v ≠ .inr j := by
      rcases mem_union.mp h with h | h
      · rw [hA _ h]
        simp [P,distinguishedBoundaryQuotient,boundaryFirstPart]
      · rw [hB _ h]
        simp [P,distinguishedBoundaryQuotient,show B.Nonempty from ⟨v,h⟩,boundarySecondPart]
    rcases hBetween e he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact hi.elim (hNot _ (mem_union_left _ ha)) (hNot _ (mem_union_right _ hb))
    · exact hi.elim (hNot _ (mem_union_right _ hb)) (hNot _ (mem_union_left _ ha))

end OverfullWork.ChenShan
