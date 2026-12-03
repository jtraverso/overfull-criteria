module

public import OverfullWork.ChenShanBoundaryConcreteCuts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable local instance boundaryRemovalCutsCopyDecidableEq (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 450000 in
/-- Deleting the selected exterior matchings and any additional
copies internal to a core subtracts exactly the selected pattern
mass from a whole cut. -/
theorem concrete_boundary_removal_whole_cut (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V))
    (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ)
    (F : BoundaryColor count → Finset (Copies G))
    (hSub : ∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j c.1 = true then 1 else 0)
    (hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (internal : Finset (Copies G))
    (hInside : ∀ e ∈ internal, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨
      ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B)) :
    let X := boundaryWholeShore A B x
    let removed := univ.biUnion F ∪ internal
    (crossingCopies (ends G) (univ \ removed) X).card +
      (∑ p, count p * boundaryPatternCut p x.2.2 x.1 x.2.1) = G.cutSize X := by
  intro X removed
  obtain ⟨hA,hB,_⟩ := boundary_whole_shore_membership A B hAB x
  change ∀ v ∈ A, v ∈ X ↔ x.1 = true at hA
  change ∀ v ∈ B, v ∈ X ↔ x.2.1 = true at hB
  have hInternal : crossingCopies (ends G) internal X = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e he hc
    rcases hInside e he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact (show ¬ CopyCrosses X (ends G e) by simp [CopyCrosses,hA _ h₁,hA _ h₂]) hc
    · exact (show ¬ CopyCrosses X (ends G e) by simp [CopyCrosses,hB _ h₁,hB _ h₂]) hc
  have hCuts : (crossingCopies (ends G) (univ.biUnion F) X).card =
      ∑ p, count p * boundaryPatternCut p x.2.2 x.1 x.2.1 := by
    rw [boundary_removal_cut_count univ F (ends G) X (fun c _ c' _ h => hDis c c' h)]
    have h (c : BoundaryColor count) : (crossingCopies (ends G) (F c) X).card =
        boundaryPatternCut c.1 x.2.2 x.1 x.2.1 :=
      concrete_boundary_matching_whole_cut_count G A B hAB x c.1 (F c) (hSub c) (hCount c)
    simp only [h,Fintype.sum_sigma,sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hCutRemoved : crossingCopies (ends G) removed X = crossingCopies (ends G) (univ.biUnion F) X := by
    have hSplit : crossingCopies (ends G) removed X =
        crossingCopies (ends G) (univ.biUnion F) X ∪ crossingCopies (ends G) internal X := by
      exact filter_union (fun e => CopyCrosses X (ends G e)) (univ.biUnion F) internal
    rw [hSplit,hInternal,union_empty]
  have hDiff : crossingCopies (ends G) (univ \ removed) X =
      crossingCopies (ends G) univ X \ crossingCopies (ends G) removed X := by
    ext e
    simp only [crossingCopies,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨hAll,hNot⟩,hX⟩
      exact ⟨⟨hAll,hX⟩,fun h => hNot h.1⟩
    · rintro ⟨⟨hAll,hX⟩,hNot⟩
      exact ⟨⟨hAll,fun h => hNot ⟨h,hX⟩⟩,hX⟩
  have hSubCut : crossingCopies (ends G) removed X ⊆ crossingCopies (ends G) univ X :=
    filter_subset_filter _ (subset_univ _)
  rw [hDiff,← hCuts,← hCutRemoved,card_sdiff_add_card_eq_card hSubCut,original_cut_copy_card]

end OverfullWork.ChenShan
