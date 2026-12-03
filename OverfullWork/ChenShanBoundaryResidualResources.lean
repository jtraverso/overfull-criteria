module

public import OverfullWork.ChenShanBoundaryResidualGraph

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable local instance boundaryResidualResourceCopyDecidableEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

/-- Internal completions do not consume boundary resources. The
residual pool is depleted by exactly the number of requested colors. -/
theorem boundary_residual_resource_count (G : MultiGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ)
    (F H : BoundaryColor count → Finset (Copies G))
    (hContain : ∀ c, F c ⊆ H c)
    (hInside : ∀ c e, e ∈ H c → e ∉ F c →
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨ ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B))
    (hFDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (hCount : ∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j c.1 = true then 1 else 0)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) :
    let R := boundaryGraphOfCopies G (univ \ univ.biUnion H)
    (boundaryResourceCopies R A B j).card + (boundaryResourceColors count j).card =
      (boundaryResourceCopies G A B j).card := by
  intro R
  let pool := boundaryResourceCopies G A B j
  let rem : Finset (Copies G) := univ \ univ.biUnion H
  let used := pool ∩ univ.biUnion H
  have hRemain : (boundaryResourceCopies R A B j).card = (pool \ used).card := by
    rw [boundary_resource_copy_count]
    change (∑ e ∈ boundaryResourceEdges A B j, (rem.filter (fun c => c.1 = e)).card) = _
    rw [sum_card_fiberwise_eq_card_filter]
    apply congrArg (fun C : Finset (Copies G) => C.card)
    ext e
    simp only [rem,pool,used,boundaryResourceCopies,mem_filter,mem_sdiff,mem_inter,mem_univ,true_and]
    constructor
    · rintro ⟨hNo,hPool⟩
      exact ⟨hPool,fun h => hNo h.2⟩
    · rintro ⟨hPool,hNo⟩
      exact ⟨fun h => hNo ⟨hPool,h⟩,hPool⟩
  have hUsed : used = univ.biUnion (fun c => F c ∩ pool) := by
    ext e
    change e ∈ pool ∩ univ.biUnion H ↔ _
    constructor
    · intro he
      obtain ⟨heP,heH⟩ := mem_inter.mp he
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp heH
      have hf : e ∈ F c := by
        by_contra h
        have hf := boundary_resource_copy_avoids_core_interiors G A B hAB j e heP
        exact (hInside c e hc h).elim hf.1 hf.2
      exact mem_biUnion.mpr ⟨c,mem_univ _,mem_inter.mpr ⟨hf,heP⟩⟩
    · intro he
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
      obtain ⟨hf,hp⟩ := mem_inter.mp hc
      exact mem_inter.mpr ⟨hp,mem_biUnion.mpr ⟨c,mem_univ _,hContain c hf⟩⟩
  have hPoolsDis : (↑(univ : Finset (BoundaryColor count)) : Set (BoundaryColor count)).PairwiseDisjoint
      (fun c => F c ∩ pool) := by
    intro c _ c' _ h
    exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left (hFDis c c' h))
  have hUsedCard : used.card = (boundaryResourceColors count j).card := by
    rw [hUsed,card_biUnion hPoolsDis,boundaryResourceColors,card_filter]
    apply sum_congr rfl
    intro c _
    exact hCount c j
  rw [hRemain,← hUsedCard]
  exact card_sdiff_add_card_eq_card inter_subset_left

theorem boundary_residual_reserved_copies (G : MultiGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ)
    (F H : BoundaryColor count → Finset (Copies G))
    (hContain : ∀ c, F c ⊆ H c)
    (hInside : ∀ c e, e ∈ H c → e ∉ F c →
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨ ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B))
    (hFDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (hCount : ∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j c.1 = true then 1 else 0)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) (r₀ : ℕ)
    (hBudget : (r₀ : ℝ) + patternDemand boundaryResourceUsed (fun p => count p) j ≤
      (boundaryResourceCopies G A B j).card) :
    r₀ ≤ (boundaryResourceCopies (boundaryGraphOfCopies G (univ \ univ.biUnion H)) A B j).card := by
  have hCard := boundary_residual_resource_count G A B hAB count F H hContain hInside hFDis hCount j
  dsimp only at hCard
  rw [← boundary_resource_colors_card] at hBudget
  have hNat : r₀ + (boundaryResourceColors count j).card ≤ (boundaryResourceCopies G A B j).card := by
    exact_mod_cast hBudget
  omega

end OverfullWork.ChenShan
