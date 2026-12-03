module

public import OverfullWork.ChenShanBoundaryPieceBudgets
public import OverfullWork.KLOSExpansionStability
public import OverfullWork.ChenShanOrdinaryCoreReduction
public import OverfullWork.ChenShanBalancedCoreDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

variable {V : Type*} [Fintype V]

/-- If every residual cut copy on a shore reaches the old core,
the contraction vertex is adjacent only to old ordinary vertices.
Every such bundle is bounded by the original cut incidence there. -/
theorem boundary_contracted_hub_bundle_bound (G : MultiGraph V) (F : Finset (Copies G))
    (S T : Finset V) (hST : S ⊆ T)
    (hCut : ∀ e ∈ crossingCopies (ends G) F T,
      ((ends G e).1 ∈ T → (ends G e).1 ∈ S) ∧
      ((ends G e).2 ∈ T → (ends G e).2 ∈ S))
    (a : ℕ) (hBudget : ∀ v ∈ S, crossingIncidence G S v ≤ a) (v : ↥T) :
    (boundaryContractedPiece G F T).mult s(some v,none) ≤
      if v.val ∈ S then a else 0 := by
  rw [boundary_contracted_mult_hub]
  let L := crossingCopies (ends G) F T
  have hIncidence (e : Copies G) (he : e ∈ quotientIncidences (ends G) L v.val) :
      v.val ∈ S ∧ e ∈ quotientIncidences (ends G) (crossingCopies (ends G) univ S) v.val := by
    obtain ⟨heL,hi⟩ := mem_filter.mp he
    have ⟨hFirst,hSecond⟩ := hCut e heL
    have hvS : v.val ∈ S := hi.elim
      (fun h => h ▸ hFirst (h.symm ▸ v.property))
      (fun h => h ▸ hSecond (h.symm ▸ v.property))
    have hc : CopyCrosses S (ends G e) := (mem_filter.mp heL).2.elim
      (fun ⟨h₁,h₂⟩ => Or.inl ⟨hFirst h₁,fun hv => h₂ (hST hv)⟩)
      (fun ⟨h₁,h₂⟩ => Or.inr ⟨hSecond h₁,fun hv => h₂ (hST hv)⟩)
    exact ⟨hvS,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,hi⟩⟩
  by_cases hv : v.val ∈ S
  · rw [ite_eq_left hv]
    exact (card_le_card (fun e he => (hIncidence e he).2)).trans
      ((original_cut_incidence_copy_card G S v.val).trans_le (hBudget v.val hv))
  · rw [ite_eq_right hv]
    have hEmpty : quotientIncidences (ends G) L v.val = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun e he => hv (hIncidence e he).1)
    change (quotientIncidences (ends G) L v.val).card ≤ 0
    simp [hEmpty]

/-- Apply the hub bundle bound to the residual of the second
deletion, whose cut copies join the two old ordinary cores. -/
theorem distinguished_boundary_contracted_hub_bundle_bound (G : MultiGraph V)
    (F L : Finset (Copies G)) (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (hLeft : F ∩ (distinguishedBoundaryQuotient A B p).real G = L)
    (hBetween : ∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B))
    (d : Bool) (a : ℕ) :
    let P := distinguishedBoundaryQuotient A B p
    let S := if d then B else A
    let T := P.shore {if d then P.join.2 else P.join.1}
    S.Nonempty → (∀ v ∈ S, crossingIncidence G S v ≤ a) →
    ∀ v : ↥T, (boundaryContractedPiece G F T).mult s(some v,none) ≤
      if v.val ∈ S then a else 0 := by
  intro P S T hS hBudget v
  obtain ⟨hST,hExcept⟩ := distinguished_boundary_core_shore A B hAB p d hS
  have hCut := (distinguished_boundary_residual_cuts G F L A B hAB p hLeft hBetween).1 d
  apply boundary_contracted_hub_bundle_bound G F S T hST ?_ a hBudget v
  intro e he
  change crossingCopies (ends G) F T = L at hCut
  rw [hCut] at he
  have hOld (x : V) (hx : x ∈ A ∪ B) (hxT : x ∈ T) : x ∈ S := by
    by_contra hn
    exact (mem_compl.mp (hExcept (mem_sdiff.mpr ⟨hxT,hn⟩))) hx
  rcases hBetween e he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨hOld _ (mem_union_left _ ha),hOld _ (mem_union_right _ hb)⟩
  · exact ⟨hOld _ (mem_union_right _ hb),hOld _ (mem_union_left _ ha)⟩

private theorem boundary_map_univ_subtype (S : Finset V) :
    (univ : Finset ↥S).map (Function.Embedding.subtype _) = S := by
  ext v
  simp only [mem_map,mem_univ,true_and]
  exact ⟨fun ⟨w,hw⟩ => hw ▸ w.property,fun hv => ⟨⟨v,hv⟩,rfl⟩⟩

private theorem boundary_support_induced_degree_eq (R : SimpleGraph V) [DecidableRel R.Adj]
    (S : Finset V) (v : ↥S) :
    (R.induce (S : Set V)).degree v = PrunedCore.neighboursIn R S v.val := by
  let emb : ↥S ↪ V := Function.Embedding.subtype _
  have h := neighboursIn_map_induced (R.induce (S : Set V)) R emb
    (fun _ _ => Iff.rfl) univ v
  rw [show univ.map emb = S from boundary_map_univ_subtype S] at h
  change PrunedCore.neighboursIn R S v.val =
    PrunedCore.neighboursIn (R.induce (S : Set V)) univ v at h
  rw [h]
  rw [RobustExpansion.neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

/-- Removing a vertex costs at most one in the minimum degree of
the simple support, even when the original multigraph has parallel copies. -/
theorem boundary_trimmed_support_min_degree (R : SimpleGraph V) [DecidableRel R.Adj]
    (S S' : Finset V) (k a : ℕ)
    (hTrim : S' = S ∨ ∃ x ∈ S, S' = S.erase x)
    (hMin : ∀ v : ↥S, k - a ≤ (R.induce (S : Set V)).degree v) (v : ↥S') :
    k - (a + 1) ≤ (R.induce (S' : Set V)).degree v := by
  rcases hTrim with rfl | ⟨x,_,rfl⟩
  · have h := hMin v
    omega
  · have hvS : v.val ∈ S := erase_subset _ _ v.property
    have hOld := hMin ⟨v.val,hvS⟩
    rw [boundary_support_induced_degree_eq] at hOld ⊢
    change k - a ≤ PrunedCore.neighboursIn R S v.val at hOld
    have hLoss := neighboursIn_after_vertex_deletion R S {x} v.val
    rw [sdiff_singleton_eq_erase,card_singleton] at hLoss
    omega

/-- Trimming to even order preserves the robust reserve at half the
expansion margin and twice the window parameter. The old reserve
is a spanning subgraph of the residual support on the old core. -/
theorem boundary_even_trim_retains_expansion (R : SimpleGraph V) [DecidableRel R.Adj]
    (S : Finset V) (ν τ : ℝ) (hν : 0 ≤ ν) (hνOne : ν ≤ 1)
    (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hExp : ExpandsInside R ν τ S)
    (hWindow : 4 ≤ τ * (S.card : ℝ)) (hSurplus : 8 ≤ ν * (S.card : ℝ)) :
    ∃ S' : Finset V, Even S'.card ∧ S' ⊆ S ∧ S.card ≤ S'.card + 1 ∧
      (S' = S ∨ ∃ x ∈ S, S' = S.erase x) ∧
      ExpandsInside (R.induce (S' : Set V)) (ν / 2) (2 * τ) univ := by
  obtain ⟨S',hEven,hSub,hSize,hTrim⟩ := boundary_exists_even_trim S
  have hDiff : (S \ S').card ≤ 1 := by
    have hCard := card_sdiff_add_card_eq_card hSub
    omega
  have hEdit : ((S \ S').card : ℝ) + ((S' \ S).card : ℝ) ≤ 1 := by
    rw [sdiff_eq_empty_iff_subset.mpr hSub,card_empty,Nat.cast_zero,add_zero]
    exact_mod_cast hDiff
  have hExp' := expandsInside_of_small_edit R S S' ν τ 1 hν hνOne hτ hτHalf hExp hEdit
    (by simpa using hWindow) (by simpa using hSurplus)
  let emb : ↥S' ↪ V := Function.Embedding.subtype _
  have hMap : (univ : Finset ↥S').map emb = S' := boundary_map_univ_subtype S'
  refine ⟨S',hEven,hSub,hSize,hTrim,?_⟩
  apply expandsInside_of_induced_map (R.induce (S' : Set V)) R emb (fun _ _ => Iff.rfl)
  rwa [hMap]

/-- Pass expansion of the retained reserve to the full simple
residual support, then make the ordinary core even. -/
theorem boundary_even_trim_of_retained_reserve (M : MultiGraph V) (S : Finset V)
    (R : SimpleGraph ↥S) [DecidableRel R.Adj]
    (hR : R ≤ M.supportGraph.induce (S : Set V))
    (ν τ : ℝ) (hν : 0 ≤ ν) (hνOne : ν ≤ 1)
    (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hExp : ExpandsInside R ν τ univ)
    (hWindow : 4 ≤ τ * (S.card : ℝ)) (hSurplus : 8 ≤ ν * (S.card : ℝ)) :
    ∃ S' : Finset V, Even S'.card ∧ S' ⊆ S ∧ S.card ≤ S'.card + 1 ∧
      (S' = S ∨ ∃ x ∈ S, S' = S.erase x) ∧
      ExpandsInside (M.supportGraph.induce (S' : Set V)) (ν / 2) (2 * τ) univ := by
  let H := M.supportGraph.induce (S : Set V)
  have hH : ExpandsInside H ν τ univ := by
    intro X hX hLo hHi
    have hMono : robustNeighbourhoodIn R ν univ X ⊆ robustNeighbourhoodIn H ν univ X := by
      intro v hv
      obtain ⟨hvU,hvR⟩ := mem_filter.mp hv
      have hCount : PrunedCore.neighboursIn R X v ≤ PrunedCore.neighboursIn H X v := by
        rw [RobustExpansion.neighboursIn_eq_filter_card,RobustExpansion.neighboursIn_eq_filter_card]
        apply card_le_card
        intro w hw
        obtain ⟨hwX,hwR⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hwX,hR hwR⟩
      exact mem_filter.mpr ⟨hvU,hvR.trans (by exact_mod_cast hCount)⟩
    exact (hExp X hX hLo hHi).trans (by exact_mod_cast card_le_card hMono)
  let emb : ↥S ↪ V := Function.Embedding.subtype _
  have hMap : (univ : Finset ↥S).map emb = S := boundary_map_univ_subtype S
  have hWhole : ExpandsInside M.supportGraph ν τ S := by
    rw [← hMap]
    exact expandsInside_induced_image H M.supportGraph emb (fun _ _ => Iff.rfl) hH
  exact boundary_even_trim_retains_expansion M.supportGraph S ν τ hν hνOne hτ hτHalf hWhole
    hWindow hSurplus

end OverfullWork.ChenShan
