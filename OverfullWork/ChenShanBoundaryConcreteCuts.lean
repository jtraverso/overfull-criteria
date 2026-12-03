module

public import OverfullWork.ChenShanBoundaryConcreteAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

/-- Whether a whole shore cuts a given boundary resource. -/
def boundaryResourceCrosses {Z : Type*} (T : Finset Z) (a b : Bool) :
    BoundaryResource Z → Prop
  | .inl none => a ≠ b
  | .inl (some p) => boundaryCrosses T p.val
  | .inr (z,d) => (z ∈ T ↔ (if d then b else a) = false)

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem copyCrosses_iff_boundaryCrosses (G : MultiGraph V) (X : Finset V) (e : Copies G) :
    CopyCrosses X (ends G e) ↔ boundaryCrosses X e.1 := by
  rw [← endpoints_eq e.1,boundaryCrosses_mk]
  unfold CopyCrosses
  tauto

/-- Every copy in a given resource has the same crossing behavior on
a shore containing or excluding each entire core. -/
theorem boundary_resource_copies_cross (G : MultiGraph V)
    (A B X : Finset V) (a b : Bool)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V))
    (e : Copies G) (he : e ∈ boundaryResourceCopies G A B j) :
    CopyCrosses X (ends G e) ↔
      boundaryResourceCrosses (univ.filter (fun z => z.val ∈ X)) a b j := by
  rw [copyCrosses_iff_boundaryCrosses]
  rcases j with ((_|p)|⟨z,d⟩)
  · obtain ⟨⟨x,y⟩,hxy,heq⟩ := mem_image.mp (mem_filter.mp he).2
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rw [← heq,boundaryCrosses_mk,hA x hx,hB y hy]
    cases a <;> cases b <;> simp [boundaryResourceCrosses]
  · have heq : e.1 = Sym2.map Subtype.val p.val := mem_singleton.mp (mem_filter.mp he).2
    rw [heq]
    rcases p with ⟨p,hp⟩
    induction p using Sym2.inductionOn with
    | hf x y =>
      simp only [Sym2.map_mk,boundaryResourceCrosses,boundaryCrosses_mk,mem_filter,mem_univ,true_and]
  · obtain ⟨w,hw,heq⟩ := mem_image.mp (mem_filter.mp he).2
    rw [← heq,boundaryCrosses_mk]
    have hwX : w ∈ X ↔ (if d then b else a) = true := by
      cases d
      · exact hA w hw
      · exact hB w hw
    simp only [boundaryResourceCrosses,mem_filter,mem_univ,true_and,hwX,Bool.not_eq_true]

private theorem boundary_resource_cross_count {Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : BoundaryPattern Z) (T : Finset Z) (a b : Bool) :
    (univ.filter (fun j => boundaryResourceUsed j P = true ∧ boundaryResourceCrosses T a b j)).card =
      boundaryPatternCut P T a b := by
  let bundleCross (z : Z) (d : Bool) :=
    (¬ ∃ p ∈ P.internalPairs, z ∈ p.val) ∧ (z ∈ T ↔ (if d then b else a) = false)
  have hBundle (z : Z) (d : Bool) :
      (boundaryResourceUsed (.inr (z,d)) P = true ∧ boundaryResourceCrosses T a b (.inr (z,d))) ↔
        d = P.assignedSecond z ∧ bundleCross z d := by
    rw [boundary_resource_uses_bundle]
    unfold bundleCross boundaryResourceCrosses
    aesop
  have hPairs :
      (∑ p : {p : Sym2 Z // ¬ p.IsDiag}, if p ∈ P.internalPairs ∧ boundaryCrosses T p.val
        then 1 else 0) = (P.internalPairs.filter (fun p => boundaryCrosses T p.val)).card := by
    rw [card_filter]
    calc
      _ = ∑ p ∈ P.internalPairs, if p ∈ P.internalPairs ∧ boundaryCrosses T p.val then 1 else 0 :=
        (sum_subset (subset_univ _) (fun p _ hp => by simp [hp])).symm
      _ = _ := sum_congr rfl (fun p hp => by simp only [hp,true_and])
  have hBundles :
      (∑ j : Z × Bool, if boundaryResourceUsed (.inr j) P = true ∧
        boundaryResourceCrosses T a b (.inr j) then 1 else 0) =
        (univ.filter (fun z => bundleCross z (P.assignedSecond z))).card := by
    rw [Fintype.sum_prod_type,card_filter]
    apply sum_congr rfl
    intro z _
    simp only [hBundle,ite_and]
    simp
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_option,hBundles]
  simp only [boundaryResourceUsed,boundaryResourceCrosses,decide_eq_true_eq]
  rw [hPairs]
  unfold boundaryPatternCut
  by_cases hj : P.joiningOdd = true <;> by_cases hab : a ≠ b <;>
    simp [bundleCross,hj,hab,add_assoc,add_comm]

noncomputable local instance boundaryConcreteCutsCopyDecidableEq (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 450000 in
/-- The number of crossing copies equals the prescribed pattern
statistic at every whole shore. -/
theorem concrete_boundary_matching_cut_count (G : MultiGraph V)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (F : Finset (Copies G))
    (hSub : ∀ e ∈ F, ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ j, (F ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j P = true then 1 else 0) :
    (crossingCopies (ends G) F X).card =
      boundaryPatternCut P (univ.filter (fun z => z.val ∈ X)) a b := by
  let copies := boundaryResourceCopies G A B
  let uses (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) := boundaryResourceUsed j P = true
  let cross := boundaryResourceCrosses (univ.filter (fun z : ↥((A ∪ B)ᶜ : Finset V) => z.val ∈ X)) a b
  have hCover : F ⊆ ∅ ∪ univ.biUnion copies := by
    intro e he
    obtain ⟨j,hj⟩ := hSub e he
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  have hSlots (j) : (F ∩ copies j).card =
      @ite ℕ (uses j) (Classical.propDecidable _) 1 0 := by
    have h := hCount j
    by_cases hj : uses j
    · rw [ite_eq_left hj]
      rw [ite_eq_left (show boundaryResourceUsed j P = true from hj)] at h
      exact h
    · rw [ite_eq_right hj]
      rw [ite_eq_right (show ¬ boundaryResourceUsed j P = true from hj)] at h
      exact h
  have h := boundary_matching_cut_count univ copies ∅ F
    (fun e => CopyCrosses X (ends G e)) cross uses (empty_subset _) hCover
    (fun j _ => disjoint_empty_left (copies j))
    (fun _ _ _ _ hne => boundary_resource_copies_disjoint G A B hAB hne)
    (fun j _ e he => boundary_resource_copies_cross G A B X a b hA hB j e he)
    (fun j _ => hSlots j)
  rw [filter_empty,card_empty,zero_add] at h
  let decCross j := @instDecidableAnd (uses j) (cross j)
    (Classical.propDecidable _) (Classical.propDecidable _)
  have hEq : @Finset.filter _ (fun j => uses j ∧ cross j) decCross univ =
      univ.filter (fun j => boundaryResourceUsed j P = true ∧ cross j) := by
    ext j
    simp only [mem_filter,uses]
  have hCopies : crossingCopies (ends G) F X =
      @Finset.filter _ (fun e => CopyCrosses X (ends G e)) (Classical.decPred _) F := by
    ext e
    simp only [crossingCopies,mem_filter]
  let first := @Finset.filter _ (fun e => CopyCrosses X (ends G e)) (Classical.decPred _) F
  let second := @Finset.filter _ (fun j => uses j ∧ cross j) decCross univ
  let third := univ.filter (fun j => boundaryResourceUsed j P = true ∧ cross j)
  have h₁ : (crossingCopies (ends G) F X).card = first.card :=
    congrArg (fun D : Finset (Copies G) => D.card) hCopies
  have h₂ : first.card = second.card := h
  have h₃ : second.card = third.card :=
    congrArg (fun D : Finset (BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) => D.card) hEq
  have h₄ : third.card = boundaryPatternCut P (univ.filter (fun z => z.val ∈ X)) a b := by
    have hs := boundary_resource_cross_count P (univ.filter (fun z => z.val ∈ X)) a b
    refine Eq.trans ?_ hs
    apply congrArg (fun D : Finset (BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) => D.card)
    ext j
    simp only [third,cross,mem_filter,mem_univ,true_and]
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Specialize the cut count to the encoded shores used in selection. -/
theorem concrete_boundary_matching_whole_cut_count (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V))
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (F : Finset (Copies G))
    (hSub : ∀ e ∈ F, ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ j, (F ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j P = true then 1 else 0) :
    (crossingCopies (ends G) F (boundaryWholeShore A B x)).card =
      boundaryPatternCut P x.2.2 x.1 x.2.1 := by
  obtain ⟨hA,hB,hT⟩ := boundary_whole_shore_membership A B hAB x
  rw [← hT]
  exact concrete_boundary_matching_cut_count G A B _ x.1 x.2.1 hAB hA hB P F hSub hCount

private theorem boundary_pattern_empty_exception_cut_le {Z : Type*} [Fintype Z]
    (P : BoundaryPattern Z) (a b : Bool) :
    boundaryPatternCut P ∅ a b ≤ Fintype.card Z + 1 := by
  have hPairs : P.internalPairs.filter (fun p => boundaryCrosses ∅ p.val) = ∅ := by
    simp [boundaryCrosses]
  have hJoin : (if a ≠ b ∧ P.joiningOdd = true then 1 else 0) ≤ 1 := by
    split <;> decide
  unfold boundaryPatternCut
  rw [hPairs,card_empty,zero_add]
  exact add_le_add (card_le_univ _) hJoin

/-- A core loses at most one covered vertex per exceptional vertex
plus the possible joining endpoint. Its uncovered set has even size. -/
theorem concrete_boundary_matching_core_covered (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (d : Bool)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w) (F : Finset (Copies G))
    (hSub : ∀ e ∈ F, ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ j, (F ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) = true then 1 else 0)
    (hMatch : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1) :
    let S := if d then B else A
    let covered := S.filter (fun v => ∃ e ∈ F, Incident (ends G) e v)
    covered.card ≤ ((A ∪ B)ᶜ : Finset V).card + 1 ∧
      covered.card % 2 = S.card % 2 := by
  intro S covered
  have hA (v : V) (hv : v ∈ A) : v ∈ S ↔ (!d) = true := by
    have hn : v ∉ B := fun h => Finset.disjoint_left.mp hAB hv h
    cases d <;> simp [S,hv,hn]
  have hB (v : V) (hv : v ∈ B) : v ∈ S ↔ d = true := by
    have hn : v ∉ A := fun h => Finset.disjoint_left.mp hAB h hv
    cases d <;> simp [S,hv,hn]
  have hT : (univ.filter (fun z : ↥((A ∪ B)ᶜ : Finset V) => z.val ∈ S)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro z _ hz
    exact (mem_compl.mp z.property) (by
      cases d
      · exact mem_union_left _ hz
      · exact mem_union_right _ hz)
  have hNoInt (e : Copies G) (he : e ∈ F) :
      ¬ ((ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) := by
    obtain ⟨j,hj⟩ := hSub e he
    have h := boundary_resource_copy_avoids_core_interiors G A B hAB j e hj
    cases d
    · exact h.1
    · exact h.2
  have hc := boundary_matching_core_card_eq_crossing F (ends G) S hMatch hNoInt
  change covered.card = _ at hc
  have hCut := concrete_boundary_matching_cut_count G A B S (!d) d hAB hA hB _ F hSub hCount
  rw [hc,hCut]
  constructor
  · rw [hT]
    simpa only [Fintype.card_coe] using
      boundary_pattern_empty_exception_cut_le (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) (!d) d
  · exact boundaryPatternCut_parity_of_perfect_matching M A B S (!d) d hAB hA hB hPerfect

end OverfullWork.ChenShan
