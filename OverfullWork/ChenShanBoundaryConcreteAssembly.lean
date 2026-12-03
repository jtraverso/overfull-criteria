module

public import OverfullWork.ChenShanBoundarySeeds

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable local instance boundaryConcreteAssemblyCopyDecidableEq (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 350000 in
/-- Realize all selected boundary patterns by simultaneous matchings
of actual copies. Each resource contributes exactly one copy if the
color requests it and zero otherwise. -/
theorem exists_concrete_boundary_matchings {I : Type*} (G : MultiGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (M : I → SimpleGraph V) (hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
    (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ) (t a : ℕ)
    (ht : ((A ∪ B)ᶜ : Finset V).card ≤ t) (η : ℝ) (hη : 0 ≤ η)
    (hRealized : ∀ p, 0 < count p → ∃ i, boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ = p)
    (hBudget : ∀ j, patternDemand boundaryResourceUsed (fun p => count p) j ≤
      (1 - η) * (boundaryResourceCopies G A B j).card)
    (hMargin : ∀ z b p, 0 < count p → boundaryResourceUsed (.inr (z,b)) p = true →
      ((t : ℝ) + 2) * a ≤ η * (boundaryResourceCopies G A B (.inr (z,b))).card)
    (hOutside : ∀ b : Bool, ∀ v ∈ (if b then B else A),
      crossingIncidence G (if b then B else A) v ≤ a) :
    ∃ F : BoundaryColor count → Finset (Copies G),
      (∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j) ∧
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) ∧
      (∀ c c', c ≠ c' → Disjoint (F c) (F c')) ∧
      (∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
        if boundaryResourceUsed j c.1 = true then 1 else 0) := by
  let Z := (A ∪ B)ᶜ
  let colors (j : ↥Z × Bool) := boundaryResourceColors count (.inr j)
  let copies (j : ↥Z × Bool) := boundaryResourceCopies G A B (.inr j)
  let bundles : Finset (↥Z × Bool) := univ.filter (fun j => (colors j).Nonempty)
  let anchor (j : ↥Z × Bool) : V := j.1.val
  obtain ⟨base,hBase,hMatch,hDis,hCount⟩ := exists_concrete_boundary_seeds G A B hAB M hPerfect
    count η hη hRealized (fun j => hBudget (.inl j))
  have hReq {c : BoundaryColor count} {j : ↥Z × Bool} (hc : c ∈ colors j) :
      (¬ ∃ p ∈ c.1.internalPairs, j.1 ∈ p.val) ∧ c.1.assignedSecond j.1 = j.2 :=
    (boundary_resource_uses_bundle _ _ _).mp (mem_filter.mp hc).2
  have hUni {c : BoundaryColor count} {j j' : ↥Z × Bool} (hc : c ∈ colors j)
      (hc' : c ∈ colors j') (hj : anchor j = anchor j') : j = j' := by
    have h : j.1 = j'.1 := Subtype.ext hj
    exact Prod.ext h ((hReq hc).2.symm.trans (h ▸ (hReq hc').2))
  have hBaseDis (c : BoundaryColor count) (j : ↥Z × Bool) : Disjoint (base c) (copies j) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨p,hep⟩ := hBase c e he
    exact Finset.disjoint_left.mp (boundary_resource_copies_disjoint G A B hAB
      (show Sum.inl p ≠ Sum.inr j from Sum.inl_ne_inr)) hep he'
  have hOccupied (c : BoundaryColor count) :
      ((A ∪ B).filter (fun v => ∃ e ∈ base c, Incident (ends G) e v)).card +
        (bundles.filter (fun j => c ∈ colors j)).card ≤ t + 2 := by
    have hCore := boundary_seed_core_load (base c) (boundaryResourceCopies G A B (.inl none))
      (ends G) (A ∪ B) (by rw [hCount c none]; split <;> decide) (by
        intro e he hn
        obtain ⟨j,hej⟩ := hBase c e he
        cases j with
        | none => exact (hn hej).elim
        | some p =>
          have h (v : V) (hi : Incident (ends G) e v) : v ∉ A ∪ B := by
            obtain ⟨z,_,rfl⟩ := boundary_pair_copy_membership G A B p e hej hi
            exact mem_compl.mp z.property
          exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩)
    have hN : (bundles.filter (fun j => c ∈ colors j)).card ≤ Z.card := by
      calc
        _ ≤ (univ : Finset ↥Z).card := card_le_card_of_injOn Prod.fst
          (fun _ _ => mem_univ _) (fun _ h _ h' hh =>
            hUni (mem_filter.mp h).2 (mem_filter.mp h').2 (congrArg Subtype.val hh))
        _ = Z.card := Fintype.card_coe _
    exact (add_le_add hCore (hN.trans ht)).trans_eq (Nat.add_comm _ _)
  have hShape (j : ↥Z × Bool) (e : Copies G) (he : e ∈ copies j) :
      ends G e = (anchor j,boundaryCoreEndpoint G A B e) ∨
        ends G e = (boundaryCoreEndpoint G A B e,anchor j) :=
    (boundary_bundle_copy_shape G A B j.1 j.2 e he).2
  have hCore (j : ↥Z × Bool) (e : Copies G) (he : e ∈ copies j) :
      boundaryCoreEndpoint G A B e ∈ A ∪ B := by
    have h := (boundary_bundle_copy_shape G A B j.1 j.2 e he).1
    cases hb : j.2
    · exact mem_union_left _ (by simpa only [hb,Bool.false_eq_true,ite_false] using h)
    · exact mem_union_right _ (by simpa only [hb,ite_true] using h)
  have hAnchor (j : ↥Z × Bool) (c : BoundaryColor count) (hc : c ∈ colors j)
      (e : Copies G) (he : e ∈ base c) : ¬ Incident (ends G) e (anchor j) := by
    intro hi
    obtain ⟨p,hep⟩ := hBase c e he
    cases p with
    | none => exact (mem_compl.mp j.1.property) (boundary_join_copy_in_core G A B e hep hi)
    | some p =>
      obtain ⟨z,hz,hzj⟩ := boundary_pair_copy_membership G A B p e hep hi
      have hp : p ∈ c.1.internalPairs := by
        by_contra hn
        have hCard := hCount c (some p)
        have hNo : c ∉ boundaryResourceColors count (.inl (some p)) := by
          simpa only [boundaryResourceColors,mem_filter,mem_univ,true_and,boundary_resource_uses_pair] using hn
        rw [ite_eq_right hNo] at hCard
        exact (not_lt_of_ge hCard.le) (card_pos.mpr ⟨e,mem_inter.mpr ⟨he,hep⟩⟩)
      exact (hReq hc).1 ⟨p,hp,(Subtype.ext hzj : z = j.1) ▸ hz⟩
  have hPoolDis {j j' : ↥Z × Bool} (h : j ≠ j') : Disjoint (copies j) (copies j') :=
    boundary_resource_copies_disjoint G A B hAB (fun he => h (Sum.inr_injective he))
  have hColorBudget (j : ↥Z × Bool) : ((colors j).card : ℝ) ≤ (1 - η) * (copies j).card :=
    (boundary_resource_colors_card count (.inr j)).trans_le (hBudget (.inr j))
  have hActiveMargin (j : ↥Z × Bool) (hj : j ∈ bundles) :
      (((t + 2) * a : ℕ) : ℝ) ≤ η * (copies j).card := by
    obtain ⟨c,hc⟩ := (mem_filter.mp hj).2
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
      hMargin j.1 j.2 c.1 (Nat.zero_lt_of_lt c.2.isLt) (mem_filter.mp hc).2
  have hOccupied' (c : BoundaryColor count) :
      ((A ∪ B).filter (fun v => ∃ e ∈ base c, Incident (ends G) e v)).card +
        (@Finset.filter _ (fun j => c ∈ colors j)
          (fun j => @Finset.decidableMem _ (Classical.decEq _) c (colors j)) bundles).card ≤ t + 2 := by
    have hEq : @Finset.filter _ (fun j => c ∈ colors j)
        (fun j => @Finset.decidableMem _ (Classical.decEq _) c (colors j)) bundles =
        bundles.filter (fun j => c ∈ colors j) := by
      ext j
      simp only [mem_filter]
    rw [hEq]
    exact hOccupied c
  obtain ⟨F,hSub,hFMatch,hFDis,hF⟩ := exists_boundary_matching_assembly bundles colors copies
    (ends G) anchor (boundaryCoreEndpoint G A B) (A ∪ B) base (t+2) a η
    (fun j _ e he => hShape j e he) (fun j _ e he => hCore j e he)
    (fun j _ => mem_compl.mp j.1.property) (fun _ _ _ _ _ hc hc' he => hUni hc hc' he)
    (fun j _ c hc e he => hAnchor j c hc e he)
    hMatch hDis (fun c j _ => hBaseDis c j) (fun _ _ _ _ h => hPoolDis h)
    hOccupied' (fun j _ v => boundary_bundle_endpoint_count G A B a j.1 j.2 v (hOutside j.2))
    (fun j _ => hColorBudget j) hActiveMargin
  refine ⟨F,?_,hFMatch,hFDis,?_⟩
  · intro c e he
    rcases mem_union.mp ((hSub c).2 he) with hb | hb
    · obtain ⟨j,hj⟩ := hBase c e hb
      exact ⟨.inl j,hj⟩
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      exact ⟨.inr j,hj⟩
  · intro c j
    cases j with
    | inl j =>
      have heq : F c ∩ boundaryResourceCopies G A B (.inl j) =
          base c ∩ boundaryResourceCopies G A B (.inl j) := by
        apply subset_antisymm _ (inter_subset_inter_right (hSub c).1)
        intro e he
        obtain ⟨hf,hp⟩ := mem_inter.mp he
        rcases mem_union.mp ((hSub c).2 hf) with hb | hb
        · exact mem_inter.mpr ⟨hb,hp⟩
        · obtain ⟨w,_,hw⟩ := mem_biUnion.mp hb
          exact (Finset.disjoint_left.mp
            (boundary_resource_copies_disjoint G A B hAB Sum.inl_ne_inr) hp hw).elim
      rw [heq,hCount c j]
      simp [boundaryResourceColors]
    | inr j =>
      by_cases hj : j ∈ bundles
      · simpa only [colors,copies,boundaryResourceColors,mem_filter,mem_univ,true_and] using hF c j hj
      · have hn : ¬ boundaryResourceUsed (.inr j) c.1 = true :=
          fun h => hj (mem_filter.mpr ⟨mem_univ _,c,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
        rw [ite_eq_right hn]
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hf,hp⟩ := mem_inter.mp he
        rcases mem_union.mp ((hSub c).2 hf) with hb | hb
        · exact Finset.disjoint_left.mp (hBaseDis c j) hb hp
        · obtain ⟨w,hw,heW⟩ := mem_biUnion.mp hb
          have hne : w ≠ j := fun h => hj (h ▸ hw)
          exact Finset.disjoint_left.mp
            (boundary_resource_copies_disjoint G A B hAB (fun h => hne (Sum.inr_injective h))) heW hp

end OverfullWork.ChenShan
