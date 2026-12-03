module

public import OverfullWork.ChenShanBoundarySelectedColors
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Merge the selected surplus circuits with their path partners.
The selected classes and the unused original classes partition the
crossing copies, with every exceptional vertex absent from the unused classes. -/
theorem boundary_odd_assemble_selected_colors {Q C : Type*} [Fintype C] [DecidableEq C]
    (P : QuotientParts V Q) (G : MultiGraph V) (F : C → Finset (Copies G))
    (t : C → ℕ) (Z : Finset V) (f : C → C) (extra : Finset C)
    (hSub : ∀ c, F c ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! c, e ∈ F c)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hSize : ∀ c, (F c).card ≤ 4 ∧ t c ≤ 1)
    (hParity : ∀ c q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F c) q).card % 2 = if q = P.join.1 ∨ q = P.join.2 then t c else 0)
    (hSelection :
      let paths := (univ : Finset C).filter (fun c => t c = 1)
      let affected := (univ : Finset C).filter (fun c => ∃ v ∈ Z, v ∈ boundaryColorVertices G (F c))
      Set.InjOn f (affected \ paths) ∧
      (∀ c ∈ affected \ paths, f c ∈ paths \ affected ∧
        Disjoint (boundaryColorVertices G (F c)) (boundaryColorVertices G (F (f c)))) ∧
      extra ⊆ paths \ (affected ∪ (affected \ paths).image f)) :
    let paths := (univ : Finset C).filter (fun c => t c = 1)
    let affected := (univ : Finset C).filter (fun c => ∃ v ∈ Z, v ∈ boundaryColorVertices G (F c))
    let selected := affected ∪ extra
    let partners := (affected \ paths).image f
    let unused := univ \ (selected ∪ partners)
    let H (c : C) := if c ∈ affected \ paths then F c ∪ F (f c) else F c
    (∀ c, H c ⊆ P.real G) ∧
    (∀ c v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
    (∀ c, (boundaryColorVertices G (H c)).card ≤ 16) ∧
    (∀ c ∈ selected, ∀ q,
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (H c) q).card % 2 =
        if q = P.join.1 ∨ q = P.join.2 then 1 else 0) ∧
    (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
    (∀ c ∈ unused, ∀ v ∈ Z, v ∉ boundaryColorVertices G (F c)) ∧
    (∀ c ∈ selected, ∀ d ∈ unused, Disjoint (H c) (F d)) ∧
    (selected.biUnion H ∪ unused.biUnion F = P.real G) ∧
    (unused ∩ paths).card = paths.card - selected.card := by
  intro paths affected selected partners unused H
  obtain ⟨hInj,hF,hExtra⟩ := hSelection
  let items := affected \ paths
  have hInj' : Set.InjOn f (items : Set C) := by
    rw [show items = affected \ paths from rfl,coe_sdiff]
    exact hInj
  have hItems : items ⊆ selected := sdiff_subset.trans subset_union_left
  have hPar (c : C) (hc : c ∈ items) : f c ∈ partners := mem_image.mpr ⟨c,hc,rfl⟩
  have hParNot (c : C) (hc : c ∈ items) : f c ∉ selected := by
    intro hm
    rcases mem_union.mp hm with ha | he
    · exact (mem_sdiff.mp (hF c hc).1).2 ha
    · exact (mem_sdiff.mp (hExtra he)).2 (mem_union_right _ (hPar c hc))
  have hBaseDis {c d : C} (h : c ≠ d) : Disjoint (F c) (F d) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact h (((hCover e).mp (hSub c he)).unique he he')
  have hMemH (c : C) (e : Copies G) :
      e ∈ H c ↔ e ∈ F c ∨ c ∈ items ∧ e ∈ F (f c) := by
    change e ∈ (if c ∈ items then F c ∪ F (f c) else F c) ↔ _
    by_cases hc : c ∈ items <;> simp [hc]
  have hCardHit (c : C) (hc : c ∈ paths) : t c = 1 := (mem_filter.mp hc).2
  have hMerge (c : C) (hc : c ∈ items) :=
    boundary_merge_path_matching G (F c) (F (f c)) P.part (hF c hc).2
      (hMatch c) (hMatch (f c)) (hSize c).1 (hSize (f c)).1 (by
        have hNo : t c ≠ 1 := fun ht => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _,ht⟩)
        have hZero : t c = 0 := by have := (hSize c).2; omega
        intro q
        rw [hParity,hZero,ite_self])
  have hSubH (c : C) : H c ⊆ P.real G := by
    intro e he
    rcases (hMemH c e).mp he with he | ⟨_,he⟩
    · exact hSub c he
    · exact hSub (f c) he
  refine ⟨hSubH,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c v
    change (quotientIncidences (ends G) (if c ∈ items then F c ∪ F (f c) else F c) v).card ≤ 1
    split_ifs with hc
    · exact (hMerge c hc).1 v
    · exact hMatch c v
  · intro c
    change (boundaryColorVertices G (if c ∈ items then F c ∪ F (f c) else F c)).card ≤ 16
    split_ifs with hc
    · exact (hMerge c hc).2.1
    · exact (boundaryColorVertices_card_le G _).trans (by have := (hSize c).1; omega)
  · intro c hc q
    change (quotientIncidences _ (if c ∈ items then F c ∪ F (f c) else F c) q).card % 2 = _
    by_cases hci : c ∈ items
    · have hp := (mem_sdiff.mp (hF c hci).1).1
      rw [ite_eq_left hci,(hMerge c hci).2.2 q,hParity,hCardHit _ hp]
    · have hp : c ∈ paths := by
        rcases mem_union.mp hc with ha | he
        · exact not_not.mp (fun hn => hci (mem_sdiff.mpr ⟨ha,hn⟩))
        · exact (mem_sdiff.mp (hExtra he)).1
      rw [ite_eq_right hci,hParity,hCardHit c hp]
  · intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro e he he'
    rcases (hMemH c e).mp he with hce | ⟨hci,hce⟩ <;>
      rcases (hMemH d e).mp he' with hde | ⟨hdi,hde⟩
    · exact Finset.disjoint_left.mp (hBaseDis hcd) hce hde
    · exact Finset.disjoint_left.mp (hBaseDis (c := c) (d := f d) (fun h => hParNot d hdi (h ▸ hc))) hce hde
    · exact Finset.disjoint_left.mp (hBaseDis (c := f c) (d := d) (fun h => hParNot c hci (h.symm ▸ hd))) hce hde
    · exact Finset.disjoint_left.mp (hBaseDis (fun h => hcd
        (hInj' hci hdi h))) hce hde
  · intro c hc v hv hi
    exact (mem_sdiff.mp hc).2 (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,v,hv,hi⟩)))
  · intro c hc d hd
    apply Finset.disjoint_left.mpr
    intro e he he'
    rcases (hMemH c e).mp he with he | ⟨hci,he⟩
    · exact Finset.disjoint_left.mp (hBaseDis (c := c) (d := d) (fun h => (mem_sdiff.mp hd).2
        (mem_union_left _ (h ▸ hc)))) he he'
    · exact Finset.disjoint_left.mp (hBaseDis (c := f c) (d := d) (fun h => (mem_sdiff.mp hd).2
        (mem_union_right _ (h ▸ hPar c hci)))) he he'
  · apply subset_antisymm
    · intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨c,_,he⟩ := mem_biUnion.mp he
        exact hSubH c he
      · obtain ⟨c,_,he⟩ := mem_biUnion.mp he
        exact hSub c he
    · intro e he
      obtain ⟨c,hc,_⟩ := (hCover e).mp he
      by_cases hu : c ∈ selected ∪ partners
      · apply mem_union_left
        rcases mem_union.mp hu with hs | hp
        · exact mem_biUnion.mpr ⟨c,hs,(hMemH c e).mpr (Or.inl hc)⟩
        · obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
          exact mem_biUnion.mpr ⟨d,hItems hd,(hMemH d e).mpr (Or.inr ⟨hd,hc⟩)⟩
      · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,hu⟩,hc⟩)
  · have hPsub : partners ⊆ paths := by
      intro c hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      exact (mem_sdiff.mp (hF d hd).1).1
    have hSelectedSub : selected \ paths = items := by
      ext c
      simp only [selected,items,mem_sdiff,mem_union]
      constructor
      · rintro ⟨hc,hp⟩
        exact ⟨hc.resolve_right (fun he => hp (mem_sdiff.mp (hExtra he)).1),hp⟩
      · exact fun h => ⟨Or.inl h.1,h.2⟩
    have hUsed : paths ∩ (selected ∪ partners) = (selected ∩ paths) ∪ partners := by
      ext c
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨hp,hs⟩ => hs.elim (fun h => Or.inl ⟨h,hp⟩) Or.inr,
        fun h => h.elim (fun ⟨hs,hp⟩ => ⟨hp,Or.inl hs⟩) (fun hh => ⟨hPsub hh,Or.inr hh⟩)⟩
    have hUnused : unused ∩ paths = paths \ (selected ∪ partners) := by
      ext c
      simp only [unused,mem_inter,mem_sdiff,mem_univ,true_and]
      exact and_comm
    have hUsedDis : Disjoint (selected ∩ paths) partners := by
      apply Finset.disjoint_left.mpr
      intro c hc hp
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
      exact hParNot d hd (mem_inter.mp hc).1
    have hPc : partners.card = items.card := card_image_of_injOn hInj'
    have hCount := card_sdiff_add_card_inter selected paths
    rw [hSelectedSub] at hCount
    have hPaths := card_sdiff_add_card_inter paths (selected ∪ partners)
    rw [hUsed,card_union_of_disjoint hUsedDis,hPc] at hPaths
    rw [hUnused]
    omega

/-- With even parts, keep the colors meeting exceptional vertices
and add one empty color for each position in the extra palette. -/
theorem boundary_even_assemble_selected_colors {Q C : Type*} [Fintype C] [DecidableEq C]
    (P : QuotientParts V Q) (G : MultiGraph V) (F : C → Finset (Copies G))
    (Z : Finset V) (r b : ℕ)
    (hSub : ∀ c, F c ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! c, e ∈ F c)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hSize : ∀ c, (F c).card ≤ 4)
    (hParity : ∀ c q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F c) q).card % 2 = 0)
    (hExterior : ∀ v ∈ Z, crossingIncidence G (P.shore {P.part v}) v ≤ b) :
    let affected := (univ : Finset C).filter (fun c => ∃ v ∈ Z, v ∈ boundaryColorVertices G (F c))
    let selected := affected.disjSum (univ : Finset (Fin r))
    let unused := univ \ affected
    let H : C ⊕ Fin r → Finset (Copies G) := Sum.elim F (fun _ => ∅)
    (∀ c, H c ⊆ P.real G) ∧
    (∀ c v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
    (∀ c, (boundaryColorVertices G (H c)).card ≤ 16) ∧
    (∀ c q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (H c) q).card % 2 = 0) ∧
    (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
    (∀ c ∈ unused, ∀ v ∈ Z, v ∉ boundaryColorVertices G (F c)) ∧
    (∀ c ∈ selected, ∀ d ∈ unused, Disjoint (H c) (F d)) ∧
    (selected.biUnion H ∪ unused.biUnion F = P.real G) ∧
    selected.card ≤ Z.card * b + r := by
  intro affected selected unused H
  have hBaseDis (c d : C) (h : c ≠ d) : Disjoint (F c) (F d) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact h (((hCover e).mp (hSub c he)).unique he he')
  have hSubH (c : C ⊕ Fin r) : H c ⊆ P.real G := by
    cases c with
    | inl c => exact hSub c
    | inr _ => exact empty_subset _
  refine ⟨hSubH,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c v
    cases c with
    | inl c => exact hMatch c v
    | inr _ => simp [H,quotientIncidences]
  · intro c
    cases c with
    | inl c => exact (boundaryColorVertices_card_le G (F c)).trans (by have := hSize c; omega)
    | inr _ => simp [H,boundaryColorVertices]
  · intro c q
    cases c with
    | inl c => exact hParity c q
    | inr _ => simp [H,quotientIncidences]
  · intro c _ d _ hcd
    cases c <;> cases d
    · exact hBaseDis _ _ (fun h => hcd (congrArg Sum.inl h))
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  · intro c hc v hv hi
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _,v,hv,hi⟩)
  · intro c hc d hd
    cases c with
    | inr _ => exact disjoint_empty_left _
    | inl c =>
      exact hBaseDis c d (fun e => (mem_sdiff.mp hd).2 (e ▸ inl_mem_disjSum.mp hc))
  · apply subset_antisymm
    · intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨c,_,he⟩ := mem_biUnion.mp he
        exact hSubH c he
      · obtain ⟨c,_,he⟩ := mem_biUnion.mp he
        exact hSub c he
    · intro e he
      obtain ⟨c,hc,_⟩ := (hCover e).mp he
      by_cases ha : c ∈ affected
      · exact mem_union_left _ (mem_biUnion.mpr ⟨.inl c,inl_mem_disjSum.mpr ha,hc⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,ha⟩,hc⟩)
  · have hEq : affected = univ.filter (fun c => ∃ v ∈ Z, ∃ e ∈ F c, Incident (ends G) e v) := by
      ext c
      simp [affected,mem_boundaryColorVertices,quotientIncidences,Finset.nonempty_def]
    change (affected.disjSum (univ : Finset (Fin r))).card ≤ _
    rw [card_disjSum,card_univ,Fintype.card_fin,hEq]
    exact Nat.add_le_add_right ((quotient_matchings_touching_card_le P G F hSub hCover Z).trans
      (by simpa using sum_le_sum hExterior)) _

/-- A crossing class avoiding the exceptional vertices lies between
the two old cores. Its size is one for a path and zero or two for a
surplus circuit. Coincident core labels force the class to be empty. -/
theorem boundary_unused_crossing_shape {Q : Type*} (P : QuotientParts V Q)
    (G : MultiGraph V) (Z : Finset V) (F : Finset (Copies G)) (t : ℕ)
    (hOrd : ∀ v ∉ Z, P.part v = P.join.1 ∨ P.part v = P.join.2)
    (hSub : F ⊆ P.real G) (hAvoid : ∀ v ∈ Z, v ∉ boundaryColorVertices G F)
    (hBound : (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
      F P.join.1).card ≤ 2)
    (hParity : (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
      F P.join.1).card % 2 = t) :
    (∀ e ∈ F, (P.part (ends G e).1,P.part (ends G e).2) = P.join ∨
      (P.part (ends G e).2,P.part (ends G e).1) = P.join) ∧
    (t = 1 → F.card = 1) ∧ (t = 0 → F = ∅ ∨ F.card = 2) ∧
    (P.join.1 = P.join.2 → F = ∅) := by
  have hReal (e : Copies G) (he : e ∈ F) :
      P.part (ends G e).1 ≠ P.part (ends G e).2 := (mem_filter.mp (hSub he)).2
  have hNotZ (e : Copies G) (he : e ∈ F) (v : V) (hi : Incident (ends G) e v) : v ∉ Z :=
    fun hz => hAvoid v hz ((mem_boundaryColorVertices G F v).mpr ⟨e,mem_filter.mpr ⟨he,hi⟩⟩)
  have hShape (e : Copies G) (he : e ∈ F) :
      (P.part (ends G e).1,P.part (ends G e).2) = P.join ∨
      (P.part (ends G e).2,P.part (ends G e).1) = P.join := by
    have hLeft := hOrd _ (hNotZ e he _ (Or.inl rfl))
    have hRight := hOrd _ (hNotZ e he _ (Or.inr rfl))
    rcases hLeft with h₁ | h₁ <;> rcases hRight with h₂ | h₂
    · exact (hReal e he (h₁.trans h₂.symm)).elim
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₂ h₁)
    · exact (hReal e he (h₁.trans h₂.symm)).elim
  have hEq : quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) F P.join.1 = F := by
    apply subset_antisymm (filter_subset _ _)
    intro e he
    apply mem_filter.mpr
    refine ⟨he,?_⟩
    rcases hShape e he with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
  rw [hEq] at hBound hParity
  refine ⟨hShape,by omega,?_,?_⟩
  · intro ht
    by_cases he : F.card = 0
    · exact Or.inl (card_eq_zero.mp he)
    · exact Or.inr (by omega)
  · intro hSame
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    rcases hShape e he with h | h
    · exact hReal e he ((congrArg Prod.fst h).trans (hSame.trans (congrArg Prod.snd h).symm))
    · exact hReal e he ((congrArg Prod.snd h).trans (hSame.symm.trans (congrArg Prod.fst h).symm))

end OverfullWork.ChenShan
