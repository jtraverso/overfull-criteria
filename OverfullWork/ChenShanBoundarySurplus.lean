module

public import OverfullWork.ChenShanBoundarySecondInterior

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Disjoint colors using no interior copy of a shore consume one
distinct crossing copy per hit at a vertex of the shore. -/
theorem boundary_matching_exterior_load {C : Type*} (G : MultiGraph V)
    (S : Finset V) (palette : Finset C) (F : C → Finset (Copies G))
    (v : V) (hv : v ∈ S)
    (hOut : ∀ c ∈ palette, ∀ e ∈ F c, ¬ ((ends G e).1 ∈ S ∧ (ends G e).2 ∈ S))
    (hDis : ∀ c ∈ palette, ∀ d ∈ palette, c ≠ d → Disjoint (F c) (F d)) :
    (palette.filter (fun c => v ∈ boundaryColorVertices G (F c))).card ≤ crossingIncidence G S v := by
  let inc (c : C) := quotientIncidences (ends G) (F c) v
  have hSub (c : C) (hc : c ∈ palette) : inc c ⊆ crossingCopies (ends G) univ S := by
    intro e he
    obtain ⟨heF,heI⟩ := mem_filter.mp he
    have h := hOut c hc e heF
    have hCross : CopyCrosses S (ends G e) := by
      rcases heI with h1 | h2
      · exact Or.inl ⟨h1.symm ▸ hv,fun hx => h ⟨h1.symm ▸ hv,hx⟩⟩
      · exact Or.inr ⟨h2.symm ▸ hv,fun hx => h ⟨hx,h2.symm ▸ hv⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hCross⟩
  have hId (c : C) : quotientIncidences (ends G) (inc c) v = inc c :=
    filter_eq_self.mpr (fun _ e => (mem_filter.mp e).2)
  have h := boundary_matching_vertex_load palette inc (crossingCopies (ends G) univ S) (ends G) v
    hSub (fun c hc d hd hne => (hDis c hc d hd hne).mono (filter_subset _ _) (filter_subset _ _))
  simpa only [hId,inc,mem_boundaryColorVertices,original_cut_incidence_copy_card] using h

/-- The surplus circuits and prepared reserve colors share the same
ordinary exterior-incidence budget. At exceptional vertices the
surplus circuits have no endpoints, so only ordinary occupied
endpoints need be recorded in the assignment. -/
theorem boundary_surplus_incidence_budget {C D : Type*} (G : MultiGraph V)
    (A B : Finset V) (items : Finset D) (palette : Finset C)
    (U : D → Finset (Copies G)) (F : C → Finset (Copies G)) (a : ℕ)
    (hOrd : ∀ i ∈ items, boundaryColorVertices G (U i) ⊆ A ∪ B)
    (hOutU : ∀ i ∈ items, ∀ e ∈ U i, ∀ d : Bool,
      ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A)))
    (hOutF : ∀ c ∈ palette, ∀ e ∈ F c, ∀ d : Bool,
      ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A)))
    (hDisU : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → Disjoint (U i) (U j))
    (hDisF : ∀ c ∈ palette, ∀ d ∈ palette, c ≠ d → Disjoint (F c) (F d))
    (hDisUF : ∀ i ∈ items, ∀ c ∈ palette, Disjoint (U i) (F c))
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a) :
    ∀ v, (items.filter (fun i => v ∈ boundaryColorVertices G (U i))).card +
      (palette.filter (fun c => v ∈ boundaryColorVertices G (F c) ∩ (A ∪ B))).card ≤ a := by
  intro v
  by_cases hv : v ∈ A ∪ B
  · let all := items.disjSum palette
    let K : D ⊕ C → Finset (Copies G) := Sum.elim U F
    have hLoad (d : Bool) (hvd : v ∈ (if d then B else A)) :
        (all.filter (fun c => v ∈ boundaryColorVertices G (K c))).card ≤ a := by
      apply le_trans (boundary_matching_exterior_load G (if d then B else A) all K v hvd ?_ ?_)
        (hOutside d v hvd)
      · intro c hc e he
        cases c with
        | inl i => exact hOutU i (inl_mem_disjSum.mp hc) e he d
        | inr c => exact hOutF c (inr_mem_disjSum.mp hc) e he d
      · intro c hc c' hc' hne
        cases c with
        | inl i =>
          cases c' with
          | inl j =>
            exact hDisU i (inl_mem_disjSum.mp hc) j (inl_mem_disjSum.mp hc')
              (fun h => hne (congrArg Sum.inl h))
          | inr c => exact hDisUF i (inl_mem_disjSum.mp hc) c (inr_mem_disjSum.mp hc')
        | inr c =>
          cases c' with
          | inl i => exact (hDisUF i (inl_mem_disjSum.mp hc') c (inr_mem_disjSum.mp hc)).symm
          | inr c' =>
            exact hDisF c (inr_mem_disjSum.mp hc) c' (inr_mem_disjSum.mp hc')
              (fun h => hne (congrArg Sum.inr h))
    have hEq : all.filter (fun c => v ∈ boundaryColorVertices G (K c)) =
        (items.filter (fun i => v ∈ boundaryColorVertices G (U i))).disjSum
          (palette.filter (fun c => v ∈ boundaryColorVertices G (F c) ∩ (A ∪ B))) := by
      ext c
      cases c <;> simp [all,K,hv]
    rw [← card_disjSum,← hEq]
    rcases mem_union.mp hv with h | h
    · exact hLoad false h
    · exact hLoad true h
  · have hI : items.filter (fun i => v ∈ boundaryColorVertices G (U i)) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi hu => hv (hOrd i hi hu))
    have hP : palette.filter (fun c => v ∈ boundaryColorVertices G (F c) ∩ (A ∪ B)) = ∅ :=
      filter_eq_empty_iff.mpr (fun _ _ hu => hv (mem_inter.mp hu).2)
    rw [hI,hP]
    simp

set_option maxHeartbeats 700000 in
/-- Install all assigned surplus matchings. Each selected color
stays a matching, and its quotient parity is preserved because
each added class has even incidence at every quotient label. -/
theorem boundary_install_surplus_colors_of_size {Q C D : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V)
    (items : Finset D) (selected palette : Finset C)
    (U : D → Finset (Copies G)) (F : C → Finset (Copies G)) (f : D → C) (b cap : ℕ)
    (hPalette : palette ⊆ selected)
    (hMatchU : ∀ i ∈ items, ∀ v, (quotientIncidences (ends G) (U i) v).card ≤ 1)
    (hMatchF : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hSmall : ∀ i ∈ items, (U i).card ≤ b)
    (hRealU : ∀ i ∈ items, U i ⊆ P.real G)
    (hEven : ∀ i ∈ items, ∀ q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (U i) q).card % 2 = 0)
    (hDisU : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → Disjoint (U i) (U j))
    (hDisF : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d))
    (hDisUF : ∀ i ∈ items, ∀ c ∈ selected, Disjoint (U i) (F c))
    (hAssign : ∀ i ∈ items, f i ∈ palette ∧
      Disjoint (boundaryColorVertices G (U i)) (boundaryColorVertices G (F (f i))))
    (hSeparate : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → f i = f j →
      Disjoint (boundaryColorVertices G (U i)) (boundaryColorVertices G (U j)))
    (hCap : ∀ c ∈ palette, (items.filter (fun i => f i = c)).card ≤ cap) :
    let added (c : C) := (items.filter (fun i => f i = c)).biUnion U
    let H (c : C) := F c ∪ added c
    (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
    (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
    (∀ c, (boundaryColorVertices G (H c)).card ≤ (boundaryColorVertices G (F c)).card + (2 * b) * cap) ∧
    (∀ c ∈ selected, ∀ q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (H c ∩ P.real G) q).card % 2 =
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c ∩ P.real G) q).card % 2) ∧
    selected.biUnion H = selected.biUnion F ∪ items.biUnion U := by
  intro added H
  let fibers (c : C) := items.filter (fun i => f i = c)
  have hMem (c : C) (e : Copies G) :
      e ∈ H c ↔ e ∈ F c ∨ ∃ i ∈ items, f i = c ∧ e ∈ U i := by
    change e ∈ F c ∪ (fibers c).biUnion U ↔ _
    simp only [mem_union,mem_biUnion,mem_filter,fibers]
    tauto
  have hV (L : Finset (Copies G)) (e : Copies G) (v : V) (he : e ∈ L)
      (hv : Incident (ends G) e v) : v ∈ boundaryColorVertices G L :=
    (mem_boundaryColorVertices G L v).mpr ⟨e,mem_filter.mpr ⟨he,hv⟩⟩
  have hAddDis (c : C) (hc : c ∈ selected) : Disjoint (F c) (added c) := by
    apply Finset.disjoint_left.mpr
    intro e he hd
    obtain ⟨i,hi,hUi⟩ := mem_biUnion.mp hd
    exact Finset.disjoint_left.mp (hDisUF i (mem_filter.mp hi).1 c hc) hUi he
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc v
    apply card_le_one.mpr
    intro e he e' he'
    obtain ⟨he,hev⟩ := mem_filter.mp he
    obtain ⟨he',hev'⟩ := mem_filter.mp he'
    rcases (hMem c e).mp he with he | ⟨i,hi,hic,he⟩ <;>
      rcases (hMem c e').mp he' with he' | ⟨j,hj,hjc,he'⟩
    · exact card_le_one.mp (hMatchF c hc v) e (mem_filter.mpr ⟨he,hev⟩)
        e' (mem_filter.mpr ⟨he',hev'⟩)
    · exact (Finset.disjoint_left.mp (hAssign j hj).2 (hV _ _ v he' hev')
        (hjc.symm ▸ hV _ _ v he hev)).elim
    · exact (Finset.disjoint_left.mp (hAssign i hi).2 (hV _ _ v he hev)
        (hic.symm ▸ hV _ _ v he' hev')).elim
    · by_cases h : i = j
      · subst j
        exact card_le_one.mp (hMatchU i hi v) e (mem_filter.mpr ⟨he,hev⟩)
          e' (mem_filter.mpr ⟨he',hev'⟩)
      · exact (Finset.disjoint_left.mp (hSeparate i hi j hj h (hic.trans hjc.symm))
          (hV _ _ v he hev) (hV _ _ v he' hev')).elim
  · intro c hc d hd hne
    apply Finset.disjoint_left.mpr
    intro e he hd'
    rcases (hMem c e).mp he with he | ⟨i,hi,hic,he⟩ <;>
      rcases (hMem d e).mp hd' with hd' | ⟨j,hj,hjd,hd'⟩
    · exact Finset.disjoint_left.mp (hDisF c hc d hd hne) he hd'
    · exact Finset.disjoint_left.mp (hDisUF j hj c hc) hd' he
    · exact Finset.disjoint_left.mp (hDisUF i hi d hd) he hd'
    · exact Finset.disjoint_left.mp (hDisU i hi j hj (fun h => hne (hic.symm.trans (h ▸ hjd)))) he hd'
  · intro c
    have hf : (fibers c).card ≤ cap := by
      by_cases hc : c ∈ palette
      · exact hCap c hc
      · have he : fibers c = ∅ := filter_eq_empty_iff.mpr
          (fun i hi h => hc (h ▸ (hAssign i hi).1))
        rw [he,card_empty]
        exact Nat.zero_le _
    have hSub : boundaryColorVertices G (H c) ⊆
        boundaryColorVertices G (F c) ∪ (fibers c).biUnion (fun i => boundaryColorVertices G (U i)) := by
      intro v hv
      obtain ⟨e,he⟩ := (mem_boundaryColorVertices G (H c) v).mp hv
      obtain ⟨heH,hi⟩ := mem_filter.mp he
      rcases (hMem c e).mp heH with hf | ⟨i,hitem,hic,hu⟩
      · exact mem_union_left _ (hV _ _ _ hf hi)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hitem,hic⟩,hV _ _ _ hu hi⟩)
    have hb : ((fibers c).biUnion (fun i => boundaryColorVertices G (U i))).card ≤ (2 * b) * cap := by
      calc
        _ ≤ (fibers c).card * (2 * b) := card_biUnion_le_card_mul _ _ _
          (fun i hi => (boundaryColorVertices_card_le G (U i)).trans (by
            have := hSmall i (mem_filter.mp hi).1
            omega))
        _ ≤ _ := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2 * b) hf
    exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))
  · intro c hc q
    let endsQ : Copies G → Q × Q := fun e => (P.part (ends G e).1,P.part (ends G e).2)
    let hits (i : D) := quotientIncidences endsQ (U i) q
    have hEq : quotientIncidences endsQ (added c) q = (fibers c).biUnion hits := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hi⟩ := mem_filter.mp he
        obtain ⟨i,hf,he⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨i,hf,mem_filter.mpr ⟨he,hi⟩⟩
      · intro he
        obtain ⟨i,hf,he⟩ := mem_biUnion.mp he
        obtain ⟨he,hi⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hf,he⟩,hi⟩
    have hPairwise : ((fibers c : Finset D) : Set D).PairwiseDisjoint hits := by
      intro i hi j hj hne
      exact (hDisU i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne).mono
        (filter_subset _ _) (filter_subset _ _)
    have hEven' : ∀ i ∈ fibers c, 2 ∣ (hits i).card :=
      fun i hi => Nat.dvd_of_mod_eq_zero (hEven i (mem_filter.mp hi).1 q)
    have h0 : (quotientIncidences endsQ (added c) q).card % 2 = 0 := by
      rw [hEq,card_biUnion hPairwise]
      exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum hEven')
    have hAddedReal : added c ⊆ P.real G := by
      intro e he
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact hRealU i (mem_filter.mp hi).1 he
    have hSplit : H c ∩ P.real G = (F c ∩ P.real G) ∪ added c := by
      ext e
      change e ∈ (F c ∪ added c) ∩ P.real G ↔ _
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,hR⟩ => h.elim (fun hF => Or.inl ⟨hF,hR⟩) Or.inr,
        fun h => h.elim (fun ⟨hF,hR⟩ => ⟨Or.inl hF,hR⟩)
          (fun hA => ⟨Or.inr hA,hAddedReal hA⟩)⟩
    change (quotientIncidences endsQ (H c ∩ P.real G) q).card % 2 = _
    rw [hSplit,boundary_color_union_incidence_card G ((hAddDis c hc).mono inter_subset_left Subset.rfl),
      Nat.add_mod,h0,add_zero,Nat.mod_mod]
  · apply subset_antisymm
    · intro e he
      obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
      rcases (hMem c e).mp he with he | ⟨i,hi,_,he⟩
      · exact mem_union_left _ (mem_biUnion.mpr ⟨c,hc,he⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,he⟩)
    · intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨c,hc,(hMem c e).mpr (Or.inl he)⟩
      · obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨f i,hPalette (hAssign i hi).1,(hMem (f i) e).mpr (Or.inr ⟨i,hi,rfl,he⟩)⟩

/-- Install all assigned surplus matchings. Each selected color
stays a matching, and its quotient parity is preserved because
each added class has even incidence at every quotient label. -/
theorem boundary_install_surplus_colors {Q C D : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V)
    (items : Finset D) (selected palette : Finset C)
    (U : D → Finset (Copies G)) (F : C → Finset (Copies G)) (f : D → C) (cap : ℕ)
    (hPalette : palette ⊆ selected)
    (hMatchU : ∀ i ∈ items, ∀ v, (quotientIncidences (ends G) (U i) v).card ≤ 1)
    (hMatchF : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hSmall : ∀ i ∈ items, (U i).card ≤ 2)
    (hRealU : ∀ i ∈ items, U i ⊆ P.real G)
    (hEven : ∀ i ∈ items, ∀ q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (U i) q).card % 2 = 0)
    (hDisU : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → Disjoint (U i) (U j))
    (hDisF : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d))
    (hDisUF : ∀ i ∈ items, ∀ c ∈ selected, Disjoint (U i) (F c))
    (hAssign : ∀ i ∈ items, f i ∈ palette ∧
      Disjoint (boundaryColorVertices G (U i)) (boundaryColorVertices G (F (f i))))
    (hSeparate : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → f i = f j →
      Disjoint (boundaryColorVertices G (U i)) (boundaryColorVertices G (U j)))
    (hCap : ∀ c ∈ palette, (items.filter (fun i => f i = c)).card ≤ cap) :
    let added (c : C) := (items.filter (fun i => f i = c)).biUnion U
    let H (c : C) := F c ∪ added c
    (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
    (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
    (∀ c, (boundaryColorVertices G (H c)).card ≤ (boundaryColorVertices G (F c)).card + 4 * cap) ∧
    (∀ c ∈ selected, ∀ q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (H c ∩ P.real G) q).card % 2 =
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c ∩ P.real G) q).card % 2) ∧
    selected.biUnion H = selected.biUnion F ∪ items.biUnion U := by
  simpa only [show 2 * 2 = 4 by decide] using
    boundary_install_surplus_colors_of_size P G items selected palette U F f 2 cap
      hPalette hMatchU hMatchF hSmall hRealU hEven hDisU hDisF hDisUF hAssign hSeparate hCap

/-- Distribute the remaining two-edge circuits over the extra colors,
then add them to the partial matchings covering the exceptional
vertices. The cap is twice the quotient of the circuit count by the
palette size, plus two. -/
theorem exists_boundary_surplus_distribution {Q C D : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (items : Finset D) (selected palette : Finset C)
    (U : D → Finset (Copies G)) (F : C → Finset (Copies G)) (a : ℕ)
    (hPalette : palette ⊆ selected) (hRoom : 8 * a < palette.card)
    (hMatchU : ∀ i ∈ items, ∀ v, (quotientIncidences (ends G) (U i) v).card ≤ 1)
    (hMatchF : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hSmall : ∀ i ∈ items, (U i).card ≤ 2)
    (hRealU : ∀ i ∈ items, U i ⊆ P.real G)
    (hEven : ∀ i ∈ items, ∀ q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (U i) q).card % 2 = 0)
    (hBetween : ∀ i ∈ items, ∀ e ∈ U i,
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨ ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B))
    (hOutF : ∀ c ∈ selected, ∀ e ∈ F c, ∀ d : Bool,
      ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A)))
    (hDisU : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → Disjoint (U i) (U j))
    (hDisF : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d))
    (hDisUF : ∀ i ∈ items, ∀ c ∈ selected, Disjoint (U i) (F c))
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a) :
    let cap := 2 * (items.card / palette.card + 1)
    ∃ H : C → Finset (Copies G),
      (∀ c, F c ⊆ H c) ∧
      (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
      (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
      (∀ c, (boundaryColorVertices G (H c)).card ≤ (boundaryColorVertices G (F c)).card + 4 * cap) ∧
      (∀ c ∈ selected, ∀ v ∈ ((A ∪ B)ᶜ : Finset V),
        quotientIncidences (ends G) (H c) v = quotientIncidences (ends G) (F c) v) ∧
      (∀ c ∈ selected, ∀ e ∈ H c, ∀ d : Bool,
        ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A))) ∧
      (∀ c ∈ selected, ∀ q, (quotientIncidences
        (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (H c ∩ P.real G) q).card % 2 =
        (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c ∩ P.real G) q).card % 2) ∧
      selected.biUnion H = selected.biUnion F ∪ items.biUnion U := by
  intro cap
  have hOrd (i : D) (hi : i ∈ items) : boundaryColorVertices G (U i) ⊆ A ∪ B := by
    intro v hv
    obtain ⟨e,he⟩ := (mem_boundaryColorVertices G (U i) v).mp hv
    obtain ⟨he,heV⟩ := mem_filter.mp he
    rcases hBetween i hi e he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact heV.elim (fun h => h ▸ mem_union_left B ha) (fun h => h ▸ mem_union_right A hb)
    · exact heV.elim (fun h => h ▸ mem_union_right A hb) (fun h => h ▸ mem_union_left B ha)
  have hOutU (i : D) (hi : i ∈ items) (e : Copies G) (he : e ∈ U i) (d : Bool) :
      ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A)) := by
    intro hb
    cases d
    · exact (hBetween i hi e he).elim
        (fun h => Finset.disjoint_left.mp hAB hb.2 h.2)
        (fun h => Finset.disjoint_left.mp hAB hb.1 h.2)
    · exact (hBetween i hi e he).elim
        (fun h => Finset.disjoint_left.mp hAB h.1 hb.1)
        (fun h => Finset.disjoint_left.mp hAB h.1 hb.2)
  obtain ⟨f,hAssign,hSeparate,hCap⟩ :=
    exists_surplus_palette_assignment_of_incidence_budget items palette
      (fun i => boundaryColorVertices G (U i))
      (fun c => boundaryColorVertices G (F c) ∩ (A ∪ B)) a cap
      (fun i hi => (boundaryColorVertices_card_le G (U i)).trans (by have := hSmall i hi; omega))
      (boundary_surplus_incidence_budget G A B items palette U F a hOrd hOutU
        (fun c hc => hOutF c (hPalette hc)) hDisU
        (fun c hc d hd => hDisF c (hPalette hc) d (hPalette hd))
        (fun i hi c hc => hDisUF i hi c (hPalette hc)) hOutside)
      (surplus_palette_room a items.card palette.card hRoom)
  have hAssign' (i : D) (hi : i ∈ items) : f i ∈ palette ∧
      Disjoint (boundaryColorVertices G (U i)) (boundaryColorVertices G (F (f i))) := by
    refine ⟨(hAssign i hi).1,Finset.disjoint_left.mpr ?_⟩
    intro v hv hf
    exact Finset.disjoint_left.mp (hAssign i hi).2 hv (mem_inter.mpr ⟨hf,hOrd i hi hv⟩)
  let added (c : C) := (items.filter (fun i => f i = c)).biUnion U
  let H (c : C) := F c ∪ added c
  obtain ⟨hMatch,hDis,hSize,hParity,hUnion⟩ :=
    boundary_install_surplus_colors P G items selected palette U F f cap hPalette hMatchU hMatchF
      hSmall hRealU hEven hDisU hDisF hDisUF hAssign' hSeparate hCap
  refine ⟨H,fun _ => subset_union_left,hMatch,hDis,hSize,?_,?_,hParity,hUnion⟩
  · intro c _ v hv
    apply subset_antisymm
    · intro e he
      obtain ⟨heH,hi⟩ := mem_filter.mp he
      rcases mem_union.mp heH with hf | hu
      · exact mem_filter.mpr ⟨hf,hi⟩
      · obtain ⟨i,hic,heU⟩ := mem_biUnion.mp hu
        have hHit := (mem_boundaryColorVertices G (U i) v).mpr ⟨e,mem_filter.mpr ⟨heU,hi⟩⟩
        exact ((mem_compl.mp hv) (hOrd i (mem_filter.mp hic).1 hHit)).elim
    · intro e he
      exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  · intro c hc e he d
    rcases mem_union.mp he with heF | heU
    · exact hOutF c hc e heF d
    · obtain ⟨i,hi,heU⟩ := mem_biUnion.mp heU
      exact hOutU i (mem_filter.mp hi).1 e heU d

/-- The number of nonempty two-edge surplus classes is bounded by
half the available crossing multiplicity of either old core. -/
theorem boundary_surplus_two_edge_count {D : Type*}
    (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (items : Finset D) (U : D → Finset (Copies G)) (a : ℕ)
    (hTwo : ∀ i ∈ items, (U i).card = 2)
    (hBetween : ∀ i ∈ items, ∀ e ∈ U i,
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨ ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B))
    (hDis : ∀ i ∈ items, ∀ j ∈ items, i ≠ j → Disjoint (U i) (U j))
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a) :
    ∀ d : Bool, 2 * items.card ≤ (if d then B else A).card * a := by
  have hCut (S : Finset V) (h : ∀ v ∈ S, crossingIncidence G S v ≤ a) : G.cutSize S ≤ S.card * a := by
    have hs : G.cutSize S = ∑ v ∈ S, crossingIncidence G S v := by
      unfold MultiGraph.cutSize
      exact sum_congr rfl (fun v hv => by simp only [crossingIncidence,ite_eq_left hv])
    rw [hs]
    simpa using sum_le_sum h
  intro d
  let S := if d then B else A
  have hSub (i : D) (hi : i ∈ items) : U i ⊆ crossingCopies (ends G) univ S := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hb := hBetween i hi e he
    cases d
    · change CopyCrosses A (ends G e)
      exact hb.elim (fun h => Or.inl ⟨h.1,fun hn => Finset.disjoint_left.mp hAB hn h.2⟩)
        (fun h => Or.inr ⟨h.1,fun hn => Finset.disjoint_left.mp hAB hn h.2⟩)
    · change CopyCrosses B (ends G e)
      exact hb.elim (fun h => Or.inr ⟨h.2,fun hn => Finset.disjoint_left.mp hAB h.1 hn⟩)
        (fun h => Or.inl ⟨h.2,fun hn => Finset.disjoint_left.mp hAB h.1 hn⟩)
  have hP : (items : Set D).PairwiseDisjoint U := fun i hi j hj hne => hDis i hi j hj hne
  calc
    2 * items.card = (items.biUnion U).card := by
      rw [card_biUnion hP,sum_congr rfl hTwo]
      simp [Nat.mul_comm]
    _ ≤ (crossingCopies (ends G) univ S).card := card_le_card (by
      intro e he
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact hSub i hi he)
    _ = G.cutSize S := original_cut_copy_card G S
    _ ≤ _ := hCut S (hOutside d)

end OverfullWork.ChenShan
