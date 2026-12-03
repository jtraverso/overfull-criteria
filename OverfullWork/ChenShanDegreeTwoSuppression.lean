module

public import OverfullWork.ChenShanQuotientSeparators

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E Q L : Type*}

/-- An internal vertex of degree two with distinct neighbors.
The two edges are actual copies and can have either orientation. -/
structure QuotientTwoEdgePath
    (ends : E → Q × Q) (F : Finset E) (a v b : Q) (x y : E) : Prop where
  av : a ≠ v
  bv : b ≠ v
  ab : a ≠ b
  left_mem : x ∈ parallelBundle ends F a v
  right_mem : y ∈ parallelBundle ends F b v
  only_at_center : ∀ e ∈ F, Incident ends e v → e = x ∨ e = y

namespace QuotientTwoEdgePath

variable {ends : E → Q × Q} {F : Finset E} {a v b : Q} {x y : E}

theorem left_inc (h : QuotientTwoEdgePath ends F a v b x y) (q : Q) :
    Incident ends x q ↔ a = q ∨ v = q :=
  bundle_incident ends F a v x h.left_mem q

theorem right_inc (h : QuotientTwoEdgePath ends F a v b x y) (q : Q) :
    Incident ends y q ↔ b = q ∨ v = q :=
  bundle_incident ends F b v y h.right_mem q

theorem left_in (h : QuotientTwoEdgePath ends F a v b x y) : x ∈ F :=
  ((mem_parallelBundle ends F a v x).mp h.left_mem).1

theorem right_in (h : QuotientTwoEdgePath ends F a v b x y) : y ∈ F :=
  ((mem_parallelBundle ends F b v y).mp h.right_mem).1

theorem copies_ne (h : QuotientTwoEdgePath ends F a v b x y) : x ≠ y := by
  intro he
  have ha := (h.left_inc a).mpr (Or.inl rfl)
  rw [he,h.right_inc a] at ha
  exact ha.elim h.ab.symm h.av.symm

end QuotientTwoEdgePath

/-- Replace the left copy by a copy between the two neighbors. -/
noncomputable def suppressPathEnds (ends : E → Q × Q) (a b : Q) (x : E) (e : E) : Q × Q :=
  if e = x then (a,b) else ends e

/-- At the second neighbor the replacement copy uses the old label
of the right copy. -/
noncomputable def suppressPathLabel (label : Q → E → L) (b : Q) (x y : E) (q : Q) (e : E) : L :=
  if e = x ∧ q = b then label q y else label q e

private noncomputable def suppressPathRenaming (b q : Q) (x y : E) : E ≃ E :=
  if q = b then Equiv.swap x y else Equiv.refl E

private theorem map_eq_of_mem_iff_of_equiv
    (f : E ≃ E) (A B : Finset E) (h : ∀ e, e ∈ A ↔ f e ∈ B) :
    A.map f.toEmbedding = B := by
  ext e
  obtain ⟨d,rfl⟩ := f.surjective e
  change f.toEmbedding d ∈ A.map f.toEmbedding ↔ f d ∈ B
  rw [mem_map']
  exact h d

private theorem suppress_rename_other (b q : Q) (x y e : E) (hx : e ≠ x) (hy : e ≠ y) :
    suppressPathRenaming b q x y e = e := by
  by_cases h : q = b <;> simp [suppressPathRenaming,h,Equiv.swap_apply_of_ne_of_ne hx hy]

private theorem suppress_label_rename
    (label : Q → E → L) (b q : Q) (x y e : E) (hy : e ≠ y) :
    suppressPathLabel label b x y q e = label q (suppressPathRenaming b q x y e) := by
  by_cases hx : e = x
  · subst e
    by_cases hq : q = b <;> simp [suppressPathLabel,suppressPathRenaming,hq,Equiv.swap_apply_left]
  · simp [suppressPathLabel,hx,suppress_rename_other b q x y e hx hy]

private theorem suppress_inc_rename
    (ends : E → Q × Q) (F : Finset E) (a v b q : Q) (x y e : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (hq : q ≠ v) (hy : e ≠ y) :
    Incident (suppressPathEnds ends a b x) e q ↔ Incident ends (suppressPathRenaming b q x y e) q := by
  by_cases hx : e = x
  · subst e
    by_cases hqb : q = b
    · subst q
      have hi := (h.right_inc b).mpr (Or.inl rfl)
      simp [Incident,suppressPathEnds,suppressPathRenaming,Equiv.swap_apply_left]
      exact hi
    · simp only [suppressPathRenaming,hqb,ite_false,Equiv.refl_apply,h.left_inc]
      change ((suppressPathEnds ends a b x x).1 = q ∨
        (suppressPathEnds ends a b x x).2 = q) ↔ a = q ∨ v = q
      simp [suppressPathEnds,Ne.symm hqb,Ne.symm hq]
  · rw [suppress_rename_other b q x y e hx hy]
    unfold Incident
    simp [suppressPathEnds,hx]

private theorem suppress_center_isolated
    (ends : E → Q × Q) (F : Finset E) (a v b : Q) (x y e : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (he : e ∈ F.erase y) :
    ¬ Incident (suppressPathEnds ends a b x) e v := by
  by_cases hx : e = x
  · subst e
    simp [Incident,suppressPathEnds,h.av,h.bv]
  · intro hv
    have hi : Incident ends e v := by simpa [Incident,suppressPathEnds,hx] using hv
    exact (h.only_at_center e (mem_erase.mp he).2 hi).elim hx (mem_erase.mp he).1

private noncomputable def suppressPathShore (X : Finset Q) (v w : Q) : Finset Q :=
  if w ∈ X then insert v X else X.erase v

private theorem suppressShore_center (X : Finset Q) (v w : Q) :
    v ∈ suppressPathShore X v w ↔ w ∈ X := by
  by_cases h : w ∈ X <;> simp [suppressPathShore,h]

private theorem suppressShore_other (X : Finset Q) (v w q : Q) (hq : q ≠ v) :
    q ∈ suppressPathShore X v w ↔ q ∈ X := by
  by_cases h : w ∈ X <;> simp [suppressPathShore,h,hq]

private theorem crosses_parallel_iff
    (ends : E → Q × Q) (F : Finset E) (a b : Q) (X : Finset Q) (e : E)
    (he : e ∈ parallelBundle ends F a b) :
    CopyCrosses X (ends e) ↔ CopyCrosses X (a,b) := by
  rcases ((mem_parallelBundle ends F a b e).mp he).2 with h | h
  · rw [h]
  · simp only [h,CopyCrosses,or_comm]

private theorem suppress_crossings_mem
    (ends : E → Q × Q) (F : Finset E) (a v b q : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (X : Finset Q) (e : E) :
    e ∈ crossingCopies (suppressPathEnds ends a b x) (F.erase y) X ↔
      suppressPathRenaming b q x y e ∈
        crossingCopies ends F (suppressPathShore X v (if q = b then a else b)) := by
  let Z := suppressPathShore X v (if q = b then a else b)
  have ha : a ∈ Z ↔ a ∈ X := suppressShore_other _ _ _ _ h.av
  have hb : b ∈ Z ↔ b ∈ X := suppressShore_other _ _ _ _ h.bv
  have hv : v ∈ Z ↔ (if q = b then a else b) ∈ X := suppressShore_center _ _ _
  change e ∈ crossingCopies _ _ X ↔ suppressPathRenaming b q x y e ∈ crossingCopies ends F Z
  simp only [crossingCopies,mem_filter]
  by_cases hx : e = x
  · subst e
    by_cases hq : q = b
    · rw [show suppressPathRenaming b q x y x = y by simp [suppressPathRenaming,hq,Equiv.swap_apply_left]]
      rw [crosses_parallel_iff ends F b v Z y h.right_mem]
      simp [mem_erase,h.copies_ne,h.left_in,h.right_in,suppressPathEnds,CopyCrosses,hv,hb,hq,or_comm]
    · rw [show suppressPathRenaming b q x y x = x by simp [suppressPathRenaming,hq]]
      rw [crosses_parallel_iff ends F a v Z x h.left_mem]
      simp [mem_erase,h.copies_ne,h.left_in,suppressPathEnds,CopyCrosses,hv,ha,hq]
  · by_cases hy : e = y
    · subst e
      by_cases hq : q = b
      · rw [show suppressPathRenaming b q x y y = x by simp [suppressPathRenaming,hq,Equiv.swap_apply_right]]
        rw [crosses_parallel_iff ends F a v Z x h.left_mem]
        simp [CopyCrosses,hv,ha,hq]
      · rw [show suppressPathRenaming b q x y y = y by simp [suppressPathRenaming,hq]]
        rw [crosses_parallel_iff ends F b v Z y h.right_mem]
        simp [CopyCrosses,hv,hb,hq]
    · rw [suppress_rename_other b q x y e hx hy]
      simp only [suppressPathEnds,hx,ite_false]
      by_cases he : e ∈ F
      · have hn : ¬ Incident ends e v := fun hi => (h.only_at_center e he hi).elim hx hy
        have h1 : (ends e).1 ≠ v := fun heq => hn (Or.inl heq)
        have h2 : (ends e).2 ≠ v := fun heq => hn (Or.inr heq)
        have hCross : CopyCrosses Z (ends e) ↔ CopyCrosses X (ends e) := by
          unfold CopyCrosses
          have ha' := suppressShore_other X v (if q = b then a else b) (ends e).1 h1
          have hb' := suppressShore_other X v (if q = b then a else b) (ends e).2 h2
          change (ends e).1 ∈ Z ↔ _ at ha'
          change (ends e).2 ∈ Z ↔ _ at hb'
          rw [ha',hb']
        simp [mem_erase,hy,he,hCross]
      · simp [he]

/-- Suppressing a two-edge path with distinct neighbors preserves the
cut inequalities when the replacement copy carries the two old
endpoint labels. -/
theorem cutAdmissible_suppress_two_edge_path
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a v b : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (hAdm : CutAdmissible ends label F) :
    CutAdmissible (suppressPathEnds ends a b x) (suppressPathLabel label b x y) (F.erase y) := by
  intro X q l
  let Z := suppressPathShore X v (if q = b then a else b)
  let f := suppressPathRenaming b q x y
  have hCross := suppress_crossings_mem ends F a v b q x y h X
  have hCrossCount : (crossingCopies (suppressPathEnds ends a b x) (F.erase y) X).card =
      (crossingCopies ends F Z).card := by
    rw [← card_map f.toEmbedding]
    exact congrArg Finset.card (map_eq_of_mem_iff_of_equiv f _ _ hCross)
  by_cases hq : q = v
  · subst q
    have he : classCutCopies (suppressPathEnds ends a b x) (suppressPathLabel label b x y) (F.erase y) X v l =
        ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨⟨⟨hf,_⟩,hi⟩,_⟩ := mem_filter.mp he |>.imp (fun h => (mem_filter.mp h).imp
        (fun h => mem_filter.mp h) id) id
      exact suppress_center_isolated ends F a v b x y e h hf hi
    simp [he]
  · have hMember (e : E) :
        e ∈ classCutCopies (suppressPathEnds ends a b x) (suppressPathLabel label b x y) (F.erase y) X q l ↔
          f e ∈ classCutCopies ends label F Z q l := by
      unfold classCutCopies quotientIncidences
      simp only [mem_filter]
      by_cases he : e ∈ crossingCopies (suppressPathEnds ends a b x) (F.erase y) X
      · have hy : e ≠ y := (mem_erase.mp (mem_filter.mp he).1).1
        have he' : f e ∈ crossingCopies ends F Z := (hCross e).mp he
        simp only [he,he',true_and,suppress_inc_rename ends F a v b q x y e h hq hy,
          suppress_label_rename label b q x y e hy]
        rfl
      · have he' : f e ∉ crossingCopies ends F Z := fun he' => he ((hCross e).mpr he')
        simp [he,he']
    have hClass : (classCutCopies (suppressPathEnds ends a b x) (suppressPathLabel label b x y)
        (F.erase y) X q l).card = (classCutCopies ends label F Z q l).card := by
      rw [← card_map f.toEmbedding]
      exact congrArg Finset.card (map_eq_of_mem_iff_of_equiv f _ _ hMember)
    rw [hClass,hCrossCount]
    exact hAdm Z q l

/-- Degrees are unchanged at the surviving vertices and become zero
at the suppressed vertex. -/
theorem even_suppress_two_edge_path [Fintype Q]
    (ends : E → Q × Q) (F : Finset E) (a v b : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) :
    ∀ q, Even (quotientIncidences (suppressPathEnds ends a b x) (F.erase y) q).card := by
  intro q
  let Z := suppressPathShore {q} v (if q = b then a else b)
  let f := suppressPathRenaming b q x y
  have hEq : (crossingCopies (suppressPathEnds ends a b x) (F.erase y) {q}).card =
      (crossingCopies ends F Z).card := by
    rw [← card_map f.toEmbedding]
    exact congrArg Finset.card (map_eq_of_mem_iff_of_equiv f _ _
      (suppress_crossings_mem ends F a v b q x y h {q}))
  have hLoop' (e : E) (he : e ∈ F.erase y) :
      (suppressPathEnds ends a b x e).1 ≠ (suppressPathEnds ends a b x e).2 := by
    by_cases hx : e = x
    · simpa [suppressPathEnds,hx] using h.ab
    · simpa [suppressPathEnds,hx] using hLoop e (mem_erase.mp he).2
  rw [← crossingCopies_singleton_eq_incident _ _ q hLoop',hEq]
  exact even_crossingCopies ends F Z hLoop hEven

/-- Expand a circuit by restoring the second copy whenever it contains the first. -/
noncomputable def expandPathCopies (x y : E) (C : Finset E) : Finset E :=
  if x ∈ C then insert y C else C

private theorem expandPath_mem_other (x y e : E) (C : Finset E) (h : e ≠ y) :
    e ∈ expandPathCopies x y C ↔ e ∈ C := by
  by_cases hx : x ∈ C <;> simp [expandPathCopies,hx,h]

private theorem expandPath_mem_right (x y : E) (C : Finset E) (h : y ∉ C) :
    y ∈ expandPathCopies x y C ↔ x ∈ C := by
  by_cases hx : x ∈ C <;> simp [expandPathCopies,hx,h]

private theorem expandPath_subset
    (ends : E → Q × Q) (F : Finset E) (a v b : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (C : Finset E) (hC : C ⊆ F.erase y) :
    expandPathCopies x y C ⊆ F := by
  intro e he
  by_cases hy : e = y
  · simpa only [hy] using h.right_in
  · exact (mem_erase.mp (hC ((expandPath_mem_other x y e C hy).mp he))).2

private theorem expandPath_incidence_map
    (ends : E → Q × Q) (F : Finset E) (a v b q : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (C : Finset E) (hC : C ⊆ F.erase y) (hq : q ≠ v) :
    (quotientIncidences (suppressPathEnds ends a b x) C q).map (suppressPathRenaming b q x y).toEmbedding =
      quotientIncidences ends (expandPathCopies x y C) q := by
  apply map_eq_of_mem_iff_of_equiv
  intro e
  have hY : y ∉ C := fun he => (mem_erase.mp (hC he)).1 rfl
  rw [quotientIncidences,quotientIncidences,mem_filter,mem_filter]
  by_cases hy : e = y
  · subst e
    by_cases hb : q = b
    · subst q
      rw [show suppressPathRenaming b b x y y = x by simp [suppressPathRenaming,Equiv.swap_apply_right],
        h.left_inc]
      simp [hY,h.ab,h.bv.symm]
    · rw [show suppressPathRenaming b q x y y = y by simp [suppressPathRenaming,hb], h.right_inc]
      simp [hY,Ne.symm hb,Ne.symm hq]
  · rw [suppress_inc_rename ends F a v b q x y e h hq hy]
    have hn : e ∈ C ↔ suppressPathRenaming b q x y e ∈ expandPathCopies x y C := by
      by_cases hx : e = x
      · subst e
        by_cases hb : q = b
        · rw [show suppressPathRenaming b q x y x = y by simp [suppressPathRenaming,hb,Equiv.swap_apply_left],
            expandPath_mem_right x y C hY]
        · rw [show suppressPathRenaming b q x y x = x by simp [suppressPathRenaming,hb],
            expandPath_mem_other x y x C h.copies_ne]
      · rw [suppress_rename_other b q x y e hx hy,expandPath_mem_other x y e C hy]
    rw [hn]

private theorem expandPath_center_incidences
    (ends : E → Q × Q) (F : Finset E) (a v b : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (C : Finset E) (hC : C ⊆ F.erase y) :
    quotientIncidences ends (expandPathCopies x y C) v = if x ∈ C then {x,y} else ∅ := by
  have hSub := expandPath_subset ends F a v b x y h C hC
  have hY : y ∉ C := fun he => (mem_erase.mp (hC he)).1 rfl
  ext e
  rw [quotientIncidences,mem_filter]
  by_cases hx : x ∈ C
  · simp only [hx,ite_true,mem_insert,mem_singleton]
    constructor
    · exact fun he => h.only_at_center e (hSub he.1) he.2
    · rintro (he | he)
      · rw [he]
        exact ⟨(expandPath_mem_other x y x C h.copies_ne).mpr hx,(h.left_inc v).mpr (Or.inr rfl)⟩
      · rw [he]
        exact ⟨(expandPath_mem_right x y C hY).mpr hx,(h.right_inc v).mpr (Or.inr rfl)⟩
  · simp only [hx,ite_false,notMem_empty,iff_false]
    rintro ⟨he,hi⟩
    rcases h.only_at_center e (hSub he) hi with hxe | hye
    · exact hx ((expandPath_mem_other x y x C h.copies_ne).mp (hxe ▸ he))
    · exact hx ((expandPath_mem_right x y C hY).mp (hye ▸ he))

private theorem quotient_adj_of_parallel_copy
    (ends : E → Q × Q) (F C : Finset E) (a b : Q) (e : E)
    (he : e ∈ parallelBundle ends F a b) (hC : e ∈ C) (hne : a ≠ b) :
    (quotientCopySupport ends C).Adj a b := by
  rw [quotientCopySupport,fromEdgeSet_adj]
  refine ⟨⟨e,hC,?_⟩,hne⟩
  exact Sym2.mk_eq_mk_iff.mpr ((mem_parallelBundle ends F a b e).mp he).2

/-- A circuit of the suppressed graph lifts to a compatible circuit
when the two old labels at the internal vertex are different. -/
theorem compatible_circuit_expand_two_edge_path
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a v b : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y) (hTip : label v x ≠ label v y)
    (C : Finset E) (hC : C ⊆ F.erase y)
    (hCirc : IsQuotientCircuit (suppressPathEnds ends a b x) C)
    (hCompat : RespectsIncidenceClasses (suppressPathEnds ends a b x) (suppressPathLabel label b x y) C) :
    IsQuotientCircuit ends (expandPathCopies x y C) ∧
      RespectsIncidenceClasses ends label (expandPathCopies x y C) := by
  let A := expandPathCopies x y C
  let F' := suppressPathEnds ends a b x
  have hY : y ∉ C := fun he => (mem_erase.mp (hC he)).1 rfl
  have hContains : C ⊆ A := fun e he => (expandPath_mem_other x y e C (fun h => hY (h ▸ he))).mpr he
  have hMap (q : Q) (hq : q ≠ v) := expandPath_incidence_map ends F a v b q x y h C hC hq
  have hCentral := expandPath_center_incidences ends F a v b x y h C hC
  change quotientIncidences ends A v = _ at hCentral
  have hPath (hx : x ∈ C) : (quotientCopySupport ends A).Adj a v ∧
      (quotientCopySupport ends A).Adj b v :=
    ⟨quotient_adj_of_parallel_copy ends F A a v x h.left_mem (hContains hx) h.av,
      quotient_adj_of_parallel_copy ends F A b v y h.right_mem
        ((expandPath_mem_right x y C hY).mpr hx) h.bv⟩
  have hAdj (q r : Q) (hqr : (quotientCopySupport F' C).Adj q r) :
      (quotientCopySupport ends A).Reachable q r := by
    rw [quotientCopySupport,fromEdgeSet_adj] at hqr
    obtain ⟨⟨e,he,hPair⟩,hne⟩ := hqr
    by_cases hx : e = x
    · subst e
      have hPath' := hPath he
      have hEq : (a,b) = (q,r) ∨ (a,b) = (r,q) := by
        apply Sym2.mk_eq_mk_iff.mp
        simpa [F',suppressPathEnds] using hPair
      rcases hEq with hh | hh
      · rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
        exact hPath'.1.reachable.trans hPath'.2.reachable.symm
      · rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
        exact hPath'.2.reachable.trans hPath'.1.reachable.symm
    · apply SimpleGraph.Adj.reachable
      rw [quotientCopySupport,fromEdgeSet_adj]
      exact ⟨⟨e,hContains he,by simpa [F',suppressPathEnds,hx] using hPair⟩,hne⟩
  have hReach (q r : Q) (hr : (quotientCopySupport F' C).Reachable q r) :
      (quotientCopySupport ends A).Reachable q r := by
    have hWalk := (SimpleGraph.reachable_iff_reflTransGen q r).mp hr
    clear hr
    induction hWalk with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ hadj ih => exact ih.trans (hAdj _ _ hadj)
  have hActive (q : Q) (hq : q ≠ v) (ha : (quotientIncidences ends A q).Nonempty) :
      (quotientIncidences F' C q).Nonempty := by
    rw [← hMap q hq,Finset.map_nonempty] at ha
    exact ha
  have hAtA (hx : x ∈ C) : (quotientIncidences F' C a).Nonempty := by
    exact ⟨x,mem_filter.mpr ⟨hx,by simp [Incident,F',suppressPathEnds]⟩⟩
  have hUsed (hc : (quotientIncidences ends A v).Nonempty) : x ∈ C := by
    by_contra hn
    rw [hCentral,show (if x ∈ C then {x,y} else ∅ : Finset E) = ∅ by simp [hn]] at hc
    exact not_nonempty_empty hc
  refine ⟨⟨hCirc.1.mono hContains,?_,?_⟩,?_⟩
  · intro q hNon
    by_cases hq : q = v
    · subst q
      rw [hCentral,show (if x ∈ C then {x,y} else ∅ : Finset E) = {x,y} by simp [hUsed hNon],
        card_pair h.copies_ne]
    · rw [← hMap q hq,card_map]
      exact hCirc.2.1 q (hActive q hq hNon)
  · intro q r hq hr
    by_cases hqv : q = v <;> by_cases hrv : r = v
    · rw [hqv,hrv]
    · subst q
      have hx := hUsed hq
      exact (hPath hx).1.reachable.symm.trans (hReach a r (hCirc.2.2 a r (hAtA hx) (hActive r hrv hr)))
    · subst r
      have hx := hUsed hr
      exact (hReach q a (hCirc.2.2 q a (hActive q hqv hq) (hAtA hx))).trans (hPath hx).1.reachable
    · exact hReach q r (hCirc.2.2 q r (hActive q hqv hq) (hActive r hrv hr))
  · intro q e d he hd hLabel
    by_cases hq : q = v
    · subst q
      have hx := hUsed ⟨e,he⟩
      change e ∈ quotientIncidences ends A v at he
      change d ∈ quotientIncidences ends A v at hd
      simp only [hCentral,hx,ite_true,mem_insert,mem_singleton] at he hd
      rcases he with rfl | rfl <;> rcases hd with rfl | rfl
      · rfl
      · exact (hTip hLabel).elim
      · exact (hTip hLabel.symm).elim
      · rfl
    · rw [← hMap q hq] at he hd
      obtain ⟨p,hp,rfl⟩ := mem_map.mp he
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hd
      have hpY : p ≠ y := (mem_erase.mp (hC (mem_filter.mp hp).1)).1
      have hrY : r ≠ y := (mem_erase.mp (hC (mem_filter.mp hr).1)).1
      have hl : suppressPathLabel label b x y q p = suppressPathLabel label b x y q r := by
        rw [suppress_label_rename _ _ _ _ _ _ hpY,suppress_label_rename _ _ _ _ _ _ hrY]
        exact hLabel
      exact congrArg _ (hCompat q p r hp hr hl)

/-- An even cut-admissible quotient on at most four vertices decomposes
if it has a degree-two vertex whose two copies go to distinct neighbors. -/
theorem exists_compatible_decomposition_of_degree_two_path [Fintype Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a v b : Q) (x y : E)
    (h : QuotientTwoEdgePath ends F a v b x y)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  let A := F.erase y
  let S := (univ : Finset Q).erase v
  let ends' := suppressPathEnds ends a b x
  let label' := suppressPathLabel label b x y
  have hx : x ∈ A := mem_erase.mpr ⟨h.copies_ne,h.left_in⟩
  have hy : y ∉ A := notMem_erase _ _
  have hSupport (e : E) (he : e ∈ A) : (ends' e).1 ∈ S ∧ (ends' e).2 ∈ S := by
    have hn := suppress_center_isolated ends F a v b x y e h he
    exact ⟨mem_erase.mpr ⟨fun heq => hn (Or.inl heq),mem_univ _⟩,
      mem_erase.mpr ⟨fun heq => hn (Or.inr heq),mem_univ _⟩⟩
  have hOrder' : S.card ≤ 3 := by
    rw [show S = univ.erase v from rfl,card_erase_of_mem (mem_univ v),card_univ]
    omega
  have hLoop' (e : E) (he : e ∈ A) : (ends' e).1 ≠ (ends' e).2 := by
    by_cases heq : e = x
    · simpa [ends',suppressPathEnds,heq] using h.ab
    · simpa [ends',suppressPathEnds,heq] using hLoop e (mem_erase.mp he).2
  have hTip : label v x ≠ label v y := by
    intro heq
    have hInc : quotientIncidences ends F v = {x,y} := by
      have hI := expandPath_center_incidences ends F a v b x y h A Subset.rfl
      rw [expandPathCopies] at hI
      have hx' : x ∈ F.erase y := hx
      simp only [show A = F.erase y from rfl,hx',ite_true,insert_erase h.right_in] at hI
      exact hI
    have hClass : classCutCopies ends label F {v} v (label v x) = {x,y} := by
      unfold classCutCopies
      rw [crossingCopies_singleton_eq_incident ends F v hLoop,hInc]
      ext e
      simp only [quotientIncidences,mem_filter,mem_insert,mem_singleton]
      constructor
      · exact fun h => h.1.1
      · intro he
        rcases he with hh | hh
        · rw [hh]
          exact ⟨⟨Or.inl rfl,(h.left_inc v).mpr (Or.inr rfl)⟩,rfl⟩
        · rw [hh]
          exact ⟨⟨Or.inr rfl,(h.right_inc v).mpr (Or.inr rfl)⟩,heq.symm⟩
    have hB := hAdm {v} v (label v x)
    rw [hClass,crossingCopies_singleton_eq_incident ends F v hLoop,hInc,card_pair h.copies_ne] at hB
    omega
  obtain ⟨k,C,hC,hCover⟩ := exists_compatible_decomposition_on_small_support ends' label' A S
    hOrder' hSupport hLoop' (even_suppress_two_edge_path ends F a v b x y h hLoop hEven)
    (cutAdmissible_suppress_two_edge_path ends label F a v b x y h hAdm)
  refine ⟨k,fun j => expandPathCopies x y (C j),?_,?_⟩
  · intro j
    exact ⟨expandPath_subset ends F a v b x y h (C j) (hC j).1,
      compatible_circuit_expand_two_edge_path ends label F a v b x y h hTip (C j)
        (hC j).1 (hC j).2.1 (hC j).2.2⟩
  · intro e he
    by_cases heq : e = y
    · subst e
      obtain ⟨i,hi,hUnique⟩ := hCover x hx
      have hNot (j : Fin k) : y ∉ C j := fun hj => hy ((hC j).1 hj)
      exact ⟨i,(expandPath_mem_right x y (C i) (hNot i)).mpr hi,
        fun j hj => hUnique j ((expandPath_mem_right x y (C j) (hNot j)).mp hj)⟩
    · obtain ⟨i,hi,hUnique⟩ := hCover e (mem_erase.mpr ⟨heq,he⟩)
      exact ⟨i,(expandPath_mem_other x y e (C i) heq).mpr hi,
        fun j hj => hUnique j ((expandPath_mem_other x y e (C j) heq).mp hj)⟩

end OverfullWork.ChenShan
