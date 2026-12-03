module

public import OverfullWork.ChenShanTwoWayTie

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E Q L : Type*}

/-- On at most four quotient vertices, each cut has a shore with at
most two vertices. Its complement tests the same incidence classes. -/
theorem cutAdmissible_iff_small_shores [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4) :
    CutAdmissible ends label F ↔
      ∀ X : Finset Q, X.card ≤ 2 → ∀ v l,
        2 * (classCutCopies ends label F X v l).card ≤ (crossingCopies ends F X).card := by
  refine ⟨fun h X _ => h X,?_⟩
  intro h X v l
  by_cases hx : X.card ≤ 2
  · exact h X hx v l
  · have hs : X.card + Xᶜ.card = Fintype.card Q := by simp
    have hc : Xᶜ.card ≤ 2 := by omega
    simpa only [classCutCopies,crossingCopies_compl ends F X] using h Xᶜ hc v l

/-- The three two-against-two cuts may all be represented by
shores containing one fixed vertex. -/
theorem cutAdmissible_iff_rooted_small_shores [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (root : Q)
    (hOrder : Fintype.card Q ≤ 4) :
    CutAdmissible ends label F ↔
      ∀ X : Finset Q, X.card ≤ 2 → (X.card = 2 → root ∈ X) → ∀ v l,
        2 * (classCutCopies ends label F X v l).card ≤ (crossingCopies ends F X).card := by
  refine ⟨fun h X _ _ => h X,?_⟩
  intro h
  apply (cutAdmissible_iff_small_shores ends label F hOrder).mpr
  intro X hx v l
  by_cases hr : X.card = 2 ∧ root ∉ X
  · have hs : X.card + Xᶜ.card = Fintype.card Q := by simp
    have hc : Xᶜ.card ≤ 2 := by obtain ⟨he,_⟩ := hr; omega
    simpa only [classCutCopies,crossingCopies_compl ends F X] using
      h Xᶜ hc (fun _ => mem_compl.mpr hr.2) v l
  · exact h X hx (fun he => by by_contra hn; exact hr ⟨he,hn⟩) v l

/-- The number of incidences in a shore is twice its internal copy
count plus its crossing copy count. -/
theorem shore_incidence_count_eq [DecidableEq Q]
    (ends : E → Q × Q) (F : Finset E) (X : Finset Q)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    (∑ q ∈ X,(quotientIncidences ends F q).card) =
      2 * (F.filter (fun e => (ends e).1 ∈ X ∧ (ends e).2 ∈ X)).card +
      (crossingCopies ends F X).card := by
  have hEach (e : E) (he : e ∈ F) :
      (∑ q ∈ X, if Incident ends e q then (1 : ℕ) else 0) =
        2 * (if (ends e).1 ∈ X ∧ (ends e).2 ∈ X then 1 else 0) +
        (if CopyCrosses X (ends e) then 1 else 0) := by
    rw [← card_filter]
    have hs : X.filter (fun q => Incident ends e q) = {(ends e).1,(ends e).2} ∩ X := by
      ext q
      rw [mem_filter,mem_inter,mem_insert,mem_singleton]
      unfold Incident
      grind
    rw [hs]
    by_cases ha : (ends e).1 ∈ X <;> by_cases hb : (ends e).2 ∈ X
    · have hi : ({(ends e).1,(ends e).2} : Finset Q) ∩ X = {(ends e).1,(ends e).2} :=
        inter_eq_left.mpr (by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
      rw [hi,card_pair (hLoop e he)]
      simp [CopyCrosses,ha,hb]
    · have hi : ({(ends e).1,(ends e).2} : Finset Q) ∩ X = {(ends e).1} := by
        ext q
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      simp [hi,CopyCrosses,ha,hb]
    · have hi : ({(ends e).1,(ends e).2} : Finset Q) ∩ X = {(ends e).2} := by
        ext q
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      simp [hi,CopyCrosses,ha,hb]
    · have hi : ({(ends e).1,(ends e).2} : Finset Q) ∩ X = ∅ := by
        ext q
        simp only [mem_inter,mem_insert,mem_singleton,notMem_empty]
        grind
      simp [hi,CopyCrosses,ha,hb]
  simp only [quotientIncidences,crossingCopies,card_filter]
  rw [sum_comm,sum_congr rfl hEach,sum_add_distrib,mul_sum]

/-- Every cut of an even quotient contains an even number of copies. -/
theorem even_crossingCopies [DecidableEq Q]
    (ends : E → Q × Q) (F : Finset E) (X : Finset Q)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) :
    Even (crossingCopies ends F X).card := by
  have hS : Even (∑ q ∈ X,(quotientIncidences ends F q).card) :=
    Finset.even_sum (fun q => (quotientIncidences ends F q).card) (fun q _ => hEven q)
  have h := shore_incidence_count_eq ends F X hLoop
  rw [h,Nat.even_iff] at hS
  rw [Nat.even_iff]
  omega

/-- A compatible family removes at most one copy from any cut class. -/
theorem compatible_classCutCopies_card_le_one
    (ends : E → Q × Q) (label : Q → E → L) (C : Finset E)
    (hCompat : RespectsIncidenceClasses ends label C) (X : Finset Q) (v : Q) (l : L) :
    (classCutCopies ends label C X v l).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  unfold classCutCopies at he hf
  obtain ⟨hei,hel⟩ := mem_filter.mp he
  obtain ⟨hfi,hfl⟩ := mem_filter.mp hf
  unfold quotientIncidences at hei hfi
  obtain ⟨hex,hev⟩ := mem_filter.mp hei
  obtain ⟨hfx,hfv⟩ := mem_filter.mp hfi
  apply hCompat v e f
  · exact mem_filter.mpr ⟨(mem_filter.mp hex).1,hev⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hfx).1,hfv⟩
  · exact hel.trans hfl.symm

/-- Exact deletion criterion for a compatible circuit on at most four
vertices. A two-copy loss requires hitting every tight class. A
four-copy loss requires positive slack in every class and a hit in
every class with slack two. -/
theorem cutAdmissible_sdiff_circuit_iff_of_order_le_four
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F C : Finset E)
    (hOrder : Fintype.card Q ≤ 4) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hC : C ⊆ F) (hCirc : IsQuotientCircuit ends C)
    (hCompat : RespectsIncidenceClasses ends label C)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    CutAdmissible ends label (F \ C) ↔
      ∀ X : Finset Q, X.card ≤ 2 → ∀ v l,
        ((crossingCopies ends C X).Nonempty →
          2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
          (crossingCopies ends C X).card = 2 ∧ (classCutCopies ends label C X v l).Nonempty) ∧
        ((crossingCopies ends C X).card = 4 →
          2 * (classCutCopies ends label F X v l).card + 2 = (crossingCopies ends F X).card →
          (classCutCopies ends label C X v l).Nonempty) := by
  have hLoopC (e : E) (he : e ∈ C) : (ends e).1 ≠ (ends e).2 := hLoop e (hC he)
  have hEvenC (v : Q) : Even (quotientIncidences ends C v).card := by
    by_cases h : (quotientIncidences ends C v).Nonempty
    · rw [hCirc.2.1 v h]
      decide
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      decide
  have hAtMost (X : Finset Q) : (crossingCopies ends C X).card ≤ 4 :=
    (card_le_card (filter_subset _ C)).trans
      ((quotient_circuit_card_le_order ends C hLoopC hCirc).trans hOrder)
  rw [cutAdmissible_iff_small_shores ends label (F \ C) hOrder]
  constructor
  · intro h X hX v l
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hC X v l
    have hLe := h X hX v l
    have hCev := Nat.even_iff.mp (even_crossingCopies ends C X hLoopC hEvenC)
    have hOne := compatible_classCutCopies_card_le_one ends label C hCompat X v l
    constructor
    · intro hNe ht
      have hp := card_pos.mpr hNe
      exact ⟨by omega,card_pos.mp (by omega)⟩
    · intro hFour ht
      exact card_pos.mp (by omega)
  · intro h X hX v l
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hC X v l
    have hOld := hAdm X v l
    have hCev := Nat.even_iff.mp (even_crossingCopies ends C X hLoopC hEvenC)
    have hFev := Nat.even_iff.mp (even_crossingCopies ends F X hLoop hEven)
    have hBound := hAtMost X
    obtain ⟨hTight,hNear⟩ := h X hX v l
    by_cases hCross : (crossingCopies ends C X).Nonempty
    · by_cases hZero : 2 * (classCutCopies ends label F X v l).card =
          (crossingCopies ends F X).card
      · obtain ⟨hTwo,hHit⟩ := hTight hCross hZero
        have hp := card_pos.mpr hHit
        omega
      · by_cases hTwo : 2 * (classCutCopies ends label F X v l).card + 2 =
            (crossingCopies ends F X).card
        · by_cases hFour : (crossingCopies ends C X).card = 4
          · have hp := card_pos.mpr (hNear hFour hTwo)
            omega
          · omega
        · omega
    · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hCross)
      omega

/-- A three-copy circuit can be removed exactly when it hits every
tight class on each cut it crosses. A nonempty crossing removes two
copies, so no further slack condition is needed. -/
theorem cutAdmissible_sdiff_triangle_iff [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F C : Finset E)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hC : C ⊆ F) (hCirc : IsQuotientCircuit ends C) (hThree : C.card = 3)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (hAdm : CutAdmissible ends label F) :
    CutAdmissible ends label (F \ C) ↔
      ∀ X : Finset Q, (crossingCopies ends C X).Nonempty → ∀ v l,
        2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
        (classCutCopies ends label C X v l).Nonempty := by
  have hEvenC (q : Q) : Even (quotientIncidences ends C q).card := by
    by_cases he : (quotientIncidences ends C q).Nonempty
    · rw [hCirc.2.1 q he]
      decide
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      decide
  have hLoss (X : Finset Q) (hPos : (crossingCopies ends C X).Nonempty) :
      (crossingCopies ends C X).card = 2 := by
    have hBound : (crossingCopies ends C X).card ≤ C.card := card_le_card (filter_subset _ _)
    have hParity := Nat.even_iff.mp (even_crossingCopies ends C X
      (fun e he => hLoop e (hC he)) hEvenC)
    have hp := card_pos.mpr hPos
    omega
  constructor
  · intro h X hCross v l hTight
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hC X v l
    have hAfter := h X v l
    have hTwo := hLoss X hCross
    exact card_pos.mp (by omega)
  · intro h X v l
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hC X v l
    have hBefore := hAdm X v l
    by_cases hCross : (crossingCopies ends C X).Nonempty
    · have hTwo := hLoss X hCross
      by_cases hTight : 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card
      · have hHit := card_pos.mpr (h X hCross v l hTight)
        omega
      · have hParity := Nat.even_iff.mp (even_crossingCopies ends F X hLoop hEven)
        omega
    · simp only [not_nonempty_iff_eq_empty.mp hCross,card_empty,add_zero] at hCut
      omega

/-- A four-copy loss can occur only across a balanced cut. The
entire circuit is then made up of crossing copies. -/
theorem four_copy_loss_is_balanced
    [Fintype Q] [DecidableEq Q] (ends : E → Q × Q) (C : Finset E) (X : Finset Q)
    (hOrder : Fintype.card Q ≤ 4) (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2)
    (hCirc : IsQuotientCircuit ends C) (hFour : (crossingCopies ends C X).card = 4) :
    X.card = 2 ∧ Xᶜ.card = 2 ∧ crossingCopies ends C X = C := by
  have hs : X.card + Xᶜ.card = Fintype.card Q := by simp
  have hLower (S : Finset Q) (hS : (crossingCopies ends C S).card = 4) : 2 ≤ S.card := by
    by_contra hn
    rcases S.eq_empty_or_nonempty with h | h
    · have hz : crossingCopies ends C S = ∅ := by simp [h,crossingCopies,CopyCrosses]
      rw [hz,card_empty] at hS
      omega
    · have hh : S.card = 1 := by have hp := card_pos.mpr h; omega
      obtain ⟨q,rfl⟩ := card_eq_one.mp hh
      rw [crossingCopies_singleton_eq_incident ends C q hLoop] at hS
      have hNe : (quotientIncidences ends C q).Nonempty := card_pos.mp (by omega)
      have hTwo := hCirc.2.1 q hNe
      omega
  have hX := hLower X hFour
  have hY := hLower Xᶜ (by rwa [crossingCopies_compl ends C X])
  have hSize := quotient_circuit_card_le_order ends C hLoop hCirc
  exact ⟨by omega,by omega,eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩

end OverfullWork.ChenShan
