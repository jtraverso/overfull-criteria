module

public import OverfullWork.ChenShanThreeCopySquare

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- If opposite bundles have equal sizes, checking all incidence classes
on singleton shores suffices. Consecutive-pair shores cross two equally
sized bundles and each vertex sees just one of them. -/
theorem cycleFour_cutAdmissible_iff_singletons_of_equal_opposite_sizes
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (hOpp : ∀ q : Fin 4, (cycleFourBundle ends F (q-1)).card =
      (cycleFourBundle ends F (q+1)).card) :
    CutAdmissible ends label F ↔
      ∀ q v l, 2 * (classCutCopies ends label F {q} v l).card ≤
        (crossingCopies ends F {q}).card := by
  refine ⟨fun h q => h {q},fun h => (cycleFour_cutAdmissible_iff_local ends label F hSupport).mpr ⟨h,?_⟩⟩
  intro q v l
  have hNe : ∀ q : Fin 4, q-1 ≠ q+1 := by decide
  rw [classCutCopies_cycleFour_adjacent_pair ends label F hSupport,
    crossingCopies_cycleFour_adjacent_pair ends F hSupport,
    card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hNe q))]
  have he := hOpp q
  split
  · have hb := card_le_card (filter_subset (fun e => label v e = l) (cycleFourBundle ends F (q-1)))
    omega
  · have hb := card_le_card (filter_subset (fun e => label v e = l) (cycleFourBundle ends F (q+1)))
    omega

private theorem square_class_le_own_class
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (X : Finset (Fin 4)) (v : Fin 4) (l : L) :
    (classCutCopies ends label F X v l).card ≤ (classCutCopies ends label F {v} v l).card := by
  apply card_le_card
  intro e he
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨j,h | h⟩ := hSupport e he
    · simpa only [h] using hNext j
    · simpa only [h] using (hNext j).symm
  unfold classCutCopies quotientIncidences at he ⊢
  obtain ⟨⟨hc,hv⟩,hl⟩ := mem_filter.mp he |>.imp (fun h => mem_filter.mp h) id
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hv⟩,hl⟩
  rw [crossingCopies_singleton_eq_incident ends F v hLoop]
  exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hv⟩

/-- A choice of one of the two larger opposite bundles admits an
individual removable digon. Its two adjacent bundles are smaller. -/
theorem exists_removable_cycleFour_digon_of_opposite_large_bundles
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i b : Fin 4) (m M : ℕ) (hLess : m < M) (hb : b = i ∨ b = i+2)
    (hSizes : ∀ j, (cycleFourBundle ends F j).card = if j = i ∨ j = i+2 then M else m) :
    ∃ D ⊆ cycleFourBundle ends F b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  let B := cycleFourBundle ends F
  let large (j : Fin 4) : Prop := j = i ∨ j = i+2
  have hPre : ∀ i q : Fin 4, (q-1 = i ∨ q-1 = i+2) ↔ ¬ (q = i ∨ q = i+2) := by decide
  have hSuc : ∀ i q : Fin 4, (q+1 = i ∨ q+1 = i+2) ↔ ¬ (q = i ∨ q = i+2) := by decide
  have hPrev : ∀ q : Fin 4, q ≠ q-1 := by decide
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hOpp : ∀ q : Fin 4, q-1 ≠ q+1 := by decide
  have hCancel : ∀ q : Fin 4, q+1-1 = q := by decide
  have hLarge (j : Fin 4) (hj : large j) : (B j).card = M := by
    change j = i ∨ j = i+2 at hj
    change (cycleFourBundle ends F j).card = M
    rw [hSizes]
    simp only [hj,ite_true]
  have hSmall (j : Fin 4) (hj : ¬ large j) : (B j).card = m := by
    change (cycleFourBundle ends F j).card = m
    rw [hSizes]
    simp [large] at hj
    simp [hj]
  have hMin (j : Fin 4) : m ≤ (B j).card := by
    by_cases h : large j
    · rw [hLarge j h]
      exact hLess.le
    · rw [hSmall j h]
  have hSizeL := hSmall (b-1) ((hPre i b).not.mpr (not_not_intro hb))
  have hSizeR := hSmall (b+1) ((hSuc i b).not.mpr (not_not_intro hb))
  have hCutL : crossingCopies ends F {b} = B b ∪ B (b-1) := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,union_comm]
  have hCutR : crossingCopies ends F {b+1} = B b ∪ B (b+1) := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,hCancel]
  have hSingleSize (q : Fin 4) : (crossingCopies ends F {q}).card = M+m := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,
      card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hPrev q).symm)]
    change (B (q-1)).card + (B q).card = _
    by_cases hq : large q
    · rw [hLarge q hq,hSmall (q-1) ((hPre i q).not.mpr (not_not_intro hq)),Nat.add_comm]
    · rw [hSmall q hq,hLarge (q-1) ((hPre i q).mpr hq)]
  have hHits (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X) (hCross : CopyCrosses X (b,b+1))
      (v : Fin 4) (l : L)
      (hTight : 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card) :
      ∃ e ∈ B b, Incident ends e v ∧ label v e = l := by
    obtain ⟨q,rfl | rfl⟩ := hLocal
    · have hCases : ∀ b q : Fin 4,
          CopyCrosses {q} (b,b+1) → q = b ∨ q = b+1 := by
        simp only [CopyCrosses,mem_singleton]
        decide
      rcases hCases b q hCross with h | h
      · subst q
        exact tight_class_meets_cycleFourBundle_of_smaller_partner ends label F hSupport b (b-1)
          (hPrev b) (by rw [hSizeL,hLarge b hb]; exact hLess) {b} hCutL hTight
      · subst q
        exact tight_class_meets_cycleFourBundle_of_smaller_partner ends label F hSupport b (b+1)
          (hNext b) (by rw [hSizeR,hLarge b hb]; exact hLess) {b+1} hCutR hTight
    · have hCases : ∀ b q : Fin 4,
          CopyCrosses {q,q+1} (b,b+1) → b = q-1 ∨ b = q+1 := by
        simp only [CopyCrosses,mem_insert,mem_singleton]
        decide
      have hBoth : large (q-1) ∧ large (q+1) := by
        rcases hCases b q hCross with h | h
        · refine ⟨h ▸ hb,(hSuc i q).mpr ?_⟩
          exact (hPre i q).mp (h ▸ hb)
        · refine ⟨(hPre i q).mpr ?_,h ▸ hb⟩
          exact (hSuc i q).mp (h ▸ hb)
      have hSize : (crossingCopies ends F {q,q+1}).card = M+M := by
        rw [crossingCopies_cycleFour_adjacent_pair ends F hSupport,
          card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport _ _ (hOpp q)),
          hLarge _ hBoth.1,hLarge _ hBoth.2]
      have hOwn := hAdm {v} v l
      have hLe := square_class_le_own_class ends label F hSupport {q,q+1} v l
      rw [hSingleSize] at hOwn
      omega
  have hOcc (v : Fin 4) (l : L) (h : CycleFourDigonMark ends label F b v l) :
      ∃ e ∈ B b, label v e = l := by
    obtain ⟨X,hX,hCross,hTight⟩ := h
    obtain ⟨e,he,_,hl⟩ := hHits X hX hCross v l hTight
    exact ⟨e,he,hl⟩
  have hl : (B (b-1)).card < (B b).card := by rw [hSizeL,hLarge b hb]; exact hLess
  have hr : (B (b+1)).card < (B b).card := by rw [hSizeR,hLarge b hb]; exact hLess
  apply exists_removable_cycleFour_digon_of_supported_marks_of_cut_hits ends label F hSupport hAdm hEven
    b hHits
  · exact cycleFourBundle_labels_vary_of_larger_neighbor ends label F hSupport hAdm b b (b-1)
      (Or.inl rfl) (hPrev b) hl hCutL
  · exact cycleFourBundle_labels_vary_of_larger_neighbor ends label F hSupport hAdm b (b+1) (b+1)
      (Or.inr rfl) (hNext b) hr hCutR
  · exact cycleFour_digon_marks_supported_of_cut_hits ends label F hSupport b b (b-1) (Or.inl rfl)
      (hPrev b) hl (hOcc b) (fun j _ => by rw [hSizeL]; exact hMin j) hCutL
  · exact cycleFour_digon_marks_supported_of_cut_hits ends label F hSupport b (b+1) (b+1) (Or.inr rfl)
      (hNext b) hr (hOcc (b+1)) (fun j _ => by rw [hSizeR]; exact hMin j) hCutR

/-- Remove a compatible digon from each of the two larger opposite
bundles simultaneously. The smaller bundles keep size m and the
two larger bundles have size M minus two in the admissible residual. -/
theorem exists_opposite_square_digon_pair
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m M : ℕ) (hLess : m < M)
    (hSizes : ∀ j, (cycleFourBundle ends F j).card = if j = i ∨ j = i+2 then M else m) :
    ∃ C ⊆ cycleFourBundle ends F i, ∃ D ⊆ cycleFourBundle ends F (i+2),
      C.card = 2 ∧ D.card = 2 ∧ IsQuotientCircuit ends C ∧ RespectsIncidenceClasses ends label C ∧
      IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
      CutAdmissible ends label (F \ (C ∪ D)) ∧
      ∀ j, (cycleFourBundle ends (F \ (C ∪ D)) j).card =
        if j = i ∨ j = i+2 then M-2 else m := by
  obtain ⟨C,hC,hTwoC,hCircC,hCompC,hAdmC⟩ :=
    exists_removable_cycleFour_digon_of_opposite_large_bundles ends label F hSupport hAdm hEven
      i i m M hLess (Or.inl rfl) hSizes
  obtain ⟨D,hD,hTwoD,hCircD,hCompD,hAdmD⟩ :=
    exists_removable_cycleFour_digon_of_opposite_large_bundles ends label F hSupport hAdm hEven
      i (i+2) m M hLess (Or.inr rfl) hSizes
  let A := F \ (C ∪ D)
  let B := cycleFourBundle ends F
  have hNe : ∀ i : Fin 4, i ≠ i+2 := by decide
  have hDis : Disjoint C D := (cycleFourBundle_disjoint ends F hSupport i (i+2) (hNe i)).mono hC hD
  have hSubC : C ⊆ F := fun e he => ((mem_parallelBundle ends F i (i+1) e).mp (hC he)).1
  have hSubD : D ⊆ F := fun e he => ((mem_parallelBundle ends F (i+2) (i+2+1) e).mp (hD he)).1
  have hDiff (s t : Finset E) : F \ (s ∪ t) = (F \ s) \ t := by
    ext e
    simp only [mem_sdiff,mem_union]
    tauto
  have hSupport' : IsCycleFourSupport ends A := fun e he => hSupport e (mem_sdiff.mp he).1
  have hBundle (j : Fin 4) : cycleFourBundle ends A j = (B j \ C) \ D := by
    ext e
    change e ∈ parallelBundle ends A j (j+1) ↔ e ∈ (parallelBundle ends F j (j+1) \ C) \ D
    simp only [A,mem_parallelBundle,mem_sdiff,mem_union]
    tauto
  have hSizeC : (B i).card = M := by change (cycleFourBundle ends F i).card = _; simp [hSizes]
  have hSizeD : (B (i+2)).card = M := by change (cycleFourBundle ends F (i+2)).card = _; simp [hSizes]
  have hSizeA (j : Fin 4) : (cycleFourBundle ends A j).card =
      if j = i ∨ j = i+2 then M-2 else m := by
    rw [hBundle]
    by_cases hji : j = i
    · subst j
      have hOnly : Disjoint (B i \ C) D :=
        (cycleFourBundle_disjoint ends F hSupport i (i+2) (hNe i)).mono sdiff_subset hD
      rw [sdiff_eq_self_of_disjoint hOnly,card_sdiff_of_subset hC,hSizeC,hTwoC]
      simp
    · have hOnly : Disjoint (B j) C :=
        (cycleFourBundle_disjoint ends F hSupport j i hji).mono_right hC
      rw [sdiff_eq_self_of_disjoint hOnly]
      by_cases hji' : j = i+2
      · subst j
        rw [card_sdiff_of_subset hD,hSizeD,hTwoD]
        simp
      · have hOnly' : Disjoint (B j) D :=
          (cycleFourBundle_disjoint ends F hSupport j (i+2) hji').mono_right hD
        rw [sdiff_eq_self_of_disjoint hOnly']
        change (cycleFourBundle ends F j).card = _
        rw [hSizes]
        simp [hji,hji']
  have hAlt : ∀ i q : Fin 4, (q-1 = i ∨ q-1 = i+2) ↔ (q+1 = i ∨ q+1 = i+2) := by decide
  have hOpp' (q : Fin 4) : (cycleFourBundle ends A (q-1)).card = (cycleFourBundle ends A (q+1)).card := by
    rw [hSizeA,hSizeA]
    simp only [hAlt i q]
  refine ⟨C,hC,D,hD,hTwoC,hTwoD,hCircC,hCompC,hCircD,hCompD,
    (cycleFour_cutAdmissible_iff_singletons_of_equal_opposite_sizes ends label A hSupport' hOpp').mpr ?_, hSizeA⟩
  intro q v l
  have hAtMostOne : ∀ i q : Fin 4,
      ¬ CopyCrosses {q} (i,i+1) ∨ ¬ CopyCrosses {q} (i+2,i+2+1) := by
    simp only [CopyCrosses,mem_singleton]
    decide
  have hKeep (s t : Finset E) (ht : t ⊆ F \ s) (hst : CutAdmissible ends label (F \ s))
      (hEq : crossingCopies ends t {q} = ∅) :
      2 * (classCutCopies ends label ((F \ s) \ t) {q} v l).card ≤
        (crossingCopies ends ((F \ s) \ t) {q}).card := by
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label (F \ s) t ht {q} v l
    have hOld := hst {q} v l
    simp only [hEq,card_empty,add_zero] at hCut
    omega
  rcases hAtMostOne i q with hNoC | hNoD
  · rw [show A = F \ (D ∪ C) by simp [A,union_comm],hDiff]
    refine hKeep D C ?_ hAdmD ?_
    · exact fun e he => mem_sdiff.mpr ⟨hSubC he,fun hd => Finset.disjoint_left.mp hDis he hd⟩
    · simp [crossingCopies_of_subset_cycleFourBundle ends F C i hC,hNoC]
  · rw [show A = F \ (C ∪ D) from rfl,hDiff]
    refine hKeep C D ?_ hAdmC ?_
    · exact fun e he => mem_sdiff.mpr ⟨hSubD he,fun hc => Finset.disjoint_left.mp hDis hc he⟩
    · simp [crossingCopies_of_subset_cycleFourBundle ends F D (i+2) hD,hNoD]

private theorem prepend_square_circuit
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F D : Finset E) (hD : D ⊆ F)
    (hCirc : IsQuotientCircuit ends D) (hCompat : RespectsIncidenceClasses ends label D)
    (k : ℕ) (C : Fin k → Finset E)
    (hC : ∀ j, C j ⊆ F \ D ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j))
    (hCover : ∀ e ∈ F \ D, ∃! j, e ∈ C j) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  simpa only [union_sdiff_of_subset hD] using combine_disjoint_compatible_decompositions ends label D
    (F \ D) disjoint_sdiff 1 k (fun _ => D) C (fun _ => ⟨Subset.rfl,hCirc,hCompat⟩) hC
    (fun e he => ⟨0,he,fun j _ => Subsingleton.elim j 0⟩) hCover

private theorem exists_compatible_decomposition_of_cycleFour_even_opposite_surplus
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m t : ℕ)
    (hSizes : ∀ j, (cycleFourBundle ends F j).card = if j = i ∨ j = i+2 then m+2*t else m) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction t generalizing F with
  | zero =>
    exact exists_compatible_decomposition_of_uniform_cycleFour ends label F hSupport hAdm m
      (fun j => by rw [hSizes]; split <;> omega)
  | succ t ih =>
    obtain ⟨C,hC,D,hD,_,_,hCircC,hCompC,hCircD,hCompD,hAdm',hSizes'⟩ :=
      exists_opposite_square_digon_pair ends label F hSupport hAdm hEven i m (m+2*(t+1))
        (by omega) hSizes
    have hNe : ∀ i : Fin 4, i ≠ i+2 := by decide
    have hDis : Disjoint C D := (cycleFourBundle_disjoint ends F hSupport i (i+2) (hNe i)).mono hC hD
    have hSubC : C ⊆ F := fun e he => ((mem_parallelBundle ends F i (i+1) e).mp (hC he)).1
    have hSubD : D ⊆ F \ C := by
      intro e he
      exact mem_sdiff.mpr ⟨((mem_parallelBundle ends F (i+2) (i+2+1) e).mp (hD he)).1,
        fun hc => Finset.disjoint_left.mp hDis hc he⟩
    have hDiff : F \ (C ∪ D) = (F \ C) \ D := by
      ext e
      simp only [mem_sdiff,mem_union]
      tauto
    have hEven' : ∀ q, Even (quotientIncidences ends (F \ (C ∪ D)) q).card := by
      rw [hDiff]
      exact even_sdiff_compatible_circuit ends (F \ C) D hSubD
        (even_sdiff_compatible_circuit ends F C hSubC hEven hCircC) hCircD
    obtain ⟨k,G,hG,hCover⟩ := ih (F \ (C ∪ D))
      (fun e he => hSupport e (mem_sdiff.mp he).1) hAdm' hEven'
      (fun j => by rw [hSizes']; split <;> omega)
    rw [hDiff] at hG hCover
    obtain ⟨k',G',hG',hCover'⟩ := prepend_square_circuit ends label (F \ C) D hSubD
      hCircD hCompD k G hG hCover
    exact prepend_square_circuit ends label F C hSubC hCircC hCompC k' G' hG' hCover'

/-- An even cut-admissible square with equal sizes on opposite bundles
admits a compatible circuit decomposition. -/
theorem exists_compatible_decomposition_of_cycleFour_equal_opposite_sizes
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m M : ℕ) (hOrder : m ≤ M)
    (hSizes : ∀ j, (cycleFourBundle ends F j).card = if j = i ∨ j = i+2 then M else m) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  have hPrev : ∀ i : Fin 4, ¬ (i-1 = i ∨ i-1 = i+2) := by decide
  have hSameParity := cycleFourBundle_adjacent_parity ends F hSupport hEven i
  have hm : (cycleFourBundle ends F (i-1)).card = m := by
    rw [hSizes]
    simp only [hPrev i,ite_false]
  have hM : (cycleFourBundle ends F i).card = M := by simp [hSizes]
  rw [hm,hM] at hSameParity
  have hGap : Even (M-m) := by rw [Nat.even_iff]; omega
  obtain ⟨t,ht⟩ := hGap
  have hEq : M = m+2*t := by omega
  exact exists_compatible_decomposition_of_cycleFour_even_opposite_surplus ends label F hSupport hAdm
    hEven i m t (by simpa only [hEq] using hSizes)

/-- Two minimum-size opposite bundles suffice for a compatible
decomposition, even when the other two bundles have different sizes. -/
theorem exists_compatible_decomposition_of_cycleFour_opposite_minima
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m M N : ℕ) (hLow : m ≤ M) (hHigh : M ≤ N)
    (hSizes : ∀ j, (cycleFourBundle ends F j).card =
      if j = i then N else if j = i+2 then M else m) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  have hNe : ∀ q : Fin 4, q+2 ≠ q := by decide
  have hNext : ∀ q : Fin 4, q+1 ≠ q := by decide
  have hTurn : ∀ q : Fin 4, q+1 ≠ q+2 := by decide
  have hPrevTurn : ∀ q : Fin 4, q-1 ≠ q+2 := by decide
  have hStep : ∀ q : Fin 4, q+1-1 = q := by decide
  have hStep' : ∀ q : Fin 4, q+2-1 = q+1 := by decide
  have hParity := cycleFourBundle_adjacent_parity ends F hSupport hEven (i+1)
  have hParity' := cycleFourBundle_adjacent_parity ends F hSupport hEven (i+2)
  rw [hStep] at hParity
  rw [hStep'] at hParity'
  rw [hSizes i,hSizes (i+1)] at hParity
  rw [hSizes (i+1),hSizes (i+2)] at hParity'
  simp only [ite_true,ite_false, hNe i,hNext i,hTurn i] at hParity hParity'
  have hGap : Even (N-M) := by rw [Nat.even_iff]; omega
  obtain ⟨t,ht⟩ := hGap
  have hEq : N = M+2*t := by omega
  let size (j : Fin 4) := if j = i+2 then M else m
  have hOther (j : Fin 4) (hj : j ≠ i) : (cycleFourBundle ends F j).card = size j := by
    simp only [hSizes,hj,ite_false,size]
  have hSizeL : size (i-1) = m := by simp [size,hPrevTurn i]
  have hSizeR : size (i+1) = m := by simp [size,hTurn i]
  have hAtLeast (j : Fin 4) : m ≤ size j := by
    dsimp only [size]
    split
    · exact hLow
    · exact le_rfl
  apply exists_compatible_decomposition_of_cycleFour_peel_largest ends label F hSupport hAdm hEven
    i M t (by rw [hSizes]; simpa using hEq) size hOther
  · intro j _
    dsimp only [size]
    split
    · exact le_rfl
    · exact hLow
  · intro j _
    rw [hSizeL]
    exact hAtLeast j
  · intro j _
    rw [hSizeR]
    exact hAtLeast j
  · intro A hA hAdmA hEvenA hi hSizeA
    have hSupportA : IsCycleFourSupport ends A := fun e he => hSupport e (hA he)
    apply exists_compatible_decomposition_of_cycleFour_equal_opposite_sizes ends label A hSupportA
      hAdmA hEvenA i m M hLow
    intro j
    by_cases hj : j = i
    · simp [hj,hi]
    · rw [hSizeA j hj]
      simp [size,hj]

end OverfullWork.ChenShan
