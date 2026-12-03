module

public import OverfullWork.ChenShanThreeCopySquare

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

private theorem cycleFour_crossing_eq_union_of_two_bundles
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (hSupport : IsCycleFourSupport ends F)
    (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X)
    (i j : Fin 4) (hNe : i ≠ j) (hi : CopyCrosses X (i,i+1)) (hj : CopyCrosses X (j,j+1)) :
    crossingCopies ends F X = cycleFourBundle ends F i ∪ cycleFourBundle ends F j := by
  obtain ⟨q,rfl | rfl⟩ := hLocal
  · have hCases : ∀ i j q : Fin 4, i ≠ j →
        CopyCrosses {q} (i,i+1) → CopyCrosses {q} (j,j+1) →
          (i = q-1 ∧ j = q) ∨ (i = q ∧ j = q-1) := by
      simp only [CopyCrosses,mem_singleton]
      decide
    rw [crossingCopies_cycleFour_singleton ends F hSupport]
    rcases hCases i j q hNe hi hj with ⟨hi',hj'⟩ | ⟨hi',hj'⟩
    · rw [hi',hj']
    · rw [hi',hj',union_comm]
  · have hCases : ∀ i j q : Fin 4, i ≠ j →
        CopyCrosses {q,q+1} (i,i+1) → CopyCrosses {q,q+1} (j,j+1) →
          (i = q-1 ∧ j = q+1) ∨ (i = q+1 ∧ j = q-1) := by
      simp only [CopyCrosses,mem_insert,mem_singleton]
      decide
    rw [crossingCopies_cycleFour_adjacent_pair ends F hSupport]
    rcases hCases i j q hNe hi hj with ⟨hi',hj'⟩ | ⟨hi',hj'⟩
    · rw [hi',hj']
    · rw [hi',hj',union_comm]

set_option synthInstance.maxSize 256 in
private theorem cycleFour_exists_other_local_shore
    (i a j v : Fin 4) (hNe : i ≠ a) (hji : j ≠ i) (hja : j ≠ a)
    (hv : v = i ∨ v = i+1) (hva : v = a ∨ v = a+1) :
    ∃ X : Finset (Fin 4), IsCycleFourLocalShore X ∧ X ≠ {v} ∧
      CopyCrosses X (a,a+1) ∧ CopyCrosses X (j,j+1) := by
  have hFind : ∀ i a j v : Fin 4, i ≠ a → j ≠ i → j ≠ a →
      (v = i ∨ v = i+1) → (v = a ∨ v = a+1) →
      ∃ q : Fin 4,
        (q ≠ v ∧ CopyCrosses {q} (a,a+1) ∧ CopyCrosses {q} (j,j+1)) ∨
        (CopyCrosses {q,q+1} (a,a+1) ∧ CopyCrosses {q,q+1} (j,j+1)) := by
    simp only [CopyCrosses,mem_insert,mem_singleton]
    decide
  obtain ⟨q,⟨hq,ha,hj⟩ | ⟨ha,hj⟩⟩ := hFind i a j v hNe hji hja hv hva
  · exact ⟨{q},⟨q,Or.inl rfl⟩,fun h => hq (singleton_inj.mp h),ha,hj⟩
  · refine ⟨{q,q+1},⟨q,Or.inr rfl⟩,?_,ha,hj⟩
    intro h
    have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
    have hCard := congrArg Finset.card h
    rw [card_pair (hNext q),card_singleton] at hCard
    omega

private theorem cycleFour_partner_ne_own_neighbor
    (i a j v : Fin 4) (hNe : i ≠ a) (hij : i ≠ j)
    (hv : v = i ∨ v = i+1) (hva : v = a ∨ v = a+1)
    (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X) (hOther : X ≠ {v})
    (hi : CopyCrosses X (i,i+1)) (hj : CopyCrosses X (j,j+1)) :
    j ≠ a := by
  rintro rfl
  obtain ⟨q,rfl | rfl⟩ := hLocal
  · have hCommon : ∀ i j v q : Fin 4, i ≠ j →
        (v = i ∨ v = i+1) → (v = j ∨ v = j+1) →
        CopyCrosses {q} (i,i+1) → CopyCrosses {q} (j,j+1) → q = v := by
      simp only [CopyCrosses,mem_singleton]
      decide
    exact hOther (congrArg (fun q : Fin 4 => ({q} : Finset (Fin 4))) (hCommon i j v q hNe hv hva hi hj))
  · have hCommon : ∀ i j v q : Fin 4, i ≠ j →
        (v = i ∨ v = i+1) → (v = j ∨ v = j+1) →
        CopyCrosses {q,q+1} (i,i+1) → CopyCrosses {q,q+1} (j,j+1) → False := by
      simp only [CopyCrosses,mem_insert,mem_singleton]
      decide
    exact hCommon i j v q hij hv hva hi hj

private theorem classCutCopies_cycleFour_own_eq_filter
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (v : Fin 4) (l : L) :
    classCutCopies ends label F {v} v l =
      (crossingCopies ends F {v}).filter (fun e => label v e = l) := by
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨q,h | h⟩ := hSupport e he
    · simpa only [h] using hNext q
    · simpa only [h] using (hNext q).symm
  unfold classCutCopies
  rw [crossingCopies_singleton_eq_incident ends F v hLoop]
  have hFilter : quotientIncidences ends (quotientIncidences ends F v) v = quotientIncidences ends F v :=
    filter_eq_self.mpr (fun _ he => (mem_filter.mp he).2)
  rw [hFilter]

/-- Every external tight class on a local cut crossing a bundle
specifies a partner distinct from the two bundles at the class vertex. -/
private theorem cycleFour_external_mark_partner
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (i a v : Fin 4) (hNe : i ≠ a) (hv : v = i ∨ v = i+1) (hva : v = a ∨ v = a+1)
    (l : L) (hMark : CycleFourDigonMark ends label F i v l)
    (hNotOwn : 2 * (classCutCopies ends label F {v} v l).card ≠ (crossingCopies ends F {v}).card) :
    ∃ j : Fin 4, j ≠ i ∧ j ≠ a ∧
      2 * ((cycleFourBundle ends F i).filter (fun e => label v e = l)).card =
        (cycleFourBundle ends F i).card + (cycleFourBundle ends F j).card := by
  obtain ⟨X,hLocal,hCross,hTight⟩ := hMark
  have hOther : X ≠ {v} := fun h => hNotOwn (by simpa only [h] using hTight)
  have hFind : ∃ j : Fin 4, i ≠ j ∧ CopyCrosses X (j,j+1) := by
    obtain ⟨q,rfl | rfl⟩ := hLocal
    · have hCases : ∀ i q : Fin 4, CopyCrosses {q} (i,i+1) →
          ∃ j : Fin 4, i ≠ j ∧ CopyCrosses {q} (j,j+1) := by
        simp only [CopyCrosses,mem_singleton]
        decide
      exact hCases i q hCross
    · have hCases : ∀ i q : Fin 4, CopyCrosses {q,q+1} (i,i+1) →
          ∃ j : Fin 4, i ≠ j ∧ CopyCrosses {q,q+1} (j,j+1) := by
        simp only [CopyCrosses,mem_insert,mem_singleton]
        decide
      exact hCases i q hCross
  obtain ⟨j,hij,hj⟩ := hFind
  have hja := cycleFour_partner_ne_own_neighbor i a j v hNe hij hv hva X hLocal hOther hCross hj
  have hUnion := cycleFour_crossing_eq_union_of_two_bundles ends F hSupport X hLocal i j hij hCross hj
  rw [classCutCopies_cycleFour_local_eq_bundle_filter ends label F hSupport i v hv X hLocal hCross hOther,
    hUnion,card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i j hij)] at hTight
  exact ⟨j,hij.symm,hja,hTight⟩

/-- The caps on external cuts and on the own cut imply that two
distinct marks exhaust the bundle whenever all marked labels occur. -/
theorem cycleFour_digon_marks_supported_of_partner_caps
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (i a v : Fin 4) (hNe : i ≠ a) (hv : v = i ∨ v = i+1) (hva : v = a ∨ v = a+1)
    (hB : (cycleFourBundle ends F i).Nonempty)
    (hOcc : ∀ l, CycleFourDigonMark ends label F i v l → ∃ e ∈ cycleFourBundle ends F i, label v e = l)
    (hOwnCut : crossingCopies ends F {v} = cycleFourBundle ends F i ∪ cycleFourBundle ends F a) :
    SupportedBundleMarks (cycleFourBundle ends F i) (label v) (CycleFourDigonMark ends label F i v) := by
  let B := cycleFourBundle ends F i
  let A := cycleFourBundle ends F a
  let f := label v
  let T (l : L) := 2 * (classCutCopies ends label F {v} v l).card = (crossingCopies ends F {v}).card
  have hOwnLower (l : L) (hl : T l) (j : Fin 4) (hji : j ≠ i) (hja : j ≠ a) :
      B.card ≤ 2 * (B.filter (fun e => f e = l)).card + (cycleFourBundle ends F j).card := by
    obtain ⟨X,hX,hOther,ha,hj⟩ := cycleFour_exists_other_local_shore i a j v hNe hji hja hv hva
    have hBound := hAdm X v l
    rw [classCutCopies_cycleFour_local_eq_bundle_filter ends label F hSupport a v hva X hX ha hOther,
      cycleFour_crossing_eq_union_of_two_bundles ends F hSupport X hX a j hja.symm ha hj,
      card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport a j hja.symm)] at hBound
    change 2 * (A.filter (fun e => f e = l)).card ≤ A.card + _ at hBound
    have hT := hl
    change 2 * (classCutCopies ends label F {v} v l).card = _ at hT
    rw [classCutCopies_cycleFour_own_eq_filter ends label F hSupport,
      hOwnCut,filter_union,
      card_union_of_disjoint ((cycleFourBundle_disjoint ends F hSupport i a hNe).mono
        (filter_subset _ _) (filter_subset _ _)),
      card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i a hNe)] at hT
    change 2 * ((B.filter (fun e => f e = l)).card + (A.filter (fun e => f e = l)).card) =
      B.card + A.card at hT
    omega
  have hExternal (l : L) (hMark : CycleFourDigonMark ends label F i v l) (hNot : ¬ T l) :
      ∃ j : Fin 4, j ≠ i ∧ j ≠ a ∧
        2 * (B.filter (fun e => f e = l)).card = B.card + (cycleFourBundle ends F j).card :=
    cycleFour_external_mark_partner ends label F hSupport i a v hNe hv hva l hMark hNot
  refine supportedBundleMarks_of_exhaustion B f _ hB hOcc ?_
  intro l r hl hr hne e he
  by_contra! hn
  have hPart := card_label_pair_partition B f l r hne
  have hMore : 0 < (B.filter (fun d => f d ≠ l ∧ f d ≠ r)).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩
  by_cases hL : T l
  · by_cases hR : T r
    · let C := crossingCopies ends F {v}
      have hPartC := card_label_pair_partition C f l r hne
      have heC : e ∈ C := by
        change e ∈ crossingCopies ends F {v}
        rw [hOwnCut]
        exact mem_union_left _ he
      have hMoreC : 0 < (C.filter (fun d => f d ≠ l ∧ f d ≠ r)).card :=
        card_pos.mpr ⟨e,mem_filter.mpr ⟨heC,hn⟩⟩
      change 2 * (classCutCopies ends label F {v} v l).card = _ at hL
      change 2 * (classCutCopies ends label F {v} v r).card = _ at hR
      rw [classCutCopies_cycleFour_own_eq_filter ends label F hSupport] at hL hR
      change 2 * (C.filter (fun e => f e = l)).card = C.card at hL
      change 2 * (C.filter (fun e => f e = r)).card = C.card at hR
      omega
    · obtain ⟨j,hji,hja,hExt⟩ := hExternal r hr hR
      have hlower := hOwnLower l hL j hji hja
      omega
  · obtain ⟨j,hji,hja,hExt⟩ := hExternal l hl hL
    by_cases hR : T r
    · have hlower := hOwnLower r hR j hji hja
      omega
    · obtain ⟨k,_,_,hExt'⟩ := hExternal r hr hR
      omega

private theorem cycleFour_exists_local_shore_of_two_bundles (i j : Fin 4) (hNe : i ≠ j) :
    ∃ X : Finset (Fin 4), IsCycleFourLocalShore X ∧ CopyCrosses X (i,i+1) ∧
      CopyCrosses X (j,j+1) := by
  have hFind : ∀ i j : Fin 4, i ≠ j → ∃ q : Fin 4,
      (CopyCrosses {q} (i,i+1) ∧ CopyCrosses {q} (j,j+1)) ∨
      (CopyCrosses {q,q+1} (i,i+1) ∧ CopyCrosses {q,q+1} (j,j+1)) := by
    simp only [CopyCrosses,mem_insert,mem_singleton]
    decide
  obtain ⟨q,⟨hi,hj⟩ | ⟨hi,hj⟩⟩ := hFind i j hNe
  · exact ⟨{q},⟨q,Or.inl rfl⟩,hi,hj⟩
  · exact ⟨{q,q+1},⟨q,Or.inr rfl⟩,hi,hj⟩

/-- A bundle with a smaller partner has no constant endpoint label:
the cut crossing both bundles bounds every fiber below the larger size. -/
theorem cycleFourBundle_class_lt_of_smaller_bundle
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (i j v : Fin 4) (hSize : (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card)
    (hv : v = i ∨ v = i+1) (l : L) :
    ((cycleFourBundle ends F i).filter (fun e => label v e = l)).card < (cycleFourBundle ends F i).card := by
  have hNe : i ≠ j := fun h => (h ▸ hSize).false
  obtain ⟨X,hX,hi,hj⟩ := cycleFour_exists_local_shore_of_two_bundles i j hNe
  have hCut := cycleFour_crossing_eq_union_of_two_bundles ends F hSupport X hX i j hNe hi hj
  have hSub : (cycleFourBundle ends F i).filter (fun e => label v e = l) ⊆
      classCutCopies ends label F X v l := by
    intro e he
    obtain ⟨he,hl⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hCut.symm ▸ mem_union_left _ he,?_⟩,hl⟩
    exact (bundle_incident ends F i (i+1) e he v).mpr (hv.imp Eq.symm Eq.symm)
  have hBound := hAdm X v l
  rw [hCut,card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i j hNe)] at hBound
  have hLe := card_le_card hSub
  omega

/-- Every maximum-size bundle of a nonuniform admissible even square
contains a removable compatible digon. -/
theorem exists_removable_digon_of_maximum_cycleFourBundle
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (i : Fin 4)
    (hMax : ∀ j, (cycleFourBundle ends F j).card ≤ (cycleFourBundle ends F i).card)
    (hSmall : ∃ j, (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card) :
    ∃ D ⊆ cycleFourBundle ends F i, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  let B := cycleFourBundle ends F
  obtain ⟨a,ha⟩ := hSmall
  have hPositive : 0 < (B i).card := Nat.zero_lt_of_lt ha
  have hVar (v : Fin 4) (hv : v = i ∨ v = i+1) :
      ∃ e ∈ B i, ∃ f ∈ B i, label v e ≠ label v f := by
    obtain ⟨e,he⟩ := card_pos.mp hPositive
    by_contra! hAll
    have hStrict := cycleFourBundle_class_lt_of_smaller_bundle ends label F hSupport hAdm i a v ha hv (label v e)
    have hEq : (B i).filter (fun f => label v f = label v e) = B i :=
      filter_eq_self.mpr (fun f hf => hAll f hf e he)
    change ((B i).filter (fun f => label v f = label v e)).card < (B i).card at hStrict
    rw [hEq] at hStrict
    exact hStrict.false
  have hHits (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X) (hCross : CopyCrosses X (i,i+1))
      (v : Fin 4) (l : L)
      (hTight : 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card) :
      ∃ e ∈ B i, Incident ends e v ∧ label v e = l := by
    obtain ⟨j,hij,hCut⟩ := exists_partner_bundle_on_local_cut ends F hSupport i X hLocal hCross
    by_cases hj : (B j).card < (B i).card
    · exact tight_class_meets_cycleFourBundle_of_smaller_partner ends label F hSupport i j hij hj X hCut hTight
    have hEq : (B j).card = (B i).card := le_antisymm (hMax j) (Nat.le_of_not_gt hj)
    by_contra hNo
    have hSub : classCutCopies ends label F X v l ⊆ (B j).filter (fun e => label v e = l) := by
      intro e he
      obtain ⟨⟨he,hv⟩,hl⟩ := (mem_filter.mp he).imp (fun h => mem_filter.mp h) id
      rw [hCut,mem_union] at he
      exact mem_filter.mpr ⟨he.resolve_left (fun hi => hNo ⟨e,hi,hv,hl⟩),hl⟩
    have hCt := hTight
    rw [hCut,card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i j hij)] at hCt
    change 2 * (classCutCopies ends label F X v l).card = (B i).card + (B j).card at hCt
    have hPos : (classCutCopies ends label F X v l).Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := hPos
    have hv : Incident ends e v := (mem_filter.mp (mem_filter.mp he).1).2
    have hv' : v = j ∨ v = j+1 :=
      ((bundle_incident ends F j (j+1) e (mem_filter.mp (hSub he)).1 v).mp hv).imp Eq.symm Eq.symm
    have ha' : (B a).card < (B j).card := by rw [hEq]; exact ha
    have hStrict := cycleFourBundle_class_lt_of_smaller_bundle ends label F hSupport hAdm j a v ha' hv' l
    have hLe := card_le_card hSub
    change ((B j).filter (fun e => label v e = l)).card < (B j).card at hStrict
    omega
  have hOcc (v : Fin 4) (l : L) (h : CycleFourDigonMark ends label F i v l) :
      ∃ e ∈ B i, label v e = l := by
    obtain ⟨X,hLocal,hCross,hTight⟩ := h
    obtain ⟨e,he,_,hel⟩ := hHits X hLocal hCross v l hTight
    exact ⟨e,he,hel⟩
  have hPrev : ∀ q : Fin 4, q ≠ q-1 := by decide
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hStep : ∀ q : Fin 4, q-1+1 = q := by decide
  have hCancel : ∀ q : Fin 4, q+1-1 = q := by decide
  have hCutL : crossingCopies ends F {i} = B i ∪ B (i-1) := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,union_comm]
  have hCutR : crossingCopies ends F {i+1} = B i ∪ B (i+1) := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,hCancel]
  exact exists_removable_cycleFour_digon_of_supported_marks_of_cut_hits ends label F hSupport hAdm
    hEven i hHits (hVar i (Or.inl rfl)) (hVar (i+1) (Or.inr rfl))
    (cycleFour_digon_marks_supported_of_partner_caps ends label F hSupport hAdm i (i-1) i
      (hPrev i) (Or.inl rfl) (Or.inr (hStep i).symm) (card_pos.mp hPositive) (hOcc i) hCutL)
    (cycleFour_digon_marks_supported_of_partner_caps ends label F hSupport hAdm i (i+1) (i+1)
      (hNext i) (Or.inr rfl) (Or.inl rfl) (card_pos.mp hPositive) (hOcc (i+1)) hCutR)

/-- Every even cut-admissible square of bundles admits a compatible
circuit decomposition. Nonuniform instances lose a digon in a maximum
bundle, and the uniform theorem treats the remaining case. -/
theorem exists_compatible_decomposition_of_cycleFour
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  let size (j : Fin 4) := (cycleFourBundle ends F j).card
  obtain ⟨i,_,hMi⟩ := (univ : Finset (Fin 4)).exists_max_image size univ_nonempty
  have hMax (j : Fin 4) : size j ≤ size i := hMi j (mem_univ _)
  by_cases hUniform : ∀ j, size j = size i
  · exact exists_compatible_decomposition_of_uniform_cycleFour ends label F hSupport hAdm (size i) hUniform
  have hSmall : ∃ j, size j < size i := by
    push Not at hUniform
    obtain ⟨j,hj⟩ := hUniform
    exact ⟨j,lt_of_le_of_ne (hMax j) hj⟩
  obtain ⟨D,hD,_,hCirc,hCompat,hAdm'⟩ :=
    exists_removable_digon_of_maximum_cycleFourBundle ends label F hSupport hAdm hEven i hMax hSmall
  have hSub : D ⊆ F := fun e he => ((mem_parallelBundle ends F i (i+1) e).mp (hD he)).1
  have hSSub : F \ D ⊂ F := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    obtain ⟨e,he⟩ := hCirc.1
    intro h
    exact (mem_sdiff.mp (h.symm ▸ hSub he)).2 he
  obtain ⟨k,C,hC,hCover⟩ := ih (F \ D) hSSub (fun e he => hSupport e (mem_sdiff.mp he).1)
    hAdm' (even_sdiff_compatible_circuit ends F D hSub hEven hCirc)
  exact prepend_compatible_circuit ends label F D hSub hCirc hCompat k C hC hCover

end OverfullWork.ChenShan
