module

public import OverfullWork.ChenShanUniformCycleFour

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- When a shore separates the ends of a bundle, it crosses all of
the selected copies in that bundle. Otherwise it crosses none. -/
theorem crossingCopies_of_subset_cycleFourBundle
    (ends : E → Fin 4 × Fin 4) (F D : Finset E) (i : Fin 4)
    (hD : D ⊆ cycleFourBundle ends F i) (X : Finset (Fin 4)) :
    crossingCopies ends D X = if CopyCrosses X (i,i+1) then D else ∅ := by
  have hCross (e : E) (he : e ∈ D) : CopyCrosses X (ends e) ↔ CopyCrosses X (i,i+1) := by
    rcases ((mem_parallelBundle ends F i (i+1) e).mp (hD he)).2 with h | h
    · rw [h]
    · simp only [h,CopyCrosses,or_comm]
  by_cases h : CopyCrosses X (i,i+1)
  · simpa only [h,ite_true,crossingCopies] using
      (filter_eq_self.mpr fun e he => (hCross e he).mpr h)
  · simp only [h,ite_false,crossingCopies]
    exact filter_eq_empty_iff.mpr fun e he hc => h ((hCross e he).mp hc)

/-- A singleton shore or a shore of two consecutive vertices. -/
def IsCycleFourLocalShore (X : Finset (Fin 4)) : Prop :=
  ∃ q : Fin 4, X = {q} ∨ X = {q,q+1}

/-- A local shore crossing a given bundle crosses exactly one other bundle. -/
theorem exists_partner_bundle_on_local_cut
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (hSupport : IsCycleFourSupport ends F)
    (i : Fin 4) (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X)
    (hCross : CopyCrosses X (i,i+1)) :
    ∃ j : Fin 4, i ≠ j ∧
      crossingCopies ends F X = cycleFourBundle ends F i ∪ cycleFourBundle ends F j := by
  have hPrev : ∀ q : Fin 4, q-1 ≠ q := by decide
  have hOpp : ∀ q : Fin 4, q-1 ≠ q+1 := by decide
  obtain ⟨q,rfl | rfl⟩ := hLocal
  · have hIndex : ∀ i q : Fin 4,
        CopyCrosses {q} (i,i+1) → i = q-1 ∨ i = q := by
      simp only [CopyCrosses,mem_singleton]
      decide
    rw [crossingCopies_cycleFour_singleton ends F hSupport]
    rcases hIndex i q hCross with hi | hi
    · rw [hi]
      exact ⟨q,hPrev q,rfl⟩
    · rw [hi]
      exact ⟨q-1,(hPrev q).symm,union_comm _ _⟩
  · have hIndex : ∀ i q : Fin 4,
        CopyCrosses {q,q+1} (i,i+1) → i = q-1 ∨ i = q+1 := by
      simp only [CopyCrosses,mem_insert,mem_singleton]
      decide
    rw [crossingCopies_cycleFour_adjacent_pair ends F hSupport]
    rcases hIndex i q hCross with hi | hi
    · rw [hi]
      exact ⟨q+1,hOpp q,rfl⟩
    · rw [hi]
      exact ⟨q-1,(hOpp q).symm,union_comm _ _⟩

/-- A digon in any square bundle can be removed exactly when it meets
every tight class on the local cuts separating its endpoints. -/
theorem cycleFour_cutAdmissible_sdiff_digon_iff
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F D : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (hD : D ⊆ cycleFourBundle ends F i) (hTwo : D.card = 2) :
    CutAdmissible ends label (F \ D) ↔
      ∀ X : Finset (Fin 4), IsCycleFourLocalShore X → CopyCrosses X (i,i+1) → ∀ v l,
        2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
        (classCutCopies ends label D X v l).Nonempty := by
  have hSub : D ⊆ F := fun e he => ((mem_parallelBundle ends F i (i+1) e).mp (hD he)).1
  have hNext : ∀ j : Fin 4, j ≠ j+1 := by decide
  have hLoop (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
    obtain ⟨j,h | h⟩ := hSupport e he
    · simpa only [h] using hNext j
    · simpa only [h] using (hNext j).symm
  have hCheck (X : Finset (Fin 4)) (hLoss : (crossingCopies ends D X).card = 2)
      (v : Fin 4) (l : L) :
      2 * (classCutCopies ends label (F \ D) X v l).card ≤ (crossingCopies ends (F \ D) X).card ↔
        (2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
          (classCutCopies ends label D X v l).Nonempty) := by
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F D hSub X v l
    have hOld := hAdm X v l
    have hParity := Nat.even_iff.mp (even_crossingCopies ends F X hLoop hEven)
    rw [← card_pos]
    omega
  constructor
  · intro h X _ hX v l
    apply (hCheck X _ v l).mp (h X v l)
    simp [crossingCopies_of_subset_cycleFourBundle ends F D i hD, hX, hTwo]
  · intro h
    have hRest : IsCycleFourSupport ends (F \ D) :=
      fun e he => hSupport e (mem_sdiff.mp he).1
    apply (cycleFour_cutAdmissible_iff_local ends label (F \ D) hRest).mpr
    have hLocal (X : Finset (Fin 4)) (hShore : IsCycleFourLocalShore X) (v : Fin 4) (l : L) :
        2 * (classCutCopies ends label (F \ D) X v l).card ≤
          (crossingCopies ends (F \ D) X).card := by
      by_cases hX : CopyCrosses X (i,i+1)
      · have hLoss : (crossingCopies ends D X).card = 2 := by
          simp [crossingCopies_of_subset_cycleFourBundle ends F D i hD, hX, hTwo]
        exact (hCheck X hLoss v l).mpr (h X hShore hX v l)
      · obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F D hSub X v l
        simp [crossingCopies_of_subset_cycleFourBundle ends F D i hD, hX] at hCut
        have hOld := hAdm X v l
        omega
    exact ⟨fun q => hLocal {q} ⟨q,Or.inl rfl⟩,fun q => hLocal {q,q+1} ⟨q,Or.inr rfl⟩⟩

/-- On a cut crossing a pair of bundles, every tight class meets the
larger of the two when their sizes differ. -/
theorem tight_class_meets_cycleFourBundle_of_smaller_partner
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i : Fin 4)
    (j : Fin 4) (hij : i ≠ j)
    (hSmaller : (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card)
    (X : Finset (Fin 4))
    (hCut : crossingCopies ends F X = cycleFourBundle ends F i ∪ cycleFourBundle ends F j)
    (hTight : 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card) :
    ∃ e ∈ cycleFourBundle ends F i, Incident ends e v ∧ label v e = l := by
  by_contra hNoCopy
  have hSub : classCutCopies ends label F X v l ⊆ cycleFourBundle ends F j := by
    intro e he
    unfold classCutCopies quotientIncidences at he
    obtain ⟨he,hl⟩ := mem_filter.mp he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    rw [hCut,mem_union] at he
    exact he.resolve_left (fun hi => hNoCopy ⟨e,hi,hv,hl⟩)
  have hClass := card_le_card hSub
  rw [hCut,card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i j hij)] at hTight
  omega

/-- A tight class on a local cut through a strictly largest bundle
must contain a copy in that bundle. In particular its vertex is one
of the two endpoints. -/
theorem tight_class_meets_strictly_largest_cycleFourBundle
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i : Fin 4)
    (hLargest : ∀ j ≠ i, (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card)
    (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X)
    (hCross : CopyCrosses X (i,i+1)) (v : Fin 4) (l : L)
    (hTight : 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card) :
    ∃ e ∈ cycleFourBundle ends F i, Incident ends e v ∧ label v e = l := by
  obtain ⟨j,hij,hCut⟩ := exists_partner_bundle_on_local_cut ends F hSupport i X hLocal hCross
  exact tight_class_meets_cycleFourBundle_of_smaller_partner ends label F hSupport i j hij
    (hLargest j hij.symm) X hCut hTight

/-- Labels that a digon in a square bundle has to cover on local cuts. -/
def CycleFourDigonMark
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (i v : Fin 4) (l : L) : Prop :=
  ∃ X : Finset (Fin 4), IsCycleFourLocalShore X ∧ CopyCrosses X (i,i+1) ∧
    2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card

/-- Away from the singleton shore of its own vertex, a class at an
endpoint of the chosen bundle is counted entirely in that bundle. -/
theorem classCutCopies_cycleFour_local_eq_bundle_filter
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (i v : Fin 4) (hEnd : v = i ∨ v = i+1)
    (X : Finset (Fin 4)) (hLocal : IsCycleFourLocalShore X)
    (hCross : CopyCrosses X (i,i+1)) (hOther : X ≠ {v}) (l : L) :
    classCutCopies ends label F X v l =
      (cycleFourBundle ends F i).filter (fun e => label v e = l) := by
  obtain ⟨j,hij,hCut⟩ := exists_partner_bundle_on_local_cut ends F hSupport i X hLocal hCross
  have hDisj (e : E) (he : e ∈ cycleFourBundle ends F j)
      (hx : e ∈ crossingCopies ends F X) : ¬ Incident ends e v := by
    have hj : CopyCrosses X (j,j+1) := by
      have hc := (mem_filter.mp hx).2
      rcases ((mem_parallelBundle ends F j (j+1) e).mp he).2 with h | h
      · simpa only [h] using hc
      · simpa only [h,CopyCrosses,or_comm] using hc
    intro hv
    have hv' := ((bundle_incident ends F j (j+1) e he v).mp hv).imp Eq.symm Eq.symm
    obtain ⟨q,rfl | rfl⟩ := hLocal
    · have hCases : ∀ i j q v : Fin 4, i ≠ j →
          CopyCrosses {q} (i,i+1) → CopyCrosses {q} (j,j+1) →
          (v = i ∨ v = i+1) → (v = j ∨ v = j+1) → q = v := by
        simp only [CopyCrosses,mem_singleton]
        decide
      exact hOther (congrArg (fun x : Fin 4 => ({x} : Finset (Fin 4))) (hCases i j q v hij hCross hj hEnd hv'))
    · have hCases : ∀ i j q v : Fin 4, i ≠ j →
          CopyCrosses {q,q+1} (i,i+1) → CopyCrosses {q,q+1} (j,j+1) →
          (v = i ∨ v = i+1) → (v = j ∨ v = j+1) → False := by
        simp only [CopyCrosses,mem_insert,mem_singleton]
        decide
      exact hCases i j q v hij hCross hj hEnd hv'
  ext e
  unfold classCutCopies quotientIncidences
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hx,hv⟩,hl⟩
    have hB := hx
    rw [hCut,mem_union] at hB
    exact ⟨hB.resolve_right (fun hj => hDisj e hj hx hv),hl⟩
  · rintro ⟨he,hl⟩
    exact ⟨⟨hCut.symm ▸ mem_union_left _ he,
      (bundle_incident ends F i (i+1) e he v).mpr (hEnd.imp Eq.symm Eq.symm)⟩,hl⟩

/-- If every marked label occurs in the bundle, a smaller own neighbor
of minimum size ensures that the marked labels can be covered in a digon. -/
theorem cycleFour_digon_marks_supported_of_cut_hits
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (i v a : Fin 4) (hEnd : v = i ∨ v = i+1) (hia : i ≠ a)
    (hLarge : (cycleFourBundle ends F a).card < (cycleFourBundle ends F i).card)
    (hHits : ∀ l, CycleFourDigonMark ends label F i v l → ∃ e ∈ cycleFourBundle ends F i, label v e = l)
    (hMin : ∀ j ≠ i, (cycleFourBundle ends F a).card ≤ (cycleFourBundle ends F j).card)
    (hOwnCut : crossingCopies ends F {v} = cycleFourBundle ends F i ∪ cycleFourBundle ends F a) :
    SupportedBundleMarks (cycleFourBundle ends F i) (label v) (CycleFourDigonMark ends label F i v) := by
  let B := cycleFourBundle ends F i
  let A := cycleFourBundle ends F a
  let fiber (l : L) := (B.filter (fun e => label v e = l)).card
  let T (l : L) := 2 * (classCutCopies ends label F {v} v l).card =
    (crossingCopies ends F {v}).card
  have hSize : (crossingCopies ends F {v}).card = B.card + A.card := by
    rw [hOwnCut,card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i a hia)]
  have hOtherBound (l : L) (hNot : ¬ T l) (hMark : CycleFourDigonMark ends label F i v l) :
      B.card + A.card ≤ 2 * fiber l := by
    obtain ⟨X,hLocal,hCross,hTight⟩ := hMark
    have hOther : X ≠ {v} := fun h => hNot (by simpa only [h] using hTight)
    obtain ⟨j,hij,hCut⟩ := exists_partner_bundle_on_local_cut ends F hSupport i X hLocal hCross
    have hSizej : A.card ≤ (cycleFourBundle ends F j).card := hMin j hij.symm
    rw [classCutCopies_cycleFour_local_eq_bundle_filter ends label F hSupport i v hEnd
      X hLocal hCross hOther, hCut,
      card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i j hij)] at hTight
    change 2 * fiber l = B.card + (cycleFourBundle ends F j).card at hTight
    omega
  have hOwnBound (l : L) (hT : T l) : B.card ≤ 2 * fiber l + A.card := by
    have hSub : classCutCopies ends label F {v} v l ⊆
        B.filter (fun e => label v e = l) ∪ A := by
      intro e he
      unfold classCutCopies quotientIncidences at he
      obtain ⟨he,hl⟩ := mem_filter.mp he
      have hx := (mem_filter.mp he).1
      rw [hOwnCut,mem_union] at hx
      exact mem_union.mpr (hx.imp (fun hb => mem_filter.mpr ⟨hb,hl⟩) id)
    have hLe := (card_le_card hSub).trans (card_union_le _ _)
    change 2 * (classCutCopies ends label F {v} v l).card = _ at hT
    rw [hSize] at hT
    change (classCutCopies ends label F {v} v l).card ≤ fiber l + A.card at hLe
    omega
  have hPos : B.Nonempty := card_pos.mp (by change A.card < B.card at hLarge; omega)
  refine supportedBundleMarks_of_exhaustion B (label v) _ hPos hHits ?_
  intro l m hl hm hNe e he
  by_contra! hOutside
  have hPart := card_label_pair_partition B (label v) l m hNe
  have hPos' : 0 < (B.filter (fun x => label v x ≠ l ∧ label v x ≠ m)).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hOutside⟩⟩
  change fiber l + fiber m + _ = B.card at hPart
  by_cases hL : T l
  · by_cases hM : T m
    · let C := crossingCopies ends F {v}
      let CL := classCutCopies ends label F {v} v l
      let CM := classCutCopies ends label F {v} v m
      have hEq : CL = C.filter (fun x => label v x = l) ∧
          CM = C.filter (fun x => label v x = m) := by
        have hLoop (d : E) (hd : d ∈ F) : (ends d).1 ≠ (ends d).2 := by
          have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
          obtain ⟨q,h | h⟩ := hSupport d hd
          · simpa only [h] using hNext q
          · simpa only [h] using (hNext q).symm
        have hIdem : quotientIncidences ends C v = C := by
          change quotientIncidences ends (crossingCopies ends F {v}) v = crossingCopies ends F {v}
          rw [crossingCopies_singleton_eq_incident ends F v hLoop]
          exact filter_eq_self.mpr (fun _ hx => (mem_filter.mp hx).2)
        unfold CL CM classCutCopies
        change (quotientIncidences ends C v).filter _ = _ ∧
          (quotientIncidences ends C v).filter _ = _
        rw [hIdem]
        exact ⟨rfl,rfl⟩
      have hCPart := card_label_pair_partition C (label v) l m hNe
      rw [← hEq.1,← hEq.2] at hCPart
      have hCe : e ∈ C := by
        change e ∈ crossingCopies ends F {v}
        rw [hOwnCut]
        exact mem_union_left _ he
      have hMore : 0 < (C.filter (fun x => label v x ≠ l ∧ label v x ≠ m)).card :=
        card_pos.mpr ⟨e,mem_filter.mpr ⟨hCe,hOutside⟩⟩
      change 2 * CL.card = C.card at hL
      change 2 * CM.card = C.card at hM
      omega
    · have h1 := hOwnBound l hL
      have h2 := hOtherBound m hM hm
      omega
  · have h1 := hOtherBound l hL hl
    by_cases hM : T m
    · have h2 := hOwnBound m hM
      omega
    · have h2 := hOtherBound m hM hm
      omega

/-- If the bundle paired with the chosen bundle at its own endpoint
has minimum size among the other bundles, any two distinct marks at the
endpoint exhaust the labels on the chosen bundle. -/
theorem cycleFour_digon_marks_supported_of_minimal_neighbor
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (i v a : Fin 4) (hEnd : v = i ∨ v = i+1) (hia : i ≠ a)
    (hLargest : ∀ j ≠ i, (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card)
    (hMin : ∀ j ≠ i, (cycleFourBundle ends F a).card ≤ (cycleFourBundle ends F j).card)
    (hOwnCut : crossingCopies ends F {v} = cycleFourBundle ends F i ∪ cycleFourBundle ends F a) :
    SupportedBundleMarks (cycleFourBundle ends F i) (label v) (CycleFourDigonMark ends label F i v) := by
  apply cycleFour_digon_marks_supported_of_cut_hits ends label F hSupport i v a hEnd hia
    (hLargest a hia.symm) ?_ hMin hOwnCut
  rintro l ⟨X,hLocal,hCross,hTight⟩
  obtain ⟨e,he,_,hl⟩ := tight_class_meets_strictly_largest_cycleFourBundle ends label F
    hSupport i hLargest X hLocal hCross v l hTight
  exact ⟨e,he,hl⟩

/-- Supported marks at both ends give a removable compatible digon
whenever each tight class on a crossed local cut meets the bundle. -/
theorem exists_removable_cycleFour_digon_of_supported_marks_of_cut_hits
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (i : Fin 4)
    (hHits : ∀ X : Finset (Fin 4), IsCycleFourLocalShore X → CopyCrosses X (i,i+1) → ∀ v l,
      2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
      ∃ e ∈ cycleFourBundle ends F i, Incident ends e v ∧ label v e = l)
    (hVarL : ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label i e ≠ label i f)
    (hVarR : ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label (i+1) e ≠ label (i+1) f)
    (hMarksL : SupportedBundleMarks (cycleFourBundle ends F i) (label i) (CycleFourDigonMark ends label F i i))
    (hMarksR : SupportedBundleMarks (cycleFourBundle ends F i) (label (i+1))
      (CycleFourDigonMark ends label F i (i+1))) :
    ∃ D ⊆ cycleFourBundle ends F i, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  obtain ⟨e,he,f,hf,hLeft,hRight,hCoverL,hCoverR⟩ := exists_pair_covering_supported_bundle_marks
    _ _ _ _ _ hVarL hVarR hMarksL hMarksR
  have hNext : ∀ j : Fin 4, j ≠ j+1 := by decide
  have hCircuit := parallel_pair_is_compatible_circuit ends label F i (i+1) e f
    (hNext i) he hf hLeft hRight
  let D : Finset E := {e,f}
  have hD : D ⊆ cycleFourBundle ends F i := by
    intro x hx
    simp only [D,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he
    · exact hf
  have hTwo : D.card = 2 := card_pair (fun h => hLeft (congrArg (label i) h))
  refine ⟨D,hD,hTwo,hCircuit.1,hCircuit.2,?_⟩
  apply (cycleFour_cutAdmissible_sdiff_digon_iff ends label F D hSupport hAdm hEven i hD hTwo).mpr
  intro X hLocal hCross v l hTight
  obtain ⟨x,hx,hInc,_⟩ := hHits X hLocal hCross v l hTight
  have hEndpoint := (bundle_incident ends F i (i+1) x hx v).mp hInc
  have hMark : CycleFourDigonMark ends label F i v l := ⟨X,hLocal,hCross,hTight⟩
  have hCover : label v e = l ∨ label v f = l := by
    rcases hEndpoint with rfl | rfl
    · exact hCoverL l hMark
    · exact hCoverR l hMark
  have hMember (d : E) (hd : d ∈ D) (hLabel : label v d = l) :
      d ∈ classCutCopies ends label D X v l := by
    unfold classCutCopies quotientIncidences
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,hLabel⟩
    · simp [crossingCopies_of_subset_cycleFourBundle ends F D i hD, hCross, hd]
    · exact (bundle_incident ends F i (i+1) d (hD hd) v).mpr hEndpoint
  exact hCover.elim (fun h => ⟨e,hMember e (mem_insert_self _ _) h⟩)
    (fun h => ⟨f,hMember f (mem_insert_of_mem (mem_singleton_self _)) h⟩)

/-- Coverage of supported marks at the two endpoints gives a
removable compatible digon in a strictly largest bundle. -/
theorem exists_removable_cycleFour_digon_of_supported_marks
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (i : Fin 4)
    (hLargest : ∀ j ≠ i, (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card)
    (hVarL : ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label i e ≠ label i f)
    (hVarR : ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label (i+1) e ≠ label (i+1) f)
    (hMarksL : SupportedBundleMarks (cycleFourBundle ends F i) (label i) (CycleFourDigonMark ends label F i i))
    (hMarksR : SupportedBundleMarks (cycleFourBundle ends F i) (label (i+1))
      (CycleFourDigonMark ends label F i (i+1))) :
    ∃ D ⊆ cycleFourBundle ends F i, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) :=
  exists_removable_cycleFour_digon_of_supported_marks_of_cut_hits ends label F hSupport hAdm hEven i
    (fun X hLocal hCross v l hTight => tight_class_meets_strictly_largest_cycleFourBundle
      ends label F hSupport i hLargest X hLocal hCross v l hTight) hVarL hVarR hMarksL hMarksR

/-- A bundle larger than the other bundle at a vertex cannot carry
a constant label at that vertex in a cut-admissible square. -/
theorem cycleFourBundle_labels_vary_of_larger_neighbor
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (i v a : Fin 4) (hv : v = i ∨ v = i+1) (ha : i ≠ a)
    (hSize : (cycleFourBundle ends F a).card < (cycleFourBundle ends F i).card)
    (hCut : crossingCopies ends F {v} = cycleFourBundle ends F i ∪ cycleFourBundle ends F a) :
    ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label v e ≠ label v f := by
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (cycleFourBundle ends F i).card)
  by_contra! hAll
  have hSub : cycleFourBundle ends F i ⊆ classCutCopies ends label F {v} v (label v e) := by
    intro f hf
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hCut.symm ▸ mem_union_left _ hf,?_⟩,hAll f hf e he⟩
    exact (bundle_incident ends F i (i+1) f hf v).mpr (hv.imp Eq.symm Eq.symm)
  have hLe := card_le_card hSub
  have hT := hAdm {v} v (label v e)
  rw [hCut,card_union_of_disjoint (cycleFourBundle_disjoint ends F hSupport i a ha)] at hT
  omega

/-- If a square has a strictly largest bundle and its two neighboring
bundles both have minimum size, the largest bundle contains a removable
compatible digon. -/
theorem exists_removable_cycleFour_digon_of_largest_and_minimal_neighbors
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (i : Fin 4)
    (hLargest : ∀ j ≠ i, (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card)
    (hMinLeft : ∀ j ≠ i, (cycleFourBundle ends F (i-1)).card ≤ (cycleFourBundle ends F j).card)
    (hMinRight : ∀ j ≠ i, (cycleFourBundle ends F (i+1)).card ≤ (cycleFourBundle ends F j).card) :
    ∃ D ⊆ cycleFourBundle ends F i, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hPrev : ∀ q : Fin 4, q ≠ q-1 := by decide
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hCancel : ∀ q : Fin 4, q+1-1 = q := by decide
  have hCutL : crossingCopies ends F {i} =
      cycleFourBundle ends F i ∪ cycleFourBundle ends F (i-1) := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,union_comm]
  have hCutR : crossingCopies ends F {i+1} =
      cycleFourBundle ends F i ∪ cycleFourBundle ends F (i+1) := by
    rw [crossingCopies_cycleFour_singleton ends F hSupport,hCancel]
  exact exists_removable_cycleFour_digon_of_supported_marks ends label F hSupport hAdm hEven i hLargest
    (cycleFourBundle_labels_vary_of_larger_neighbor ends label F hSupport hAdm i i (i-1)
      (Or.inl rfl) (hPrev i) (hLargest _ (hPrev i).symm) hCutL)
    (cycleFourBundle_labels_vary_of_larger_neighbor ends label F hSupport hAdm i (i+1) (i+1)
      (Or.inr rfl) (hNext i) (hLargest _ (hNext i).symm) hCutR)
    (cycleFour_digon_marks_supported_of_minimal_neighbor ends label F hSupport i i (i-1)
      (Or.inl rfl) (hPrev i) hLargest hMinLeft hCutL)
    (cycleFour_digon_marks_supported_of_minimal_neighbor ends label F hSupport i (i+1) (i+1)
      (Or.inr rfl) (hNext i) hLargest hMinRight hCutR)

/-- Repeatedly peel the unique largest bundle while its neighbors are
of minimum size. The other bundle sizes stay fixed. -/
theorem exists_compatible_decomposition_of_cycleFour_peel_largest
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m t : ℕ)
    (hLarge : (cycleFourBundle ends F i).card = m + 2*t)
    (size : Fin 4 → ℕ) (hEqual : ∀ j ≠ i, (cycleFourBundle ends F j).card = size j)
    (hBound : ∀ j ≠ i, size j ≤ m)
    (hMinL : ∀ j ≠ i, size (i-1) ≤ size j)
    (hMinR : ∀ j ≠ i, size (i+1) ≤ size j)
    (hBase : ∀ A ⊆ F, CutAdmissible ends label A →
      (∀ q, Even (quotientIncidences ends A q).card) →
      (cycleFourBundle ends A i).card = m →
      (∀ j ≠ i, (cycleFourBundle ends A j).card = size j) →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ A, ∃! j, e ∈ C j)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction t generalizing F with
  | zero =>
    exact hBase F Subset.rfl hAdm hEven (by simpa using hLarge) hEqual
  | succ t ih =>
    have hPrev : ∀ j : Fin 4, j-1 ≠ j := by decide
    have hNext : ∀ j : Fin 4, j+1 ≠ j := by decide
    have hLargest (j : Fin 4) (hj : j ≠ i) :
        (cycleFourBundle ends F j).card < (cycleFourBundle ends F i).card := by
      rw [hEqual j hj,hLarge]
      have := hBound j hj
      omega
    obtain ⟨D,hD,hTwo,hCirc,hCompat,hRest⟩ :=
      exists_removable_cycleFour_digon_of_largest_and_minimal_neighbors
        ends label F hSupport hAdm hEven i hLargest
        (fun j hj => by rw [hEqual _ (hPrev i),hEqual j hj]; exact hMinL j hj)
        (fun j hj => by rw [hEqual _ (hNext i),hEqual j hj]; exact hMinR j hj)
    let A := F \ D
    have hSub : D ⊆ F := fun e he => ((mem_parallelBundle ends F i (i+1) e).mp (hD he)).1
    have hBundle (j : Fin 4) : cycleFourBundle ends A j = cycleFourBundle ends F j \ D := by
      ext e
      change e ∈ parallelBundle ends A j (j+1) ↔ e ∈ parallelBundle ends F j (j+1) \ D
      simp only [A,mem_parallelBundle,mem_sdiff]
      tauto
    have hLarge' : (cycleFourBundle ends A i).card = m + 2*t := by
      rw [hBundle,card_sdiff_of_subset hD,hTwo,hLarge]
      omega
    have hEqual' (j : Fin 4) (hj : j ≠ i) : (cycleFourBundle ends A j).card = size j := by
      rw [hBundle,sdiff_eq_self_of_disjoint
        ((cycleFourBundle_disjoint ends F hSupport j i hj).mono_right hD),hEqual j hj]
    obtain ⟨k,C,hC,hCover⟩ := ih A (fun e he => hSupport e (mem_sdiff.mp he).1) hRest
      (even_sdiff_compatible_circuit ends F D hSub hEven hCirc) hLarge' hEqual'
      (fun B hBA => hBase B (hBA.trans sdiff_subset))
    let G : Fin (k+1) → Finset E := Fin.cases D C
    refine ⟨k+1,G,?_,?_⟩
    · intro j
      refine Fin.cases ⟨hSub,hCirc,hCompat⟩ (fun r => ?_) j
      exact ⟨(hC r).1.trans sdiff_subset,(hC r).2⟩
    · intro e he
      by_cases h : e ∈ D
      · refine ⟨0,h,fun j => Fin.cases (fun _ => rfl) (fun r hr => ?_) j⟩
        exact ((mem_sdiff.mp ((hC r).1 hr)).2 h).elim
      · obtain ⟨j,hj,hUniq⟩ := hCover e (mem_sdiff.mpr ⟨he,h⟩)
        refine ⟨j.succ,hj,fun r => Fin.cases (fun hr => (h hr).elim) (fun s hs => ?_) r⟩
        exact congrArg Fin.succ (hUniq s hs)

/-- When three bundle sizes equal (m), a surplus of (2t) in the
fourth can be removed by compatible digons. A decomposition for the
uniform residual then completes the original decomposition. -/
theorem exists_compatible_decomposition_of_cycleFour_one_larger
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m t : ℕ)
    (hLarge : (cycleFourBundle ends F i).card = m + 2*t)
    (hEqual : ∀ j ≠ i, (cycleFourBundle ends F j).card = m)
    (hBase : ∀ A ⊆ F, CutAdmissible ends label A →
      (∀ j, (cycleFourBundle ends A j).card = m) →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ A, ∃! j, e ∈ C j)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  apply exists_compatible_decomposition_of_cycleFour_peel_largest ends label F hSupport hAdm hEven
    i m t hLarge (fun _ => m) hEqual (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  intro A hA hAdmA _ hi hOther
  apply hBase A hA hAdmA
  intro j
  by_cases hj : j = i
  · simpa only [hj] using hi
  · exact hOther j hj

/-- A constant incidence label in one bundle supplies the uniform
base case for a square with one larger bundle. -/
theorem exists_compatible_decomposition_of_cycleFour_one_larger_mono
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m t : ℕ)
    (hLarge : (cycleFourBundle ends F i).card = m + 2*t)
    (hEqual : ∀ j ≠ i, (cycleFourBundle ends F j).card = m)
    (r : Fin 4) (l : L) (hMono : ∀ e ∈ cycleFourBundle ends F r, label r e = l) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  apply exists_compatible_decomposition_of_cycleFour_one_larger ends label F hSupport hAdm
    hEven i m t hLarge hEqual
  intro A hA hAdmA hUniform
  have hMonoA (e : E) (he : e ∈ cycleFourBundle ends A r) : label r e = l := by
    obtain ⟨hMem,hEnds⟩ := (mem_parallelBundle ends A r (r+1) e).mp he
    exact hMono e ((mem_parallelBundle ends F r (r+1) e).mpr ⟨hA hMem,hEnds⟩)
  obtain ⟨C,hC,hCover⟩ := exists_compatible_decomposition_of_uniform_cycleFour_mono ends label A
    (fun e he => hSupport e (hA he)) hAdmA m hUniform r l hMonoA
  exact ⟨m,C,fun j => ⟨(hC j).1,(hC j).2.2⟩,hCover⟩

end OverfullWork.ChenShan
