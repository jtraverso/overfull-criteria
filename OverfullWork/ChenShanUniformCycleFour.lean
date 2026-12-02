module

public import OverfullWork.ChenShanCycleFourSupport

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- A choice of one copy per bundle with distinct incident labels is a compatible circuit. -/
theorem square_chosen_circuit
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (pick : Fin 4 → E) (hPick : ∀ j, pick j ∈ cycleFourBundle ends F j)
    (hDistinct : ∀ q, label q (pick (q-1)) ≠ label q (pick q)) :
    let D := univ.image pick
    D ⊆ F ∧ D.card = 4 ∧ IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D := by
  intro D
  have hF (j : Fin 4) : pick j ∈ F :=
    ((mem_parallelBundle ends F j (j+1) _).mp (hPick j)).1
  have hInj : Function.Injective pick := by
    intro a b h
    obtain ⟨j,_,hUnique⟩ := cycleFourBundle_index ends F hSupport (pick a) (hF a)
    exact (hUnique a (hPick a)).trans ((hUnique b (h.symm ▸ hPick b)).symm)
  have hChoose (j : Fin 4) : pick j ∈ D := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hIncAt (q : Fin 4) : quotientIncidences ends D q = {pick (q-1),pick q} := by
    have hIndex : ∀ q k : Fin 4, (k = q ∨ k+1 = q) ↔ (k = q-1 ∨ k = q) := by decide
    ext e
    rw [quotientIncidences,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨he,hi⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact ((hIndex q j).mp ((bundle_incident ends F j (j+1) _ (hPick j) q).mp hi)).imp
        (congrArg pick) (congrArg pick)
    · rintro (rfl | rfl)
      · exact ⟨hChoose _,(bundle_incident ends F (q-1) (q-1+1) _ (hPick _) q).mpr
          ((hIndex q (q-1)).mpr (Or.inl rfl))⟩
      · exact ⟨hChoose _,(bundle_incident ends F q (q+1) _ (hPick q) q).mpr (Or.inl rfl)⟩
  have hAdj (q : Fin 4) : (quotientCopySupport ends D).Adj q (q+1) := by
    have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
    rw [quotientCopySupport,fromEdgeSet_adj]
    refine ⟨⟨pick q,hChoose q,?_⟩,hNext q⟩
    rcases ((mem_parallelBundle ends F q (q+1) _).mp (hPick q)).2 with h | h
    · rw [h]
    · rw [h,Sym2.eq_swap]
  have hReach (q : Fin 4) : (quotientCopySupport ends D).Reachable 0 q := by
    fin_cases q
    · exact SimpleGraph.Reachable.rfl
    · exact (hAdj 0).reachable
    · exact (hAdj 0).reachable.trans (hAdj 1).reachable
    · exact (hAdj 3).reachable.symm
  refine ⟨?_,?_,⟨⟨pick 0,hChoose 0⟩,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact hF j
  · change (univ.image pick).card = 4
    rw [card_image_of_injective univ hInj]
    simp
  · intro q _
    rw [hIncAt,card_pair (fun h => hDistinct q (congrArg (label q) h))]
  · intro q r _ _
    exact (hReach q).symm.trans (hReach r)
  · intro q e f he hf hEq
    rw [hIncAt] at he hf
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · rfl
    · exact (hDistinct q hEq).elim
    · exact (hDistinct q hEq.symm).elim
    · rfl

/-- Deleting one copy from each bundle preserves cut admissibility
exactly when the chosen copies meet every tight class in the singleton
and consecutive-pair cuts. -/
theorem cycleFour_cutAdmissible_sdiff_choice_iff
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (pick : Fin 4 → E) (hPick : ∀ j, pick j ∈ cycleFourBundle ends F j) :
    let D := univ.image pick
    CutAdmissible ends label (F \ D) ↔
      (∀ q v l, 2 * (classCutCopies ends label F {q} v l).card =
        (crossingCopies ends F {q}).card →
        (classCutCopies ends label D {q} v l).Nonempty) ∧
      (∀ q v l, 2 * (classCutCopies ends label F {q,q+1} v l).card =
        (crossingCopies ends F {q,q+1}).card →
        (classCutCopies ends label D {q,q+1} v l).Nonempty) := by
  intro D
  have hSub : D ⊆ F := by
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact ((mem_parallelBundle ends F j (j+1) _).mp (hPick j)).1
  have hSupportD : IsCycleFourSupport ends D := fun e he => hSupport e (hSub he)
  have hSupportRest : IsCycleFourSupport ends (F \ D) := fun e he => hSupport e (mem_sdiff.mp he).1
  have hBundle (j : Fin 4) : cycleFourBundle ends D j = {pick j} := by
    ext e
    rw [mem_singleton]
    constructor
    · intro he
      obtain ⟨heD,hEnds⟩ := (mem_parallelBundle ends D j (j+1) e).mp he
      obtain ⟨k,_,hk⟩ := mem_image.mp heD
      obtain ⟨i,_,hIndex⟩ := cycleFourBundle_index ends F hSupport e (hSub heD)
      have hj := hIndex j ((mem_parallelBundle ends F j (j+1) e).mpr ⟨hSub heD,hEnds⟩)
      have hk' := hIndex k (hk ▸ hPick k)
      exact hk.symm.trans (congrArg pick (hk'.trans hj.symm))
    · rintro rfl
      exact (mem_parallelBundle ends D j (j+1) (pick j)).mpr
        ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,((mem_parallelBundle ends F j (j+1) _).mp (hPick j)).2⟩
  have hPair (i j : Fin 4) (hij : i ≠ j) :
      (cycleFourBundle ends D i ∪ cycleFourBundle ends D j).card = 2 := by
    rw [card_union_of_disjoint (cycleFourBundle_disjoint ends D hSupportD i j hij), hBundle, hBundle]
    simp
  have hPrev : ∀ q : Fin 4, q-1 ≠ q := by decide
  have hOpp : ∀ q : Fin 4, q-1 ≠ q+1 := by decide
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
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
  rw [cycleFour_cutAdmissible_iff_local ends label (F \ D) hSupportRest]
  refine and_congr (forall_congr' fun q => forall_congr' fun v => forall_congr' fun l => ?_)
    (forall_congr' fun q => forall_congr' fun v => forall_congr' fun l => ?_)
  · apply hCheck
    rw [crossingCopies_cycleFour_singleton ends D hSupportD]
    exact hPair _ _ (hPrev q)
  · apply hCheck
    rw [crossingCopies_cycleFour_adjacent_pair ends D hSupportD]
    exact hPair _ _ (hOpp q)

/-- Removing one copy per bundle keeps the uniform residual admissible
when every tight class at its own vertex is hit. -/
theorem admissible_sdiff_of_uniform_square_choice
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (pick : Fin 4 → E) (hPick : ∀ j, pick j ∈ cycleFourBundle ends F j)
    (hHit : ∀ q l,
      ((cycleFourBundle ends F (q-1)).filter (fun e => label q e = l)).card +
        ((cycleFourBundle ends F q).filter (fun e => label q e = l)).card = m →
        label q (pick (q-1)) = l ∨ label q (pick q) = l) :
    CutAdmissible ends label (F \ univ.image pick) ∧
      ∀ j, (cycleFourBundle ends (F \ univ.image pick) j).card = m-1 := by
  let D := univ.image pick
  have hEq (j : Fin 4) : cycleFourBundle ends (F \ D) j =
      (cycleFourBundle ends F j).erase (pick j) := by
    ext e
    rw [show cycleFourBundle ends (F \ D) j = parallelBundle ends (F \ D) j (j+1) from rfl,
      mem_parallelBundle,mem_sdiff,mem_erase,
      show cycleFourBundle ends F j = parallelBundle ends F j (j+1) from rfl,mem_parallelBundle]
    constructor
    · rintro ⟨⟨he,hD⟩,hEnds⟩
      refine ⟨?_,he,hEnds⟩
      intro h
      exact hD (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
    · rintro ⟨hNe,he,hEnds⟩
      refine ⟨⟨he,?_⟩,hEnds⟩
      intro hi
      obtain ⟨k,_,hk⟩ := mem_image.mp hi
      obtain ⟨w,_,hUniq⟩ := cycleFourBundle_index ends F hSupport e he
      have hj := hUniq j ((mem_parallelBundle ends F j (j+1) e).mpr ⟨he,hEnds⟩)
      have hk' := hUniq k (hk ▸ hPick k)
      have heq := hk'.trans hj.symm
      exact hNe (hk.symm.trans (congrArg pick heq))
  have hUniform' (j : Fin 4) : (cycleFourBundle ends (F \ D) j).card = m-1 := by
    rw [hEq,card_erase_of_mem (hPick j),hUniform]
  have hSupport' : IsCycleFourSupport ends (F \ D) := fun e he => hSupport e (mem_sdiff.mp he).1
  have hRel (j q : Fin 4) (l : L) :
      (cycleFourBundle ends (F \ D) j).filter (fun e => label q e = l) ⊆
        (cycleFourBundle ends F j).filter (fun e => label q e = l) := by
    rw [hEq]
    intro e he
    obtain ⟨he,hl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_erase.mp he).2,hl⟩
  have hDrop (j q : Fin 4) (l : L) (hl : label q (pick j) = l) :
      ((cycleFourBundle ends (F \ D) j).filter (fun e => label q e = l)).card <
        ((cycleFourBundle ends F j).filter (fun e => label q e = l)).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hRel j q l,?_⟩
    intro h
    have hc : pick j ∈ (cycleFourBundle ends F j).filter (fun e => label q e = l) :=
      mem_filter.mpr ⟨hPick j,hl⟩
    have hc' := (mem_filter.mp (h.symm ▸ hc)).1
    rw [hEq] at hc'
    exact (notMem_erase _ _) hc'
  refine ⟨(cycleFour_uniform_admissible_iff_own ends label (F \ D) hSupport' (m-1) hUniform').mpr ?_,hUniform'⟩
  intro q l
  have hOld := (cycleFour_uniform_admissible_iff_own ends label F hSupport m hUniform).mp hAdm q l
  have hL := card_le_card (hRel (q-1) q l)
  have hR := card_le_card (hRel q q l)
  by_cases hs :
      ((cycleFourBundle ends F (q-1)).filter (fun e => label q e = l)).card +
        ((cycleFourBundle ends F q).filter (fun e => label q e = l)).card = m
  · rcases hHit q l hs with h | h
    · have hp := hDrop (q-1) q l h
      omega
    · have hp := hDrop q q l h
      omega
  · omega

/-- A monochromatic incident bundle at one vertex permits a removable
quadrilateral. Its one selected copy per bundle keeps the residual
bundle sizes uniform. -/
theorem exists_removable_quadrilateral_of_uniform_cycleFour_mono_at_vertex
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hm : 0 < m) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (i : Fin 4) (l₀ : L) (hMono : (∀ e ∈ cycleFourBundle ends F i, label i e = l₀) ∨
      (∀ e ∈ cycleFourBundle ends F (i-1), label i e = l₀)) :
    ∃ D ⊆ F, D.card = 4 ∧ IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
      CutAdmissible ends label (F \ D) ∧
      ∀ j, (cycleFourBundle ends (F \ D) j).card = m-1 := by
  let B := cycleFourBundle ends F
  let Tight (q : Fin 4) (l : L) :=
    ((B (q-1)).filter (fun e => label q e = l)).card +
      ((B q).filter (fun e => label q e = l)).card = m
  have hT := (cycleFour_uniform_admissible_iff_own ends label F hSupport m hUniform).mp hAdm
  have hStep (q : Fin 4) (x : E) (hx : x ∈ B (q-1)) :
      ∃ y ∈ B q, label q x ≠ label q y ∧
        ∀ l, Tight q l → label q x = l ∨ label q y = l := by
    obtain ⟨y,hy,hn,hHit⟩ := exists_partner_covering_tight_labels (B q) (B (q-1)) (label q)
      (by dsimp [B]; rw [hUniform,hUniform])
      (fun l => by rw [hUniform]; exact (Nat.add_comm _ _).trans_le (hT q l)) x hx
    refine ⟨y,hy,hn.symm,?_⟩
    intro l hl
    have h := hHit l (by
      dsimp only [B,Tight] at *
      rw [hUniform,Nat.add_comm]
      exact hl)
    exact h.symm
  have hIndices : ∀ i : Fin 4, (i+1)-1 = i ∧ (i+2)-1 = i+1 ∧ (i+3)-1 = i+2 ∧ i-1 = i+3 :=
    by decide
  obtain ⟨h₁,h₂,h₃,h₀⟩ := hIndices i
  obtain ⟨e,he⟩ := card_pos.mp (by simpa [B,hUniform] using hm : 0 < (B i).card)
  obtain ⟨f,hf,hfN,hHitF⟩ := hStep (i+1) e (by rwa [h₁])
  obtain ⟨g,hg,hgN,hHitG⟩ := hStep (i+2) f (by rwa [h₂])
  obtain ⟨j,hj,hjN,hHitJ⟩ := hStep (i+3) g (by rwa [h₃])
  have hj' : j ∈ B (i-1) := by rwa [h₀]
  have hClose : label i j ≠ label i e ∧
      ∀ l, Tight i l → label i j = l ∨ label i e = l := by
    rcases hMono with hMono | hMono
    · obtain ⟨hN,hCover⟩ := mono_equal_bundle_compatible_and_hits (B i) (B (i-1)) (label i)
        (by dsimp [B]; rw [hUniform,hUniform])
        (fun l => by rw [hUniform]; exact (Nat.add_comm _ _).trans_le (hT i l))
        l₀ hMono e j he hj'
      refine ⟨hN.symm,fun l hl => (hCover l ?_).symm⟩
      dsimp only [B,Tight] at *
      rw [hUniform,Nat.add_comm]
      exact hl
    · obtain ⟨hN,hCover⟩ := mono_equal_bundle_compatible_and_hits (B (i-1)) (B i) (label i)
        (by dsimp [B]; rw [hUniform,hUniform])
        (fun l => by rw [hUniform]; exact hT i l) l₀ hMono j e hj' he
      exact ⟨hN,fun l hl => hCover l (by simpa only [B,hUniform] using hl)⟩
  let pick (q : Fin 4) := if q = i then e else if q = i+1 then f else if q = i+2 then g else j
  have hDistinctIndices : ∀ i : Fin 4, i+1 ≠ i ∧ i+2 ≠ i ∧ i+2 ≠ i+1 ∧ i+3 ≠ i ∧
      i+3 ≠ i+1 ∧ i+3 ≠ i+2 := by decide
  obtain ⟨h10,h20,h21,h30,h31,h32⟩ := hDistinctIndices i
  have hp₀ : pick i = e := by simp [pick]
  have hp₁ : pick (i+1) = f := by simp [pick,h10]
  have hp₂ : pick (i+2) = g := by simp [pick,h20,h21]
  have hp₃ : pick (i+3) = j := by simp [pick,h30,h31,h32]
  have hAll : ∀ i q : Fin 4, q = i ∨ q = i+1 ∨ q = i+2 ∨ q = i+3 := by decide
  have hPick (q : Fin 4) : pick q ∈ B q := by
    rcases hAll i q with h | h | h | h
    · rw [h,hp₀]; exact he
    · rw [h,hp₁]; exact hf
    · rw [h,hp₂]; exact hg
    · rw [h,hp₃]; exact hj
  have hAllNe (q : Fin 4) : label q (pick (q-1)) ≠ label q (pick q) := by
    rcases hAll i q with h | h | h | h
    · rw [h,h₀,hp₀,hp₃]; exact hClose.1
    · rw [h,h₁,hp₀,hp₁]; exact hfN
    · rw [h,h₂,hp₁,hp₂]; exact hgN
    · rw [h,h₃,hp₂,hp₃]; exact hjN
  have hHit (q : Fin 4) (l : L) (hl : Tight q l) :
      label q (pick (q-1)) = l ∨ label q (pick q) = l := by
    rcases hAll i q with h | h | h | h
    · rw [h,h₀,hp₀,hp₃]; exact hClose.2 l (h ▸ hl)
    · rw [h,h₁,hp₀,hp₁]; exact hHitF l (h ▸ hl)
    · rw [h,h₂,hp₁,hp₂]; exact hHitG l (h ▸ hl)
    · rw [h,h₃,hp₂,hp₃]; exact hHitJ l (h ▸ hl)
  obtain ⟨hSub,hCard,hCirc,hCompat⟩ := square_chosen_circuit ends label F hSupport pick hPick hAllNe
  exact ⟨univ.image pick,hSub,hCard,hCirc,hCompat,
    admissible_sdiff_of_uniform_square_choice ends label F hSupport hAdm m hUniform pick hPick hHit⟩

/-- A constant label in the outgoing bundle gives a removable quadrilateral. -/
theorem exists_removable_quadrilateral_of_uniform_cycleFour_mono
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hm : 0 < m) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (i : Fin 4) (l₀ : L) (hMono : ∀ e ∈ cycleFourBundle ends F i, label i e = l₀) :
    ∃ D ⊆ F, D.card = 4 ∧ IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
      CutAdmissible ends label (F \ D) ∧
      ∀ j, (cycleFourBundle ends (F \ D) j).card = m-1 :=
  exists_removable_quadrilateral_of_uniform_cycleFour_mono_at_vertex ends label F hSupport hAdm
    m hm hUniform i l₀ (Or.inl hMono)

/-- With uniform bundles and a constant label on an incident bundle,
the whole square decomposes into quadrilaterals. -/
theorem exists_compatible_decomposition_of_uniform_cycleFour_mono_at_vertex
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (i : Fin 4) (l : L) (hMono : (∀ e ∈ cycleFourBundle ends F i, label i e = l) ∨
      (∀ e ∈ cycleFourBundle ends F (i-1), label i e = l)) :
    ∃ C : Fin m → Finset E,
      (∀ j, C j ⊆ F ∧ (C j).card = 4 ∧ IsQuotientCircuit ends (C j) ∧
        RespectsIncidenceClasses ends label (C j)) ∧ (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction m generalizing F with
  | zero =>
    refine ⟨Fin.elim0,fun j => j.elim0,?_⟩
    intro e he
    obtain ⟨j,hj,_⟩ := cycleFourBundle_index ends F hSupport e he
    exact ((card_pos.mpr ⟨e,hj⟩).ne' (hUniform j)).elim
  | succ m ih =>
    obtain ⟨D,hD,hCard,hCirc,hCompat,hAdm',hUniform'⟩ :=
      exists_removable_quadrilateral_of_uniform_cycleFour_mono_at_vertex ends label F hSupport hAdm
        (m+1) (Nat.succ_pos _) hUniform i l hMono
    have hSupport' : IsCycleFourSupport ends (F \ D) := fun e he => hSupport e (mem_sdiff.mp he).1
    have hMono' (j : Fin 4) (h : ∀ e ∈ cycleFourBundle ends F j, label i e = l)
        (e : E) (he : e ∈ cycleFourBundle ends (F \ D) j) : label i e = l := by
      obtain ⟨he,hi⟩ := (mem_parallelBundle ends (F \ D) j (j+1) e).mp he
      exact h e ((mem_parallelBundle ends F j (j+1) e).mpr ⟨(mem_sdiff.mp he).1,hi⟩)
    obtain ⟨C,hC,hCover⟩ := ih (F \ D) hSupport' hAdm'
      (fun j => by simpa using hUniform' j) (hMono.imp (hMono' i) (hMono' (i-1)))
    let G : Fin (m+1) → Finset E := Fin.cases D C
    refine ⟨G,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact ⟨hD,hCard,hCirc,hCompat⟩
      · exact ⟨(hC k).1.trans sdiff_subset,(hC k).2⟩
    · intro e he
      by_cases h : e ∈ D
      · refine ⟨0,h,fun j => Fin.cases (fun _ => rfl) (fun k hk => ?_) j⟩
        exact ((mem_sdiff.mp ((hC k).1 hk)).2 h).elim
      · obtain ⟨j,hj,hUniq⟩ := hCover e (mem_sdiff.mpr ⟨he,h⟩)
        refine ⟨j.succ,hj,fun k => Fin.cases (fun hk => (h hk).elim) (fun t ht => ?_) k⟩
        exact congrArg Fin.succ (hUniq t ht)

/-- A constant label on the outgoing bundle suffices for the uniform decomposition. -/
theorem exists_compatible_decomposition_of_uniform_cycleFour_mono
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (i : Fin 4) (l : L) (hMono : ∀ e ∈ cycleFourBundle ends F i, label i e = l) :
    ∃ C : Fin m → Finset E,
      (∀ j, C j ⊆ F ∧ (C j).card = 4 ∧ IsQuotientCircuit ends (C j) ∧
        RespectsIncidenceClasses ends label (C j)) ∧ (∀ e ∈ F, ∃! j, e ∈ C j) :=
  exists_compatible_decomposition_of_uniform_cycleFour_mono_at_vertex ends label F hSupport hAdm
    m hUniform i l (Or.inl hMono)

end OverfullWork.ChenShan
