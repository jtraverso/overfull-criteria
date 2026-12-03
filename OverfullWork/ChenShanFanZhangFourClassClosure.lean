module

public import OverfullWork.ChenShanFanZhangProfileLift
public import OverfullWork.ChenShanFanZhangSmallQuotient

@[expose] public section

namespace OverfullWork.ChenShan.FourClassProfiles

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

private theorem exists_slot (a b : Fin 4) (m : Bool) (hne : a ≠ b)
    (hm : m = true → a = 0 ∨ b = 0) :
    ∃ i, ((a,b) = endpoints i ∨ (a,b) = (endpoints i).swap) ∧ marked i = m := by
  revert hne hm
  fin_cases a <;> fin_cases b <;> cases m <;> decide

private theorem card_mask (F : Finset E) (slot : E → Fin 9) (I : Finset (Fin 9)) :
    (F.filter fun e => slot e ∈ I).card = ∑ i ∈ I, multiplicity F slot i :=
  (sum_card_fiberwise_eq_card_filter F I slot).symm

private theorem swap_crosses (S : Finset (Fin 4)) (p : Fin 4 × Fin 4) :
    CopyCrosses S p.swap ↔ CopyCrosses S p := by simp only [CopyCrosses,Prod.fst_swap,Prod.snd_swap,or_comm]

private theorem incident_mask (ends : E → Fin 4 × Fin 4) (F : Finset E) (slot : E → Fin 9)
    (hEnd : ∀ e ∈ F, ends e = endpoints (slot e) ∨ ends e = (endpoints (slot e)).swap)
    (v : Fin 4) (I : Finset (Fin 9))
    (hI : ∀ i, i ∈ I ↔ (endpoints i).1 = v ∨ (endpoints i).2 = v) :
    (quotientIncidences ends F v).card = ∑ i ∈ I, multiplicity F slot i := by
  have hEq : quotientIncidences ends F v = F.filter (fun e => slot e ∈ I) := by
    ext e
    unfold quotientIncidences
    rw [mem_filter,mem_filter,hI]
    unfold Incident
    apply and_congr_right
    intro he
    rcases hEnd e he with hh | hh <;> simp [hh, or_comm]
  rw [hEq,card_mask]

private theorem cut_mask (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (ell : L) (F : Finset E) (slot : E → Fin 9)
    (hEnd : ∀ e ∈ F, ends e = endpoints (slot e) ∨ ends e = (endpoints (slot e)).swap)
    (hMark : ∀ e ∈ F, marked (slot e) = true ↔ Incident ends e 0 ∧ label 0 e = ell)
    (hAdm : CutAdmissible ends label F) (S : Finset (Fin 4)) (I J : Finset (Fin 9))
    (hI : ∀ i, i ∈ I ↔ CopyCrosses S (endpoints i))
    (hJ : ∀ i, i ∈ J ↔ CopyCrosses S (endpoints i) ∧ marked i = true) :
    2 * (∑ i ∈ J, multiplicity F slot i) ≤ ∑ i ∈ I, multiplicity F slot i := by
  have hCross (e : E) (he : e ∈ F) :
      CopyCrosses S (ends e) ↔ CopyCrosses S (endpoints (slot e)) := by
    rcases hEnd e he with hp | hp
    · rw [hp]
    · rw [hp,swap_crosses]
  have hA : crossingCopies ends F S = F.filter (fun e => slot e ∈ I) := by
    ext e
    simp only [crossingCopies,mem_filter,hI]
    exact and_congr_right (hCross e)
  have hB : classCutCopies ends label F S 0 ell = F.filter (fun e => slot e ∈ J) := by
    ext e
    simp only [classCutCopies,quotientIncidences,crossingCopies,mem_filter,hJ]
    constructor
    · rintro ⟨⟨⟨he,hC⟩,hV⟩,hl⟩
      exact ⟨he,(hCross e he).mp hC,(hMark e he).mpr ⟨hV,hl⟩⟩
    · rintro ⟨he,hC,hm⟩
      obtain ⟨hv,hl⟩ := (hMark e he).mp hm
      exact ⟨⟨⟨he,(hCross e he).mpr hC⟩,hv⟩,hl⟩
  simpa only [hA,hB,card_mask] using hAdm S 0 ell

private theorem profile_inequalities (p : Profile) (n r : ℕ)
    (hSize : n ≤ 2*r+5)
    (hRoot : p 0 + (p 1 + (p 2 + (p 3 + (p 4 + (p 5))))) = 2*r) (hMark : p 0 + (p 2 + (p 4)) = r)
    (hTotal : p 0 + (p 1 + (p 2 + (p 3 + (p 4 + (p 5 + (p 6 + (p 7 + (p 8)))))))) = n)
    (hd1 : p 0 + (p 1 + (p 6 + (p 7))) ≤ 6) (he1 : (p 0 + (p 1 + (p 6 + (p 7)))) % 2 = 0)
    (hd2 : p 2 + (p 3 + (p 6 + (p 8))) ≤ 6) (he2 : (p 2 + (p 3 + (p 6 + (p 8)))) % 2 = 0)
    (hd3 : p 4 + (p 5 + (p 7 + (p 8))) ≤ 6) (he3 : (p 4 + (p 5 + (p 7 + (p 8)))) % 2 = 0)
    (hc1 : 2 * (p 0) ≤ p 0 + (p 1 + (p 6 + (p 7))))
    (hc2 : 2 * (p 2) ≤ p 2 + (p 3 + (p 6 + (p 8))))
    (hc3 : 2 * (p 4) ≤ p 4 + (p 5 + (p 7 + (p 8))))
    (hc4 : 2 * (p 0 + (p 2)) ≤ p 0 + (p 1 + (p 2 + (p 3 + (p 7 + (p 8))))))
    (hc5 : 2 * (p 0 + (p 4)) ≤ p 0 + (p 1 + (p 4 + (p 5 + (p 6 + (p 8))))))
    (hc6 : 2 * (p 2 + (p 4)) ≤ p 2 + (p 3 + (p 4 + (p 5 + (p 6 + (p 7))))))
    : p 0 + p 2 + p 4 = r ∧ p 1 + p 3 + p 5 = r ∧ p 6 + p 7 + p 8 ≤ 5 ∧
      admissible p = true := by
  simp only [admissible,evenAtMostSix,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 2500000 in
/-- The single marked-vertex case for four named vertices. All cut and degree
counts are taken on the original edge copies. -/
theorem decompose_at_zero (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (ell : L) (F : Finset E)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hDeg : ∀ v ≠ 0, (quotientIncidences ends F v).card ≤ 6)
    (hOther : ∀ v ≠ 0, ∀ e f, e ∈ quotientIncidences ends F v →
      f ∈ quotientIncidences ends F v → label v e = label v f → e = f)
    (r : ℕ) (hr : r = 3 ∨ r = 4)
    (hZero : (quotientIncidences ends F 0).card = 2*r)
    (hEll : ((quotientIncidences ends F 0).filter fun e => label 0 e = ell).card = r)
    (hSize : F.card ≤ 2*r+5) :
    HasCompatibleCircuitDecomposition ends label F := by
  let m (e : E) : Bool := decide (Incident ends e 0 ∧ label 0 e = ell)
  have hExists (e : E) (he : e ∈ F) :
      ∃ i, (ends e = endpoints i ∨ ends e = (endpoints i).swap) ∧ marked i = m e := by
    have hm (h : m e = true) : Incident ends e 0 := (of_decide_eq_true h).1
    simpa only [Prod.eta] using exists_slot (ends e).1 (ends e).2 (m e) (hLoop e he) hm
  let slot (e : E) : Fin 9 := if he : e ∈ F then (hExists e he).choose else 0
  have hSpec (e : E) (he : e ∈ F) :
      (ends e = endpoints (slot e) ∨ ends e = (endpoints (slot e)).swap) ∧
        marked (slot e) = m e := by
    simpa only [slot,dite_eq_left he] using (hExists e he).choose_spec
  have hEnd (e : E) (he : e ∈ F) := (hSpec e he).1
  have hMark (e : E) (he : e ∈ F) :
      marked (slot e) = true ↔ Incident ends e 0 ∧ label 0 e = ell := by
    rw [(hSpec e he).2]
    simp [m]
  let p := multiplicity F slot
  have hD0 := incident_mask ends F slot hEnd 0 {0,1,2,3,4,5} (by decide)
  have hD1 := incident_mask ends F slot hEnd 1 {0,1,6,7} (by decide)
  have hD2 := incident_mask ends F slot hEnd 2 {2,3,6,8} (by decide)
  have hD3 := incident_mask ends F slot hEnd 3 {4,5,7,8} (by decide)
  have hC1 := cut_mask ends label ell F slot hEnd hMark hAdm {1}
    {0,1,6,7} {0} (by unfold CopyCrosses; decide) (by unfold CopyCrosses; decide)
  have hC2 := cut_mask ends label ell F slot hEnd hMark hAdm {2}
    {2,3,6,8} {2} (by unfold CopyCrosses; decide) (by unfold CopyCrosses; decide)
  have hC3 := cut_mask ends label ell F slot hEnd hMark hAdm {3}
    {4,5,7,8} {4} (by unfold CopyCrosses; decide) (by unfold CopyCrosses; decide)
  have hC4 := cut_mask ends label ell F slot hEnd hMark hAdm {1,2}
    {0,1,2,3,7,8} {0,2} (by unfold CopyCrosses; decide) (by unfold CopyCrosses; decide)
  have hC5 := cut_mask ends label ell F slot hEnd hMark hAdm {1,3}
    {0,1,4,5,6,8} {0,4} (by unfold CopyCrosses; decide) (by unfold CopyCrosses; decide)
  have hC6 := cut_mask ends label ell F slot hEnd hMark hAdm {2,3}
    {2,3,4,5,6,7} {2,4} (by unfold CopyCrosses; decide) (by unfold CopyCrosses; decide)
  have hM := card_mask F slot {0,2,4}
  have hFM : F.filter (fun e => slot e ∈ ({0,2,4} : Finset (Fin 9))) =
      (quotientIncidences ends F 0).filter (fun e => label 0 e = ell) := by
    have hI : ∀ i : Fin 9, i ∈ ({0,2,4} : Finset (Fin 9)) ↔ marked i = true := by decide
    ext e
    unfold quotientIncidences
    rw [mem_filter,mem_filter,mem_filter,hI]
    constructor
    · rintro ⟨he,hm⟩
      obtain ⟨hv,hl⟩ := (hMark e he).mp hm
      exact ⟨⟨he,hv⟩,hl⟩
    · rintro ⟨⟨he,hv⟩,hl⟩
      exact ⟨he,(hMark e he).mpr ⟨hv,hl⟩⟩
  rw [hFM,hEll] at hM
  have hAll := card_mask F slot univ
  simp only [mem_univ, filter_true] at hAll
  have hNine : (univ : Finset (Fin 9)) = {0,1,2,3,4,5,6,7,8} := by decide
  rw [hNine] at hAll
  simp (disch := decide) only [sum_insert, sum_singleton] at hD0 hD1 hD2 hD3 hC1 hC2 hC3 hC4 hC5 hC6 hM hAll
  obtain ⟨hM4,hU4,hR5,hAdmissible⟩ :=
    profile_inequalities p F.card r hSize (hD0.symm.trans hZero) hM.symm hAll.symm
      (hD1 ▸ hDeg 1 (by decide)) (hD1 ▸ Nat.even_iff.mp (hEven 1))
      (hD2 ▸ hDeg 2 (by decide)) (hD2 ▸ Nat.even_iff.mp (hEven 2))
      (hD3 ▸ hDeg 3 (by decide)) (hD3 ▸ Nat.even_iff.mp (hEven 3))
      hC1 hC2 hC3 hC4 hC5 hC6
  exact decompose_singleton_center_profile ends label ell slot F hEnd hLoop
    (fun e he => by
      obtain ⟨heF,hv⟩ := mem_filter.mp he
      simpa [hv] using hMark e heF)
    hOther r hr hM4 hU4 hR5 hAdmissible

section Relabel

variable {Q : Type*}

private def renamedEnds (ends : E → Q × Q) (φ : Q ≃ Fin 4) (e : E) : Fin 4 × Fin 4 :=
  (φ (ends e).1, φ (ends e).2)

private theorem renamed_incidence (ends : E → Q × Q) (φ : Q ≃ Fin 4) (F : Finset E) (v : Q) :
    quotientIncidences (renamedEnds ends φ) F (φ v) = quotientIncidences ends F v := by
  apply filter_congr
  intro e _
  simp [Incident, renamedEnds]

private theorem renamed_admissible (ends : E → Q × Q) (label : Q → E → L)
    (φ : Q ≃ Fin 4) (F : Finset E) (h : CutAdmissible ends label F) :
    CutAdmissible (renamedEnds ends φ) (fun v => label (φ.symm v)) F := by
  intro S v l
  let T := S.map φ.symm.toEmbedding
  have hCross : crossingCopies (renamedEnds ends φ) F S = crossingCopies ends F T := by
    apply filter_congr
    intro e _
    simp [CopyCrosses,renamedEnds,T]
  obtain ⟨w,rfl⟩ := φ.surjective v
  simpa only [classCutCopies,hCross,renamed_incidence,Equiv.symm_apply_apply] using h T w l

private theorem decomposition_of_rename (ends : E → Q × Q) (label : Q → E → L)
    (φ : Q ≃ Fin 4) (F : Finset E)
    (h : HasCompatibleCircuitDecomposition (renamedEnds ends φ) (fun v => label (φ.symm v)) F) :
    HasCompatibleCircuitDecomposition ends label F := by
  obtain ⟨k,C,hC,hCover⟩ := h
  refine ⟨k,C,?_,hCover⟩
  intro i
  obtain ⟨hSub,⟨hNon,hDeg,hReach⟩,hCompat⟩ := hC i
  let hom : quotientCopySupport (renamedEnds ends φ) (C i) →g quotientCopySupport ends (C i) := ⟨φ.symm, by
      intro a b hab
      obtain ⟨hne,e,he,hee⟩ := (support_adj_iff_copy _ _ _ _).mp hab
      refine (support_adj_iff_copy _ _ _ _).mpr ⟨fun hn => hne (φ.symm.injective hn),e,he,?_⟩
      let changeEnds := Prod.map φ.symm φ.symm
      rcases hee with hp | hp
      · exact Or.inl (by simpa [renamedEnds,changeEnds] using congrArg changeEnds hp)
      · exact Or.inr (by simpa [renamedEnds,changeEnds] using congrArg changeEnds hp)⟩
  refine ⟨hSub,⟨hNon,?_,?_⟩,?_⟩
  · intro v hv
    simpa only [renamed_incidence] using
      hDeg (φ v) ((renamed_incidence ends φ (C i) v).symm ▸ hv)
  · intro v w hv hw
    have hr := hReach (φ v) (φ w)
      ((renamed_incidence ends φ (C i) v).symm ▸ hv)
      ((renamed_incidence ends φ (C i) w).symm ▸ hw)
    simpa [hom] using hr.map hom
  · intro v e f he hf heq
    exact hCompat (φ v) e f ((renamed_incidence ends φ (C i) v).symm ▸ he)
      ((renamed_incidence ends φ (C i) v).symm ▸ hf) (by simpa using heq)

/-- Relabel the vertices of a four-vertex quotient so that its sole
nonsingleton incidence vertex is zero. -/
theorem decompose_with_single_center [Fintype Q]
    (ends : E → Q × Q) (label : Q → E → L) (v : Q) (l : L) (F : Finset E)
    (hOrder : Fintype.card Q = 4) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hAdm : CutAdmissible ends label F)
    (hEven : ∀ w, Even (quotientIncidences ends F w).card)
    (hOtherDeg : ∀ w ≠ v, (quotientIncidences ends F w).card ≤ 6)
    (hOther : ∀ w ≠ v, ∀ e f, e ∈ quotientIncidences ends F w →
      f ∈ quotientIncidences ends F w → label w e = label w f → e = f)
    (r : ℕ) (hr : r = 3 ∨ r = 4)
    (hRootDeg : (quotientIncidences ends F v).card = 2*r)
    (hEll : ((quotientIncidences ends F v).filter fun e => label v e = l).card = r)
    (hSize : F.card ≤ 2*r+5) :
    HasCompatibleCircuitDecomposition ends label F := by
  let ψ := Fintype.equivFinOfCardEq hOrder
  let φ := ψ.trans (Equiv.swap (ψ v) 0)
  have hV : φ v = 0 := by simp [φ]
  apply decomposition_of_rename ends label φ F
  refine decompose_at_zero _ _ l F (fun e he h => hLoop e he (φ.injective h))
    (renamed_admissible ends label φ F hAdm) ?_ ?_ ?_ r hr ?_ ?_ hSize
  · intro w
    obtain ⟨x,rfl⟩ := φ.surjective w
    rw [renamed_incidence]
    exact hEven x
  · intro w hw
    obtain ⟨x,rfl⟩ := φ.surjective w
    rw [renamed_incidence]
    exact hOtherDeg x (fun h => hw ((congrArg φ h).trans hV))
  · intro w hw
    obtain ⟨x,rfl⟩ := φ.surjective w
    simpa only [renamed_incidence,Equiv.symm_apply_apply] using hOther x (fun h => hw ((congrArg φ h).trans hV))
  · rw [← hV,renamed_incidence,hRootDeg]
  · rw [← hV,renamed_incidence,Equiv.symm_apply_apply]
    exact hEll

/-- The mixed marked/unmarked certificate rules out a size-four
nontrivial incidence class in a minimal counterexample on at most four vertices. -/
theorem no_minimal_four_class [Fintype Q] (ends : E → Q × Q) (F : Finset E)
    (label : Q → E → E) (v : Q) (l : E)
    (hMin : IsMinimalIncidenceCounterexample ends F label)
    (hOrder : Fintype.card Q ≤ 4) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEll : ((quotientIncidences ends F v).filter fun e => label v e = l).card = 4) :
    False := by
  have hAtLeast := hMin.nontrivial_class_le_vertices hLoop v l (by omega)
  have hCard : Fintype.card Q = 4 := by omega
  have hMinDeg (w : Q) : (quotientIncidences ends F w).card ≤ 8 := by
    simpa [hEll] using hMin.degree_le_twice_nontrivial_class hLoop v l (by omega) w
  have hRootDeg : (quotientIncidences ends F v).card = 8 := by
    simpa only [hEll] using hMin.degree_eq_twice_nontrivial_class hLoop v l (by omega)
  obtain ⟨hSize,hLocal⟩ := hMin.four_class_copy_count_le_thirteen hLoop hOrder v l hEll
  have hOtherDeg (w : Q) (hw : w ≠ v) : (quotientIncidences ends F w).card ≤ 6 := by
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < _ from by omega :
      1 < ((quotientIncidences ends F v).filter (fun e => label v e = l)).card)
    obtain ⟨hxi,hxl⟩ := mem_filter.mp hx
    obtain ⟨hyi,hyl⟩ := mem_filter.mp hy
    have hSat := (hMin.restored_class_bound_and_saturation hLoop v x y hxi hyi hne
      (hxl.trans hyl.symm)).2
    rw [hxl,hEll] at hSat
    have hLt : (quotientIncidences ends F w).card ≠ 8 := fun hh =>
      hw (hSat hCard.symm (by decide) w hh)
    have hB := hMinDeg w
    have hEven := Nat.even_iff.mp (hMin.1 w)
    omega
  have hOther (w : Q) (hw : w ≠ v) (e f : E)
      (he : e ∈ quotientIncidences ends F w) (hf : f ∈ quotientIncidences ends F w)
      (hEq : label w e = label w f) : e = f := by
    by_contra hNe
    have hTwo : 2 ≤ ((quotientIncidences ends F w).filter (fun x => label w x = label w e)).card :=
      one_lt_card.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,f,mem_filter.mpr ⟨hf,hEq.symm⟩,hNe⟩
    exact hw (hLocal w (label w e) hTwo)
  exact hMin.2.2.1 (decompose_with_single_center ends label v l F hCard hLoop hMin.2.1
    hMin.1 hOtherDeg hOther 4 (Or.inr rfl) hRootDeg hEll hSize)

/-- After excluding the size-four case, only degree four and a bounded
size-three obstruction remain for the four-vertex quotient. -/
theorem exists_minimal_two_or_three_class_obstruction [Fintype Q]
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card) (hAdm : CutAdmissible ends label F)
    (hBad : ¬ HasCompatibleCircuitDecomposition ends label F) :
    ∃ A ⊆ F, ∃ c : Q → E → E, IncidenceRefines ends A c label ∧
      IsMinimalIncidenceCounterexample ends A c ∧
      ((∀ w, (quotientIncidences ends A w).card ≤ 4) ∨
       (A.card ≤ 12 ∧ (∀ w, (quotientIncidences ends A w).card ≤ 6) ∧
         ∃ v l, ((quotientIncidences ends A v).filter (fun e => c v e = l)).card = 3)) := by
  obtain ⟨A,hAF,c,hRef,hMin⟩ := exists_minimal_incidence_counterexample ends F label hEven hAdm hBad
  have hLoopA (e : E) (he : e ∈ A) := hLoop e (hAF he)
  obtain ⟨v,l,hr⟩ := hMin.exists_nontrivial_class hLoopA
  obtain ⟨hSize,hCopies,hDegree⟩ := hMin.four_vertex_size_bounds hLoopA hOrder v l hr
  refine ⟨A,hAF,c,hRef,hMin,?_⟩
  rcases hSize with h₂ | h₃ | h₄
  · exact Or.inl (hMin.degree_le_four_of_class_size_two hLoopA v l h₂)
  · rw [h₃] at hCopies hDegree
    exact Or.inr ⟨hCopies,hDegree,v,l,h₃⟩
  · exact (no_minimal_four_class ends A c v l hMin hOrder hLoopA h₄).elim

end Relabel

end OverfullWork.ChenShan.FourClassProfiles
