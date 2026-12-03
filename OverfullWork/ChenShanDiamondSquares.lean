module

public import OverfullWork.ChenShanDiamondForcedTip

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

private theorem diamond_cut_normalize (X : Finset (Fin 4)) :
    ∃ Y : Finset (Fin 4), (X = Y ∨ Xᶜ = Y) ∧
      ((∃ s t, Y = diamondShore s t) ∨ (∃ u, Y = {diamondTip u}) ∨ Y = {1,3} ∨ Y = ∅) := by
  by_cases hSep : CopyCrosses X ((0 : Fin 4),2)
  · obtain ⟨s,t,hs⟩ := diamondShore_of_separating_hubs X hSep
    exact ⟨diamondShore s t,hs,Or.inl ⟨s,t,rfl⟩⟩
  have hNorm (Y : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ Y) (h2 : (2 : Fin 4) ∉ Y) :
      (∃ u, Y = {diamondTip u}) ∨ Y = {1,3} ∨ Y = ∅ := by
    by_cases h1 : (1 : Fin 4) ∈ Y <;> by_cases h3 : (3 : Fin 4) ∈ Y
    · refine Or.inr (Or.inl ?_)
      ext v
      fin_cases v <;> simp [h0,h1,h2,h3]
    · refine Or.inl ⟨false,?_⟩
      ext v
      fin_cases v <;> simp [diamondTip,h0,h1,h2,h3]
    · refine Or.inl ⟨true,?_⟩
      ext v
      fin_cases v <;> simp [diamondTip,h0,h1,h2,h3]
    · refine Or.inr (Or.inr ?_)
      ext v
      fin_cases v <;> simp [h0,h1,h2,h3]
  by_cases h0 : (0 : Fin 4) ∈ X
  · have h2 : (2 : Fin 4) ∈ X := by
      by_contra hn
      exact hSep (Or.inl ⟨h0,hn⟩)
    exact ⟨Xᶜ,Or.inr rfl,Or.inr (hNorm Xᶜ (by simpa using h0) (by simpa using h2))⟩
  · have h2 : (2 : Fin 4) ∉ X := fun hn => hSep (Or.inr ⟨hn,h0⟩)
    exact ⟨X,Or.inl rfl,Or.inr (hNorm X h0 h2)⟩

private theorem diamond_classCutCopies_tips_union
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (v : Fin 4) (l : L) :
    classCutCopies ends label F {1,3} v l =
      classCutCopies ends label F {1} v l ∪ classCutCopies ends label F {3} v l ∧
    Disjoint (classCutCopies ends label F {1} v l) (classCutCopies ends label F {3} v l) := by
  obtain ⟨hCut,hDis⟩ := diamond_tips_cut_eq_disjoint_union ends F hS
  constructor
  · unfold classCutCopies quotientIncidences
    rw [hCut,filter_union,filter_union]
  · exact hDis.mono ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))

/-- A class with slack two on the two-tip cut is tight on at least
one of its two singleton summands. -/
theorem diamond_tips_slack_two_implies_singleton_tight
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (v : Fin 4) (l : L)
    (hNear : 2 * (classCutCopies ends label F {1,3} v l).card + 2 =
      (crossingCopies ends F {1,3}).card) :
    ∃ u : Bool, 2 * (classCutCopies ends label F {diamondTip u} v l).card =
      (crossingCopies ends F {diamondTip u}).card := by
  obtain ⟨hCut,hDis⟩ := diamond_tips_cut_eq_disjoint_union ends F hS
  obtain ⟨hClass,hDisClass⟩ := diamond_classCutCopies_tips_union ends label F hS v l
  rw [hCut,hClass,card_union_of_disjoint hDis,card_union_of_disjoint hDisClass] at hNear
  have hL := hAdm {1} v l
  have hR := hAdm {3} v l
  have hP := Nat.even_iff.mp (even_crossingCopies ends F {1} (diamond_no_loops ends F hS) hEven)
  have hQ := Nat.even_iff.mp (even_crossingCopies ends F {3} (diamond_no_loops ends F hS) hEven)
  by_cases hT : 2 * (classCutCopies ends label F {1} v l).card = (crossingCopies ends F {1}).card
  · exact ⟨false,hT⟩
  · refine ⟨true,?_⟩
    change 2 * (classCutCopies ends label F {3} v l).card = (crossingCopies ends F {3}).card
    omega

/-- For a compatible diamond square, the two-tip cut must have all
classes strict. The four diagonal cuts and the two tip singleton
cuts must meet their tight classes. These conditions are sufficient:
the singleton checks already cover slack two on the two-tip cut. -/
theorem diamond_square_removable_iff
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F C : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hSub : C ⊆ F) (hCompat : RespectsIncidenceClasses ends label C)
    (hDiagonal : diamondBundle ends C none = ∅)
    (hArms : ∀ u h : Bool, (diamondBundle ends C (some (u,h))).card = 1) :
    CutAdmissible ends label (F \ C) ↔
      (∀ v l, 2 * (classCutCopies ends label F {1,3} v l).card < (crossingCopies ends F {1,3}).card) ∧
      (∀ s t : Bool, CoversTightCutClasses ends label F (diamondShore s t)
        (crossingCopies ends C (diamondShore s t))) ∧
      (∀ u : Bool, CoversTightCutClasses ends label F {diamondTip u}
        (crossingCopies ends C {diamondTip u})) := by
  have hSC : IsDiamondSupport ends C := fun e he => hS e (hSub he)
  have hDiag (s t : Bool) : (crossingCopies ends C (diamondShore s t)).card = 2 := by
    rw [diamond_crossingCopies_card ends C hSC,hDiagonal,card_empty,hArms,hArms]
  have hOne (u : Bool) : (crossingCopies ends C {diamondTip u}).card = 2 := by
    rw [crossingCopies_diamondTip ends C hSC,
      card_union_of_disjoint (diamondBundle_disjoint ends C _ _ (by simp)),hArms,hArms]
  have hTips : (crossingCopies ends C {1,3}).card = 4 := by
    obtain ⟨hCut,hDis⟩ := diamond_tips_cut_eq_disjoint_union ends C hSC
    rw [hCut,card_union_of_disjoint hDis]
    change (crossingCopies ends C {diamondTip false}).card +
      (crossingCopies ends C {diamondTip true}).card = 4
    rw [hOne,hOne]
  constructor
  · intro hRest
    have hTwoHit (X : Finset (Fin 4)) (hLoss : (crossingCopies ends C X).card = 2) :
        CoversTightCutClasses ends label F X (crossingCopies ends C X) := by
      apply (coversTightCutClasses_crossing_iff ends label F C X).mpr
      intro v l hT
      obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hSub X v l
      have hR := hRest X v l
      exact card_pos.mp (by omega)
    refine ⟨?_,fun s t => hTwoHit _ (hDiag s t),fun u => hTwoHit _ (hOne u)⟩
    intro v l
    obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hSub {1,3} v l
    have hPos := compatible_classCutCopies_card_le_one ends label C hCompat {1,3} v l
    have hR := hRest {1,3} v l
    omega
  · rintro ⟨hStrict,hDiagHit,hOneHit⟩
    apply (cutAdmissible_iff_small_shores ends label (F \ C) (by simp)).mpr
    intro X _ v l
    have hLossTwo (Y : Finset (Fin 4)) (hTwo : (crossingCopies ends C Y).card = 2)
        (hHit : CoversTightCutClasses ends label F Y (crossingCopies ends C Y)) :
        2 * (classCutCopies ends label (F \ C) Y v l).card ≤ (crossingCopies ends (F \ C) Y).card := by
      obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hSub Y v l
      have hOld := hAdm Y v l
      have hParity := Nat.even_iff.mp (even_crossingCopies ends F Y (diamond_no_loops ends F hS) hEven)
      by_cases hT : 2 * (classCutCopies ends label F Y v l).card = (crossingCopies ends F Y).card
      · have hPos := card_pos.mpr ((coversTightCutClasses_crossing_iff ends label F C Y).mp hHit v l hT)
        omega
      · omega
    obtain ⟨Y,hXY,hY⟩ := diamond_cut_normalize X
    have hY' : 2 * (classCutCopies ends label (F \ C) Y v l).card ≤ (crossingCopies ends (F \ C) Y).card := by
      rcases hY with ⟨s,t,rfl⟩ | ⟨u,rfl⟩ | rfl | rfl
      · exact hLossTwo _ (hDiag s t) (hDiagHit s t)
      · exact hLossTwo _ (hOne u) (hOneHit u)
      · obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hSub {1,3} v l
        have hStr := hStrict v l
        have hParity := Nat.even_iff.mp (even_crossingCopies ends F {1,3} (diamond_no_loops ends F hS) hEven)
        by_cases hN : 2 * (classCutCopies ends label F {1,3} v l).card + 2 = (crossingCopies ends F {1,3}).card
        · obtain ⟨u,hu⟩ := diamond_tips_slack_two_implies_singleton_tight ends label F hS hAdm hEven v l hN
          obtain ⟨e,he,hv,hl⟩ := hOneHit u v l hu
          have he' : e ∈ crossingCopies ends C {1,3} := by
            rw [(diamond_tips_cut_eq_disjoint_union ends C hSC).1]
            cases u
            · exact mem_union_left _ he
            · exact mem_union_right _ he
          have hMem : e ∈ classCutCopies ends label C {1,3} v l :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨he',hv⟩,hl⟩
          have hPos := card_pos.mpr ⟨e,hMem⟩
          omega
        · omega
      · simp [classCutCopies,quotientIncidences,crossingCopies,CopyCrosses]
    rcases hXY with rfl | heq
    · exact hY'
    · simpa only [← heq,classCutCopies,crossingCopies_compl] using hY'

end OverfullWork.ChenShan
