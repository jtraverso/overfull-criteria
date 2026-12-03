module

public import OverfullWork.ChenShanDiamondDegreeTwo

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- A set of crossing copies meets every class that attains the
admissibility bound on the given cut. -/
def CoversTightCutClasses
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (X : Finset (Fin 4)) (D : Finset E) : Prop :=
  ∀ v l, 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
    ∃ e ∈ D, Incident ends e v ∧ label v e = l

/-- Covering a tight class is equivalent to having a selected crossing copy in that class. -/
theorem coversTightCutClasses_crossing_iff
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F C : Finset E)
    (X : Finset (Fin 4)) :
    CoversTightCutClasses ends label F X (crossingCopies ends C X) ↔
      ∀ v l, 2 * (classCutCopies ends label F X v l).card = (crossingCopies ends F X).card →
        (classCutCopies ends label C X v l).Nonempty := by
  constructor
  · intro h v l ht
    obtain ⟨e,he,hv,hl⟩ := h v l ht
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,hv⟩,hl⟩⟩
  · intro h v l ht
    obtain ⟨e,he⟩ := h v l ht
    obtain ⟨hi,hl⟩ := mem_filter.mp he
    obtain ⟨hc,hv⟩ := mem_filter.mp hi
    exact ⟨e,hc,hv,hl⟩

private theorem coversTightCutClasses_compl
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F D : Finset E)
    (X : Finset (Fin 4)) :
    CoversTightCutClasses ends label F Xᶜ D ↔ CoversTightCutClasses ends label F X D := by
  simp only [CoversTightCutClasses,classCutCopies,crossingCopies_compl ends F X]

private theorem diamond_triangle_crossingCopies
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (X : Finset (Fin 4)) :
    crossingCopies ends {d,x,y} X =
      (if CopyCrosses X ((0 : Fin 4),2) then {d} else ∅) ∪
      (if CopyCrosses X ((0 : Fin 4),diamondTip u) then {x} else ∅) ∪
      (if CopyCrosses X ((2 : Fin 4),diamondTip u) then {y} else ∅) := by
  ext e
  have hD := diamond_crosses_of_mem_bundle ends F none X d hd
  have hX := diamond_crosses_of_mem_bundle ends F (some (u,false)) X x hx
  have hY := diamond_crosses_of_mem_bundle ends F (some (u,true)) X y hy
  change CopyCrosses X (ends d) ↔ CopyCrosses X ((0 : Fin 4),2) at hD
  change CopyCrosses X (ends x) ↔ CopyCrosses X ((0 : Fin 4),diamondTip u) at hX
  change CopyCrosses X (ends y) ↔ CopyCrosses X ((2 : Fin 4),diamondTip u) at hY
  have hSingle (i : E) (P : Prop) [Decidable P] :
      e ∈ (if P then {i} else ∅ : Finset E) ↔ e = i ∧ P := by
    by_cases h : P <;> simp [h]
  simp only [crossingCopies,mem_filter,mem_insert,mem_singleton,mem_union,hSingle]
  constructor
  · rintro ⟨rfl | rfl | rfl,h⟩
    · exact Or.inl (Or.inl ⟨rfl,hD.mp h⟩)
    · exact Or.inl (Or.inr ⟨rfl,hX.mp h⟩)
    · exact Or.inr ⟨rfl,hY.mp h⟩
  · rintro ((⟨rfl,h⟩ | ⟨rfl,h⟩) | ⟨rfl,h⟩)
    · exact ⟨Or.inl rfl,hD.mpr h⟩
    · exact ⟨Or.inr (Or.inl rfl),hX.mpr h⟩
    · exact ⟨Or.inr (Or.inr rfl),hY.mpr h⟩

/-- A diagonal cut meets a triangle in its diagonal copy and the
one selected arm at the triangle's tip. -/
theorem diamond_triangle_crossingCopies_diagonal
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true))) (s t : Bool) :
    crossingCopies ends {d,x,y} (diamondShore s t) = {d,if (if u then t else s) then y else x} := by
  rw [diamond_triangle_crossingCopies ends F u d x y hd hx hy]
  have hL := diamondArm_crosses_iff s t u false
  have hR := diamondArm_crosses_iff s t u true
  change CopyCrosses _ ((0 : Fin 4),diamondTip u) ↔ _ at hL
  change CopyCrosses _ ((2 : Fin 4),diamondTip u) ↔ _ at hR
  rw [hL,hR]
  cases (if u then t else s) <;> simp [diamondDiag_crosses]

/-- A shore containing the chosen tip and neither hub meets
the triangle in its two arms. -/
theorem diamond_triangle_crossingCopies_arms
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (X : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ X) (h2 : (2 : Fin 4) ∉ X) (hu : diamondTip u ∈ X) :
    crossingCopies ends {d,x,y} X = {x,y} := by
  rw [diamond_triangle_crossingCopies ends F u d x y hd hx hy]
  simp [CopyCrosses,h0,h2,hu]

private theorem diamond_triangle_cut_normalize
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (X : Finset (Fin 4)) (hCross : (crossingCopies ends {d,x,y} X).Nonempty) :
    ∃ Y : Finset (Fin 4), (X = Y ∨ Xᶜ = Y) ∧
      ((∃ s t, Y = diamondShore s t) ∨ Y = {diamondTip u} ∨ Y = {1,3}) := by
  by_cases hSep : CopyCrosses X ((0 : Fin 4),2)
  · obtain ⟨s,t,h⟩ := diamondShore_of_separating_hubs X hSep
    exact ⟨diamondShore s t,h,Or.inl ⟨s,t,rfl⟩⟩
  have hBound (Y : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ Y) (h2 : (2 : Fin 4) ∉ Y)
      (hY : (crossingCopies ends {d,x,y} Y).Nonempty) : Y = {diamondTip u} ∨ Y = {1,3} := by
    have hu : diamondTip u ∈ Y := by
      by_contra hn
      rw [diamond_triangle_crossingCopies ends F u d x y hd hx hy] at hY
      simp [CopyCrosses,h0,h2,hn] at hY
    have hV : ∀ (v : Fin 4), v ≠ 0 → v ≠ 2 → v = diamondTip u ∨ v = diamondTip (!u) := by
      cases u <;> simp only [diamondTip,Bool.not_false,Bool.not_true,ite_true] <;> decide
    by_cases hOther : diamondTip (!u) ∈ Y
    · right
      have heq : ({diamondTip u,diamondTip (!u)} : Finset (Fin 4)) = {1,3} := by
        cases u <;> simp [diamondTip,pair_comm]
      rw [← heq]
      ext q
      rw [mem_insert,mem_singleton]
      exact ⟨fun he => hV q (fun h => h0 (h ▸ he)) (fun h => h2 (h ▸ he)),
        fun h => h.elim (fun he => he.symm ▸ hu) (fun he => he.symm ▸ hOther)⟩
    · left
      ext q
      rw [mem_singleton]
      refine ⟨fun he => ?_,fun he => he.symm ▸ hu⟩
      exact (hV q (fun h => h0 (h ▸ he)) (fun h => h2 (h ▸ he))).resolve_right
        (fun h => hOther (h ▸ he))
  by_cases h0 : (0 : Fin 4) ∈ X
  · have h2 : (2 : Fin 4) ∈ X := by
      by_contra hn
      exact hSep (Or.inl ⟨h0,hn⟩)
    exact ⟨Xᶜ,Or.inr rfl,Or.inr (hBound Xᶜ (by simpa using h0) (by simpa using h2)
      (by simpa only [crossingCopies_compl] using hCross))⟩
  · have h2 : (2 : Fin 4) ∉ X := fun hn => hSep (Or.inr ⟨hn,h0⟩)
    exact ⟨X,Or.inl rfl,Or.inr (hBound X h0 h2 hCross)⟩

/-- An admissible diamond permits deleting a compatible triangle
exactly when its selected pairs cover the tight classes on the six
cuts the triangle crosses, up to taking complements. -/
theorem diamond_triangle_removable_iff
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (hLeft : label 0 d ≠ label 0 x) (hRight : label 2 d ≠ label 2 y)
    (hTip : label (diamondTip u) x ≠ label (diamondTip u) y) :
    CutAdmissible ends label (F \ {d,x,y}) ↔
      (∀ s t : Bool, CoversTightCutClasses ends label F (diamondShore s t)
        {d,if (if u then t else s) then y else x}) ∧
      CoversTightCutClasses ends label F {diamondTip u} {x,y} ∧
      CoversTightCutClasses ends label F {1,3} {x,y} := by
  let C : Finset E := {d,x,y}
  have hCirc := (triangle_is_compatible_circuit ends label F 0 2 (diamondTip u)
    (by decide) (by cases u <;> decide) (by cases u <;> decide) d x y hd hx hy hLeft hRight hTip).1
  have hSub : C ⊆ F := by
    intro e he
    simp only [C,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ((mem_parallelBundle ends F 0 2 _).mp hd).1
    · exact ((mem_parallelBundle ends F 0 (diamondTip u) _).mp hx).1
    · exact ((mem_parallelBundle ends F 2 (diamondTip u) _).mp hy).1
  have hNeX : d ≠ x := fun h => hLeft (congrArg (label 0) h)
  have hNeY : d ≠ y := fun h => hRight (congrArg (label 2) h)
  have hNeXY : x ≠ y := fun h => hTip (congrArg (label (diamondTip u)) h)
  have hCard : C.card = 3 := by
    rw [show C = insert d {x,y} from rfl,card_insert_of_notMem (by simp [hNeX,hNeY]),card_pair hNeXY]
  have hDiag (s t : Bool) := diamond_triangle_crossingCopies_diagonal ends F u d x y hd hx hy s t
  have hSingle := diamond_triangle_crossingCopies_arms ends F u d x y hd hx hy {diamondTip u}
    (by cases u <;> decide) (by cases u <;> decide) (mem_singleton_self _)
  have hBoth := diamond_triangle_crossingCopies_arms ends F u d x y hd hx hy {1,3}
    (by decide) (by decide) (by cases u <;> decide)
  rw [cutAdmissible_sdiff_triangle_iff ends label F C (diamond_no_loops ends F hSupport)
    hSub hCirc hCard hEven hAdm]
  constructor
  · intro h
    have hTest (X : Finset (Fin 4)) (P : Finset E)
        (heq : crossingCopies ends C X = P) (hp : P.Nonempty) :
        CoversTightCutClasses ends label F X P := by
      rw [← heq,coversTightCutClasses_crossing_iff]
      exact h X (heq.symm ▸ hp)
    exact ⟨fun s t => hTest (diamondShore s t) _ (hDiag s t) ⟨d,mem_insert_self _ _⟩,
      hTest _ _ hSingle ⟨x,mem_insert_self _ _⟩,hTest _ _ hBoth ⟨x,mem_insert_self _ _⟩⟩
  · rintro ⟨hD,hS,hB⟩ X hCross
    apply (coversTightCutClasses_crossing_iff ends label F C X).mp
    obtain ⟨Y,hXY,hY⟩ := diamond_triangle_cut_normalize ends F u d x y hd hx hy X hCross
    have hGood : CoversTightCutClasses ends label F Y (crossingCopies ends C Y) := by
      rcases hY with ⟨s,t,rfl⟩ | rfl | rfl
      · rw [hDiag]
        exact hD s t
      · rw [hSingle]
        exact hS
      · rw [hBoth]
        exact hB
    rcases hXY with rfl | hY
    · exact hGood
    · rw [← hY,crossingCopies_compl,coversTightCutClasses_compl] at hGood
      exact hGood

/-- Because the tips are nonadjacent, the cut separating them from
the hubs is the disjoint union of their singleton cuts. -/
theorem diamond_tips_cut_eq_disjoint_union
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (hSupport : IsDiamondSupport ends F) :
    crossingCopies ends F {1,3} = crossingCopies ends F {1} ∪ crossingCopies ends F {3} ∧
      Disjoint (crossingCopies ends F {1}) (crossingCopies ends F {3}) := by
  have hCases (a : DiamondBundleIndex) :
      (CopyCrosses ({1,3} : Finset (Fin 4)) (diamondBundleEnds a) ↔
        CopyCrosses ({1} : Finset (Fin 4)) (diamondBundleEnds a) ∨
          CopyCrosses ({3} : Finset (Fin 4)) (diamondBundleEnds a)) ∧
      ¬ (CopyCrosses ({1} : Finset (Fin 4)) (diamondBundleEnds a) ∧
        CopyCrosses ({3} : Finset (Fin 4)) (diamondBundleEnds a)) := by
    cases a with
    | none => simp [CopyCrosses,diamondBundleEnds]
    | some p =>
      rcases p with ⟨t,h⟩
      cases t <;> cases h <;> simp [CopyCrosses,diamondBundleEnds,diamondTip,diamondHub]
  have hCopy (e : E) (he : e ∈ F) :
      (CopyCrosses ({1,3} : Finset (Fin 4)) (ends e) ↔
        CopyCrosses ({1} : Finset (Fin 4)) (ends e) ∨ CopyCrosses ({3} : Finset (Fin 4)) (ends e)) ∧
      ¬ (CopyCrosses ({1} : Finset (Fin 4)) (ends e) ∧ CopyCrosses ({3} : Finset (Fin 4)) (ends e)) := by
    obtain ⟨a,ha⟩ := hSupport e he
    have hBundle : e ∈ diamondBundle ends F a := (mem_parallelBundle ends F _ _ e).mpr ⟨he,ha⟩
    simpa only [diamond_crosses_of_mem_bundle ends F a _ e hBundle] using hCases a
  constructor
  · ext e
    simp only [crossingCopies,mem_union,mem_filter]
    by_cases he : e ∈ F
    · simp only [he,true_and,(hCopy e he).1]
    · simp [he]
  · rw [Finset.disjoint_left]
    intro e he1 he3
    obtain ⟨he,h1⟩ := mem_filter.mp he1
    exact (hCopy e he).2 ⟨h1,(mem_filter.mp he3).2⟩

/-- Tightness on the two-tip shore implies tightness on both singleton
tip shores, in the same class and at the same vertex. -/
theorem diamond_tips_tight_implies_singleton_tight
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F) (v : Fin 4) (l : L)
    (hTight : 2 * (classCutCopies ends label F {1,3} v l).card = (crossingCopies ends F {1,3}).card)
    (u : Bool) :
    2 * (classCutCopies ends label F {diamondTip u} v l).card =
      (crossingCopies ends F {diamondTip u}).card := by
  obtain ⟨hCut,hDis⟩ := diamond_tips_cut_eq_disjoint_union ends F hSupport
  have hClass : classCutCopies ends label F {1,3} v l =
      classCutCopies ends label F {1} v l ∪ classCutCopies ends label F {3} v l := by
    unfold classCutCopies quotientIncidences
    rw [hCut,filter_union,filter_union]
  have hSub (X : Finset (Fin 4)) : classCutCopies ends label F X v l ⊆ crossingCopies ends F X :=
    (filter_subset _ _).trans (filter_subset _ _)
  rw [hClass,card_union_of_disjoint (hDis.mono (hSub _) (hSub _)),
    hCut,card_union_of_disjoint hDis] at hTight
  have h1 := hAdm {1} v l
  have h3 := hAdm {3} v l
  cases u
  · change 2 * (classCutCopies ends label F {1} v l).card = (crossingCopies ends F {1}).card
    omega
  · change 2 * (classCutCopies ends label F {3} v l).card = (crossingCopies ends F {3}).card
    omega

/-- The four diagonal cuts and the chosen tip's singleton suffice
to test whether a compatible diamond triangle can be removed. -/
theorem diamond_triangle_removable_iff_five_cuts
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (hLeft : label 0 d ≠ label 0 x) (hRight : label 2 d ≠ label 2 y)
    (hTip : label (diamondTip u) x ≠ label (diamondTip u) y) :
    CutAdmissible ends label (F \ {d,x,y}) ↔
      (∀ s t : Bool, CoversTightCutClasses ends label F (diamondShore s t)
        {d,if (if u then t else s) then y else x}) ∧
      CoversTightCutClasses ends label F {diamondTip u} {x,y} := by
  rw [diamond_triangle_removable_iff ends label F hSupport hAdm hEven u d x y
    hd hx hy hLeft hRight hTip]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  intro v l hTight
  exact h.2 v l (diamond_tips_tight_implies_singleton_tight ends label F hSupport hAdm v l hTight u)

/-- The smaller arm size at one tip. -/
noncomputable def diamondTipMinimum
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (u : Bool) : ℕ :=
  min (diamondBundle ends F (some (u,false))).card (diamondBundle ends F (some (u,true))).card

private theorem diamond_tip_minimum_le_arm
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (u c : Bool) :
    diamondTipMinimum ends F u ≤ (diamondBundle ends F (some (u,c))).card := by
  cases c
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- A tip can have a tight class on a diagonal cut only when its
smaller arm exceeds the smaller arm at the other tip by at least
the diagonal size. -/
theorem diamond_tip_tight_requires_minimum_gap
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (s t u : Bool) (l : L)
    (ht : 2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) l).card =
      (crossingCopies ends F (diamondShore s t)).card) :
    (diamondBundle ends F none).card + diamondTipMinimum ends F (!u) ≤ diamondTipMinimum ends F u := by
  rw [diamond_classCutCopies_card ends label F hSupport,diamond_crossingCopies_card ends F hSupport,
    diamond_diag_fiber_empty_at_tip ends label F u l,card_empty,zero_add] at ht
  cases u
  · rw [diamond_arm_fiber_empty_at_other_tip ends label F true false t (by decide),card_empty,add_zero] at ht
    have hf := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm false s (diamondTip false) l
    have hmin := diamond_tip_minimum_le_arm ends F true t
    change 2 * (diamondFiber ends label F (some (false,s)) (diamondTip false) l).card ≤
      (diamondBundle ends F (some (false,s))).card + diamondTipMinimum ends F false at hf
    change (diamondBundle ends F none).card + diamondTipMinimum ends F true ≤ diamondTipMinimum ends F false
    omega
  · rw [diamond_arm_fiber_empty_at_other_tip ends label F false true s (by decide),card_empty,zero_add] at ht
    have hf := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm true t (diamondTip true) l
    have hmin := diamond_tip_minimum_le_arm ends F false s
    change 2 * (diamondFiber ends label F (some (true,t)) (diamondTip true) l).card ≤
      (diamondBundle ends F (some (true,t))).card + diamondTipMinimum ends F true at hf
    change (diamondBundle ends F none).card + diamondTipMinimum ends F false ≤ diamondTipMinimum ends F true
    omega

/-- The tight classes at a tip, when they occur on diagonal cuts,
can occur at only one tip of a diamond with a positive diagonal. -/
theorem diamond_diagonal_tight_tips_are_unique
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hPos : 0 < (diamondBundle ends F none).card)
    (u v s t s' t' : Bool) (l l' : L)
    (ht : 2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) l).card =
      (crossingCopies ends F (diamondShore s t)).card)
    (ht' : 2 * (classCutCopies ends label F (diamondShore s' t') (diamondTip v) l').card =
      (crossingCopies ends F (diamondShore s' t')).card) :
    u = v := by
  have h1 := diamond_tip_tight_requires_minimum_gap ends label F hSupport hAdm s t u l ht
  have h2 := diamond_tip_tight_requires_minimum_gap ends label F hSupport hAdm s' t' v l' ht'
  cases u <;> cases v
  · rfl
  · change _ + diamondTipMinimum ends F true ≤ diamondTipMinimum ends F false at h1
    change _ + diamondTipMinimum ends F false ≤ diamondTipMinimum ends F true at h2
    omega
  · change _ + diamondTipMinimum ends F false ≤ diamondTipMinimum ends F true at h1
    change _ + diamondTipMinimum ends F true ≤ diamondTipMinimum ends F false at h2
    omega
  · rfl

/-- Labels that must be supplied by the diagonal copy when a triangle
uses tip u. On the witnessing cut the selected arm is at the other hub. -/
def DiamondForcedDiagonalLabel
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (u h : Bool) (l : L) : Prop :=
  ∃ s t : Bool, (if u then t else s) ≠ h ∧
    2 * (classCutCopies ends label F (diamondShore s t) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore s t)).card

/-- If a triangle through a tip with strictly larger minimum arm is
selected, each label it must take from the diagonal is a strict
majority in the diagonal bundle at its hub. -/
theorem diamond_forcedDiagonalLabel_majority
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (u h : Bool) (l : L) (hGap : diamondTipMinimum ends F (!u) < diamondTipMinimum ends F u)
    (hMark : DiamondForcedDiagonalLabel ends label F u h l) :
    (diamondBundle ends F none).card <
      2 * ((diamondBundle ends F none).filter (fun e => label (diamondHub h) e = l)).card := by
  obtain ⟨s,t,hArm,ht⟩ := hMark
  rw [diamond_classCutCopies_card ends label F hSupport,diamond_crossingCopies_card ends F hSupport,
    diamondFiber_eq_filter_of_endpoint ends label F none _ _ (diamond_hub_endpoint h)] at ht
  cases u
  · change s ≠ h at hArm
    rw [diamond_arm_fiber_empty_at_other_hub ends label F false s h hArm,card_empty,add_zero] at ht
    have hf := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm true t (diamondHub h) l
    change 2 * (diamondFiber ends label F (some (true,t)) (diamondHub h) l).card ≤
      (diamondBundle ends F (some (true,t))).card + diamondTipMinimum ends F true at hf
    change diamondTipMinimum ends F true < diamondTipMinimum ends F false at hGap
    have hMin := diamond_tip_minimum_le_arm ends F false s
    omega
  · change t ≠ h at hArm
    rw [diamond_arm_fiber_empty_at_other_hub ends label F true t h hArm,card_empty,add_zero] at ht
    have hf := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm false s (diamondHub h) l
    change 2 * (diamondFiber ends label F (some (false,s)) (diamondHub h) l).card ≤
      (diamondBundle ends F (some (false,s))).card + diamondTipMinimum ends F false at hf
    change diamondTipMinimum ends F false < diamondTipMinimum ends F true at hGap
    have hMin := diamond_tip_minimum_le_arm ends F true t
    omega

/-- When the two tip minima differ, at the tip with the larger one a
single diagonal copy satisfies all diagonal-only tight labels at both hubs. -/
theorem exists_diamond_copy_covering_forced_labels
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hPos : 0 < (diamondBundle ends F none).card) (u : Bool)
    (hGap : diamondTipMinimum ends F (!u) < diamondTipMinimum ends F u) :
    ∃ e ∈ diamondBundle ends F none, ∀ h l,
      DiamondForcedDiagonalLabel ends label F u h l → label (diamondHub h) e = l := by
  let B := diamondBundle ends F none
  change 0 < B.card at hPos
  let T (h : Bool) (l : L) := DiamondForcedDiagonalLabel ends label F u h l
  let fiber (h : Bool) (l : L) := B.filter (fun e => label (diamondHub h) e = l)
  have hMajor (h : Bool) (l : L) (hl : T h l) : B.card < 2 * (fiber h l).card :=
    diamond_forcedDiagonalLabel_majority ends label F hSupport hAdm u h l hGap hl
  have hAtMost (h : Bool) (l r : L) (hl : T h l) (hr : T h r) : l = r := by
    by_contra hn
    have hPart := card_label_pair_partition B (label (diamondHub h)) l r hn
    change (fiber h l).card + (fiber h r).card + _ = B.card at hPart
    have hL := hMajor h l hl
    have hR := hMajor h r hr
    omega
  have hPick (h : Bool) : ∃ A : Finset E, A ⊆ B ∧ B.card < 2*A.card ∧
      ∀ e ∈ A, ∀ l, T h l → label (diamondHub h) e = l := by
    by_cases hT : ∃ l, T h l
    · obtain ⟨r,hr⟩ := hT
      refine ⟨fiber h r,filter_subset _ _,hMajor h r hr,?_⟩
      intro e he l hl
      exact (mem_filter.mp he).2.trans (hAtMost h r l hr hl)
    · exact ⟨B,Subset.rfl,by omega,fun _ _ l hl => (hT ⟨l,hl⟩).elim⟩
  obtain ⟨A0,hA0,hSize0,hLab0⟩ := hPick false
  obtain ⟨A2,hA2,hSize2,hLab2⟩ := hPick true
  have hUnion := card_le_card (union_subset hA0 hA2)
  have hBound := card_union_add_card_inter A0 A2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A0 ∩ A2).card by omega)
  obtain ⟨he0,he2⟩ := mem_inter.mp he
  refine ⟨e,hA0 he0,?_⟩
  intro h l hl
  cases h
  · exact hLab0 e he0 l hl
  · exact hLab2 e he2 l hl

/-- A removable triangle must use a tip that has a tight class on
any of the four diagonal cuts. -/
theorem diamond_removable_triangle_uses_tight_tip
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (hLeft : label 0 d ≠ label 0 x) (hRight : label 2 d ≠ label 2 y)
    (hTip : label (diamondTip u) x ≠ label (diamondTip u) y)
    (hRem : CutAdmissible ends label (F \ {d,x,y}))
    (v s t : Bool) (l : L)
    (hTight : 2 * (classCutCopies ends label F (diamondShore s t) (diamondTip v) l).card =
      (crossingCopies ends F (diamondShore s t)).card) :
    u = v := by
  have hCover := (diamond_triangle_removable_iff ends label F hSupport hAdm hEven u d x y
    hd hx hy hLeft hRight hTip).mp hRem
  obtain ⟨e,he,hv,_⟩ := hCover.1 s t (diamondTip v) l hTight
  have hDiag : ¬ Incident ends d (diamondTip v) := by
    have hAlias := bundle_incident ends F 0 2 d hd (diamondTip v)
    rw [hAlias]
    cases v <;> simp [diamondTip]
  by_contra hne
  have hX : ¬ Incident ends x (diamondTip v) := by
    rw [bundle_incident ends F 0 (diamondTip u) x hx (diamondTip v)]
    cases u <;> cases v <;> simp_all [diamondTip]
  have hY : ¬ Incident ends y (diamondTip v) := by
    rw [bundle_incident ends F 2 (diamondTip u) y hy (diamondTip v)]
    cases u <;> cases v <;> simp_all [diamondTip]
  simp only [mem_insert,mem_singleton] at he
  rcases he with he | he
  · exact hDiag (he ▸ hv)
  · cases hs : (if u then t else s)
    · exact hX ((by simpa [hs] using he : e = x) ▸ hv)
    · exact hY ((by simpa [hs] using he : e = y) ▸ hv)

/-- Every removable triangle uses a diagonal copy carrying all the
labels forced by cuts whose arm crosses at the other hub. -/
theorem diamond_removable_triangle_has_forced_diagonal_labels
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (u : Bool) (d x y : E)
    (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,false)))
    (hy : y ∈ diamondBundle ends F (some (u,true)))
    (hLeft : label 0 d ≠ label 0 x) (hRight : label 2 d ≠ label 2 y)
    (hTip : label (diamondTip u) x ≠ label (diamondTip u) y)
    (hRem : CutAdmissible ends label (F \ {d,x,y})) (h : Bool) (l : L)
    (hMark : DiamondForcedDiagonalLabel ends label F u h l) : label (diamondHub h) d = l := by
  have hCover := (diamond_triangle_removable_iff ends label F hSupport hAdm hEven u d x y
    hd hx hy hLeft hRight hTip).mp hRem
  obtain ⟨s,t,hSide,hTight⟩ := hMark
  obtain ⟨e,he,hv,hl⟩ := hCover.1 s t (diamondHub h) l hTight
  simp only [mem_insert,mem_singleton] at he
  rcases he with he | he
  · exact he ▸ hl
  · cases hs : (if u then t else s)
    · have hE : e = x := by simpa [hs] using he
      rw [hE,bundle_incident ends F 0 (diamondTip u) x hx] at hv
      rw [hs] at hSide
      cases u <;> cases h <;> simp_all [diamondHub,diamondTip]
    · have hE : e = y := by simpa [hs] using he
      rw [hE,bundle_incident ends F 2 (diamondTip u) y hy] at hv
      rw [hs] at hSide
      cases u <;> cases h <;> simp_all [diamondHub,diamondTip]

/-- After choosing a diagonal copy, at each hub at most one label
tight on a diagonal cut still needs to be supplied by an arm. -/
theorem diamond_missed_tight_hub_label_unique
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (d : E) (hd : d ∈ diamondBundle ends F none)
    (h s t s' t' : Bool) (l r : L)
    (hL : 2 * (classCutCopies ends label F (diamondShore s t) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore s t)).card)
    (hR : 2 * (classCutCopies ends label F (diamondShore s' t') (diamondHub h) r).card =
      (crossingCopies ends F (diamondShore s' t')).card)
    (hnl : label (diamondHub h) d ≠ l) (hnr : label (diamondHub h) d ≠ r) : l = r := by
  by_contra! hn
  have hHit := diamond_two_tight_hub_labels_exhaust_diagonal ends label F hSupport hAdm
    s t s' t' h l r hn hL hR d hd
  exact hHit.elim hnl hnr

/-- At a tip with the minimum-arm gap required for a tight tip class,
a tight hub label missed by the chosen diagonal copy occurs on the
selected arm whenever that arm crosses at the hub. -/
theorem diamond_missed_tight_hub_label_occurs_on_selected_arm
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (d : E) (hd : d ∈ diamondBundle ends F none)
    (u h s t : Bool) (l : L)
    (hGap : (diamondBundle ends F none).card + diamondTipMinimum ends F (!u) ≤ diamondTipMinimum ends F u)
    (hSide : (if u then t else s) = h)
    (hTight : 2 * (classCutCopies ends label F (diamondShore s t) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore s t)).card)
    (hMiss : label (diamondHub h) d ≠ l) :
    ∃ e ∈ diamondBundle ends F (some (u,h)), label (diamondHub h) e = l := by
  have hSmaller : (diamondFiber ends label F none (diamondHub h) l).card <
      (diamondBundle ends F none).card := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F none _ _ (diamond_hub_endpoint h)]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro he
    have hf : d ∈ (diamondBundle ends F none).filter (fun e => label (diamondHub h) e = l) :=
      he.symm ▸ hd
    exact hMiss (mem_filter.mp hf).2
  rw [diamond_classCutCopies_card ends label F hSupport,diamond_crossingCopies_card ends F hSupport] at hTight
  have hOccurrence (c : Bool)
      (hc : 0 < (diamondFiber ends label F (some (c,h)) (diamondHub h) l).card) :
      ∃ e ∈ diamondBundle ends F (some (c,h)), label (diamondHub h) e = l := by
    obtain ⟨e,he⟩ := card_pos.mp hc
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2.2⟩
  cases u
  · change s = h at hSide
    rw [hSide] at hTight
    have hf := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm true t (diamondHub h) l
    change 2 * (diamondFiber ends label F (some (true,t)) (diamondHub h) l).card ≤
      (diamondBundle ends F (some (true,t))).card + diamondTipMinimum ends F true at hf
    change _ + diamondTipMinimum ends F true ≤ diamondTipMinimum ends F false at hGap
    have hmin := diamond_tip_minimum_le_arm ends F false h
    exact hOccurrence false (by omega)
  · change t = h at hSide
    rw [hSide] at hTight
    have hf := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm false s (diamondHub h) l
    change 2 * (diamondFiber ends label F (some (false,s)) (diamondHub h) l).card ≤
      (diamondBundle ends F (some (false,s))).card + diamondTipMinimum ends F false at hf
    change _ + diamondTipMinimum ends F false ≤ diamondTipMinimum ends F true at hGap
    have hmin := diamond_tip_minimum_le_arm ends F true h
    exact hOccurrence true (by omega)

end OverfullWork.ChenShan
