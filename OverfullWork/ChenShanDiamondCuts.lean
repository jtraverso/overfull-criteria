module

public import OverfullWork.ChenShanLargestSquareBundle

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- The two hubs of the diamond support. -/
def diamondHub (h : Bool) : Fin 4 := if h then 2 else 0

/-- The two vertices off the diagonal. -/
def diamondTip (t : Bool) : Fin 4 := if t then 3 else 1

/-- The diagonal has index none. An arm is indexed by its tip and hub. -/
abbrev DiamondBundleIndex := Option (Bool × Bool)

def diamondBundleEnds : DiamondBundleIndex → Fin 4 × Fin 4
  | none => (0,2)
  | some (t,h) => (diamondHub h, diamondTip t)

/-- The copies at one of the five possible endpoint pairs. -/
noncomputable def diamondBundle (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (a : DiamondBundleIndex) : Finset E :=
  parallelBundle ends F (diamondBundleEnds a).1 (diamondBundleEnds a).2

def IsDiamondSupport (ends : E → Fin 4 × Fin 4) (F : Finset E) : Prop :=
  ∀ e ∈ F, ∃ a : DiamondBundleIndex,
    ends e = diamondBundleEnds a ∨ ends e = (diamondBundleEnds a).swap

/-- Shores separating the hubs, oriented to contain hub 0.
The two Boolean coordinates identify the arms crossing the shore. -/
noncomputable def diamondShore (s t : Bool) : Finset (Fin 4) :=
  univ.filter (fun q => q = 0 ∨ (q = 1 ∧ s = true) ∨ (q = 3 ∧ t = true))

private theorem diamondEnds_index_eq (a b : DiamondBundleIndex)
    (h : diamondBundleEnds a = diamondBundleEnds b ∨ diamondBundleEnds a = (diamondBundleEnds b).swap) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some p =>
      rcases p with ⟨t,q⟩
      cases t <;> cases q <;> simp [diamondBundleEnds,diamondHub,diamondTip] at h
  | some p =>
    rcases p with ⟨t,q⟩
    cases b with
    | none => cases t <;> cases q <;> simp [diamondBundleEnds,diamondHub,diamondTip] at h
    | some p =>
      rcases p with ⟨t',q'⟩
      cases t <;> cases q <;> cases t' <;> cases q' <;>
        simp_all [diamondBundleEnds,diamondHub,diamondTip]

theorem diamondBundle_disjoint (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (a b : DiamondBundleIndex) (hNe : a ≠ b) :
    Disjoint (diamondBundle ends F a) (diamondBundle ends F b) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  obtain ⟨_,ha⟩ := (mem_parallelBundle ends F _ _ e).mp ha
  obtain ⟨_,hb⟩ := (mem_parallelBundle ends F _ _ e).mp hb
  apply hNe
  apply diamondEnds_index_eq
  change ends e = diamondBundleEnds a ∨ ends e = (diamondBundleEnds a).swap at ha
  change ends e = diamondBundleEnds b ∨ ends e = (diamondBundleEnds b).swap at hb
  rcases ha with h | h <;> rw [h] at hb
  · exact hb
  · rcases hb with hb | hb
    · exact Or.inr (by rw [← hb,Prod.swap_swap])
    · exact Or.inl (Prod.swap_injective hb)

/-- Each normalized diagonal shore separates the hubs. -/
theorem diamondDiag_crosses (s t : Bool) : CopyCrosses (diamondShore s t) (0,2) := by
  simp [CopyCrosses,diamondShore]

/-- The choice at a tip determines its crossing arm. -/
theorem diamondArm_crosses_iff (s t u h : Bool) :
    CopyCrosses (diamondShore s t) (diamondHub h,diamondTip u) ↔ h = (if u then t else s) := by
  cases s <;> cases t <;> cases u <;> cases h <;> simp [CopyCrosses,diamondShore,diamondHub,diamondTip]

private theorem diamondTip_crosses_iff (u t h : Bool) :
    CopyCrosses {diamondTip u} (diamondHub h,diamondTip t) ↔ t = u := by
  cases u <;> cases t <;> cases h <;> simp [CopyCrosses,diamondHub,diamondTip]

private theorem diamondDiag_not_crosses_tip (u : Bool) :
    ¬ CopyCrosses {diamondTip u} ((0 : Fin 4),2) := by
  cases u <;> simp [CopyCrosses,diamondTip]

private theorem diamondShore_normalize (X : Finset (Fin 4))
    (h0 : (0 : Fin 4) ∈ X) (h2 : (2 : Fin 4) ∉ X) :
    ∃ s t, X = diamondShore s t := by
  by_cases h1 : (1 : Fin 4) ∈ X <;> by_cases h3 : (3 : Fin 4) ∈ X
  · refine ⟨true,true,?_⟩
    ext q
    fin_cases q <;> simp [diamondShore,h0,h1,h2,h3]
  · refine ⟨true,false,?_⟩
    ext q
    fin_cases q <;> simp [diamondShore,h0,h1,h2,h3]
  · refine ⟨false,true,?_⟩
    ext q
    fin_cases q <;> simp [diamondShore,h0,h1,h2,h3]
  · refine ⟨false,false,?_⟩
    ext q
    fin_cases q <;> simp [diamondShore,h0,h1,h2,h3]

theorem diamondShore_of_separating_hubs (X : Finset (Fin 4)) (hX : CopyCrosses X (0,2)) :
    ∃ s t, X = diamondShore s t ∨ Xᶜ = diamondShore s t := by
  rcases hX with ⟨h0,h2⟩ | ⟨h2,h0⟩
  · obtain ⟨s,t,h⟩ := diamondShore_normalize X h0 h2
    exact ⟨s,t,Or.inl h⟩
  · obtain ⟨s,t,h⟩ := diamondShore_normalize Xᶜ
        (mem_compl.mpr h0) (fun h => (mem_compl.mp h) h2)
    exact ⟨s,t,Or.inr h⟩

/-- Every copy of a bundle crosses precisely when its endpoints do. -/
theorem diamond_crosses_of_mem_bundle
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (a : DiamondBundleIndex)
    (X : Finset (Fin 4)) (e : E) (he : e ∈ diamondBundle ends F a) :
    CopyCrosses X (ends e) ↔ CopyCrosses X (diamondBundleEnds a) := by
  obtain ⟨_,h | h⟩ := (mem_parallelBundle ends F _ _ e).mp he
  · rw [h]
  · simp only [h,CopyCrosses,or_comm]

private theorem diamond_crossingCopies_eq_biUnion
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (hSupport : IsDiamondSupport ends F)
    (X : Finset (Fin 4)) :
    crossingCopies ends F X =
      (univ.filter (fun a : DiamondBundleIndex => CopyCrosses X (diamondBundleEnds a))).biUnion
        (diamondBundle ends F) := by
  ext e
  rw [crossingCopies,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨he,hX⟩
    obtain ⟨a,ha⟩ := hSupport e he
    have hb : e ∈ diamondBundle ends F a := (mem_parallelBundle ends F _ _ e).mpr ⟨he,ha⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,(diamond_crosses_of_mem_bundle ends F a X e hb).mp hX⟩,hb⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨((mem_parallelBundle ends F _ _ e).mp he).1,
      (diamond_crosses_of_mem_bundle ends F a X e he).mpr (mem_filter.mp ha).2⟩

private theorem diamond_shore_indices (s t : Bool) :
    (univ.filter (fun a : DiamondBundleIndex => CopyCrosses (diamondShore s t) (diamondBundleEnds a))) =
      {none,some (false,s),some (true,t)} := by
  ext a
  change a ∈ univ.filter _ ↔ a ∈ ({none,some (false,s),some (true,t)} : Finset (Option (Bool × Bool)))
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  cases a with
  | none => simp [diamondBundleEnds,diamondDiag_crosses]
  | some p =>
    rcases p with ⟨u,h⟩
    cases u <;> simp [diamondBundleEnds,diamondArm_crosses_iff]

private theorem diamond_tip_indices (u : Bool) :
    (univ.filter (fun a : DiamondBundleIndex => CopyCrosses {diamondTip u} (diamondBundleEnds a))) =
      {some (u,false),some (u,true)} := by
  ext a
  change a ∈ univ.filter _ ↔ a ∈ ({some (u,false),some (u,true)} : Finset (Option (Bool × Bool)))
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  cases a with
  | none => simp [diamondBundleEnds,diamondDiag_not_crosses_tip]
  | some p =>
    rcases p with ⟨t,h⟩
    cases h <;> simp [diamondBundleEnds,diamondTip_crosses_iff]

/-- A diagonal cut crosses the diagonal and exactly one arm at each tip. -/
theorem crossingCopies_diamondShore (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (s t : Bool) :
    crossingCopies ends F (diamondShore s t) =
      diamondBundle ends F none ∪ diamondBundle ends F (some (false,s)) ∪
        diamondBundle ends F (some (true,t)) := by
  rw [diamond_crossingCopies_eq_biUnion ends F hSupport,diamond_shore_indices]
  simp [union_assoc]

/-- The singleton shore at a tip crosses both arms at that tip. -/
theorem crossingCopies_diamondTip (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (u : Bool) :
    crossingCopies ends F {diamondTip u} =
      diamondBundle ends F (some (u,false)) ∪ diamondBundle ends F (some (u,true)) := by
  rw [diamond_crossingCopies_eq_biUnion ends F hSupport,diamond_tip_indices]
  simp

/-- Looplessness follows from the five allowed endpoint pairs. -/
theorem diamond_no_loops (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (e : E) (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
  have hn : ∀ a : DiamondBundleIndex, (diamondBundleEnds a).1 ≠ (diamondBundleEnds a).2 := by
    change ∀ a : Option (Bool × Bool), _
    decide
  obtain ⟨a,h | h⟩ := hSupport e he
  · simpa only [h] using hn a
  · rw [h]
    exact (hn a).symm

/-- The part of an incidence class supported in a single bundle. -/
noncomputable def diamondFiber
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (a : DiamondBundleIndex) (v : Fin 4) (l : L) : Finset E :=
  (diamondBundle ends F a).filter (fun e => Incident ends e v ∧ label v e = l)

theorem diamondFiber_eq_filter_of_endpoint
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (a : DiamondBundleIndex) (v : Fin 4) (l : L)
    (hv : (diamondBundleEnds a).1 = v ∨ (diamondBundleEnds a).2 = v) :
    diamondFiber ends label F a v l = (diamondBundle ends F a).filter (fun e => label v e = l) := by
  ext e
  unfold diamondFiber
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  exact (bundle_incident ends F _ _ e h.1 v).mpr hv

theorem diamondFiber_eq_empty_of_not_endpoint
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (a : DiamondBundleIndex) (v : Fin 4) (l : L)
    (hv : (diamondBundleEnds a).1 ≠ v ∧ (diamondBundleEnds a).2 ≠ v) :
    diamondFiber ends label F a v l = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro e he h
  exact ((bundle_incident ends F _ _ e he v).mp h.1).elim hv.1 hv.2

theorem diamond_crossingCopies_card
    (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (s t : Bool) :
    (crossingCopies ends F (diamondShore s t)).card =
      (diamondBundle ends F none).card + (diamondBundle ends F (some (false,s))).card +
        (diamondBundle ends F (some (true,t))).card := by
  rw [crossingCopies_diamondShore ends F hSupport,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨diamondBundle_disjoint ends F _ _ (by simp),diamondBundle_disjoint ends F _ _ (by simp)⟩),
    card_union_of_disjoint (diamondBundle_disjoint ends F _ _ (by simp))]

theorem diamond_classCutCopies_card
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (s t : Bool) (v : Fin 4) (l : L) :
    (classCutCopies ends label F (diamondShore s t) v l).card =
      (diamondFiber ends label F none v l).card +
        (diamondFiber ends label F (some (false,s)) v l).card +
        (diamondFiber ends label F (some (true,t)) v l).card := by
  unfold classCutCopies quotientIncidences diamondFiber
  rw [filter_filter,crossingCopies_diamondShore ends F hSupport,filter_union,filter_union,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨(diamondBundle_disjoint ends F _ _ (by simp)).mono (filter_subset _ _) (filter_subset _ _),
       (diamondBundle_disjoint ends F _ _ (by simp)).mono (filter_subset _ _) (filter_subset _ _)⟩),
    card_union_of_disjoint
      ((diamondBundle_disjoint ends F _ _ (by simp)).mono (filter_subset _ _) (filter_subset _ _))]

theorem diamond_arm_fiber_bound
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (u c : Bool) (v : Fin 4) (l : L) :
    2 * (diamondFiber ends label F (some (u,c)) v l).card ≤
      (diamondBundle ends F (some (u,false))).card + (diamondBundle ends F (some (u,true))).card := by
  have hCut := crossingCopies_diamondTip ends F hSupport u
  have hSub : diamondFiber ends label F (some (u,c)) v l ⊆
      classCutCopies ends label F {diamondTip u} v l := by
    intro e he
    obtain ⟨he,hv,hl⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hv⟩,hl⟩
    rw [hCut]
    cases c
    · exact mem_union_left _ he
    · exact mem_union_right _ he
  have hCard := card_le_card hSub
  have hCap := hAdm {diamondTip u} v l
  rw [hCut,card_union_of_disjoint (diamondBundle_disjoint ends F _ _ (by simp))] at hCap
  omega

/-- The diagonal threshold is the sum, over the two tips, of the
smaller arm size at each tip. -/
noncomputable def diamondArmMinTotal (ends : E → Fin 4 × Fin 4) (F : Finset E) : ℕ :=
  min (diamondBundle ends F (some (false,false))).card (diamondBundle ends F (some (false,true))).card +
    min (diamondBundle ends F (some (true,false))).card (diamondBundle ends F (some (true,true))).card

theorem diamond_arm_fiber_le_size_add_min
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (u c : Bool) (v : Fin 4) (l : L) :
    2 * (diamondFiber ends label F (some (u,c)) v l).card ≤
      (diamondBundle ends F (some (u,c))).card +
        min (diamondBundle ends F (some (u,false))).card (diamondBundle ends F (some (u,true))).card := by
  have h := diamond_arm_fiber_bound ends label F hSupport hAdm u c v l
  have hArm := card_le_card (filter_subset
    (fun e => Incident ends e v ∧ label v e = l) (diamondBundle ends F (some (u,c))))
  change (diamondFiber ends label F (some (u,c)) v l).card ≤ _ at hArm
  cases c <;> omega

end OverfullWork.ChenShan
