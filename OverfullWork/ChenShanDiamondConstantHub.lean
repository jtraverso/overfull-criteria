module

public import OverfullWork.ChenShanDiamondCopyAllocation

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

private theorem expand_diamond_tip_pairing
    {E L : Type*} (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F D : Finset E) (h u : Bool) (r : L) (hD : D ⊆ diamondBundle ends F none) (k : ℕ)
    (hMono : ∀ e ∈ diamondBundle ends F (some (u,h)), label (diamondHub h) e = r)
    (hAvoid : ∀ e ∈ D, label (diamondHub h) e ≠ r) :
    let A := diamondBundle ends F (some (u,h))
    let J := diamondBundle ends F (some (u,!h))
    ∀ (δ : ↥A ≃ ↥D) (α : Equiv.Perm ↥A) (φ : Fin k × Bool ≃ ↥J ⊕ ↥A),
      let left := Sum.elim (label (diamondHub (!h)) ∘ Subtype.val)
        (label (diamondHub (!h)) ∘ Subtype.val ∘ δ)
      let right := Sum.elim (label (diamondTip u) ∘ Subtype.val)
        (label (diamondTip u) ∘ Subtype.val ∘ α)
      (∀ i, left (φ (i,false)) ≠ left (φ (i,true)) ∧
        right (φ (i,false)) ≠ right (φ (i,true))) →
      (∀ i (e e' : ↥A), φ (i,false) = .inr e → φ (i,true) ≠ .inr e') →
      ∃ C : Fin k → Finset E,
        (∀ i, C i ⊆ J ∪ (A ∪ D) ∧ IsQuotientCircuit ends (C i) ∧
          RespectsIncidenceClasses ends label (C i)) ∧
        (∀ e ∈ J ∪ (A ∪ D), ∃! i, e ∈ C i) := by
  intro A J δ α φ left right hGood hMark
  let Slot : ↥J ⊕ ↥A → Finset E :=
    Sum.elim (fun j => {j.val}) (fun a => {(δ a).val,(α a).val})
  let C (i : Fin k) := Slot (φ (i,false)) ∪ Slot (φ (i,true))
  have hDJ : Disjoint D J := (diamondBundle_disjoint ends F none (some (u,!h)) (by simp)).mono_left hD
  have hDA : Disjoint D A := (diamondBundle_disjoint ends F none (some (u,h)) (by simp)).mono_left hD
  have hJA : Disjoint J A :=
    diamondBundle_disjoint ends F (some (u,!h)) (some (u,h)) (by cases h <;> simp)
  have hSlotSub (s : ↥J ⊕ ↥A) : Slot s ⊆ J ∪ (A ∪ D) := by
    cases s with
    | inl j => exact singleton_subset_iff.mpr (mem_union_left _ j.property)
    | inr a =>
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact mem_union_right _ (mem_union_right _ (δ a).property)
      · rw [mem_singleton.mp he]
        exact mem_union_right _ (mem_union_left _ (α a).property)
  have hBundleD (e : ↥D) : e.val ∈ parallelBundle ends F (diamondHub h) (diamondHub (!h)) := by
    cases h
    · exact hD e.property
    · rw [parallelBundle_comm]
      exact hD e.property
  have hTriangle (j : ↥J) (a : ↥A) (hl : left (.inr a) ≠ left (.inl j))
      (hr : right (.inr a) ≠ right (.inl j)) :
      IsQuotientCircuit ends (Slot (.inr a) ∪ Slot (.inl j)) ∧
        RespectsIncidenceClasses ends label (Slot (.inr a) ∪ Slot (.inl j)) := by
    have hx : label (diamondHub h) (δ a).val ≠ label (diamondHub h) (α a).val := by
      rw [hMono _ (α a).property]
      exact hAvoid _ (δ a).property
    have hc := triangle_is_compatible_circuit ends label F
      (diamondHub h) (diamondHub (!h)) (diamondTip u)
      (by cases h <;> decide) (by cases h <;> cases u <;> decide) (by cases h <;> cases u <;> decide)
      (δ a).val (α a).val j.val (hBundleD (δ a)) (α a).property j.property hx hl hr
    have heq : Slot (.inr a) ∪ Slot (.inl j) = {(δ a).val,(α a).val,j.val} := by
      ext e
      change e ∈ ({(δ a).val,(α a).val} : Finset E) ∪ {j.val} ↔ e ∈ {(δ a).val,(α a).val,j.val}
      simp only [mem_union,mem_insert,mem_singleton,or_assoc]
    rwa [heq]
  refine ⟨C,?_,?_⟩
  · intro i
    refine ⟨union_subset (hSlotSub _) (hSlotSub _),?_⟩
    obtain ⟨hl,hr⟩ := hGood i
    change IsQuotientCircuit ends (Slot (φ (i,false)) ∪ Slot (φ (i,true))) ∧
      RespectsIncidenceClasses ends label (Slot (φ (i,false)) ∪ Slot (φ (i,true)))
    cases he : φ (i,false) with
    | inl j =>
      cases he' : φ (i,true) with
      | inl j' =>
        rw [he,he'] at hl hr
        have hc := parallel_pair_is_compatible_circuit ends label F (diamondHub (!h)) (diamondTip u)
          j.val j'.val (by cases h <;> cases u <;> decide) j.property j'.property hl hr
        simpa only [Slot,Sum.elim_inl,singleton_union] using hc
      | inr a =>
        rw [he,he'] at hl hr
        change IsQuotientCircuit ends (Slot (.inl j) ∪ Slot (.inr a)) ∧
          RespectsIncidenceClasses ends label (Slot (.inl j) ∪ Slot (.inr a))
        rw [union_comm]
        exact hTriangle j a hl.symm hr.symm
    | inr a =>
      cases he' : φ (i,true) with
      | inl j =>
        rw [he,he'] at hl hr
        exact hTriangle j a hl hr
      | inr a' => exact (hMark i a a' he he').elim
  · have hSlotUnique (e : E) (s t : ↥J ⊕ ↥A) (hs : e ∈ Slot s) (ht : e ∈ Slot t) : s = t := by
      cases s with
      | inl j =>
        have hj : e = j.val := mem_singleton.mp hs
        cases t with
        | inl j' => exact congrArg Sum.inl (Subtype.ext (hj.symm.trans (mem_singleton.mp ht)))
        | inr a =>
          rcases mem_insert.mp ht with he | he
          · exact ((Finset.disjoint_left.mp hDJ) (he.symm ▸ (δ a).property) (hj.symm ▸ j.property)).elim
          · exact ((Finset.disjoint_left.mp hJA) (hj.symm ▸ j.property)
              ((mem_singleton.mp he).symm ▸ (α a).property)).elim
      | inr a =>
        cases t with
        | inl j =>
          have hj : e = j.val := mem_singleton.mp ht
          rcases mem_insert.mp hs with he | he
          · exact ((Finset.disjoint_left.mp hDJ) (he.symm ▸ (δ a).property) (hj.symm ▸ j.property)).elim
          · exact ((Finset.disjoint_left.mp hJA) (hj.symm ▸ j.property)
              ((mem_singleton.mp he).symm ▸ (α a).property)).elim
        | inr a' =>
          rcases mem_insert.mp hs with he | he <;> rcases mem_insert.mp ht with he' | he'
          · exact congrArg Sum.inr (δ.injective (Subtype.ext (he.symm.trans he')))
          · exact ((Finset.disjoint_left.mp hDA) (he.symm ▸ (δ a).property)
              ((mem_singleton.mp he').symm ▸ (α a').property)).elim
          · exact ((Finset.disjoint_left.mp hDA) (he'.symm ▸ (δ a').property)
              ((mem_singleton.mp he).symm ▸ (α a).property)).elim
          · exact congrArg Sum.inr (α.injective (Subtype.ext
              ((mem_singleton.mp he).symm.trans (mem_singleton.mp he'))))
    intro e he
    have hSome : ∃ s, e ∈ Slot s := by
      rcases mem_union.mp he with hj | he
      · exact ⟨.inl ⟨e,hj⟩,mem_singleton_self _⟩
      rcases mem_union.mp he with ha | hd
      · let a : ↥A := α.symm ⟨e,ha⟩
        refine ⟨.inr a,mem_insert_of_mem ?_⟩
        exact mem_singleton.mpr (congrArg Subtype.val (α.apply_symm_apply ⟨e,ha⟩)).symm
      · let a : ↥A := δ.symm ⟨e,hd⟩
        exact ⟨.inr a,mem_insert.mpr (Or.inl (congrArg Subtype.val (δ.apply_symm_apply ⟨e,hd⟩)).symm)⟩
    obtain ⟨s,hs⟩ := hSome
    obtain ⟨⟨i,t⟩,rfl⟩ := φ.surjective s
    refine ⟨i,?_,?_⟩
    · cases t
      · exact mem_union_left _ hs
      · exact mem_union_right _ hs
    · intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact congrArg Prod.fst (φ.injective (hSlotUnique e _ _ hj hs))
      · exact congrArg Prod.fst (φ.injective (hSlotUnique e _ _ hj hs))

/-- A diamond with a bounded diagonal and one common label on both arms
at a hub decomposes into compatible digons and triangles. -/
theorem exists_compatible_decomposition_of_diamond_constant_hub
    {E L : Type*} [Fintype L] (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (r : L)
    (hMono : ∀ u e, e ∈ diamondBundle ends F (some (u,h)) → label (diamondHub h) e = r) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  obtain ⟨D,hDDis,hDUnion,hPair⟩ := exists_diamond_tip_pairing_of_constant_hub
    ends label F hS hAdm hEven hBound h r hMono
  obtain ⟨_,_,hAvoid⟩ := diamond_constant_hub_arms_profile ends label F hS hAdm hBound h r hMono
  let A (u : Bool) := diamondBundle ends F (some (u,h))
  let J (u : Bool) := diamondBundle ends F (some (u,!h))
  let U (u : Bool) := J u ∪ (A u ∪ D u)
  have hD (u : Bool) : D u ⊆ diamondBundle ends F none := by
    rw [← hDUnion]
    cases u
    · exact subset_union_left
    · exact subset_union_right
  have hLocal (u : Bool) : ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ U u ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ U u, ∃! i, e ∈ C i) := by
    obtain ⟨k,δ,α,φ,hGood,hMark⟩ := hPair u
    obtain ⟨C,hC,hCover⟩ := expand_diamond_tip_pairing ends label F (D u) h u r (hD u) k
      (hMono u) (fun e he => hAvoid e (hD u he)) δ α φ hGood hMark
    exact ⟨k,C,hC,hCover⟩
  have hBundleSub (p : DiamondBundleIndex) : diamondBundle ends F p ⊆ F := fun e he =>
    ((mem_parallelBundle ends F _ _ e).mp he).1
  have hU : U false ∪ U true = F := by
    apply le_antisymm
    · exact union_subset
        (union_subset (hBundleSub _) (union_subset (hBundleSub _) ((hD false).trans (hBundleSub _))))
        (union_subset (hBundleSub _) (union_subset (hBundleSub _) ((hD true).trans (hBundleSub _))))
    · intro e he
      obtain ⟨p,hp⟩ := hS e he
      have hb : e ∈ diamondBundle ends F p := (mem_parallelBundle ends F _ _ e).mpr ⟨he,hp⟩
      cases p with
      | none =>
        rw [← hDUnion] at hb
        rcases mem_union.mp hb with hd | hd
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _ hd))
        · exact mem_union_right _ (mem_union_right _ (mem_union_right _ hd))
      | some p =>
        rcases p with ⟨u,w⟩
        have hChoice : w = h ∨ w = !h := by cases h <;> cases w <;> decide
        rcases hChoice with rfl | rfl
        · cases u
          · exact mem_union_left _ (mem_union_right _ (mem_union_left _ hb))
          · exact mem_union_right _ (mem_union_right _ (mem_union_left _ hb))
        · cases u
          · exact mem_union_left _ (mem_union_left _ hb)
          · exact mem_union_right _ (mem_union_left _ hb)
  have hDis : Disjoint (U false) (U true) := by
    have hDJ (u v : Bool) : Disjoint (D u) (J v) :=
      (diamondBundle_disjoint ends F none (some (v,!h)) (by simp)).mono_left (hD u)
    have hDA (u v : Bool) : Disjoint (D u) (A v) :=
      (diamondBundle_disjoint ends F none (some (v,h)) (by simp)).mono_left (hD u)
    have hArms (w w' : Bool) : Disjoint (diamondBundle ends F (some (false,w)))
        (diamondBundle ends F (some (true,w'))) := diamondBundle_disjoint ends F _ _ (by simp)
    dsimp only [U]
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨hArms _ _,hArms _ _,hDJ _ _⟩,⟨hArms _ _,hArms _ _,hDA _ _⟩,
      (hDJ _ _).symm,(hDA _ _).symm,hDDis⟩
  obtain ⟨m,C,hC,hCoverC⟩ := hLocal false
  obtain ⟨n,B,hB,hCoverB⟩ := hLocal true
  simpa only [hU] using combine_disjoint_compatible_decompositions ends label (U false) (U true)
    hDis m n C B hC hB hCoverC hCoverB

/-- The residual strict-cut problem may assume that the union of the two
arms at either hub contains more than one incidence label at that hub. -/
theorem exists_compatible_decomposition_of_diamond_nonconstant_hub_reduction
    {E L : Type*} [Fintype L]
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBase : ∀ A ⊆ F, IsDiamondSupport ends A → CutAdmissible ends label A →
      (∀ v, Even (quotientIncidences ends A v).card) →
      0 < (diamondBundle ends A none).card →
      (diamondBundle ends A none).card ≤ diamondArmMinTotal ends A →
      (∀ u s t : Bool, ∀ l,
        2 * (classCutCopies ends label A (diamondShore s t) (diamondTip u) l).card <
          (crossingCopies ends A (diamondShore s t)).card) →
      (∀ u h : Bool, (diamondBundle ends A (some (u,h))).Nonempty) →
      (∀ u : Bool, 4 ≤ (quotientIncidences ends A (diamondTip u)).card) →
      (∀ v l, 2 * (classCutCopies ends label A {1,3} v l).card < (crossingCopies ends A {1,3}).card) →
      (∀ h : Bool, ∀ l,
        2 * (classCutCopies ends label A (diamondShore (!h) (!h)) (diamondHub h) l).card <
          (crossingCopies ends A (diamondShore (!h) (!h))).card) →
      (∀ (h : Bool) (r : L), ∃ u e, e ∈ diamondBundle ends A (some (u,h)) ∧ label (diamondHub h) e ≠ r) →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ A, ∃! j, e ∈ C j)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  apply exists_compatible_decomposition_of_diamond_strict_cuts_reduction ends label F hS hAdm hEven
  intro A hAF hAS hAdmA hEvenA hPos hBound hTips hArms hDeg hTwo hHub
  by_cases hConst : ∃ (h : Bool) (r : L),
      ∀ u e, e ∈ diamondBundle ends A (some (u,h)) → label (diamondHub h) e = r
  · obtain ⟨h,r,hr⟩ := hConst
    exact exists_compatible_decomposition_of_diamond_constant_hub ends label A hAS hAdmA hEvenA hBound h r hr
  · push Not at hConst
    exact hBase A hAF hAS hAdmA hEvenA hPos hBound hTips hArms hDeg hTwo hHub hConst

end OverfullWork.ChenShan
