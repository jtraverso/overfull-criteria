module

public import OverfullWork.ChenShanPaletteBoundary514
public import OverfullWork.ChenShanSpanningBiSetup
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

noncomputable local instance (priority := high) {Y : Type*} {N : MultiGraph Y} :
    DecidableEq (Copies N) := Classical.decEq _

/-- A sampled shore block has exactly the internal edge copies and
opposite-side rows counted by the correction capacity in (5.5). -/
theorem correction_copy_counts_in_block
    {Y : Type*} [Fintype Y] [DecidableEq Y] (N : MultiGraph Y)
    (shore : Bool → Finset Y) (low block : Finset Y) (b : Bool)
    (hShore : Disjoint (shore false) (shore true)) :
    let pref := rextPreferredSide N shore
    let role := exteriorPaletteRole (shore false) (shore true) low pref
    let Z := ((shore false ∪ shore true)ᶜ \ low).filter (fun z => pref z = !b)
    let S := availableCorrectionCopies (ends N) role block univ b
    (internalCorrectionCopies (ends N) role S).card = N.edgesWithin (block ∩ shore b) ∧
    ∀ z, (role z).isCore = false →
      (paletteCoreRow (ends N) role S z).card =
        if z ∈ Z then N.degreeInto (block ∩ shore b) z else 0 := by
  intro pref role Z S
  let E := ends N
  let U := block ∩ shore b
  have hCore (x : Y) :
      role x = (if b then PaletteVertexRole.coreB else .coreA) ↔ x ∈ shore b := by
    have hx : ¬ (x ∈ shore false ∧ x ∈ shore true) :=
      fun h => disjoint_left.mp hShore h.1 h.2
    by_cases ha : x ∈ shore false <;> by_cases hb : x ∈ shore true <;>
      by_cases hl : x ∈ low <;> cases hpr : pref x <;> cases b <;>
      simp_all [role,exteriorPaletteRole]
  have hOpp (x : Y) :
      role x = (if b then PaletteVertexRole.prefersA else .prefersB) ↔ x ∈ Z := by
    by_cases ha : x ∈ shore false <;> by_cases hb : x ∈ shore true <;>
      by_cases hl : x ∈ low <;> cases hpr : pref x <;> cases b <;>
      simp [role,exteriorPaletteRole,Z,ha,hb,hl,hpr]
  have hInternal : internalCorrectionCopies E role S = univ.filter
      (fun d => (E d).1 ∈ U ∧ (E d).2 ∈ U) := by
    ext d
    let x := (E d).1
    let y := (E d).2
    rw [internalCorrectionCopies,mem_filter]
    have hS : d ∈ S ↔ CopyInCoreBlock E role block d ∧ correctionSide b (role x) (role y) := by
      unfold S availableCorrectionCopies
      rw [mem_filter]
      simp only [mem_univ,true_and]
      rfl
    rw [hS]
    simp only [mem_filter,mem_univ,true_and,CopyInCoreBlock,Bool.and_eq_true,U,mem_inter,← hCore]
    change ((((role x).isCore = true ∨ (role y).isCore = true) ∧
      ((role x).isCore = true → x ∈ block) ∧ ((role y).isCore = true → y ∈ block)) ∧
        correctionSide b (role x) (role y) = true) ∧ (role x).isCore = true ∧
          (role y).isCore = true ↔
      (x ∈ block ∧ role x = (if b then .coreB else .coreA)) ∧
        y ∈ block ∧ role y = (if b then .coreB else .coreA)
    cases b <;> cases hx : role x <;> cases hy : role y <;>
      simp [correctionSide,PaletteVertexRole.plus,PaletteVertexRole.minus,
        PaletteVertexRole.isCore]
  have hRow (z : Y) (hz : (role z).isCore = false) :
      paletteCoreRow E role S z = if z ∈ Z then
        paletteCoreRow E (fun x => if x ∈ U then .coreA else .low) univ z else ∅ := by
    ext d
    let x := (E d).1
    let y := (E d).2
    have hPair (x y : Y) :
        correctionSide b (role x) (role y) = true ↔
          (x ∈ shore b ∧ y ∈ shore b) ∨
          (x ∈ Z ∧ y ∈ shore b) ∨ (y ∈ Z ∧ x ∈ shore b) := by
      rw [← hCore,← hCore,← hOpp,← hOpp]
      cases b <;> cases hx : role x <;> cases hy : role y <;>
        simp [correctionSide,PaletteVertexRole.plus,PaletteVertexRole.minus]
    have hOriented (x y : Y) (he : x = z) (hy : (role y).isCore = true) :
        (CopyInCoreBlock (fun _ : Unit => (x,y)) role block () ∧
          correctionSide b (role x) (role y) = true) ↔ z ∈ Z ∧ y ∈ U := by
      subst x
      rw [hPair]
      have hNot : z ∉ shore b := by
        intro h
        have h' := (hCore z).mpr h
        cases b <;> simp_all [PaletteVertexRole.isCore]
      simp [CopyInCoreBlock,hz,hy,hNot,U,and_left_comm]
    have hSideCore (v : Y) (hv : v ∈ U) : (role v).isCore = true := by
      have h' := (hCore v).mpr (mem_inter.mp hv).2
      cases b <;> simp [h',PaletteVertexRole.isCore]
    have hSym (x y : Y) : correctionSide b (role x) (role y) =
        correctionSide b (role y) (role x) := by
      cases b <;> cases hx : role x <;> cases hy : role y <;> rfl
    have hFirst (he : x = z) (hy : (role y).isCore = true) :
        d ∈ S ↔ z ∈ Z ∧ y ∈ U := by
      unfold S availableCorrectionCopies
      rw [mem_filter]
      simpa only [mem_univ,true_and,CopyInCoreBlock] using hOriented x y he hy
    have hSecond (he : y = z) (hx : (role x).isCore = true) :
        d ∈ S ↔ z ∈ Z ∧ x ∈ U := by
      have h := hOriented y x he hx
      rw [hSym y x] at h
      unfold S availableCorrectionCopies
      rw [mem_filter]
      simpa only [mem_univ,true_and,CopyInCoreBlock,or_comm,and_comm,and_left_comm] using h
    have hEq : d ∈ paletteCoreRow E role S z ↔
        z ∈ Z ∧ ((x = z ∧ y ∈ U) ∨ (y = z ∧ x ∈ U)) := by
      simp only [paletteCoreRow,mem_filter]
      change d ∈ S ∧ ((x = z ∧ (role y).isCore = true) ∨
        (y = z ∧ (role x).isCore = true)) ↔ _
      constructor
      · rintro ⟨hd,⟨he,hy⟩ | ⟨he,hx⟩⟩
        · obtain ⟨hz',hu⟩ := (hFirst he hy).mp hd
          exact ⟨hz',Or.inl ⟨he,hu⟩⟩
        · obtain ⟨hz',hu⟩ := (hSecond he hx).mp hd
          exact ⟨hz',Or.inr ⟨he,hu⟩⟩
      · rintro ⟨hz',⟨he,hy⟩ | ⟨he,hx⟩⟩
        · exact ⟨(hFirst he (hSideCore y hy)).mpr ⟨hz',hy⟩,Or.inl ⟨he,hSideCore y hy⟩⟩
        · exact ⟨(hSecond he (hSideCore x hx)).mpr ⟨hz',hx⟩,Or.inr ⟨he,hSideCore x hx⟩⟩
    rw [hEq]
    by_cases h : z ∈ Z
    · rw [ite_eq_left h]
      have hU (v : Y) : (if v ∈ U then PaletteVertexRole.coreA else .low).isCore = true ↔ v ∈ U := by
        by_cases hv : v ∈ U <;> simp [hv,PaletteVertexRole.isCore]
      have hRight : d ∈ paletteCoreRow E (fun x => if x ∈ U then .coreA else .low) univ z ↔
          (x = z ∧ y ∈ U) ∨ (y = z ∧ x ∈ U) := by
        let _ : DecidableEq Y := fun a b => Classical.propDecidable (a = b)
        constructor
        · intro hd
          rcases (mem_filter.mp hd).2 with ⟨he,hc⟩ | ⟨he,hc⟩
          · exact Or.inl ⟨he,(hU y).mp hc⟩
          · exact Or.inr ⟨he,(hU x).mp hc⟩
        · intro hd
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          rcases hd with ⟨he,hc⟩ | ⟨he,hc⟩
          · exact Or.inl ⟨he,(hU y).mpr hc⟩
          · exact Or.inr ⟨he,(hU x).mpr hc⟩
      rw [hRight]
      exact and_iff_right h
    · simp [h]
  constructor
  · rw [show internalCorrectionCopies (ends N) role S = _ from hInternal]
    have h := copies_in_subset_count N U
    have h' : (((univ : Finset (Copies N)).filter
        (fun d => (ends N d).1 ∈ U ∧ (ends N d).2 ∈ U)).card:ℝ) =
        ∑ d : Copies N, eventIndicator ((ends N d).1 ∈ U ∧ (ends N d).2 ∈ U) := by
      rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      apply sum_congr rfl
      intro d _
      unfold eventIndicator
      split <;> simp_all
    exact_mod_cast h'.trans h
  · intro z hz
    rw [show paletteCoreRow (ends N) role S z = _ from hRow z hz]
    split_ifs
    · apply exterior_palette_core_row_card N _ U z
      intro v
      by_cases hv : v ∈ U <;> simp [hv,PaletteVertexRole.isCore]
    · simp

/-- Rewrite the sampled statistic as the capacity consumed by the
correction-copy selector, before the boundary and fine selections. -/
theorem sampled_capacity_eq_correction_copy_capacity
    {W Y : Type*} [Fintype W] [Fintype Y] [DecidableEq Y]
    (N : MultiGraph Y) (core : W ↪ Y) (shore : Bool → Finset Y) (low : Finset Y)
    (X : Finset W) (b : Bool) (p fraction : ℝ) (c : Y → ℝ)
    (hCore : univ.map core = shore false ∪ shore true)
    (hShore : Disjoint (shore false) (shore true)) :
    let pref := rextPreferredSide N shore
    let role := exteriorPaletteRole (shore false) (shore true) low pref
    let Z := ((shore false ∪ shore true)ᶜ \ low).filter (fun z => pref z = !b)
    let S := availableCorrectionCopies (ends N) role (X.map core) univ b
    (rextPaletteCapacityInput N core (rextSamplerShore core shore b) Z).statistic p fraction c X =
      (64*fraction/p^2)*(internalCorrectionCopies (ends N) role S).card +
      ∑ z ∈ univ.filter (fun z => (role z).isCore = false),
        min ((64*fraction/p)*(paletteCoreRow (ends N) role S z).card)
          (paletteExceptionalCap role c fraction z) := by
  intro pref role Z S
  obtain ⟨hInternal,hRows⟩ := correction_copy_counts_in_block N shore low (X.map core) b hShore
  have hRow (z : Y) (hz : (role z).isCore = false) :
      (paletteCoreRow (ends N) role S z).card =
        if z ∈ Z then N.degreeInto (X.map core ∩ shore b) z else 0 := hRows z hz
  have hMap : (X ∩ rextSamplerShore core shore b).map core = X.map core ∩ shore b := by
    rw [map_inter,rextSamplerShore_map core shore b hCore]
  rw [rextPaletteCapacityInput_statistic,hMap]
  congr 1
  · rw [hInternal]
  have hActive (z : Y) (hz : z ∈ Z) :
      (role z).isCore = false ∧ (role z).preferredSign ≠ 0 := by
    obtain ⟨hzA,hzB⟩ := not_or.mp (fun h =>
      (mem_compl.mp (mem_sdiff.mp (mem_filter.mp hz).1).1) (mem_union.mpr h))
    have hLow := (mem_sdiff.mp (mem_filter.mp hz).1).2
    cases hp : pref z <;> simp [role,exteriorPaletteRole,hzA,hzB,hLow,hp,
      PaletteVertexRole.isCore,PaletteVertexRole.preferredSign]
  let outer := univ.filter (fun z => (role z).isCore = false)
  have hZ : Z ⊆ outer := fun z hz => mem_filter.mpr ⟨mem_univ _,(hActive z hz).1⟩
  let term (z : Y) := min ((64*fraction/p)*(paletteCoreRow (ends N) role S z).card)
      (paletteExceptionalCap role c fraction z)
  change (∑ z ∈ Z, _) = ∑ z ∈ outer, term z
  calc
    _ = ∑ z ∈ Z, term z := by
      apply sum_congr rfl
      intro z hz
      unfold term
      rw [hRow z (hActive z hz).1,ite_eq_left hz]
      simp only [paletteExceptionalCap,ite_eq_right (hActive z hz).2]
    _ = _ := sum_subset hZ (by
      intro z hz hn
      unfold term
      rw [hRow z (mem_filter.mp hz).2,ite_eq_right hn,Nat.cast_zero,mul_zero]
      exact min_eq_left (Nat.cast_nonneg _))

/-- A strict original imbalance selects a large family, so its sampled
capacity bound applies to the copy sets used for correction. -/
theorem ExteriorPaletteCertificate.sampled_correction_copy_bound
    {W Y : Type*} [Fintype W] [Fintype Y] [DecidableEq Y]
    {q z k : ℕ} {β θmin θ₀ δ : ℝ}
    {N : MultiGraph Y} {A B low : Finset Y} {θ : ℝ} {balanced : N.EdgeColoring k}
    {colour : Copies N → Fin k} {k₁ k₂ : ℕ} {P : Fin q ⊕ Fin 7 → Finset (Fin k)}
    (hPalette : ExteriorPaletteCertificate q z k β θmin θ₀ δ N A B θ low balanced colour k₁ k₂ P)
    (core : W ↪ Y) (hCore : univ.map core = A ∪ B) (hShore : Disjoint A B)
    (i : Fin q ⊕ Fin 7) (X : Finset W) (p : ℝ) (c : Y → ℝ) :
    let shore (b : Bool) := if b then B else A
    let pref := rextPreferredSide N shore
    let role := exteriorPaletteRole A B low pref
    let fraction := ((P i).card:ℝ)/k
    let E := paletteSideCopies (ends N) role univ
    let original := univ.filter (fun d => colour d ∈ P i)
    (∀ b, θ*k/2^16 ≤ ((E b).card:ℝ) →
      let Z := ((A ∪ B)ᶜ \ low).filter (fun x => pref x = !b)
      (13/8:ℝ)*fraction*(E b).card ≤
        (rextPaletteCapacityInput N core (rextSamplerShore core shore b) Z).statistic
          p fraction c X) →
    ∀ b, (paletteSideCopies (ends N) role original (!b)).card <
      (paletteSideCopies (ends N) role original b).card →
      let S := availableCorrectionCopies (ends N) role (X.map core) univ b
      (13/8:ℝ)*fraction*(E b).card ≤
        (64*fraction/p^2)*(internalCorrectionCopies (ends N) role S).card +
        ∑ x ∈ univ.filter (fun x => (role x).isCore = false),
          min ((64*fraction/p)*(paletteCoreRow (ends N) role S x).card)
            (paletteExceptionalCap role c fraction x) := by
  intro shore pref role fraction E original hSample b hb S
  have hCore' : univ.map core = shore false ∪ shore true := hCore
  have hShore' : Disjoint (shore false) (shore true) := hShore
  have hLarge : θ*k/2^16 ≤ ((E b).card:ℝ) := by
    by_contra! hSmall
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hEmpty⟩ := hPalette
    have hCount : paletteSideCopies (ends N) role original b =
        (E b).filter (fun d => colour d ∈ P i) := by
      cases b <;> ext d <;>
        simp only [E,paletteSideCopies,palettePlusCopies,paletteMinusCopies,original,
          Bool.false_eq_true,ite_false,ite_true,mem_filter,mem_univ,true_and,and_comm]
    have hZero : (E b).filter (fun d => colour d ∈ P i) = ∅ := hEmpty i b hSmall
    rw [hCount,hZero,card_empty] at hb
    omega
  exact (hSample b hLarge).trans_eq
    (sampled_capacity_eq_correction_copy_capacity N core shore low X b p fraction c hCore' hShore')

/-- One indexed copy from each distinct preferred neighbor for an
ordinary vertex, and every indexed preferred copy for a special vertex. -/
noncomputable def preferredCopySource
    {Y : Type*} [Fintype Y] [DecidableEq Y] (N : MultiGraph Y)
    (shore : Bool → Finset Y) (special : Finset Y) (v : Y) : Finset (Copies N) :=
  let U := shore (rextPreferredSide N shore v)
  if v ∈ special then
    paletteCoreRow (ends N) (fun x => if x ∈ U then .coreA else .low) univ v
  else
    (N.neighboursInto U v).attach.map ⟨fun x => ⟨s(v,x.val),⟨0,(mem_filter.mp (show x.val ∈
      U.filter (fun w => 0 < N.mult s(v,w)) from x.property)).2⟩⟩,
      by
        intro x y h
        apply Subtype.ext
        rcases Sym2.eq_iff.mp (congrArg Sigma.fst h) with h | h
        · exact h.2
        · exact h.2.trans h.1⟩

/-- The chosen source realizes the two preferred-edge counts from the
sampler. The ordinary source also has distinct core representatives. -/
theorem preferredCopySource_counts
    {Y : Type*} [Fintype Y] [DecidableEq Y] (N : MultiGraph Y)
    (shore : Bool → Finset Y) (low special : Finset Y) (v : Y)
    (hShore : Disjoint (shore false) (shore true))
    (hv : v ∈ (shore false ∪ shore true)ᶜ \ low) :
    let pref := rextPreferredSide N shore
    let role := exteriorPaletteRole (shore false) (shore true) low pref
    let U := shore (pref v)
    let source := preferredCopySource N shore special
    (v ∉ special → Set.InjOn (paletteCoreRepresentative (ends N) role) (source v : Set (Copies N))) ∧
    ∀ block : Finset Y,
      (availablePreferredCopies (ends N) role block univ source v).card =
        if v ∈ special then N.degreeInto (block ∩ U) v else (N.neighboursInto U v ∩ block).card := by
  intro pref role U source
  let rep := paletteCoreRepresentative (ends N) role
  let row (S : Finset Y) :=
    paletteCoreRow (ends N) (fun x => if x ∈ S then .coreA else .low) univ v
  let T := N.neighboursInto U v
  let copy : T ↪ Copies N := ⟨fun x => ⟨s(v,x.val),⟨0,(mem_filter.mp x.property).2⟩⟩,by
    intro x y h
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (congrArg Sigma.fst h) with h | h
    · exact h.2
    · exact h.2.trans h.1⟩
  have hvA : v ∉ shore false := fun h => (mem_compl.mp (mem_sdiff.mp hv).1) (mem_union_left _ h)
  have hvB : v ∉ shore true := fun h => (mem_compl.mp (mem_sdiff.mp hv).1) (mem_union_right _ h)
  have hvLow := (mem_sdiff.mp hv).2
  have hRole : role v = if pref v then .prefersB else .prefersA := by
    simp [role,exteriorPaletteRole,hvA,hvB,hvLow]
  have hvCore : (role v).isCore = false := by rw [hRole]; cases pref v <;> rfl
  have hU (w : Y) (hw : w ∈ U) :
      role w = if pref v then .coreB else .coreA := by
    cases hb : pref v
    · have ha : w ∈ shore false := hb ▸ hw
      simp [role,exteriorPaletteRole,ha]
    · have hb' : w ∈ shore true := hb ▸ hw
      have ha : w ∉ shore false := fun ha => disjoint_left.mp hShore ha hb'
      simp [role,exteriorPaletteRole,ha,hb']
  have hEligible (d : Copies N) (w : Y) (hw : w ∈ U)
      (hd : ((ends N d).1 = v ∧ (ends N d).2 = w) ∨
        ((ends N d).2 = v ∧ (ends N d).1 = w)) :
      rep d = w ∧ (∀ block, d ∈ source v →
        (d ∈ availablePreferredCopies (ends N) role block univ source v ↔ w ∈ block)) := by
    have hCore : (role w).isCore = true := by rw [hU w hw]; cases pref v <;> rfl
    have h₁ : isPreferredCopy (role v) (role w) = true := by
      rw [hRole,hU w hw]
      cases pref v <;> rfl
    have h₂ : isPreferredCopy (role w) (role v) = true := by
      rw [hRole,hU w hw]
      cases pref v <;> rfl
    have hMem (block : Finset Y) :
        d ∈ availablePreferredCopies (ends N) role block univ source v ↔
          (d ∈ source v ∧ CopyInCoreBlock (ends N) role block d ∧
            isPreferredCopy (role (ends N d).1) (role (ends N d).2) = true) ∧
          (((ends N d).1 = v ∧ (role (ends N d).2).isCore = true) ∨
            ((ends N d).2 = v ∧ (role (ends N d).1).isCore = true)) := by
      let _ : DecidableEq Y := fun a b => Classical.propDecidable (a = b)
      unfold availablePreferredCopies paletteCoreRow
      rw [mem_filter,mem_filter]
      simp only [mem_inter,mem_univ,and_true,and_assoc]
    rcases hd with ⟨hLeft,hRight⟩ | ⟨hRight,hLeft⟩
    · refine ⟨by simp [rep,paletteCoreRepresentative,hLeft,hRight,hvCore],?_⟩
      intro block hd
      rw [hMem]
      simp [hd,CopyInCoreBlock,hLeft,hRight,hvCore,hCore,h₁]
    · refine ⟨by simp [rep,paletteCoreRepresentative,hLeft,hCore],?_⟩
      intro block hd
      rw [hMem]
      simp [hd,CopyInCoreBlock,hLeft,hRight,hvCore,hCore,h₂]
  have hCopy (w : T) :
      rep (copy w) = w.val ∧ (∀ block, copy w ∈ source v →
        (copy w ∈ availablePreferredCopies (ends N) role block univ source v ↔ w.val ∈ block)) := by
    apply hEligible _ _ (mem_filter.mp w.property).1
    have h := Sym2.eq_iff.mp (endpoints_eq (copy w).1)
    exact h.elim Or.inl (fun h => Or.inr ⟨h.2,h.1⟩)
  have hOrd (hvSpecial : v ∉ special) : source v = univ.map copy := by
    simp only [source,preferredCopySource,ite_eq_right hvSpecial,T,copy,attach_eq_univ]
    rfl
  have hSpecial (hvSpecial : v ∈ special) : source v = row U := by
    simp only [source,preferredCopySource,ite_eq_left hvSpecial,row,U]
    rfl
  have hRow (S : Finset Y) (d : Copies N) :
      d ∈ row S ↔ ((ends N d).1 = v ∧ (ends N d).2 ∈ S) ∨
        ((ends N d).2 = v ∧ (ends N d).1 ∈ S) := by
    have hc (w : Y) : (if w ∈ S then PaletteVertexRole.coreA else .low).isCore = true ↔ w ∈ S := by
      by_cases hw : w ∈ S <;> simp [hw,PaletteVertexRole.isCore]
    let _ : DecidableEq Y := fun a b => Classical.propDecidable (a = b)
    simp only [row,paletteCoreRow,mem_filter,mem_univ,true_and,hc]
  have hSubset (block : Finset Y) :
      availablePreferredCopies (ends N) role block univ source v ⊆ source v :=
    fun _ hd => by
      let _ : DecidableEq Y := fun a b => Classical.propDecidable (a = b)
      exact (mem_inter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  constructor
  · intro hvSpecial a ha b hb h
    obtain ⟨x,_,rfl⟩ := mem_map.mp (show a ∈ univ.map copy from hOrd hvSpecial ▸ ha)
    obtain ⟨y,_,rfl⟩ := mem_map.mp (show b ∈ univ.map copy from hOrd hvSpecial ▸ hb)
    exact congrArg copy (Subtype.ext ((hCopy x).1.symm.trans (h.trans (hCopy y).1)))
  · intro block
    by_cases hvSpecial : v ∈ special
    · rw [ite_eq_left hvSpecial]
      have hEq : availablePreferredCopies (ends N) role block univ source v = row (block ∩ U) := by
        ext d
        constructor
        · intro hd
          have hs := (hRow U d).mp (hSpecial hvSpecial ▸ hSubset block hd)
          apply (hRow _ d).mpr
          rcases hs with ⟨he,hw⟩ | ⟨he,hw⟩
          · have h := (hEligible d _ hw (Or.inl ⟨he,rfl⟩)).2 block (hSubset block hd)
            exact Or.inl ⟨he,mem_inter.mpr ⟨h.mp hd,hw⟩⟩
          · have h := (hEligible d _ hw (Or.inr ⟨he,rfl⟩)).2 block (hSubset block hd)
            exact Or.inr ⟨he,mem_inter.mpr ⟨h.mp hd,hw⟩⟩
        · intro hd
          rcases (hRow _ d).mp hd with ⟨he,hw⟩ | ⟨he,hw⟩
          · obtain ⟨hb,hu⟩ := mem_inter.mp hw
            have hs := (hSpecial hvSpecial).symm ▸ (hRow U d).mpr (Or.inl ⟨he,hu⟩)
            exact ((hEligible d _ hu (Or.inl ⟨he,rfl⟩)).2 block hs).mpr hb
          · obtain ⟨hb,hu⟩ := mem_inter.mp hw
            have hs := (hSpecial hvSpecial).symm ▸ (hRow U d).mpr (Or.inr ⟨he,hu⟩)
            exact ((hEligible d _ hu (Or.inr ⟨he,rfl⟩)).2 block hs).mpr hb
      rw [hEq]
      apply exterior_palette_core_row_card
      intro w
      by_cases hw : w ∈ block ∩ U <;> simp [hw,PaletteVertexRole.isCore]
    · rw [ite_eq_right hvSpecial]
      let selected := (univ : Finset T).filter (fun w => w.val ∈ block)
      have hEq : availablePreferredCopies (ends N) role block univ source v = selected.map copy := by
        ext d
        constructor
        · intro hd
          obtain ⟨w,_,rfl⟩ := mem_map.mp (hOrd hvSpecial ▸ hSubset block hd)
          exact mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,
            ((hCopy w).2 block (hSubset block hd)).mp hd⟩,rfl⟩
        · intro hd
          obtain ⟨w,hw,rfl⟩ := mem_map.mp hd
          have hs : copy w ∈ source v := (hOrd hvSpecial).symm ▸ mem_map.mpr ⟨w,mem_univ _,rfl⟩
          exact ((hCopy w).2 block hs).mpr (mem_filter.mp hw).2
      rw [hEq,card_map]
      have hMap : selected.map (Function.Embedding.subtype (· ∈ T)) = T ∩ block := by
        ext w
        constructor
        · intro hw
          obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
          exact mem_inter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
        · intro hw
          exact mem_map.mpr ⟨⟨w,(mem_inter.mp hw).1⟩,
            mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hw).2⟩,rfl⟩
      exact (card_map _).symm.trans (congrArg card hMap)

/-- The sampled preferred-incidence bounds give the preferred-copy
counts and boundary losses required by both matching selectors. -/
theorem sampled_preferred_copy_bounds
    {Y I : Type*} [Fintype Y] [DecidableEq Y] [Fintype I]
    {W : I → Type*} [∀ i, Fintype (W i)]
    (N : MultiGraph Y) (shore : Bool → Finset Y) (low special boundary : Finset Y)
    (core : (Σ i, W i) ↪ Y) (s : I → ℕ) (X : BlockParts (V := W) s)
    (β p p₁ θ : ℝ) (k : ℕ) (v : Y)
    (hCore : univ.map core = shore false ∪ shore true)
    (hShore : Disjoint (shore false) (shore true))
    (hBoundary : boundary ⊆ shore false ∪ shore true)
    (hβ : 0 ≤ β) (hp₁ : 0 ≤ p₁)
    (hv : v ∈ (shore false ∪ shore true)ᶜ \ low) :
    let pref := rextPreferredSide N shore
    let role := exteriorPaletteRole (shore false) (shore true) low pref
    let c : ℝ := N.degreeInto (shore false ∪ shore true) v
    let src := preferredCopySource N shore special
    let rep := paletteCoreRepresentative (ends N) role
    let row := paletteCoreRow (ends N) role univ v
    let S := availablePreferredCopies (ends N) role ((blockPartsSelected s X).map core) univ src v
    θ*k ≤ c →
    (boundary.card:ℝ) ≤ β*p₁*θ*k/32 →
    (v ∈ special → ((row.filter (fun d => rep d ∈ boundary)).card:ℝ) ≤ p₁*c/12) →
    (v ∉ special → β*p*c/8 ≤ ordinaryBlockPreferred s
      (rextPreferredEnds core (N.neighboursInto (shore (pref v)) v)) X) →
    (v ∈ special → p*c/3 ≤ specialBlockPreferred s
      (rextPreferredWeight N core (rextSamplerShore core shore (pref v)) v) X) →
    (if v ∈ special then p*c/3 else β*p*c/8) ≤ (S.card:ℝ) ∧
    (((S ∩ paletteBoundaryCopies (ends N) boundary).card:ℝ)) ≤
      if v ∈ special then p₁*c/12 else β*p₁*c/32 := by
  intro pref role c src rep row S hActive hSize hRow hOrd hSpecial
  let block := (blockPartsSelected s X).map core
  obtain ⟨hDistinct,hCount⟩ := preferredCopySource_counts N shore low special v hShore hv
  have hOutside : v ∉ shore false ∪ shore true := mem_compl.mp (mem_sdiff.mp hv).1
  have hvCore : (role v).isCore = false := by
    cases hc : (role v).isCore
    · rfl
    · exact (hOutside ((exteriorPaletteRole_core _ _ _ _ v).mp hc)).elim
  have hvBoundary : v ∉ boundary := fun h => hOutside (hBoundary h)
  have hc : S.card = if v ∈ special then N.degreeInto (block ∩ shore (pref v)) v
      else (N.neighboursInto (shore (pref v)) v ∩ block).card := hCount block
  have hMap :
      ((blockPartsSelected s X ∩ rextSamplerShore core shore (pref v)).map core) =
        block ∩ shore (pref v) := by
    rw [map_inter,rextSamplerShore_map core shore (pref v) hCore]
  by_cases h : v ∈ special
  · simp only [ite_eq_left h]
    refine ⟨?_,?_⟩
    · rw [hc,ite_eq_left h]
      have ht := hSpecial h
      rw [rextPreferredWeight_sampled,hMap] at ht
      exact ht
    · have ht := preferred_boundary_loss_of_palette_bounds (ends N) role block boundary src v
        true β p₁ θ k c hβ hp₁ hvCore hvBoundary hActive hSize (by simp) (fun _ => by
          convert hRow h using 3
          ext d
          simp only [mem_filter,row,rep])
      exact ht
  · simp only [ite_eq_right h]
    refine ⟨?_,?_⟩
    · rw [hc,ite_eq_right h]
      have ht := hOrd h
      rw [rextPreferredEnds_sampled] at ht
      exact ht
    · have ht := preferred_boundary_loss_of_palette_bounds (ends N) role block boundary src v
        false β p₁ θ k c hβ hp₁ hvCore hvBoundary hActive hSize (fun _ => hDistinct h) (by simp)
      exact ht

/-- Choose equally sized coarse blocks when the fine block count is a
positive multiple of seven, as in the paper's two palette families. -/
theorem exists_equal_recut_palette_groups (q : ℕ) (hq : 0 < q) (hSeven : 7 ∣ q) :
    ∃ group : Fin q → Fin 7, Function.Surjective group ∧
      (∀ g, (univ.filter (fun l => group l = g)).card = q/7) ∧
      ∀ g, recutPaletteProportion group (.inr g) = 1/7 := by
  have hqSeven : 7*(q/7) = q := Nat.mul_div_cancel' hSeven
  have hPos : 0 < q/7 := by omega
  let e : Fin q ≃ Fin 7 × Fin (q/7) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_prod,Fintype.card_fin] using hqSeven.symm)
  let group (l : Fin q) := (e l).1
  have hSurj : Function.Surjective group :=
    fun g => ⟨e.symm (g,⟨0,hPos⟩),by simp [group]⟩
  have hCard (g : Fin 7) : (univ.filter (fun l => group l = g)).card = q/7 := by
    let f : Fin (q/7) ↪ Fin q := ⟨fun j => e.symm (g,j),fun x y h =>
      congrArg Prod.snd (e.symm.injective h)⟩
    have hEq : (univ.filter (fun l => group l = g)) = univ.map f := by
      ext l
      constructor
      · intro hl
        have he : (e l).1 = g := (mem_filter.mp hl).2
        exact mem_map.mpr ⟨(e l).2,mem_univ _,by
          change e.symm (g,(e l).2) = l
          rw [← he,Prod.eta,e.symm_apply_apply]⟩
      · intro hl
        obtain ⟨j,_,rfl⟩ := mem_map.mp hl
        exact mem_filter.mpr ⟨mem_univ _,by
          change (e (e.symm (g,j))).1 = g
          rw [e.apply_symm_apply]⟩
    rw [hEq,card_map,card_univ,Fintype.card_fin]
  refine ⟨group,hSurj,hCard,fun g => ?_⟩
  have hP : recutPaletteProportion group (.inr g) = ((q/7:ℕ):ℝ)/q := by
    simp only [recutPaletteProportion,Sum.elim_inr]
    have hEq : @Finset.filter (Fin q) (fun l => group l = g)
        (fun l => Classical.propDecidable (group l = g)) univ =
        univ.filter (fun l => group l = g) := by
      ext l
      simp only [mem_filter]
    rw [hEq,hCard]
  rw [hP]
  apply (div_eq_iff (by exact_mod_cast (ne_of_gt hq))).mpr
  have h := congrArg (fun n : ℕ => (n:ℝ)) hqSeven
  push_cast at h
  linarith only [h]

/-- Apply the correction boundary estimates to the actual forward boundary of
the BST witness. The bound on ordinary representatives and the special-row
count are carried with that same boundary for the preferred selections. -/
theorem SpanningBiSetupBoundaryCertificate.palette_selection_boundary
    {V Y I : Type*} {T : Type} [Fintype V] [Fintype Y] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (s : Equiv.Perm I) (start : I) (side : I → Bool)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g L (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (P : Copy (Fin f) I → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (P a) m)
    (G : Digraph V) (ε d : ℝ) (emb : V ↪ Y)
    {q z k : ℕ} {β θmin θ₀ δ : ℝ} {N : MultiGraph Y} {A B : Finset Y}
    {θ : ℝ} {low : Finset Y} {balanced : N.EdgeColoring k}
    {colour : Copies N → Fin k} {k₁ k₂ : ℕ} {palette : Fin q ⊕ Fin 7 → Finset (Fin k)}
    (hPalette : ExteriorPaletteCertificate q z k β θmin θ₀ δ N A B θ low balanced colour k₁ k₂ palette)
    (special : Finset Y) (p₁ p₂ : ℝ) (sideSize : ℕ)
    (hEmb : ∀ v, emb v ∈ A ∪ B) :
    let role := exteriorPaletteRole A B low (rextPreferredSide N (fun b => if b then B else A))
    let E (b : Bool) := paletteSideCopies (ends N) role univ b
    let large (b : Bool) := if ⌈θ*k/2^16⌉₊ ≤ (E b).card then E b else ∅
    let endsInCore (e : Copies N) := ({(ends N e).1,(ends N e).2} : Finset Y).filter
      (fun v => (role v).isCore)
    let active := special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)
    let row := paletteCoreRow (ends N) role univ
    let rep := paletteCoreRepresentative (ends N) role
    let boundary := ((univ : Finset (Fin f)).biUnion (fun i => P (i,start,.forward))).map emb
    SpanningBiSetupBoundaryCertificate s start side tail walk P m F G ε d emb
      large endsInCore active row rep β p₁ p₂ θmin k sideSize →
    PaletteCorrectionBoundaryInputs (ends N) role colour palette boundary p₁ p₂ ∧
    (∀ v ∈ active, ((row v).filter (fun e => rep e ∈ boundary)).card ≤ (p₁/12) * ((row v).card:ℝ)) ∧
    (boundary.card:ℝ) ≤ β*p₁*θmin*k/32 := by
  intro role E large endsInCore active row rep boundary hBST
  obtain ⟨_,_,_,_,_,_,_,_,hOrd,hSpecial,hSize⟩ := hBST
  have hSub : boundary ⊆ A ∪ B := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact hEmb x
  refine ⟨hPalette.correction_inputs_off_boundary boundary p₁ p₂ hSub ?_,hSpecial,?_⟩
  · intro b
    exact hOrd b
  · dsimp only [boundary]
    rw [card_map]
    exact hSize

end OverfullWork.ChenShan.ExpandedCycleVisit
