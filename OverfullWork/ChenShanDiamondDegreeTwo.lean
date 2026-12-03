module

public import OverfullWork.ChenShanDiamondDiagonal
public import OverfullWork.ChenShanDegreeTwoSuppression

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- A diamond decomposes if one tip has exactly one copy in each of
its two arms. The diagonal and the other tip's arms are arbitrary. -/
theorem exists_compatible_decomposition_of_diamond_singleton_arms [Fintype L]
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (u : Bool)
    (hL : (diamondBundle ends F (some (u,false))).card = 1)
    (hR : (diamondBundle ends F (some (u,true))).card = 1) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  obtain ⟨x,hX⟩ := card_eq_one.mp hL
  obtain ⟨y,hY⟩ := card_eq_one.mp hR
  have hLoop := diamond_no_loops ends F hSupport
  have hPath : QuotientTwoEdgePath ends F 0 (diamondTip u) 2 x y := by
    refine ⟨by cases u <;> decide,by cases u <;> decide,by decide,?_,?_,?_⟩
    · change x ∈ diamondBundle ends F (some (u,false))
      rw [hX]
      exact mem_singleton_self _
    · change y ∈ diamondBundle ends F (some (u,true))
      rw [hY]
      exact mem_singleton_self _
    · intro e he hv
      have hMember : e ∈ quotientIncidences ends F (diamondTip u) := mem_filter.mpr ⟨he,hv⟩
      rw [← crossingCopies_singleton_eq_incident ends F (diamondTip u) hLoop,
        crossingCopies_diamondTip ends F hSupport,hX,hY] at hMember
      simpa only [mem_union,mem_singleton] using hMember
  exact exists_compatible_decomposition_of_degree_two_path ends label F 0 (diamondTip u) 2 x y
    hPath (by simp) hLoop hEven hAdm

/-- An empty arm leaves a triangle and a possible pendant bundle
whose supports meet at just one hub. -/
theorem exists_compatible_decomposition_of_diamond_empty_arm [Fintype L]
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (u h : Bool)
    (hEmpty : diamondBundle ends F (some (u,h)) = ∅) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  let S : Finset (Fin 4) := {0,2,diamondTip (!u)}
  let T : Finset (Fin 4) := {diamondHub (!h),diamondTip u}
  have hFirst : S.card ≤ 3 := by cases u <;> decide
  have hSecond : T.card ≤ 3 := by cases u <;> cases h <;> decide
  have hSep : (S ∩ T).card ≤ 1 := by cases u <;> cases h <;> decide
  apply exists_compatible_decomposition_of_small_separator ends label F S T hFirst hSecond hSep
    ?_ (diamond_no_loops ends F hSupport) hEven hAdm
  intro e he
  obtain ⟨a,ha⟩ := hSupport e he
  have hNe : a ≠ some (u,h) := by
    intro hEq
    subst a
    have hMem : e ∈ diamondBundle ends F (some (u,h)) :=
      (mem_parallelBundle ends F _ _ e).mpr ⟨he,ha⟩
    rw [hEmpty] at hMem
    exact notMem_empty _ hMem
  have hPlaced (a : DiamondBundleIndex) (hNe : a ≠ some (u,h)) :
      ((diamondBundleEnds a).1 ∈ S ∧ (diamondBundleEnds a).2 ∈ S) ∨
        ((diamondBundleEnds a).1 ∈ T ∧ (diamondBundleEnds a).2 ∈ T) := by
    cases a with
    | none =>
      left
      simp [diamondBundleEnds,S]
    | some p =>
      rcases p with ⟨t,j⟩
      cases u <;> cases h <;> cases t <;> cases j <;>
        simp_all [S,T,diamondBundleEnds,diamondHub,diamondTip]
  rcases ha with ha | ha
  · simpa only [ha] using hPlaced a hNe
  · rw [ha]
    exact (hPlaced a hNe).imp And.symm And.symm

end OverfullWork.ChenShan
