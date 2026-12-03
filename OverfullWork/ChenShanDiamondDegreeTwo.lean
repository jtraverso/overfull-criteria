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

end OverfullWork.ChenShan
