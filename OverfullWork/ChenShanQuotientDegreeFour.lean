module

public import OverfullWork.ChenShanK4DegreeFour
public import OverfullWork.ChenShanQuotientRelabel

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

private theorem diamond_pair_of_not_tip_pair (a b : Fin 4) (hne : a ≠ b)
    (hab : (a,b) ≠ (1,3)) (hba : (a,b) ≠ (3,1)) :
    ∃ i : DiamondBundleIndex,
      (a,b) = diamondBundleEnds i ∨ (a,b) = (diamondBundleEnds i).swap := by
  revert hne hab hba
  fin_cases a <;> fin_cases b <;> decide

private theorem missing_pair_coordinates {Q : Type*} [Fintype Q]
    (hOrder : Fintype.card Q = 4) (a b : Q) (hne : a ≠ b) :
    ∃ φ : Q ≃ Fin 4, φ a = 1 ∧ φ b = 3 := by
  let ψ := Fintype.equivFinOfCardEq hOrder
  let τ := ψ.trans (Equiv.swap (ψ a) 1)
  have ha : τ a = 1 := by simp [τ]
  have hb : τ b ≠ 1 := fun h => hne (τ.injective (ha.trans h.symm))
  refine ⟨τ.trans (Equiv.swap (τ b) 3),?_,?_⟩
  · simp [ha,Equiv.swap_apply_def,hb.symm]
  · simp

/-- The square is included in the diamond theorem as the zero-diagonal
case. Thus a missing pair can be placed at the two tips, and complete
support is the only other case. -/
theorem compatible_decomposition_of_order_le_four_of_degree_le_four
    {Q E L : Type*} [Fintype Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F)
    (hDegree : ∀ v, (quotientIncidences ends F v).card ≤ 4) :
    HasCompatibleCircuitDecomposition ends label F := by
  by_cases hSmall : Fintype.card Q ≤ 3
  · exact compatible_decomposition_of_order_le_three ends label F hSmall hLoop hEven hAdm
  have hFour : Fintype.card Q = 4 := by omega
  by_cases hComplete : ∀ a b : Q, a ≠ b → (parallelBundle ends F a b).Nonempty
  · let φ := Fintype.equivFinOfCardEq hFour
    apply decomposition_of_rename ends label φ F
    refine exists_compatible_decomposition_of_k4_degree_four _ _ F
      (renamed_admissible ends label φ F hAdm) (fun e he h => hLoop e he (φ.injective h)) ?_ ?_ ?_
    · intro a b hab
      obtain ⟨v,rfl⟩ := φ.surjective a
      obtain ⟨w,rfl⟩ := φ.surjective b
      obtain ⟨e,he⟩ := hComplete v w (fun h => hab (congrArg φ h))
      obtain ⟨heF,hPair⟩ := (mem_parallelBundle ends F v w e).mp he
      exact ⟨e,(mem_parallelBundle _ F _ _ e).mpr ⟨heF,hPair.imp
        (congrArg (Prod.map φ φ)) (congrArg (Prod.map φ φ))⟩⟩
    · intro v
      obtain ⟨w,rfl⟩ := φ.surjective v
      simpa only [renamed_incidence] using hEven w
    · intro v
      obtain ⟨w,rfl⟩ := φ.surjective v
      simpa only [renamed_incidence] using hDegree w
  · push Not at hComplete
    obtain ⟨a,b,hab,hMissing⟩ := hComplete
    obtain ⟨φ,ha,hb⟩ := missing_pair_coordinates hFour a b hab
    obtain ⟨K,hK,coded,hFwd,hBack⟩ := exists_finite_incidence_labels ends label F
    letI : Fintype K := hK
    apply hBack.decomposition
    apply decomposition_of_rename ends coded φ F
    have hDiamond : IsDiamondSupport (renamedEnds ends φ) F := by
      intro e he
      have hNot (p q : Q) (hpq : (p,q) = (a,b) ∨ (p,q) = (b,a))
          (h : renamedEnds ends φ e = (φ p,φ q)) : False := by
        have heq : ends e = (p,q) :=
          Prod.ext (φ.injective (congrArg Prod.fst h)) (φ.injective (congrArg Prod.snd h))
        have heB := (mem_parallelBundle ends F a b e).mpr
          ⟨he,hpq.imp heq.trans heq.trans⟩
        rw [hMissing] at heB
        exact notMem_empty e heB
      apply diamond_pair_of_not_tip_pair _ _ (fun h => hLoop e he (φ.injective h))
      · intro h
        exact hNot a b (Or.inl rfl) (by change (φ (ends e).1,φ (ends e).2) = _; rwa [ha,hb])
      · intro h
        exact hNot b a (Or.inr rfl) (by change (φ (ends e).1,φ (ends e).2) = _; rwa [hb,ha])
    refine exists_compatible_decomposition_of_diamond_degree_four _ _ F hDiamond
      (renamed_admissible ends coded φ F (hFwd.cutAdmissible hAdm)) ?_ ?_
    · intro v
      obtain ⟨w,rfl⟩ := φ.surjective v
      simpa only [renamed_incidence] using hEven w
    · intro v
      obtain ⟨w,rfl⟩ := φ.surjective v
      simpa only [renamed_incidence] using hDegree w

end OverfullWork.ChenShan
