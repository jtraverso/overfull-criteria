module

public import OverfullWork.ChenShanOrdinaryProtectedRepair
public import OverfullWork.MaximumMatchingPeeling

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- In a completed matching, each reserve incidence either replaces
a released matching incidence or covers an originally uncovered
vertex outside the omitted set. -/
theorem ordinary_repair_incidence_identity (M P R : SimpleGraph V)
    (X : Finset V) (hSeparate : Disjoint M R) (hHost : P ≤ M ⊔ R)
    (hM : ∀ v, M.degree v ≤ 1)
    (hAvoid : ∀ v ∈ X, M.degree v = 0)
    (hP : ∀ v, P.degree v = if v ∈ X then 0 else 1) (v : V) :
    (R ⊓ P).degree v = (M \ P).degree v +
      if v ∉ X ∧ M.degree v = 0 then 1 else 0 := by
  have hCommon (x y : V) : ¬ (M.Adj x y ∧ R.Adj x y) :=
    fun h => SimpleGraph.disjoint_left.mp hSeparate x y h.1 h.2
  have hNew : P \ (M ⊓ P) = R ⊓ P := by
    ext x y
    change (P.Adj x y ∧ ¬(M.Adj x y ∧ P.Adj x y)) ↔ R.Adj x y ∧ P.Adj x y
    constructor
    · rintro ⟨hp,hm⟩
      exact ⟨(hHost hp).resolve_left (fun h => hm ⟨h,hp⟩),hp⟩
    · rintro ⟨hr,hp⟩
      exact ⟨hp,fun h => hCommon _ _ ⟨h.1,hr⟩⟩
  have hOld : M \ (M ⊓ P) = M \ P := by
    ext x y
    change (M.Adj x y ∧ ¬(M.Adj x y ∧ P.Adj x y)) ↔ M.Adj x y ∧ ¬P.Adj x y
    tauto
  have h₁ := MaximumMatching.degree_sdiff_add_of_le P (M ⊓ P) inf_le_right v
  have h₂ := MaximumMatching.degree_sdiff_add_of_le M (M ⊓ P) inf_le_left v
  have hd₁ : (R ⊓ P).degree v + (M ⊓ P).degree v = P.degree v := by
    convert h₁ using 1
    congr 1
    simpa only [ncard_neighborSet] using congrArg (fun H : SimpleGraph V => (H.neighborSet v).ncard) hNew.symm
  have hd₂ : (M \ P).degree v + (M ⊓ P).degree v = M.degree v := by
    convert h₂ using 1
    congr 1
    simpa only [ncard_neighborSet] using congrArg (fun H : SimpleGraph V => (H.neighborSet v).ncard) hOld.symm
  by_cases hx : v ∈ X
  · simp only [hx,not_true_eq_false,false_and,ite_false,Nat.add_zero]
    have h := hAvoid v hx
    have h' := hP v
    rw [ite_eq_left hx] at h'
    omega
  · have h' := hP v
    rw [ite_eq_right hx] at h'
    simp only [hx,not_false_eq_true,true_and]
    have hm := hM v
    split <;> omega

end OverfullWork.ChenShan
