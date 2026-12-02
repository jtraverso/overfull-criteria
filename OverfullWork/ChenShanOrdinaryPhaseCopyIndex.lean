module

public import OverfullWork.ChenShanOrdinaryCompletedOccurrences
public import OverfullWork.ChenShanCrossingMatchingHistory

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

noncomputable local instance (priority := high) ordinaryPhaseShoreDecEq {V : Type*} {A : Finset V} :
    DecidableEq ↥A := Classical.decEq _

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : MultiGraph V} {k : ℕ} {A B : Finset V} {edge : ↥A → ↥B → Prop}
variable {C : M.EdgeColoring k}
variable (H : CrossingMatchingHistory (crossingExteriorOmissions C A)
  (crossingExteriorOmissions C B) edge (range k))

abbrev CrossingMatchingHistory.OrdinaryPhase
    (_H : CrossingMatchingHistory (crossingExteriorOmissions C A)
      (crossingExteriorOmissions C B) edge (range k)) (i : Fin k) :=
  ↥(crossingExteriorOmissions C A i.val)ᶜ ⊕ Copies (C.colourGraph i)

noncomputable def CrossingMatchingHistory.ordinaryPhaseEnds
    (i : Fin k) : H.OrdinaryPhase i → V × V :=
  Sum.elim (fun x => (x.val.val,(H.matching ⟨i.val,mem_range.mpr i.isLt⟩ x).val.val))
    (ends (C.colourGraph i))

theorem CrossingMatchingHistory.ordinary_phase_perfect {mass : ℕ}
    (hBounds : PaletteMatchingBounds C A B mass) (hAB : Disjoint A B) (i : Fin k) :
    ∀ v, ∃! e, (H.ordinaryPhaseEnds i e).1 = v ∨ (H.ordinaryPhaseEnds i e).2 = v :=
  ordinary_round_completed_occurrences C hBounds hAB i (H.matching ⟨i.val,mem_range.mpr i.isLt⟩)

theorem ordinary_edge_mem (i : Fin k) (x : ↥(crossingExteriorOmissions C A i.val)ᶜ) :
    (x.val,(H.matching ⟨i.val,mem_range.mpr i.isLt⟩ x).val) ∈
      crossingMatchingEdges (H.matching ⟨i.val,mem_range.mpr i.isLt⟩) :=
  (mem_crossingMatchingEdges _ _ _).mpr ⟨x,rfl,rfl⟩

/-- Ordinary completed color classes use the packed physical edges
and distinct copies of the remaining exterior palette. -/
noncomputable def CrossingMatchingHistory.ordinaryCopyIndex :
    (Σ i, H.OrdinaryPhase i) → ↥H.used ⊕ (Σ i, Copies (C.colourGraph i))
  | ⟨i,.inl x⟩ =>
    .inl ⟨(x.val,(H.matching ⟨i.val,mem_range.mpr i.isLt⟩ x).val),
      mem_biUnion.mpr ⟨⟨i.val,mem_range.mpr i.isLt⟩,mem_univ _,ordinary_edge_mem H i x⟩⟩
  | ⟨i,.inr c⟩ => .inr ⟨i,c⟩

/-- The physical index of a crossing occurrence retains the endpoints of its color. -/
theorem CrossingMatchingHistory.ordinaryCopyIndex_left (i : Fin k)
    (x : ↥(crossingExteriorOmissions C A i.val)ᶜ) :
    ∃ p : ↥H.used, H.ordinaryCopyIndex ⟨i,.inl x⟩ = .inl p ∧
      s((H.ordinaryPhaseEnds i (.inl x)).1,(H.ordinaryPhaseEnds i (.inl x)).2) =
        s(p.val.1.val,p.val.2.val) := by
  let j : ↥(range k) := ⟨i.val,mem_range.mpr i.isLt⟩
  let p : ↥H.used := ⟨(x.val,(H.matching j x).val),
    mem_biUnion.mpr ⟨j,mem_univ _,ordinary_edge_mem H i x⟩⟩
  exact ⟨p,rfl,rfl⟩

theorem CrossingMatchingHistory.ordinaryCopyIndex_injective :
    Function.Injective H.ordinaryCopyIndex := by
  rintro ⟨i,x | c⟩ ⟨j,y | d⟩ he
  · have h : (x.val,(H.matching ⟨i.val,mem_range.mpr i.isLt⟩ x).val) =
        (y.val,(H.matching ⟨j.val,mem_range.mpr j.isLt⟩ y).val) := congrArg Subtype.val (Sum.inl.inj he)
    have hij : i = j := by
      by_contra hn
      have hn' : (⟨i.val,mem_range.mpr i.isLt⟩ : ↥(range k)) ≠ ⟨j.val,mem_range.mpr j.isLt⟩ :=
        fun he => hn (Fin.ext (congrArg Subtype.val he))
      exact disjoint_left.mp (H.disjoint hn') (ordinary_edge_mem H i x) (h.symm ▸ ordinary_edge_mem H j y)
    subst j
    exact congrArg (Sigma.mk i) (congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h)))
  · cases he
  · cases he
  · cases Sum.inr.inj he
    rfl

end OverfullWork.ChenShan
