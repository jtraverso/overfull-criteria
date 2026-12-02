module

public import OverfullWork.ChenShanExteriorCopyPartition
public import OverfullWork.ChenShanCrossingOmissions

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

noncomputable local instance (priority := high) ordinaryCompletedShoreDecEq {V : Type*} {A : Finset V} :
    DecidableEq ↥A := Classical.decEq _

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An ordinary crossing round uses actual exterior copies and one
crossing edge for each vertex in the unoccupied left shore. -/
theorem ordinary_round_completed_occurrences
    {M : MultiGraph V} {k mass : ℕ} {A B : Finset V}
    (C : M.EdgeColoring k) (bounds : PaletteMatchingBounds C A B mass)
    (hAB : Disjoint A B) (i : Fin k)
    (f : ↥(crossingExteriorOmissions C A i.val)ᶜ ≃ ↥(crossingExteriorOmissions C B i.val)ᶜ) :
    let cross (x : ↥(crossingExteriorOmissions C A i.val)ᶜ) := (x.val.val,(f x).val.val)
    let matched := Sum.elim cross (ends (C.colourGraph i))
    ∀ v, ∃! e, (matched e).1 = v ∨ (matched e).2 = v := by
  intro cross matched v
  have hX (a : ↥A) :
      a ∈ crossingExteriorOmissions C A i.val ↔ (C.colourGraph i).degree a.val = 1 := by
    simp only [crossingExteriorOmissions,dite_eq_left i.isLt,mem_filter,mem_univ,true_and]
  have hY (b : ↥B) :
      b ∈ crossingExteriorOmissions C B i.val ↔ (C.colourGraph i).degree b.val = 1 := by
    simp only [crossingExteriorOmissions,dite_eq_left i.isLt,mem_filter,mem_univ,true_and]
  let meets (e : ↥(crossingExteriorOmissions C A i.val)ᶜ) := (cross e).1 = v ∨ (cross e).2 = v
  have hNoExterior (e) (he : meets e) : (C.colourGraph i).degree v ≠ 1 := by
    rcases he with h | h
    · change e.val.val = v at h
      have hNot := (mem_compl.mp e.property : e.val ∉ crossingExteriorOmissions C A i.val)
      exact fun hd => hNot ((hX e.val).mpr (h.symm ▸ hd))
    · change (f e).val.val = v at h
      have hNot := (mem_compl.mp (f e).property : (f e).val ∉ crossingExteriorOmissions C B i.val)
      exact fun hd => hNot ((hY (f e).val).mpr (h.symm ▸ hd))
  have hCrossUnique (e e') (he : meets e) (he' : meets e') : e = e' := by
    rcases he with h | h <;> rcases he' with h' | h'
    · exact Subtype.ext (Subtype.ext (h.trans h'.symm))
    · change e.val.val = v at h
      change (f e').val.val = v at h'
      exact (disjoint_left.mp hAB (h ▸ e.val.property) (h' ▸ (f e').val.property)).elim
    · change (f e).val.val = v at h
      change e'.val.val = v at h'
      exact (disjoint_left.mp hAB (h' ▸ e'.val.property) (h ▸ (f e).val.property)).elim
    · exact f.injective (Subtype.ext (Subtype.ext (h.trans h'.symm)))
  have hExt := exterior_colour_copy_incidence C i v
  by_cases hd : (C.colourGraph i).degree v = 1
  · obtain ⟨e,he⟩ := hExt.1.mpr hd
    refine ⟨.inr e,he,?_⟩
    rintro (a | a) ha
    · exact (hNoExterior a ha hd).elim
    · exact congrArg Sum.inr (hExt.2 a e ha he)
  · have hIn : v ∈ A ∪ B := by
      by_contra hn
      exact hd (bounds.covers v (mem_compl.mpr hn) i)
    have hHit : ∃ e, meets e := by
      rcases mem_union.mp hIn with hA | hB
      · let a : ↥A := ⟨v,hA⟩
        exact ⟨⟨a,mem_compl.mpr (fun h => hd ((hX a).mp h))⟩,Or.inl rfl⟩
      · let b : ↥B := ⟨v,hB⟩
        let b' : ↥(crossingExteriorOmissions C B i.val)ᶜ :=
          ⟨b,mem_compl.mpr (fun h => hd ((hY b).mp h))⟩
        refine ⟨f.symm b',Or.inr ?_⟩
        exact congrArg (fun b : ↥(crossingExteriorOmissions C B i.val)ᶜ => b.val.val)
          (f.apply_symm_apply b')
    obtain ⟨e,he⟩ := hHit
    refine ⟨.inl e,he,?_⟩
    rintro (a | a) ha
    · exact congrArg Sum.inl (hCrossUnique a e ha he)
    · exact (hd (hExt.1.mp ⟨a,ha⟩)).elim

end OverfullWork.ChenShan
