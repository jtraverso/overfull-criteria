module

public import OverfullWork.ChenShanFinalCoreDegree

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : MultiGraph V} {k : ℕ}

/-- The omitted vertices of an exterior color in the shore type of
Theorem 3.15. Natural indices enumerate the original finite palette. -/
noncomputable def crossingExteriorOmissions (C : M.EdgeColoring k) (A : Finset V) (i : ℕ) :
    Finset ↥A :=
  if hi : i < k then univ.filter (fun v => (C.colourGraph ⟨i,hi⟩).degree v.val = 1) else ∅

private theorem crossingExteriorOmissions_card (C : M.EdgeColoring k) (A : Finset V)
    (i : Fin k) :
    (crossingExteriorOmissions C A i.val).card = (exteriorColorCovered C A i).card := by
  let emb := Function.Embedding.subtype (· ∈ A)
  have hMap : (crossingExteriorOmissions C A i.val).map emb = exteriorColorCovered C A i := by
    ext v
    simp only [crossingExteriorOmissions,dite_eq_left i.isLt,exteriorColorCovered,mem_map,mem_filter,
      mem_univ,true_and]
    constructor
    · rintro ⟨w,hw,he⟩
      subst v
      exact ⟨w.property,hw⟩
    · intro hv
      exact ⟨⟨v,hv.1⟩,hv.2,rfl⟩
  rw [← hMap,card_map]

/-- An omission is a covering incidence of the original exterior
color. Summing omission incidences recovers the exterior degree. -/
theorem crossingExteriorOmissions_load (C : M.EdgeColoring k) (A : Finset V) (v : ↥A) :
    ((range k).filter (fun i => v ∈ crossingExteriorOmissions C A i)).card = M.degree v.val := by
  let emb : Fin k ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hMap : ((univ : Finset (Fin k)).filter
      (fun i => v.val ∈ exteriorColorCovered C A i)).map emb =
        (range k).filter (fun i => v ∈ crossingExteriorOmissions C A i) := by
    ext i
    simp only [mem_map,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨j,hj,he⟩
      change j.val = i at he
      subst i
      exact ⟨j.isLt,by simpa only [crossingExteriorOmissions,dite_eq_left j.isLt,mem_filter, mem_univ,
        exteriorColorCovered,true_and,v.property] using hj⟩
    · rintro ⟨hi,hv⟩
      exact ⟨⟨i,hi⟩,by simpa only [crossingExteriorOmissions,dite_eq_left hi,mem_filter, mem_univ,
        exteriorColorCovered,true_and,v.property] using hv,rfl⟩
  rw [← hMap,card_map]
  exact exteriorColorCovered_load C A v.val v.property

/-- Convert the matching balance bound into the equal omission sizes
and absolute per-color size bounds required by the crossing packer. -/
theorem crossingExteriorOmissions_sizes {A B : Finset V} {mass : ℕ}
    (C : M.EdgeColoring k) (h : PaletteMatchingBounds C A B mass) (i : ℕ) (hi : i < k) :
    (crossingExteriorOmissions C A i).card = (crossingExteriorOmissions C B i).card ∧
      ((crossingExteriorOmissions C A i).card:ℝ) ≤ (mass:ℝ)/k+2 := by
  let j : Fin k := ⟨i,hi⟩
  have hA := crossingExteriorOmissions_card C A j
  have hB := crossingExteriorOmissions_card C B j
  change (crossingExteriorOmissions C A i).card = _ at hA
  change (crossingExteriorOmissions C B i).card = _ at hB
  obtain ⟨hEq,hSize⟩ := (exteriorColorCovered_counts C h).1 j
  have hEqR : ((exteriorColorCovered C A j).card:ℝ) = (exteriorColorCovered C B j).card := by
    exact_mod_cast hEq
  rw [hA,hB]
  rw [mul_div_assoc] at hSize
  exact ⟨hEq,by linarith only [hSize,hEqR]⟩

end OverfullWork.ChenShan
