module

public import OverfullWork.ChenShanPaletteAssembly514
public import OverfullWork.MaximumMatchingPeeling
public import OverfullWork.ChenShanBipartiteRange

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The omitted vertices of a crossing round are those already
matched by its exterior color. -/
noncomputable def exteriorColorCovered {M : MultiGraph V} {q : ℕ}
    (C : M.EdgeColoring q) (A : Finset V) (i : Fin q) : Finset V :=
  A.filter (fun v => (C.colourGraph i).degree v = 1)

/-- Omission incidences across a palette count the degree of its exterior graph. -/
theorem exteriorColorCovered_load {M : MultiGraph V} {q : ℕ}
    (C : M.EdgeColoring q) (S : Finset V) (v : V) (hv : v ∈ S) :
    ((univ : Finset (Fin q)).filter (fun i => v ∈ exteriorColorCovered C S i)).card =
      M.degree v := by
  simp only [exteriorColorCovered,mem_filter,hv,true_and,card_filter]
  rw [← sum_colour_degrees_at_vertex C v]
  apply sum_congr rfl
  intro i _
  have hOne := C.colourGraph_degree_le_one i v
  by_cases hi : (C.colourGraph i).degree v = 1
  · simp [hi]
  · have hZero : (C.colourGraph i).degree v = 0 := by omega
    simp [hZero]

/-- The omitted sets have the exact cardinalities and loads required
by the crossing packing. -/
theorem exteriorColorCovered_counts {M : MultiGraph V} {q mass : ℕ}
    {A B : Finset V} (C : M.EdgeColoring q) (h : PaletteMatchingBounds C A B mass) :
    (∀ i, (exteriorColorCovered C A i).card = (exteriorColorCovered C B i).card ∧
        ((exteriorColorCovered C A i).card:ℝ)+((exteriorColorCovered C B i).card:ℝ) ≤
          2*(mass:ℝ)/q+4) ∧
      ∀ S : Finset V, ∀ v ∈ S,
        ((univ : Finset (Fin q)).filter (fun i => v ∈ exteriorColorCovered C S i)).card =
          M.degree v := by
  constructor
  · intro i
    have hSideA := sideCount_eq_card_covered C A i
    have hSideB := sideCount_eq_card_covered C B i
    have hEq := h.balanced i
    have hSize := h.core_bound i
    change sideCount C A i = ((exteriorColorCovered C A i).card:ℤ) at hSideA
    change sideCount C B i = ((exteriorColorCovered C B i).card:ℤ) at hSideB
    rw [hSideA,hSideB] at hEq hSize
    exact ⟨by exact_mod_cast hEq,by exact_mod_cast hSize⟩
  · exact exteriorColorCovered_load C

/-- Degree identity (5.15) once the real edges used by the special
systems and absorber have been counted. The exterior graph is split
on individual copies, and the simple host loses its counted edges. -/
theorem degree_after_removing_selected_and_absorber
    {I : Type*} [Fintype I]
    (H F : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel F.Adj]
    (M : MultiGraph V) (S : I → Finset (Copies M))
    (hF : F ≤ H) (hSep : Pairwise (fun i j => Disjoint (S i) (S j)))
    (k d : ℕ) (v : V) (hRegular : (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hUse : F.degree v+∑ i, (paletteCopySubgraph M (S i)).degree v = d) :
    let R := paletteCopySubgraph M (univ \ univ.biUnion S)
    (H \ F).degree v+R.degree v = k-d ∧ F.degree v ≤ d := by
  intro R
  have hOuter := paletteCopySubgraph_degree_add_sum_complement M S hSep v
  have hInner := MaximumMatching.degree_sdiff_add_of_le H F hF v
  rw [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph] at hRegular
  change R.degree v + _ = _ at hOuter
  constructor <;> omega

end OverfullWork.ChenShan
