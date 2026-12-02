module

public import OverfullWork.ChenShanCrossingOmissions
public import OverfullWork.ChenShanCrossingPhysicalGraph
public import OverfullWork.ChenShanMatchingPacking315

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

universe u

/-- Apply Theorem 3.15 to the exterior coloring itself. The omitted
sets are defined from its color classes and each round retains that
color index. -/
theorem exists_physical_crossing_packing
    (α γ p ν τ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hγOne : γ < 1)
    (hp : 0 < p) (hpγ : p < γ/8) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ < p*α/100) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (A B : Finset V) (m k r cap : ℕ) (M : MultiGraph V) (C : M.EdgeColoring k),
        N ≤ m → A.card = m → B.card = m → Disjoint A B →
        α*m ≤ ((k+2*r:ℕ):ℝ) → γ*m ≤ (2*r:ℕ) →
        CrossingExpandsReal (crossingPhysicalEdges G A B) ν τ →
        (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) →
        (∀ v ∈ A ∪ B, G.degree v + M.degree v = k+2*r) →
        PaletteMatchingBounds C A B (m*cap) →
        (∀ v ∈ A ∪ B, M.degree v ≤ cap) →
        (cap:ℝ) ≤ ε*m → ((m*cap:ℕ):ℝ)/k+2 ≤ ε*m →
        let X := crossingExteriorOmissions C A
        let Y := crossingExteriorOmissions C B
        let edges := crossingPhysicalEdges G A B
        ∃ (P : CrossingMatchingHistory X Y (fun x y => (x,y) ∈ edges) (range k))
          (D : Digraph (↥A ⊕ ↥B)),
          IsOrientationOf D (crossingSimpleGraph (edges \ P.used)) ∧
          ∀ v, inDegree D v = r ∧ outDegree D v = r := by
  obtain ⟨ε,hε,N,hPack⟩ := exists_packing_with_balanced_ordinary_remainder.{u,u}
    α γ p ν τ hα hγ hγOne hp hpγ hν hντ hτ
  refine ⟨ε,hε,N,?_⟩
  intro V _ _ G _ A B m k r cap M C hSize hA hB hAB hDense hReserve hExpand hCross
    hDegree hBounds hCap hεCap hεSize X Y edges
  have hLeft (x : ↥A) : (crossingRow edges x).card+((range k).filter (fun i => x ∈ X i)).card = k+2*r := by
    have h : ∀ y, G.Adj x.val y → y ∈ B := by
      intro y hxy
      rcases hCross _ _ hxy with ha | hb
      · exact ha.2
      · exact (disjoint_left.mp hAB x.property hb.1).elim
    rw [crossingPhysicalEdges_row_eq_degree G A B x h,crossingExteriorOmissions_load]
    exact hDegree x.val (mem_union_left _ x.property)
  have hRight (y : ↥B) : (crossingColumn edges y).card+((range k).filter (fun i => y ∈ Y i)).card = k+2*r := by
    have h : ∀ x, G.Adj y.val x → x ∈ A := by
      intro x hyx
      rcases hCross _ _ hyx with ha | hb
      · exact (disjoint_left.mp hAB ha.1 y.property).elim
      · exact hb.2
    rw [crossingPhysicalEdges_column_eq_degree G A B y h,crossingExteriorOmissions_load]
    exact hDegree y.val (mem_union_right _ y.property)
  have hOmit (i : ℕ) (hi : i < k) : (X i).card = (Y i).card ∧ ((X i).card:ℝ) ≤ ε*m := by
    have h := crossingExteriorOmissions_sizes C hBounds i hi
    exact ⟨h.1,h.2.trans hεSize⟩
  have hRun := hPack m k r edges X Y hSize ((Fintype.card_coe A).trans hA)
    ((Fintype.card_coe B).trans hB) hDense hReserve hExpand
    (by
      intro x
      convert hLeft x using 3
      ext i
      simp only [mem_filter])
    (by
      intro y
      convert hRight y using 3
      ext i
      simp only [mem_filter])
    hOmit
    (by
      intro x
      have hLoad := crossingExteriorOmissions_load C A x
      have hBound : (M.degree x.val:ℝ) ≤ cap := by exact_mod_cast hCap x.val (mem_union_left _ x.property)
      have h := hBound.trans hεCap
      rw [← hLoad] at h
      convert h using 3
      ext i
      simp only [mem_filter,X])
    (by
      intro y
      have hLoad := crossingExteriorOmissions_load C B y
      have hBound : (M.degree y.val:ℝ) ≤ cap := by exact_mod_cast hCap y.val (mem_union_right _ y.property)
      have h := hBound.trans hεCap
      rw [← hLoad] at h
      convert h using 3
      ext i
      simp only [mem_filter,Y])
  obtain ⟨P,D,hD,hReg⟩ := hRun
  refine ⟨P,D,?_,hReg⟩
  convert hD using 2
  ext e
  simp only [mem_sdiff]

end OverfullWork.ChenShan
