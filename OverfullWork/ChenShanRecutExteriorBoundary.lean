module

public import OverfullWork.ChenShanFixedDensityRecut
public import OverfullWork.ChenShanColourableCoreTrimming
public import OverfullWork.ChenShanBoundaryWeights

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedClusterQuotient BiUniversalWalkPadding
open scoped Classical

/-- On the actual recut, color the enlarged exterior and select a minimum-weight
retained base cluster on the designated side. The weight may depend on the
chosen exterior coloring. This certificate is passed into the marked walk
construction before it chooses any labels. -/
theorem recut_boundary_from_exterior_coloring
    {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (owner : V → Option I) (a : V → Bool) (p : I → Bool) (side : Bool)
    [Nonempty (Side p side)] (k exteriorCap b : ℕ) (mass : ℝ)
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hColour : Nonempty (M.EdgeColoring k)) (hSlack : 3*(exteriorCap+2*b) ≤ k) :
    let A (bit : Bool) := (univ : Finset V).filter (fun x => a x = bit)
    let N (Del : Bool → Finset V) :=
      M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H (Del false ∪ Del true)))
    (∀ x y, H.Adj x y → x ∈ A false ∪ A true ∧ y ∈ A false ∪ A true) →
    (∀ v ∈ A false ∪ A true, M.degree v ≤ exteriorCap) →
    ∀ (weight : ∀ Del, (N Del).EdgeColoring k → V → ℝ),
    (∀ Del (c : (N Del).EdgeColoring k) v, 0 ≤ weight Del c v) →
    (∀ Del (c : (N Del).EdgeColoring k), (∑ v, weight Del c v) ≤ mass) →
    RecutBoundaryChoice owner a p b (fun Del owner' start =>
      ∃ c : (N Del).EdgeColoring k,
        (∀ v ∈ (A false \ Del false) ∪ (A true \ Del true),
          (N Del).degree v ≤ exteriorCap+(Del false ∪ Del true).card) ∧
        p start = side ∧
        (∀ j : Side p side,
          (∑ v ∈ cluster owner' start, weight Del c v) ≤ ∑ v ∈ cluster owner' j, weight Del c v) ∧
        (∑ v ∈ cluster owner' start, weight Del c v) ≤ mass/Fintype.card (Side p side)) := by
  intro A N hSupport hSmall weight hWeight hMass Del owner' hDel _
  have hAB : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact Bool.false_ne_true ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2)
  have hSize : (Del false ∪ Del true).card < 2*b := by
    have h₀ := (hDel false).2
    have h₁ := (hDel true).2
    have hUnion := card_union_le (Del false) (Del true)
    omega
  obtain ⟨⟨c⟩,hDeg⟩ := colourable_exterior_after_balanced_recut M H (A false) (A true)
    (Del false) (Del true) hAB (hDel false).1 (hDel true).1
    hSupport k exteriorCap b hSize hRegular hSmall hColour hSlack
  let w := weight Del c
  let cost (i : Side p side) := ∑ v ∈ cluster owner' i, w v
  obtain ⟨i,_,hMin⟩ := (univ : Finset (Side p side)).exists_min_image cost univ_nonempty
  obtain ⟨j,hAvg⟩ := exists_boundary_base_of_weight
    (fun j : Side p side => cluster owner' j) univ w (hWeight Del c)
    (fun j l hjl => clusters_disjoint owner' (fun h => hjl (Subtype.ext h)))
    (fun _ => subset_univ _) mass (hMass Del c)
  exact ⟨i,c,hDeg,i.property,fun l => hMin l (mem_univ l),(hMin j (mem_univ j)).trans hAvg⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
