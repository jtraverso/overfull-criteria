module

public import OverfullWork.ChenShanCrossingRemainderLift
public import OverfullWork.ChenShanRecutParityCycles

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion InducedDigraphSampling DirectedSpanningConfiguration
open scoped Classical

/-- Feed the ordinary orientation constructed by crossing packing
to the absorber on the same physical reserves. The deleted edge set
prevents overlap with either the chord or the parity arcs. -/
theorem RecutAbsorbsRemainder.apply_crossing_orientation
    {V : Type*} [Fintype V] {Z A B : Finset V}
    {DF GF DC GC reserve Habs CA : Digraph V} {Q : Digraph ↥Zᶜ}
    {p f ℓF q sF sC nF nC r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
    {finePaths : PaletteSpecialFactorWitness fine} {coarsePaths : PaletteSpecialFactorWitness coarse}
    (hAbs : RecutAbsorbsRemainder (r := r) finePaths coarsePaths reserve Habs CA Q)
    (H F G : SimpleGraph V) (hG : G ≤ H \ F) (hAB : Disjoint A B) (hU : Zᶜ = A ∪ B)
    (hCore : ∀ x y, CA.Adj x y → x ∈ Zᶜ ∧ y ∈ Zᶜ)
    (hRemoved : (hostEdges (H.induce (Zᶜ : Finset V)) (induced CA Zᶜ ⊔ Q)).map
      (Function.Embedding.subtype (· ∈ Zᶜ)) ≤ F)
    (used : Finset (↥A × ↥B)) (D : Digraph (↥A ⊕ ↥B))
    (hD : IsOrientationOf D (crossingSimpleGraph (crossingPhysicalEdges G A B \ used)))
    (hRegular : ∀ v, inDegree D v = r ∧ outDegree D v = r) :
    let emb := (Equiv.Finset.union A B hAB).toEmbedding.trans (Function.Embedding.subtype (· ∈ A ∪ B))
    let J := liftDirectedPair emb emb D
    ∃ (C : Digraph V) (P : PaletteSpecialFactorReplacement coarsePaths (Habs \ C)),
      CA ≤ C ∧ C ≤ Habs ∧
      RecutRemainderCycles (Z := Z) (r := r) finePaths coarsePaths reserve Habs CA J Q C P := by
  intro emb J
  obtain ⟨hPhysical,hSides,hBound,hInduced⟩ := lift_crossing_ordinary_remainder G A B hAB used D r hD hRegular
  have hSafe (x y : V) (h : J.Adj x y) : H.Adj x y ∧ ¬ F.Adj x y :=
    hG (hPhysical x y h)
  obtain ⟨hCA,hQ⟩ := ordinary_arcs_disjoint_from_absorber H F Zᶜ CA J Q hCore hSafe hRemoved
  have hInd : ∀ v : ↥Zᶜ, inDegree (induced J Zᶜ) v = r ∧ outDegree (induced J Zᶜ) v = r := by
    rw [hU]
    exact hInduced
  obtain ⟨C,P,hCa,hCh,hMake⟩ := hAbs
  exact ⟨C,P,hCa,hCh,hMake J hBound hInd (fun x y h => hSides x.val y.val h) hCA hQ⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
