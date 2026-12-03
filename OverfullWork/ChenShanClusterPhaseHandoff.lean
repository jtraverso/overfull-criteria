module

public import OverfullWork.ChenShanClusterRefinementRun

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

variable {V I : Type*} [Fintype V]

noncomputable local instance (priority := high) phaseHandoffDecAdj (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

/-- At the end of a phase, including an exhausted reserve schedule,
the induced cores still contain the surviving reserve graphs. -/
theorem ClusterAdaptivePhaseState.core_expansion_and_exterior
    {U : I → Finset V} {H A : ∀ i, SimpleGraph ↥(U i)}
    {ε ν τ : ℝ} {q s a : ℕ} {P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν τ q}
    {F : SimpleGraph V} (hState : ClusterAdaptivePhaseState U H A ε ν τ q s a P F)
    (hs : s ≤ q) (i : I) :
    ExpandsInside (F.induce (U i : Set V)) ν τ univ ∧
      ∀ v : ↥(U i), (F.neighborFinset v.val \ U i).card ≤ a := by
  obtain ⟨history,hValid,hResidual,hLoad⟩ := hState
  have hAvail : A i \ (history i).used ≤ F.induce (U i : Set V) := by
    intro x y hxy
    have he := hResidual i (show (H i \ (history i).used).Adj x y from
      ⟨(P i).reserve_le hxy.1,hxy.2⟩)
    change 0 < (if s(x.val,y.val) ∈ F.edgeSet then 1 else 0) at he
    change F.Adj x.val y.val
    by_contra hn
    simp [mem_edgeSet,hn] at he
  refine ⟨?_,fun v => (Nat.le_add_left _ _).trans (hLoad i v)⟩
  apply cluster_expandsInside_of_subgraph (A i \ (history i).used) (F.induce (U i : Set V)) ν τ hAvail
  convert (P i).reserve_expands s hs (history i) (hValid i) using 1

/-- The phase invariant supplies both graph hypotheses that must be
transported across a cut refinement before a fresh reserve is sampled. -/
theorem ClusterAdaptivePhaseState.trimmed_core_expansion_and_exterior
    {U : I → Finset V} {H A : ∀ i, SimpleGraph ↥(U i)}
    {ε ν τ : ℝ} {q s a : ℕ} {P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν τ q}
    {F : SimpleGraph V} (hState : ClusterAdaptivePhaseState U H A ε ν τ q s a P F)
    (hs : s ≤ q) (i : I) (W : Finset V) (hSub : W ⊆ U i) (hDrop : (U i \ W).card ≤ 1)
    (hν : 0 ≤ ν) (hνOne : ν ≤ 1) (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hWindow : 4 ≤ τ * (U i).card) (hSurplus : 8 ≤ ν * (U i).card) :
    ExpandsInside (F.induce (W : Set V)) (ν / 2) (2 * τ) univ ∧
      ∀ v : ↥W, (F.neighborFinset v.val \ W).card ≤ a + 1 := by
  obtain ⟨hExp,hExterior⟩ := hState.core_expansion_and_exterior hs i
  refine ⟨?_,fun v => ?_⟩
  · have he := cluster_trimmed_core_expansion F (U i) W hSub hDrop ν τ hν hνOne hτ hτHalf
      (by convert hExp using 1) hWindow hSurplus
    convert he using 1
  · have he := (cluster_trimmed_core_exterior_degree F (U i) W v.val).trans
      (Nat.add_le_add (hExterior ⟨v.val,hSub v.property⟩) hDrop)
    convert he using 1

end OverfullWork.ChenShan
