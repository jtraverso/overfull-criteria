module

public import OverfullWork.ChenShanOrientedPairGeometry

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

universe u

/-- The geometry of the five reserves starting from the initial
common refinement. The same product-cell edit budget used to
normalize degrees also transfers the neighborhood tests through the
cluster changes, before sampling and orienting the reserve edges. -/
theorem exists_oriented_reserve_setup_geometry_from_initial_profiles {K : Type*} {J T : Type u}
    [Fintype K] [Fintype J] [Fintype T] [Nonempty J] [Nonempty T] {l : ℕ}
    (τ θ δ ε₀ ε β α γ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε)
    (η ζ εClean εProduct : ℝ) (hζ : 0 ≤ ζ) (hε₀Pos : 0 < ε₀) (hε₀One : ε₀ ≤ 1)
    (hAdjustmentBudget : 2*(η+2*ζ/ε₀) ≤ ε₀) (hCenterBudget : η+2*ζ/ε₀ ≤ β)
    (εFinal δReserve d₀ : ℝ) (hFinalOne : εFinal ≤ 1)
    (hFinalOrder : ε ≤ εFinal) (hδReserve : 0 < δReserve)
    (hFinalError : ∀ i, 2*δReserve+specialReserveRate i*ε ≤ εFinal)
    (clusterBound : ℕ := Fintype.card K) (hCluster : Fintype.card K ≤ clusterBound := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], biSetupReserveSamplingOrder clusterBound (Fintype.card J) (Fintype.card T) τ θ ε δ εFinal δReserve ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (U : Finset V)
        (Pinitial P : K → Finset V) (B : K × J → Finset V)
        (Cinitial : K → J × T → Finset V)
        (m : ℕ) (F : ∀ a, ProductRefinement (J := J) (K := T) (P a) m)
        (owner : V → K) (required : K → K → Prop)
        (visit : Fin l → K × J) (ρ : K → K → ℝ) (d : ℝ),
      let A := fun (i : K × J) => (F i.1).row i.2
      let S : K ⊕ (K × J) → Finset V := Sum.elim P A
      let parent : K ⊕ (K × J) → K := Sum.elim id Prod.fst
      let C := fun a q => (F a).cells q
      let edits := fun a q => max (Cinitial a q \ (C a q \ U)).card
        ((C a q \ U) \ Cinitial a q).card
      let resize := fun a q => |((Cinitial a q).card:ℝ)-(C a q).card|
      let Pclean := fun a => univ.biUnion (Cinitial a)
      (∀ a b, required a b ↔ required b a) → (∀ a, ¬required a a) →
      (∀ a x, x ∈ P a → owner x = a) →
      τ*Fintype.card V ≤ (m:ℝ) →
      (∀ a b, ρ a b = ρ b a) → (∀ a b, 0 < ρ a b) →
      0 ≤ d → d ≤ 1 → d₀ ≤ d/10 → (∀ a b, d ≤ ρ a b) →
      (∀ w, (visit w).1 ≠ (visit (finRotate l w)).1) →
      (∀ w, (A (visit w) ∩ U).Nonempty →
        required (visit ((finRotate l).symm w)).1 (visit w).1 ∧
        required (visit w).1 (visit (finRotate l w)).1) →
      (∀ i, (((S i) \ Pinitial (parent i)).card:ℝ) ≤ ζ*(S i).card) →
      (∀ i, ((Pinitial (parent i)).card:ℝ)*η+ζ*(S i).card ≤ ε₀*(S i).card) →
      (∀ a b, required a b →
        IsUniform (retainedDigraph G) η (Pinitial a) (Pinitial b) ∧
        density (retainedDigraph G) (Pinitial a) (Pinitial b) = ρ a b) →
      (∀ w, let a := (visit w).1; let b := (visit (finRotate l w)).1
        IsUniform (retainedDigraph G) η (Pinitial a) (Pinitial b) ∧
        density (retainedDigraph G) (Pinitial a) (Pinitial b) = ρ a b) →
      (∀ a b, ρ a b ≤ 1) →
      (∀ a q, (edits a q:ℝ)+resize a q ≤ γ*(C a q).card) →
      (∀ a q, εProduct*(Cinitial a q).card+edits a q+resize a q ≤ α*(C a q).card) →
      (∀ x ∈ U, ∀ b q, required (owner x) b →
        ⌈d*(C b q).card+((Cinitial b q \ (C b q \ U)).card:ℝ)⌉₊ ≤
          ((Cinitial b q).filter (G.Adj x)).card) →
      (∀ x ∉ U, ∀ b q, required (owner x) b →
        |(((Cinitial b q).filter (G.Adj x)).card:ℝ) -
          ρ (owner x) b*(Cinitial b q).card| ≤ εProduct*(Cinitial b q).card) →
      (∀ i, εClean*(B i).card +
        (max (B i \ A i).card (A i \ B i).card:ℕ) + |((B i).card:ℝ)-(A i).card| ≤
          ε₀*(A i).card) →
      (∀ w, let i := visit w; let j := visit (finRotate l w)
        ¬required i.1 j.1 →
        (∀ x ∈ A i, x ∉ U →
          |(((B j).filter (G.Adj x)).card:ℝ)-ρ i.1 j.1*(B j).card| ≤ εClean*(B j).card) ∧
        (∀ y ∈ A j, y ∉ U →
          |(((B i).filter (G.Adj y)).card:ℝ)-ρ i.1 j.1*(B i).card| ≤ εClean*(B i).card)) →
      ∀ order : LinearOrder V,
      ∃ (M : SimpleGraph V) (w : Sym2 V → Fin 5 × Bool), M ≤ G ∧
        let reserve := @sampledSpecialReserves V order M w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i a b, required a b → IsLowerSuperregularPair (reserve i) εFinal d₀ (P a) (P b)) ∧
        (∀ i w, IsLowerSuperregularPair (reserve i) εFinal d₀
          (A (visit w)) (A (visit (finRotate l w)))) ∧
        (∀ reduced : K → K → Prop, 0 < d →
          (∀ a b, reduced a b → a ≠ b ∧
            IsUniform (retainedDigraph G) η (Pinitial a) (Pinitial b) ∧
            density (retainedDigraph G) (Pinitial a) (Pinitial b) = ρ a b) →
          (∀ i, d₀+δReserve ≤ specialReserveRate i*(d-ε)) →
          ∀ i a b, reduced a b → IsUniform (reserve i) εFinal (P a) (P b) ∧
            d₀ ≤ density (reserve i) (P a) (P b)) ∧
        (∀ εProfile : ℝ, 0 < d → 2*ε ≤ εProfile^2 →
          ε₀+δ ≤ εProfile → εProfile ≤ εFinal →
          (2+ε₀)*δ ≤ (εProfile-ε₀)*εProfile →
          (∀ i, specialReserveRate i*εProfile+δReserve ≤ εFinal) →
          (2+εProfile)*δReserve ≤ (εFinal-εProfile)*εFinal →
          (∀ x y, owner x = owner y → ¬G.Adj x y) →
          ∀ εInitial : ℝ, 0 ≤ εInitial → εInitial ≤ ε₀ →
          (2+εInitial)*(2*γ) ≤ (ε₀-εInitial)*ε₀ →
          (∀ a, Pairwise (fun q r => Disjoint (Cinitial a q) (Cinitial a r))) →
          (∀ a, εInitial*((Pclean a).card:ℝ)+(2*γ)*(P a).card ≤
            ε₀*(P a).card) →
          (∀ a q, UniformProfileCell (outProfile (retainedDigraph G))
            (Pclean a) (Cinitial a q) (Fintype.card (J × T)) εInitial) →
          (∀ i a j, UniformProfileCell (outProfile (reserve i))
              (P a) ((F a).row j) (Fintype.card J) εFinal ∧
            UniformProfileCell (inProfile (reserve i))
              (P a) ((F a).row j) (Fintype.card J) εFinal) ∧
          (∀ i a k, UniformProfileCell (outProfile (reserve i))
              (P a) ((F a).column k) (Fintype.card T) εFinal ∧
            UniformProfileCell (inProfile (reserve i))
              (P a) ((F a).column k) (Fintype.card T) εFinal)) := by
  intro V _ hn G U Pinitial P B Cinitial m F owner required visit ρ d A S parent C edits resize Pclean
    hSym hIrrefl hOwner hm hSymρ hρ hd hdOne hdFloor hdρ hDistinct hAdded hLoss hScale
    hInitialCoarse hInitialWalk hρOne hAddedBudget hOriginalBudget hOldCapacity
    hOldOriginal hCleanBudgetOld hCleanOld order
  have hN := exists_oriented_reserve_setup_geometry (K := K) (J := J) (T := T) (l := l)
    τ θ δ ε₀ ε β α γ hτ hθ hδ hε hεOne hεOrder hα hγ hDegreeBudget hCleanBudget
    hRequiredBudget η ζ εClean εProduct hζ hε₀Pos hε₀One hAdjustmentBudget hCenterBudget
    εFinal δReserve d₀ hFinalOne hFinalOrder hδReserve hFinalError
    clusterBound hCluster (V := V)
  obtain ⟨M,w,hSub,hDis,hHost,hOrientation,hCoarse,hWalk,hReduced,hProfiles⟩ :=
    hN hn G U Pinitial P B Cinitial m F owner required visit ρ d hSym hIrrefl hOwner hm
      hSymρ hρ hd hdOne hdFloor hdρ hDistinct hAdded hLoss hScale hInitialCoarse
      hInitialWalk hρOne hAddedBudget hOriginalBudget
      (fun x hx b q hr => Nat.ceil_le.mp (hOldCapacity x hx b q hr)) hOldOriginal
      hCleanBudgetOld hCleanOld order
  refine ⟨M,w,hSub,hDis,hHost,hOrientation,hCoarse,hWalk,hReduced,?_⟩
  intro εProfile hdPos hCentred hProfileOrder hProfileFinal hOrdError
    hReserveThreshold hReserveError hWithin εInitial hInitial₀ hInitialOrder hEditError
    hCellsDis hInitialThreshold hInitial
  have hAdjusted (a : K) :
      (∀ j, UniformProfileCell (outProfile (retainedDigraph G))
        (P a) ((F a).row j) (Fintype.card J) ε₀) ∧
      (∀ t, UniformProfileCell (outProfile (retainedDigraph G))
        (P a) ((F a).column t) (Fintype.card T) ε₀) := by
    obtain ⟨hRows,hCols⟩ := uniform_projections_of_product_cells (Cinitial a)
      (outProfile (retainedDigraph G)) (hCellsDis a) (hInitial a)
    exact (F a).uniform_marginals_after_product_cell_changes
      (Cinitial a) U (outProfile (retainedDigraph G)) (hCellsDis a) hInitial₀ hInitialOrder
      (hInitialThreshold a) hEditError (hAddedBudget a) hRows hCols
  exact hProfiles εProfile hdPos hCentred hProfileOrder hProfileFinal hOrdError
    hReserveThreshold hReserveError hWithin (fun a => (hAdjusted a).1) (fun a => (hAdjusted a).2)

end OverfullWork.ChenShan
