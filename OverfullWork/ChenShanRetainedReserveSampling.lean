module

public import OverfullWork.ChenShanSpanningReserveSampling
public import OverfullWork.ChenShanRetainedRefinement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

set_option maxHeartbeats 1600000 in
/-- Run the five-reserve sampler on a partition with prescribed retained
support. The graph and cells are restricted along the same embedding. -/
theorem exists_spanning_walk_reserves_on_support
    {I J Q : Type*} {T : Type} [Fintype I] [Fintype Q] [Fintype T] [Nonempty T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (walk : RefinedBiUniversalWalk R g L src dst part)
    (s : Equiv.Perm I) (start : I) (hL : 0 < L)
    (hg : ∀ a, g a = next s (finRotate f) start a)
    (hNoLoop : ∀ a, ¬R.Adj a a)
    (hReq : ∀ a b, required s (finRotate f) start a b → R.Adj a b)
    (τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hηProfile : 0 ≤ ηProfile)
    (hd : 0 < d) (hdOne : d ≤ 1) (hdFloor : d₀ ≤ d/10)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε)
    (hAdjustmentBudget : 2*(η+2*γ/ε₀) ≤ ε₀) (hCenterBudget : η+2*γ/ε₀ ≤ β)
    (hWalkBudget : κ+ηProfile+γ ≤ ε₀) (hWalkDensity : ηProfile+κ ≤ d)
    (hFinalOne : εFinal ≤ 1) (hFinalOrder : ε ≤ εFinal) (hδReserve : 0 < δReserve)
    (hFinalError : ∀ i, 2*δReserve+specialReserveRate i*ε ≤ εFinal)
    (hReducedError : ∀ i, d₀+δReserve ≤ specialReserveRate i*(d-ε))
    (εProfile : ℝ) (hCentered : 2*ε ≤ εProfile^2)
    (hProfileOrder : ε₀+δ ≤ εProfile) (hProfileFinal : εProfile ≤ εFinal)
    (hOrdError : (2+ε₀)*δ ≤ (εProfile-ε₀)*εProfile)
    (hReserveThreshold : ∀ i, specialReserveRate i*εProfile+δReserve ≤ εFinal)
    (hReserveError : (2+εProfile)*δReserve ≤ (εFinal-εProfile)*εFinal)
    (hInitialOrder : ηProfile+2*γ ≤ ε₀)
    (hEditError : (2+ηProfile)*(2*γ) ≤ (ε₀-ηProfile)*ε₀)
    (hProduct : 0 ≤ εProduct) (hCombined : εProduct+γ ≤ α)
    (hProductBudget : ηProfile*(1+κ)+κ ≤ εProduct)
    (clusterBound : ℕ := Fintype.card (Copy (Fin f) I))
    (hCluster : Fintype.card (Copy (Fin f) I) ≤ clusterBound := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V] (support : Finset V),
      biSetupReserveSamplingOrder clusterBound (2*L) (Fintype.card T)
        τ θ ε δ εFinal δReserve ≤ Fintype.card support →
      ∀ (G : SimpleGraph V) (initial P : Copy (Fin f) I → Finset V)
        (labels : Q → Finset V)
        (O C : Q → Copy (Fin f) I × (Fin (2*L) × T) → Finset V)
        (m u : Q → ℕ) (cap : Q → T → ℕ)
        (F : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (P k) (∑ l, (m l+u l))),
      (hInitialSupport : ∀ k, initial k ⊆ support) →
      (hLabelSupport : ∀ l, labels l ⊆ support) →
      (hFinalSupport : ∀ k, P k ⊆ support) →
      let requiredPair := required s (finRotate f) start
      let old k q := labelledCell O (k,q)
      let clean k := univ.biUnion (old k)
      let U := coarseAdded clean P
      let ρ b c := density (retainedDigraph G) (initial b) (initial c)
      Pairwise (fun l l' => Disjoint (labels l) (labels l')) →
      (∀ l i, O l i ⊆ labels l) → (∀ l i, C l i ⊆ labels l) →
      (∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j))) →
      (∀ l i, (O l i).card = m l) →
      (∀ k q, (F k).cells q = labelledCell C (k,q)) →
      (∀ l k j t, (O l (k,(j,t)) \ C l (k,(j,t))).card ≤
        cap l t + if j = walk.mark k then Fintype.card (Fin (2*L))*u l+cap l t else 0) →
      (∀ l t, ((Fintype.card (Fin (2*L))+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l)) →
      (∀ k, clean k ⊆ initial k) →
      Pairwise (fun b c => Disjoint (P b) (P c)) → univ.biUnion P = support →
      (∀ k j, j ≠ walk.mark k → (F k).row j ⊆ clean k) →
      (∀ k x y, x ∈ P k → y ∈ P k → ¬G.Adj x y) →
      τ*Fintype.card support ≤ ((∑ l, (m l+u l) : ℕ):ℝ) →
      (∀ k, ((initial k).card:ℝ)*η ≤ (ε₀-γ)*(∑ l, (m l+u l):ℕ)) →
      (∀ b c, R.Adj b c → IsUniform (retainedDigraph G) η (initial b) (initial c) ∧ d ≤ ρ b c) →
      (∀ b c, (requiredPair b c ∨ (walkPairs walk).Adj b c) →
        IsSuperregularPair (retainedDigraph G) κ (ρ b c) (clean b) (clean c)) →
      (∀ x ∈ U, ∀ b c j t, x ∈ P b → requiredPair b c → ∀ l,
        ⌈d*(m l+u l)+(cap l t +
          (if j = walk.mark c then Fintype.card (Fin (2*L))*u l+cap l t else 0) : ℕ)⌉₊ ≤
            ((O l (c,(j,t))).filter (G.Adj x)).card) →
      (∀ k q, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
        (old k q) (Fintype.card (Fin (2*L) × T)) ηProfile) →
      let _ : DecidableEq support := Classical.decEq _
      let G' : SimpleGraph support := G.comap Subtype.val
      let P' k := (P k).subtype (· ∈ support)
      let F' k := (F k).onSupport support (hFinalSupport k)
      let A' (i : Copy (Fin f) I × Fin (2*L)) := (F' i.1).row i.2
      ∀ order : LinearOrder support,
      ∃ (M : SimpleGraph support) (w : Sym2 support → Fin 5 × Bool), M ≤ G' ∧
        let reserve := @sampledSpecialReserves support order M w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G'.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i b c, requiredPair b c → IsLowerSuperregularPair (reserve i) εFinal d₀ (P' b) (P' c)) ∧
        (∀ i k, IsLowerSuperregularPair (reserve i) εFinal d₀
          (A' (walk.visits k)) (A' (walk.visits (finRotate walk.length k)))) ∧
        (∀ i b c, R.Adj b c → IsUniform (reserve i) εFinal (P' b) (P' c) ∧
          d₀ ≤ density (reserve i) (P' b) (P' c)) ∧
        (∀ i k j, UniformProfileCell (outProfile (reserve i)) (P' k)
            ((F' k).row j) (2*L) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P' k) ((F' k).row j) (2*L) εFinal) ∧
        (∀ i k t, UniformProfileCell (outProfile (reserve i)) (P' k)
            ((F' k).column t) (Fintype.card T) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P' k) ((F' k).column t) (Fintype.card T) εFinal) := by
  intro V _ support hn G initial P labels O C m u cap F hInitSupp hLabSupp hFinalSupp
    requiredPair old clean U ρ hLabels hO hC hOldDis hOldSize hCells hLoss hEdit
    hSub hDis hSpan hMarked hWithin hFrac hScale hReg hClean hTests hProfiles _ G' P' F' A' order
  let restrict (S : Finset V) := S.subtype (· ∈ support)
  let O' (l : Q) (i : Copy (Fin f) I × (Fin (2*L) × T)) := restrict (O l i)
  let C' (l : Q) (i : Copy (Fin f) I × (Fin (2*L) × T)) := restrict (C l i)
  let initial' k := restrict (initial k)
  let old' k q := labelledCell O' (k,q)
  let clean' k := univ.biUnion (old' k)
  have hRestrictCard {S : Finset V} (hS : S ⊆ support) : (restrict S).card = S.card :=
    (InducedDigraphSampling.host_card support _).symm.trans (congrArg Finset.card (subtype_map_of_mem hS))
  have hRestrictDis {S T : Finset V} (h : Disjoint S T) : Disjoint (restrict S) (restrict T) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp h (mem_subtype.mp ha) (mem_subtype.mp hb)
  have hOld k q : old' k q = restrict (old k q) := by
    ext x
    simp only [old',old,labelledCell,restrict,O',mem_subtype,mem_biUnion,mem_univ,true_and]
  have hCleanEq k : clean' k = restrict (clean k) := by
    ext x
    simp only [clean',clean,hOld,restrict,mem_subtype,mem_biUnion,mem_univ,true_and]
  have hSpan' : univ.biUnion P' = univ := by
    ext x
    have hx : x.val ∈ univ.biUnion P := hSpan.symm ▸ x.property
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
    exact ⟨fun _ => mem_univ _,fun _ => mem_biUnion.mpr ⟨k,mem_univ _,mem_subtype.mpr hk⟩⟩
  have hCleanSupp k : clean k ⊆ support := (hSub k).trans (hInitSupp k)
  have hOldSupp k q : old k q ⊆ support :=
    (subset_biUnion_of_mem (old k) (mem_univ q)).trans (hCleanSupp k)
  have hDen b c : density (retainedDigraph G') (initial' b) (initial' c) = ρ b c := by
    change density (InducedDigraphSampling.induced (retainedDigraph G) support) (initial' b) (initial' c) = _
    rw [InducedDigraphSampling.induced_density]
    change density (retainedDigraph G) (InducedDigraphSampling.host support (restrict _)) (InducedDigraphSampling.host support (restrict _)) = _
    rw [show InducedDigraphSampling.host support (restrict (initial b)) = initial b from subtype_map_of_mem (hInitSupp b),
        show InducedDigraphSampling.host support (restrict (initial c)) = initial c from subtype_map_of_mem (hInitSupp c)]
  refine exists_spanning_walk_reserves_of_labelled_transfers (Q := Q) (T := T)
    walk s start hL hg hNoLoop hReq
    τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀
    hτ hθ hδ hε₀ hε hεOne hεOrder hα hγ hκ hηProfile hd hdOne hdFloor
    hDegreeBudget hCleanBudget hRequiredBudget hAdjustmentBudget hCenterBudget
    hWalkBudget hWalkDensity hFinalOne hFinalOrder hδReserve hFinalError hReducedError
    εProfile hCentered hProfileOrder hProfileFinal hOrdError hReserveThreshold hReserveError
    hInitialOrder hEditError hProduct hCombined hProductBudget clusterBound hCluster
    hn G' initial' P' (fun l => restrict (labels l)) O' C' m u cap F'
    (fun _ _ h => hRestrictDis (hLabels h))
    (fun l i => subtype_mono (hO l i)) (fun l i => subtype_mono (hC l i))
    (fun l _ _ h => hRestrictDis (hOldDis l h))
    (fun l i => (hRestrictCard ((hO l i).trans (hLabSupp l))).trans (hOldSize l i))
    ?_ ?_ hEdit ?_ (fun _ _ h => hRestrictDis (hDis h)) hSpan' ?_
    (fun k x y hx hy => hWithin k x.val y.val (mem_subtype.mp hx) (mem_subtype.mp hy))
    hFrac ?_ ?_ ?_ ?_ ?_ order
  · intro k q
    change restrict ((F k).cells q) = labelledCell C' (k,q)
    rw [hCells]
    ext x
    simp only [labelledCell,restrict,C',mem_subtype,mem_biUnion,mem_univ,true_and]
  · intro l k j t
    have hDiff : O' l (k,(j,t)) \ C' l (k,(j,t)) =
        restrict (O l (k,(j,t)) \ C l (k,(j,t))) := by
      ext x
      simp only [O',C',restrict,mem_sdiff,mem_subtype]
    have hSupp : O l (k,(j,t)) \ C l (k,(j,t)) ⊆ support :=
      sdiff_subset.trans ((hO l (k,(j,t))).trans (hLabSupp l))
    have hCard : (O' l (k,(j,t)) \ C' l (k,(j,t))).card =
        (O l (k,(j,t)) \ C l (k,(j,t))).card :=
      (congrArg Finset.card hDiff).trans (hRestrictCard hSupp)
    exact hCard.le.trans (hLoss l k j t)
  · intro k
    change clean' k ⊆ initial' k
    rw [hCleanEq]
    exact subtype_mono (hSub k)
  · intro k j hj x hx
    change x ∈ (F' k).row j at hx
    change x ∈ clean' k
    rw [hCleanEq]
    apply mem_subtype.mpr
    apply hMarked k j hj
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_subtype.mp ht⟩
  · intro k
    change ((restrict (initial k)).card:ℝ)*η ≤ _
    rw [hRestrictCard (hInitSupp k)]
    exact hScale k
  · intro b c hb
    change IsUniform (InducedDigraphSampling.induced (retainedDigraph G) support) η
      (initial' b) (initial' c) ∧ d ≤ density (retainedDigraph G') (initial' b) (initial' c)
    refine ⟨InducedDigraphSampling.uniform_induced (retainedDigraph G) support
      (initial' b) (initial' c) η ?_,(hReg b c hb).2.trans_eq (hDen b c).symm⟩
    have hHost (k : Copy (Fin f) I) : InducedDigraphSampling.host support (initial' k) = initial k :=
      subtype_map_of_mem (hInitSupp k)
    rw [hHost b,hHost c]
    exact (hReg b c hb).1
  · intro b c hb
    change IsSuperregularPair (InducedDigraphSampling.induced (retainedDigraph G) support) κ
      (density (retainedDigraph G') (initial' b) (initial' c)) (clean' b) (clean' c)
    rw [hDen,hCleanEq,hCleanEq]
    exact superregular_on_support _ _ _ _ (hCleanSupp b) (hCleanSupp c) (hClean b c hb)
  · intro x hx b c j t hb hc l
    have hxR : x ∈ coarseAdded (fun k => restrict (clean k)) (fun k => restrict (P k)) := by
      simpa only [← hCleanEq] using hx
    rw [coarseAdded_on_support] at hxR
    have hx' : x.val ∈ U := mem_subtype.mp hxR
    change _ ≤ ((restrict (O l (c,(j,t)))).filter (fun y => G.Adj x.val y.val)).card
    rw [filter_card_on_support support _ ((hO l _).trans (hLabSupp l))]
    exact hTests x.val hx' b c j t (mem_subtype.mp hb) hc l
  · intro k q
    change UniformProfileCell (outProfile (InducedDigraphSampling.induced (retainedDigraph G) support))
      (clean' k) (old' k q) _ _
    rw [hCleanEq,hOld]
    exact uniform_outProfile_on_support _ _ _ _ (hCleanSupp k) (hOldSupp k q) (hProfiles k q)

end OverfullWork.ChenShan.ExpandedCycleVisit
