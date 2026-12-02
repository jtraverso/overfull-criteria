module

public import OverfullWork.ChenShanExpandedReserveSampling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

universe u
set_option maxHeartbeats 1500000

/-- The reserve indexed by zero satisfies BST1–BST8 and the palette
exclusions on the same forward copies that were charged for transfers. -/
theorem exists_sampled_bi_setup_with_palette_exclusions
    {I Q D X : Type*} {T : Type} {S : Bool → Type u} [Fintype I] [Fintype Q] [Fintype T] [Nonempty T] [∀ side, Fintype (S side)] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (base : (Σ side : Bool, S side) ≃ I)
    (s : Equiv.Perm I) (start : I)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g L (chordSource g tail) (chordTarget tail)
      (fun j => (base.symm j.1.2.1).1))
    (hL : 0 < L)
    (hs : ∀ i, (base.symm (s i)).1 = !(base.symm i).1)
    (hRoute : ∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
      4*(tail j).length*(tail j).length ≤ 2*L)
    (hCycleOrder : ∀ i j, g.SameCycle i j)
    (hRBip : ∀ a b, R.Adj a b → (base.symm b.2.1).1 = !(base.symm a.2.1).1)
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
    (hProductBudget : ηProfile*(1+κ)+κ ≤ εProduct) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
    ∀ (G : SimpleGraph V)
    (Rbase : SimpleGraph I) [DecidableRel Rbase.Adj]
    (_ : ∀ i, Rbase.Adj i (s i))
    (initialBase : I → Finset V)
    (labels : Q → Finset V) (_ : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    (_ : univ.biUnion labels = univ)
    (O : Q → Copy (Fin f) I × (Fin (2*L) × T) → Finset V) (B : Q → Copy (Fin f) I × T → Finset V)
    (m u : Q → ℕ) (cap : Q → T → ℕ)
    (_ : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (_ : ∀ l i, (O l i).card = m l)
    (_ : ∀ l, univ.biUnion (B l) = labels l)
    (_ : ∀ l a t, univ.biUnion (fun j => O l (a,(j,t))) ⊆ B l (a,t))
    (_ : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (reach reachAfter width forbidden : Bool → ℕ) (congestion : ℕ)
    (startCap : Q → T → Fin f × Bool → ℕ)
    (added : Q → T → ∀ a : Fin f × Bool, S a.2 → ℕ)
    (ηRoute εRoute σ μ : ℝ)
    (_ : 0 < εRoute) (_ : εRoute ≤ σ) (_ : εRoute ≤ 1)
    (_ : 2*ηRoute ≤ εRoute) (_ : ηRoute ≤ εRoute*σ)
    (_ : ηRoute+εRoute ≤ μ) (_ : d ≤ μ/4)
    (_ : (Fintype.card Q:ℝ)*(2+3*Fintype.card (Fin f))*Fintype.card (Fin (2*L) × T)*εRoute ≤ 1/2)
    (_ : γ ≤ 1) (_ : γ ≤ μ/8)
    (_ : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (_ : ∀ l t, ((Fintype.card (Fin (2*L))+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l))
    (_ : ∀ l t, 4*cap l t ≤ Fintype.card (Fin (2*L))*m l)
    (_ : ∀ l, 0 < m l)
    (_ : ∀ a b, Rbase.Adj a b → G.IsUniform ηRoute (initialBase b) (initialBase a) ∧
      2*μ ≤ (G.edgeDensity (initialBase b) (initialBase a):ℝ))
    (_ : ∀ a, (initialBase a).Nonempty)
    (_ : ∀ l b q, O l (b,q) ⊆ initialBase b.2.1)
    (_ : ∀ l b q, ((initialBase b.2.1).card:ℝ)*σ ≤ (O l (b,q)).card)
    (initialCopy : Copy (Fin f) I → Finset V)
    (_ : ∀ l k q, O l (k,q) ⊆ initialCopy k)
    (vertexSide : V → Bool)
    (_ : ∀ x y, G.Adj x y → vertexSide y = !vertexSide x)
    (E : Bool → Finset D) (support : D → Finset V) (active : Finset X)
    (rows : X → Finset D) (rep : D → V)
    (_ : ∀ b e, e ∈ E b → (support e).card ≤ 2)
    (p₁ p₂ κBoundary share shift : ℝ) (_ : 0 ≤ shift)
    (h k sideSize : ℕ) (_ : 0 < h)
    (_ : Fintype.card I = 2*h) (_ : Fintype.card V = 2*sideSize)
    (_ : 0 < α) (_ : α*sideSize ≤ (k:ℝ))
    (_ : 32 ≤ (3*h:ℝ)*α*β*p₁*κBoundary)
    (_ : (∑ v ∈ initialBase start, boundaryWeight E support active rows rep v) ≤ share)
    (_ : share+shift*(4+active.card) ≤ min (min (p₁^2/512) (p₂^2/1024)) (p₁/12)),
    let sideBase (side : Bool) : S side ↪ I :=
      ⟨fun i => base ⟨side,i⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (base.injective h)).2.eq⟩
    let opposite side := (sideBase side).trans s.toEmbedding
    let index := transferBatchesEquiv (W := Fin f) base
    let initial l a t := univ.biUnion (fun j => O l (a,(j,t)))
    let clean a := univ.biUnion (fun q : Fin (2*L) × T => labelledCell O (a,q))
    let loss (l : Q) (i : Copy (Fin f) I × (Fin (2*L) × T)) :=
      cap l i.2.2 + if i.2.1 = walk.mark i.1 then Fintype.card (Fin (2*L))*u l+cap l i.2.2 else 0
    (∀ side, BipartiteRobustMargin.ExpandsTo Rbase (univ.map (sideBase side))
      (univ.map (opposite side)) (reach side+1) (width side)) →
    (∀ side, 0 < reachAfter side) → (∀ side, forbidden side+reachAfter side ≤ reach side) →
    (∀ side i, width side+forbidden side+1 ≤
      PrunedCore.neighboursIn Rbase (univ.map (opposite side)) (sideBase side i)) →
    (∀ side i, width side+1 ≤
      PrunedCore.neighboursIn Rbase (univ.map (sideBase side)) (opposite side i)) →
    (∀ side, Fintype.card (S side) ≤ congestion*(forbidden side+1)) →
    (∀ l t a, (∑ i, added l t a i) = 3*Fintype.card (S a.2)*(Fintype.card (Fin (2*L))*u l)) →
    (∀ l t a i, added l t a i-Fintype.card (Fin (2*L))*u l ≤ startCap l t a) →
    (∀ l t a, 3*congestion*(Fintype.card (S a.2)/reachAfter a.2+3)*(Fintype.card (Fin (2*L))*u l)+1+
      startCap l t a+2*(Fintype.card (Fin (2*L))*u l) ≤ cap l t) →
    (∀ l t a i k, (B l (index ⟨a,(i,k)⟩,t)).card =
      Fintype.card (Fin (2*L))*m l+(if k = 0 then added l t a i else 0)) →
    (∀ l a t x, x ∈ B l (a,t) \ initial l a t →
      ∀ b q, required s (finRotate f) start a b → ∀ j,
        ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) →
    (∀ l t a i x, x ∈ B l (index ⟨a,i⟩,t) → vertexSide x = a.2) →
    τ*Fintype.card V ≤ ((∑ l, (m l+u l) : ℕ):ℝ) →
    (∀ k, ((initialCopy k).card:ℝ)*η ≤ (ε₀-γ)*(∑ l, (m l+u l):ℕ)) →
    (∀ b c, R.Adj b c → IsUniform (retainedDigraph G) η (initialCopy b) (initialCopy c) ∧
      d ≤ density (retainedDigraph G) (initialCopy b) (initialCopy c)) →
    (∀ b c, (required s (finRotate f) start b c ∨ (walkPairs walk).Adj b c) →
      IsSuperregularPair (retainedDigraph G) κ
        (density (retainedDigraph G) (initialCopy b) (initialCopy c)) (clean b) (clean c)) →
    (∀ k q, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
      (labelledCell O (k,q)) (Fintype.card (Fin (2*L) × T)) ηProfile) →
    (∀ l (w : Fin f) t, B l ((w,start,.forward),t) ⊆ initialBase start) →
    (∀ l t, 4*(cap l t:ℝ)/(Fintype.card (Fin (2*L))*m l) ≤ shift) →
    ∃ P : Q → Copy (Fin f) I × T → Finset V,
      let final a := univ.biUnion (fun t => labelledCell P (a,t))
      let boundary := (univ : Finset (Fin f)).biUnion (fun w => final (w,start,.forward))
      let sideUnion (A B : Finset V) := A ∪ B
      let touching (b : Bool) := (E b).filter (fun e => (support e ∩ boundary).Nonempty)
      let touchingSpecial (x : X) := (rows x).filter (fun e => rep e ∈ boundary)
      ∃ F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (final a) (∑ l, (m l+u l)),
      ∀ order : LinearOrder V,
      ∃ (M : SimpleGraph V) (w : Sym2 V → Fin 5 × Bool), M ≤ G ∧
        let reserve := @sampledSpecialReserves V order M w
        let side (a : I) := (base.symm a).1
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G.edgeSet) ∧
        (∀ i a b, required s (finRotate f) start a b →
          IsLowerSuperregularPair (reserve i) εFinal d₀ (final a) (final b)) ∧
        (∃ A B : Finset V,
            Disjoint A B ∧ sideUnion A B = univ ∧ A.card = sideSize ∧ B.card = sideSize ∧
            (∀ a, (final a).card = (2*L)*Fintype.card T*(∑ l, (m l+u l)) ∧ (if side a.2.1 then final a ⊆ A else final a ⊆ B)) ∧
            (∀ x y, (reserve 0).Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))) ∧
          (∀ a b, R.Adj a b → side b.2.1 = !side a.2.1 ∧
            IsUniform (reserve 0) εFinal (final a) (final b) ∧ d₀ ≤ density (reserve 0) (final a) (final b)) ∧
          (∀ a b, g.SameCycle a b) ∧ (∀ a, R.Adj a (g a) ∧ IsLowerSuperregularPair (reserve 0) εFinal d₀ (final a) (final (g a))) ∧
          (∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
            4*(tail j).length*(tail j).length ≤ 2*L) ∧
          (∀ a j, UniformProfileCell (outProfile (reserve 0)) (final a) ((F a).row j) (2*L) εFinal ∧
            UniformProfileCell (inProfile (reserve 0)) (final a) ((F a).row j) (2*L) εFinal) ∧
          (∀ i, let a := walk.visits i; let b := walk.visits (finRotate walk.length i)
            IsLowerSuperregularPair (reserve 0) εFinal d₀ ((F a.1).row a.2) ((F b.1).row b.2)) ∧
          (∀ a t, UniformProfileCell (outProfile (reserve 0)) (final a) ((F a).column t) (Fintype.card T) εFinal ∧
            UniformProfileCell (inProfile (reserve 0)) (final a) ((F a).column t) (Fintype.card T) εFinal) ∧
          (∀ b, (touching b).card ≤
            min (p₁^2/512) (p₂^2/1024) * ((E b).card:ℝ)) ∧
          (∀ x ∈ active, (touchingSpecial x).card ≤ (p₁/12) * ((rows x).card:ℝ)) ∧
          (boundary.card:ℝ) ≤ β*p₁*κBoundary*k/32 := by
  obtain ⟨N,hN⟩ := exists_sampled_reserves_from_expanded_routes (Q := Q) (T := T) (S := S)
    walk s start hL hg hNoLoop hReq
    τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀
    hτ hθ hδ hε₀ hε hεOne hεOrder hα hγ hκ hηProfile hd hdOne hdFloor
    hDegreeBudget hCleanBudget hRequiredBudget hAdjustmentBudget hCenterBudget
    hWalkBudget hWalkDensity hFinalOne hFinalOrder hδReserve hFinalError hReducedError
    εProfile hCentered hProfileOrder hProfileFinal hOrdError hReserveThreshold hReserveError
    hInitialOrder hEditError hProduct hCombined hProductBudget
  refine ⟨N,?_⟩
  intro V _ hn G Rbase _ hBaseCycle initialBase labels hLabels hLabelsSpan O B m u cap
    hOldDis hOldSize hBefore hSub hBeforeDis reach reachAfter width forbidden congestion startCap added
    ηRoute εRoute σ μ hεRoute hεσ hεRouteOne hRouteErr hSlice hDensityMargin hHalf hBudget
    hγOne hγSmall hRound hEdit hEnough hm hRouteReg hNonempty hOld hFraction
    initialCopy hCopy vertexSide hHostBip E support active rows rep hSupport
    p₁ p₂ κBoundary share shift hShift h k sideSize hh hBaseSize hAmbient hαPos hDegree hOrder hShare hTol
    sideBase opposite index initial clean loss
    hExpand hReach hForbidden hOut hIn hCongestion hTotal hStarts hCap hInitial hInserted
    hBeforeSide hmSize hScale hReduced hClean hProfiles hOriginal hRatio
  let ω := boundaryWeight E support active rows rep
  obtain ⟨P,_,hWeight,hDis,hCover,_,F,hSamples⟩ :=
    hN hn G Rbase base hBaseCycle initialBase labels hLabels hLabelsSpan O B m u cap
      hOldDis hOldSize hBefore hSub hBeforeDis reach reachAfter width forbidden congestion startCap added
      ηRoute εRoute σ μ hεRoute hεσ hεRouteOne hRouteErr hSlice hDensityMargin hHalf hBudget
      hγOne hγSmall hRound hEdit hEnough hm hRouteReg hNonempty hOld hFraction
      initialCopy hCopy vertexSide hHostBip ω (boundaryWeight_nonneg E support active rows rep)
      hExpand hReach hForbidden hOut hIn hCongestion hTotal hStarts hCap hInitial hInserted
      hBeforeSide hmSize hScale hReduced hClean hProfiles
  let boundaryCopies : Finset (Copy (Fin f) I) :=
    univ.image (fun w : Fin f => (w,start,ExpandedCycleVisit.forward))
  let final a := univ.biUnion (fun t => labelledCell P (a,t))
  have hOldBoundary (l a t) (ha : a ∈ boundaryCopies) : B l (a,t) ⊆ initialBase start := by
    obtain ⟨w,_,hw⟩ := mem_image.mp ha
    rw [← hw]
    exact hOriginal l w t
  have hBoundary := hWeight boundaryCopies (initialBase start) univ (4+active.card) share shift
    hShift hOldBoundary (fun _ _ => subset_univ _)
    (boundaryWeight_total E support active rows rep univ hSupport) hShare hRatio
  have hUnion : boundaryCopies.biUnion final =
      (univ : Finset (Fin f)).biUnion (fun w => final (w,start,.forward)) := by
    rw [show boundaryCopies = univ.image (fun w : Fin f => (w,start,ExpandedCycleVisit.forward)) from rfl,
      image_biUnion]
  rw [hUnion] at hBoundary
  refine ⟨P,F,?_⟩
  intro order
  obtain ⟨M,w,hMG,hCross,hDisjoint,hHost,_,hRequired,hWalk,hRed,hRows,hCols⟩ := hSamples order
  refine ⟨M,w,hMG,hDisjoint,hHost,hRequired,?_⟩
  obtain ⟨hGeometry,hOrd,hSpec,hSmall⟩ :=
    spanning_bi_setup_with_boundary s start (fun a => (base.symm a).1) hs tail walk
    hRoute hCycleOrder hg (fun a => hReq a (g a) (Or.inl (hg a))) hRBip final _ F hDis hCover
    (@sampledSpecialReserves V order M w 0) εFinal d₀ (hCross 0) (hRed 0)
    (hRequired 0) (hWalk 0) (hRows 0) (hCols 0) (Function.Embedding.refl V) E support active rows rep α β p₁ p₂ κBoundary
    hαPos h k sideSize hh hBaseSize hAmbient hDegree hOrder (by simpa only [Finset.map_refl] using hBoundary.trans hTol)
  obtain ⟨hParts,hRedFinal,hHamilton,hCycFinal,hChord,hRowFinal,hRefined,hColFinal⟩ := hGeometry
  exact ⟨hParts,hRedFinal,hHamilton,hCycFinal,hChord,hRowFinal,hRefined,hColFinal,by simpa only [Finset.map_refl] using hOrd,
    by simpa only [Finset.map_refl] using hSpec,hSmall⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
