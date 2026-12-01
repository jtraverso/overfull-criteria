module

public import OverfullWork.ChenShanExpandedBatchPartition
public import OverfullWork.ChenShanSpanningReserveSampling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

universe u
set_option maxHeartbeats 1500000

/-- Sample the five reserves on the same spanning refinement whose
boundary is controlled by the expanded-cycle moves. -/
theorem exists_sampled_reserves_from_expanded_routes
    {I J Q : Type*} {T : Type} {S : Bool → Type u} [Fintype I] [Fintype Q] [Fintype T] [Nonempty T] [∀ side, Fintype (S side)] {f L : ℕ}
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
    (hProductBudget : ηProfile*(1+κ)+κ ≤ εProduct) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
    ∀ (G : SimpleGraph V)
    (Rbase : SimpleGraph I) [DecidableRel Rbase.Adj]
    (base : (Σ side : Bool, S side) ≃ I) (_ : ∀ i, Rbase.Adj i (s i))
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
    (ω : V → ℝ) (_ : ∀ x, 0 ≤ ω x),
    let sideBase (side : Bool) : S side ↪ I :=
      ⟨fun i => base ⟨side,i⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (base.injective h)).2.eq⟩
    let opposite side := (sideBase side).trans s.toEmbedding
    let index := transferBatchesEquiv (W := Fin f) base
    let initial l a t := univ.biUnion (fun j => O l (a,(j,t)))
    let sources (l : Q) (t : T) (a : Fin f × Bool) :=
      univ.biUnion (fun i : S a.2 => initial l (index ⟨a,(i,0)⟩) t)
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
    ∃ P : Q → Copy (Fin f) I × T → Finset V,
      (∀ l t a i, P l (index ⟨a,i⟩,t) ⊆
        univ.biUnion (fun j => B l (index ⟨a,j⟩,t))) ∧
      (∀ (boundary : Finset (Copy (Fin f) I)) (original core : Finset V) (mass share shift : ℝ),
        0 ≤ shift →
        (∀ l a t, a ∈ boundary → B l (a,t) ⊆ original) →
        (∀ l t, univ.biUnion (sources l t) ⊆ core) →
        (∑ x ∈ core, ω x) ≤ mass → (∑ x ∈ original, ω x) ≤ share →
        (∀ l t, 4*(cap l t:ℝ)/(Fintype.card (Fin (2*L))*m l) ≤ shift) →
        (∑ x ∈ boundary.biUnion (fun a => univ.biUnion (fun t => labelledCell P (a,t))), ω x) ≤
          share+shift*mass) ∧
      let final a := univ.biUnion (fun t => labelledCell P (a,t))
      Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = univ ∧
      (∀ a x, x ∈ final a → vertexSide x = (base.symm a.2.1).1) ∧
      ∃ F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (final a) (∑ l, (m l+u l)),
      ∀ order : LinearOrder V,
      ∃ (M : SimpleGraph V) (w : Sym2 V → Fin 5 × Bool), M ≤ G ∧
        let reserve := @sampledSpecialReserves V order M w
        (∀ i a b x y, x ∈ final a → y ∈ final b → (reserve i).Adj x y →
          (base.symm b.2.1).1 = !(base.symm a.2.1).1) ∧
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i b c, required s (finRotate f) start b c → IsLowerSuperregularPair (reserve i) εFinal d₀ (final b) (final c)) ∧
        (∀ i k, IsLowerSuperregularPair (reserve i) εFinal d₀
          ((F (walk.visits k).1).row (walk.visits k).2)
          ((F (walk.visits (finRotate walk.length k)).1).row (walk.visits (finRotate walk.length k)).2)) ∧
        (∀ i b c, R.Adj b c → IsUniform (reserve i) εFinal (final b) (final c) ∧
          d₀ ≤ density (reserve i) (final b) (final c)) ∧
        (∀ i k j, UniformProfileCell (outProfile (reserve i)) (final k)
            ((F k).row j) (2*L) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (final k) ((F k).row j) (2*L) εFinal) ∧
        (∀ i k t, UniformProfileCell (outProfile (reserve i)) (final k)
            ((F k).column t) (Fintype.card T) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (final k) ((F k).column t) (Fintype.card T) εFinal) := by
  refine ⟨biSetupReserveSamplingOrder (Fintype.card (Copy (Fin f) I)) (2*L) (Fintype.card T)
    τ θ ε δ εFinal δReserve,?_⟩
  intro V _ hn G Rbase _ base hCycle initialBase labels hLabels hLabelsSpan O B m u cap
    hOldDis hOldSize hBefore hSub hBeforeDis reach reachAfter width forbidden congestion startCap added
    ηRoute εRoute σ μ hεRoute hεσ hεRouteOne hRouteErr hSlice hDensityMargin hHalf hBudget
    hγOne hγSmall hRound hEdit hEnough hm hRouteReg hNonempty hOld hFraction
    initialCopy hCopy vertexSide hHostBip ω hω sideBase opposite index initial sources clean loss
    hExpand hReach hForbidden hOut hIn hCongestion hTotal hStarts hCap hInitial hInserted
    hBeforeSide hmSize hScale hReduced hClean hProfiles
  have hN := exists_spanning_walk_reserves_of_labelled_transfers (Q := Q) (T := T)
    walk s start hL hg hNoLoop hReq
    τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀
    hτ hθ hδ hε₀ hε hεOne hεOrder hα hγ hκ hηProfile hd hdOne hdFloor
    hDegreeBudget hCleanBudget hRequiredBudget hAdjustmentBudget hCenterBudget
    hWalkBudget hWalkDensity hFinalOne hFinalOrder hδReserve hFinalError hReducedError
    εProfile hCentered hProfileOrder hProfileFinal hOrdError hReserveThreshold hReserveError
    hInitialOrder hEditError hProduct hCombined hProductBudget
    (Fintype.card (Copy (Fin f) I)) le_rfl (V := V)
  have hVisits : 0 < Fintype.card (Fin (2*L)) := by rw [Fintype.card_fin]; omega
  obtain ⟨P,hLocal,hWeight,hQuota,hDis,hCover,C,hC,hLoss,F,hCells,hMark⟩ :=
    exists_spanning_refinement_from_expanded_routes G Rbase base s (finRotate f) start hCycle
      initialBase labels hLabels hLabelsSpan O B walk.mark m u cap hOldDis hOldSize hBefore hSub hBeforeDis
      reach reachAfter width forbidden congestion startCap added ηRoute εRoute σ γ μ d
      hεRoute hεσ hεRouteOne hRouteErr hSlice hDensityMargin hd.le hHalf hBudget
      hγ hγOne hγSmall hRound hEdit hEnough hVisits hm hRouteReg hNonempty hOld hFraction ω hω
      hExpand hReach hForbidden hOut hIn hCongestion hTotal hStarts hCap hInitial
      (fun l a t x hx b p hr j => by
        by_cases h : p.1 = walk.mark b
        · simpa only [loss,ite_eq_left h] using hInserted l a t x hx b p hr j
        · simpa only [loss,ite_eq_right h] using hInserted l a t x hx b p hr j)
  let final k := univ.biUnion (fun t => labelledCell P (k,t))
  have hSide (k x) (hx : x ∈ final k) : vertexSide x = (base.symm k.2.1).1 := by
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hLocal l t a i hl)
    have he : (base.symm (index ⟨a,i⟩).2.1).1 = a.2 :=
      congrArg Sigma.fst (base.symm_apply_apply ⟨a.2,i.1⟩)
    rw [he]
    exact hBeforeSide l t a j x hj
  have hWithin (k x y) (hx : x ∈ final k) (hy : y ∈ final k) (hxy : G.Adj x y) : False := by
    have hb := hHostBip x y hxy
    rw [hSide k x hx,hSide k y hy] at hb
    cases (base.symm k.2.1).1 <;> simp at hb
  have hOLabel (l) (p : Copy (Fin f) I × (Fin (2*L) × T)) : O l p ⊆ labels l := by
    have hh := (subset_biUnion_of_mem (fun j => O l (p.1,(j,p.2.2))) (mem_univ p.2.1)).trans
      (hSub l p.1 p.2.2)
    rw [← hBefore l]
    exact hh.trans (subset_biUnion_of_mem _ (mem_univ _))
  have hCleanSub (k) : clean k ⊆ initialCopy k := by
    intro x hx
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
    exact hCopy l k q hl
  refine ⟨P,hLocal,hWeight,hDis,hCover,hSide,F,?_⟩
  have hSample := hN hn G initialCopy final labels O C m u cap F hLabels hOLabel hC hOldDis hOldSize hCells
    (fun l k j t => by
      by_cases h : j = walk.mark k
      · simpa only [ite_eq_left h] using hLoss l k (j,t)
      · simpa only [ite_eq_right h] using hLoss l k (j,t)) hEdit hCleanSub hDis hCover hMark hWithin hmSize hScale
    hReduced hClean (fun x hx b c j t hb hr l => by
      by_cases h : j = walk.mark c
      · simpa only [ite_eq_left h] using hQuota x hx b c (j,t) hb hr l
      · simpa only [ite_eq_right h] using hQuota x hx b c (j,t) hb hr l) hProfiles
  intro order
  obtain ⟨M,w,hMG,hSeparate,hHost,hOrientation,hRequired,hWalk,hRed,hRows,hCols⟩ := hSample order
  refine ⟨M,w,hMG,?_,hSeparate,hHost,hOrientation,hRequired,hWalk,hRed,hRows,hCols⟩
  intro i a b x y hx hy hxy
  have hEdge := ((@sampledSpecialReserves_adj V order M w i x y).mp hxy).1
  simpa only [hSide a x hx,hSide b y hy] using hHostBip x y (hMG hEdge)

end OverfullWork.ChenShan.ExpandedCycleVisit
