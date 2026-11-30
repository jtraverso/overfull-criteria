module

public import OverfullWork.ChenShanExpandedBiSetup
public import OverfullWork.ChenShanExpandedInsertions
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

universe u
set_option maxHeartbeats 1500000

/-- Build the spanning bi-setup from the cleaned labelled profiles
and the discarded vertex pools. The insertions, transfers and
sampling produce a single partition and its boundary exclusions. -/
theorem exists_sampled_bi_setup_from_labelled_profiles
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
    (O : Q → Copy (Fin f) I × (Fin (2*L) × T) → Finset V)
    (m u : Q → ℕ) (cap : Q → T → ℕ)
    (_ : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (_ : ∀ l i, (O l i).card = m l)
    (reach reachAfter width forbidden : Bool → ℕ) (congestion : ℕ)
    (extra : Q → T → Fin f × Bool → Finset V)
    (_ : ∀ side, S side)
    (θInsert δInsert εInsert : ℝ)
    (_ : 0 ≤ θInsert) (_ : εInsert ≤ 1) (_ : εInsert ≤ θInsert)
    (n : ℕ) (_ : 0 < n)
    (_ : ∀ i, (initialBase i).card = n)
    (_ : Pairwise (fun a b => Disjoint (initialBase a) (initialBase b)))
    (preclean : Q → Copy (Fin f) I × (Fin (2*L) × T) → Finset V)
    (parts : Q → ℕ) (_ : ∀ l, 0 < parts l)
    (trimError : ℝ)
    (_ : ∀ l p, O l p ⊆ preclean l p)
    (_ : ∀ l p, ((preclean l p \ O l p).card:ℝ) ≤ trimError*(preclean l p).card)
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
    let pool l (p : T × (Fin f × Bool)) :=
      univ.biUnion (fun i : S p.2.2 × Fin 3 => initial l (index ⟨p.2,i⟩) p.1) ∪ extra l p.1 p.2
    let opp (side : Bool) (i : S side) := initialBase (s (base ⟨side,i⟩))
    let startCap l t (a : Fin f × Bool) :=
      ⌈4*((extra l t a).card:ℝ)/((δInsert-θInsert)*(Fintype.card (S a.2):ℝ))⌉₊+1
    μ+trimError ≤ (1-εInsert)*θInsert →
    (∀ side, 2 ≤ (δInsert-θInsert)*(Fintype.card (S side):ℝ)) →
    (∀ l t a x, x ∈ extra l t a → δInsert*(Fintype.card (S a.2):ℝ)*n ≤
      profileCount (univ.biUnion (opp a.2)) (outProfile (retainedDigraph G) x)) →
    (∀ side (i : S side) l b q, b.2.1 = s (base ⟨side,i⟩) →
      UniformProfileCell (outProfile (retainedDigraph G)) (opp side i) (preclean l (b,q)) (parts l) εInsert ∧
      (opp side i).card = parts l*(preclean l (b,q)).card) →
    (∀ l t a, (extra l t a).card = 3*Fintype.card (S a.2)*(Fintype.card (Fin (2*L))*u l)) →
    (∀ l t a (i : S a.2 × Fin 3), Disjoint (initial l (index ⟨a,i⟩) t) (extra l t a)) →
    (∀ l, Pairwise (fun p q => Disjoint (pool l p) (pool l q))) →
    (∀ l, univ.biUnion (pool l) = labels l) →
    (∀ l t a x, x ∈ pool l (t,a) → vertexSide x = a.2) →
    (∀ side, BipartiteRobustMargin.ExpandsTo Rbase (univ.map (sideBase side))
      (univ.map (opposite side)) (reach side+1) (width side)) →
    (∀ side, 0 < reachAfter side) → (∀ side, forbidden side+reachAfter side ≤ reach side) →
    (∀ side i, width side+forbidden side+1 ≤
      PrunedCore.neighboursIn Rbase (univ.map (opposite side)) (sideBase side i)) →
    (∀ side i, width side+1 ≤
      PrunedCore.neighboursIn Rbase (univ.map (sideBase side)) (opposite side i)) →
    (∀ side, Fintype.card (S side) ≤ congestion*(forbidden side+1)) →
    (∀ l t a, 3*congestion*(Fintype.card (S a.2)/reachAfter a.2+3)*(Fintype.card (Fin (2*L))*u l)+1+
      startCap l t a+2*(Fintype.card (Fin (2*L))*u l) ≤ cap l t) →
    τ*Fintype.card V ≤ ((∑ l, (m l+u l) : ℕ):ℝ) →
    (∀ k, ((initialCopy k).card:ℝ)*η ≤ (ε₀-γ)*(∑ l, (m l+u l):ℕ)) →
    (∀ b c, R.Adj b c → IsUniform (retainedDigraph G) η (initialCopy b) (initialCopy c) ∧
      d ≤ density (retainedDigraph G) (initialCopy b) (initialCopy c)) →
    (∀ b c, (required s (finRotate f) start b c ∨ (walkPairs walk).Adj b c) →
      IsSuperregularPair (retainedDigraph G) κ
        (density (retainedDigraph G) (initialCopy b) (initialCopy c)) (clean b) (clean c)) →
    (∀ k q, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
      (labelledCell O (k,q)) (Fintype.card (Fin (2*L) × T)) ηProfile) →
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
  obtain ⟨N,hN⟩ := exists_sampled_bi_setup_with_palette_exclusions
    (Q := Q) (T := T) (D := D) (X := X) base s start tail walk hL hs hRoute hCycleOrder hRBip hg
    hNoLoop hReq τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀
    hτ hθ hδ hε₀ hε hεOne hεOrder hα hγ hκ hηProfile hd hdOne hdFloor
    hDegreeBudget hCleanBudget hRequiredBudget hAdjustmentBudget hCenterBudget
    hWalkBudget hWalkDensity hFinalOne hFinalOrder hδReserve hFinalError hReducedError
    εProfile hCentered hProfileOrder hProfileFinal hOrdError hReserveThreshold hReserveError
    hInitialOrder hEditError hProduct hCombined hProductBudget
  refine ⟨N,?_⟩
  intro V _ hn G Rbase _ hBaseCycle initialBase labels hLabels hLabelsSpan O m u cap
    hOldDis hOldSize reach reachAfter width forbidden congestion extra avoid θInsert δInsert εInsert
    hθInsert hεInsertOne hεInsertThreshold n hnPos hBaseCard hBaseDis preclean parts hParts trimError hTrimSub hTrimSize
    ηRoute εRoute σ μ hεRoute hεσ hεRouteOne hRouteErr hSlice hDensityMargin hHalf hBudget
    hγOne hγSmall hRound hEdit hEnough hm hRouteReg hNonempty hOld hFraction
    initialCopy hCopy vertexSide hHostBip E support active rows rep hSupport
    p₁ p₂ κBoundary share shift hShift h k sideSize hh hBaseSize hAmbient hαPos hDegree hOrder hShare hTol
    sideBase opposite index initial clean pool opp startCap
    hFloor hGap hTotal hUniform hExtraSize hExtra hPoolDis hPoolCover hSide
    hExpand hReach hForbidden hOut hIn hCongestion hCap hmSize hScale hReduced hClean hProfiles hRatio
  have hOldBoundary (l : Q) (w : Fin f) (t : T) :
      initial l (w,start,.forward) t ⊆ initialBase start := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact hOld l (w,start,.forward) (j,t) hj
  have hμ : 0 ≤ μ := by linarith only [hd,hHalf]
  have hLower (side : Bool) (i : S side) (x : V)
      (hx : θInsert*n ≤ profileCount (opp side i) (outProfile (retainedDigraph G) x))
      (l : Q) (b : Copy (Fin f) I) (q : Fin (2*L) × T) (hb : b.2.1 = s (base ⟨side,i⟩)) :
      μ*(O l (b,q)).card ≤ profileCount (O l (b,q)) (outProfile (retainedDigraph G) x) := by
    have hCard : (opp side i).card = n := hBaseCard (s (base ⟨side,i⟩))
    exact insertion_profile_after_cleaning (outProfile (retainedDigraph G)) x
      (opp side i) (preclean l (b,q)) (O l (b,q)) (parts l) θInsert εInsert trimError μ
      (hParts l) hεInsertOne hεInsertThreshold hμ (hUniform side i l b q hb).2
      (hUniform side i l b q hb).1 (by rwa [hCard])
      (hTrimSub l (b,q)) (hTrimSize l (b,q)) hFloor
  obtain ⟨B,added,hBefore,hBeforeDis,hSub,hInitial,hSum,hStarts,hBeforeSide,
    hOriginal,_,hInserted⟩ :=
    exists_labelled_insertions_on_expanded_cycle G base s (finRotate f) start labels O walk.mark m u cap
      hOldSize hOldDis extra initialBase vertexSide avoid θInsert δInsert μ d γ
      hθInsert hd.le hHalf hγ hγOne hγSmall hRound hEdit
      opp n hnPos (fun side _ _ hne => hBaseDis (fun he => hne ((Sigma.mk.inj_iff.mp
        (base.injective (s.injective he))).2.eq))) (fun side i => hBaseCard (s (base ⟨side,i⟩)))
      hGap hTotal hLower hExtraSize hExtra hPoolDis hPoolCover hSide hOldBoundary
  exact hN hn G Rbase hBaseCycle initialBase labels hLabels hLabelsSpan O B m u cap
    hOldDis hOldSize hBefore hSub hBeforeDis reach reachAfter width forbidden congestion startCap added
    ηRoute εRoute σ μ hεRoute hεσ hεRouteOne hRouteErr hSlice hDensityMargin hHalf hBudget
    hγOne hγSmall hRound hEdit hEnough hm hRouteReg hNonempty hOld hFraction
    initialCopy hCopy vertexSide hHostBip E support active rows rep hSupport
    p₁ p₂ κBoundary share shift hShift h k sideSize hh hBaseSize hAmbient hαPos hDegree hOrder hShare hTol
    hExpand hReach hForbidden hOut hIn hCongestion hSum
    (fun l t a i => (Nat.sub_le _ _).trans (hStarts l t a i)) hCap hInitial
    (fun l a t x hx b q hr j => by
      by_cases h : q.1 = walk.mark b
      · simpa only [ite_eq_left h] using hInserted l a t x hx b q hr j
      · simpa only [ite_eq_right h] using hInserted l a t x hx b q hr j)
    hBeforeSide hmSize hScale hReduced hClean hProfiles hOriginal hRatio

end OverfullWork.ChenShan.ExpandedCycleVisit
