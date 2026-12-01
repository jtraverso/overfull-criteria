module

public import OverfullWork.ChenShanAssembledRecutReserves
public import OverfullWork.ChenShanRecutReserveTolerances
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedClusterQuotient
  DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

universe u v

set_option maxHeartbeats 1200000 in
/-- Use the joint tolerance schedule in the sampler on the actual recut. -/
theorem FixedDensityRecut.sample_assembled_recut_with_tolerances
    {V I J Q : Type*} {T : Type} [Fintype V] [Fintype I] [Fintype Q] [Fintype T] [Nonempty T]
    (G : SimpleGraph V) [decG : DecidableRel G.Adj]
    {a : V → Bool} {ν τCore αCore baseDensity baseError θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τCore αCore baseDensity baseError θMax
      kMin K f (Fintype.card (Q × Fin f × T)) L cellMin bOther m₀)
    {R₁ : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (walk : RefinedBiUniversalWalk R₁ g (L+1) src dst part) (start : I)
    (A C : Copy (Fin f) I → Q × (Fin (2*(L+1)) × T) → Finset V)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (lost : ℕ) (ω : V → ℝ) (mass share : ℝ)
    (θMove μ σ ηMove εTest cleanTol profileError weightError : ℝ)
    (p : RecutReserveTolerances) (γ εFinal d d₀ : ℝ)
    (hp : p.Valid f (2*(L+1)*Fintype.card T) d d₀ εFinal)
    (hγ : 0 ≤ γ) (hγMax : γ ≤ p.γMax)
    (hCore : αCore ≤ 1)
    (hSides : ∀ b, Fintype.card (BiUniversalWalkPadding.Side a b) = m₀)
    (hCross : ∀ x y, G.Adj x y → a y = !a x)
    (hMargins : SampledRecutTransferMargins R θMove μ σ ηMove εTest γ
      cleanTol profileError weightError)
    (hLoss : (lost:ℝ) ≤ cleanTol*R.cell) (hHalf : cleanTol ≤ 1/2) (hLost : lost ≤ R.cell)
    (hOldSize : ∀ b z, (C b z).card = R.cell-lost)
    (hOldDis : Pairwise (fun x y : Copy (Fin f) I × (Q × (Fin (2*(L+1)) × T)) =>
      Disjoint (C x.1 x.2) (C y.1 y.2)))
    (hLabels : ∀ b, univ.biUnion (labels b) = R.shore b)
    (hCopy : ∀ b c, R₁.Adj b c → (quotient R.pure R.retained).Adj b.2.1 c.2.1)
    (hRegScale : baseError ≤ p.η) (hDensity : d ≤ baseDensity+baseError) :
    let s := R.order.permCongr (finRotate (Fintype.card I))
    let τ := recutReserveFraction K f L (Fintype.card T)
    let support := R.shore false ∪ R.shore true
    let initial b := univ.biUnion (A b)
    let clean b := univ.biUnion (C b)
    (∀ b, g b = next s (finRotate f) start b) →
    (∀ b, ¬R₁.Adj b b) →
    (∀ b c, required s (finRotate f) start b c → R₁.Adj b c) →
    biSetupReserveSamplingOrder (3*f*K) (2*(L+1)) (Fintype.card T)
      τ p.θ p.ε p.δ εFinal p.δReserve ≤ m₀ →
    (∀ b c, (required s (finRotate f) start b c ∨ (walkPairs walk).Adj b c) →
      IsSuperregularPair (retainedDigraph G) p.κ
        (density (retainedDigraph G) (initial b) (initial c)) (clean b) (clean c)) →
    RecutSamplerGeometry R (outProfile (retainedDigraph G)) A C lost p.ηProfile →
    RecutAssembly G R start labels C walk.mark lost θMove γ weightError d ω mass share →
    AssembledRecutReserveCertificate (T := T) (Q := Q) walk G a R.side s start support labels
      ω mass share weightError εFinal d₀ := by
  obtain ⟨hDegree,hRequired,hAdjust,hCenter,hWalk,hInitial,hEdit,hCombined,hSize⟩ :=
    hp.transfer_budgets γ hγ hγMax
  exact R.sample_assembled_recut G walk start A C labels lost ω mass share
    θMove μ σ ηMove εTest cleanTol profileError weightError
    p.θ p.δ p.ε₀ p.ε p.β p.α γ p.η p.κ p.ηProfile p.εProduct εFinal p.δReserve d d₀
    hp.theta_pos hp.delta_pos hp.early_pos hp.eps_pos hp.eps_le_one hp.early_le hp.degree_nonneg
    hγ hp.cleaning_pos.le hp.profile_nonneg hp.density_pos hp.density_le_one hp.reserve_floor
    hDegree hp.cleaning_budget hRequired hAdjust hCenter hWalk hp.walk_density
    hp.final_le_one hp.final_order hp.reserve_error_pos hp.final_error hp.reduced_error
    p.εProfile hp.centered hp.profile_order hp.profile_final hp.ordinary_error hp.reserve_threshold
    hp.reserve_profile_error hInitial hEdit hp.product_nonneg hCombined hp.product_budget
    hCore hSides hCross hMargins hLoss hHalf hLost hOldSize hOldDis hLabels hCopy
    hRegScale hDensity hSize hp.regularity_pos.le

set_option maxHeartbeats 1400000 in
/-- Start the scheduled sampler on the given anchored walk and its exact
assembly, carrying forward the cycle and routing data used by BST. -/
theorem FixedDensityRecut.sample_anchored_recut_with_schedule
    {V I Q : Type*} {T : Type} [Fintype V] [Fintype I] [Fintype Q] [Fintype T] [Nonempty Q] [Nonempty T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → Bool} {ν τCore αCore baseDensity baseError θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τCore αCore baseDensity baseError θMax
      kMin K f (Fintype.card (Q × Fin f × T)) L cellMin bOther m₀)
    (start : I)
    (O : I → Fin (Fintype.card (Q × Fin f × T)) ×
      (ExpandedCycleVisit × Fin (2*(L+1))) → Finset V)
    (El labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (ω : V → ℝ) (mass share : ℝ)
    (p : RecutReserveTolerances) (γ εFinal d d₀ : ℝ)
    (θMove μ σ ηMove εTest cleanTol profileError weightError : ℝ)
    (hp : p.Valid f (2*(L+1)*Fintype.card T) d d₀ εFinal)
    (hf : 0 < f) (hγ : 0 ≤ γ) (hγMax : γ ≤ p.γMax)
    (hCore : αCore ≤ 1)
    (hSides : ∀ b, Fintype.card (Side a b) = m₀)
    (hCross : ∀ x y, G.Adj x y → a y = !a x)
    (hMargins : SampledRecutTransferMargins R θMove μ σ ηMove εTest γ
      cleanTol profileError weightError)
    (hη : baseError ≤ p.η) (hDensity : d ≤ baseDensity+baseError)
    (hProfile : 0 ≤ profileError) (hProfMax : profileError ≤ p.profileMax)
    (hCleanMax : cleanTol ≤ p.cleanMax) :
    let s := R.order.permCongr (finRotate (Fintype.card I))
    let τ := recutReserveFraction K f L (Fintype.card T)
    let proj (b : Copy (Fin f) I) := b.2.1
    let R₀ := quotient R.pure R.retained
    let R₁ := fibrePullback R₀ proj proj
    let support := R.shore false ∪ R.shore true
    biSetupReserveSamplingOrder (3*f*K) (2*(L+1)) (Fintype.card T)
      τ p.θ p.ε p.δ εFinal p.δReserve ≤ m₀ →
    AnchoredRecutWithLabels (Label := Q) (Block := T) R₀ R.side R.order start (retainedDigraph G)
      R.shore (cluster R.retained) (outProfile (retainedDigraph G)) O El labels
      R.cell R.extra R.h p.κ cleanTol profileError
      (atMark := fun mark C lost =>
        RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*Fintype.card (Q × Fin f × T))) labels C lost ∧
        RecutAssembly G R start labels C mark lost θMove γ weightError d ω mass share) →
    ∃ (g : Equiv.Perm (Copy (Fin f) I))
      (tail : Copy (Fin f) I → List (Copy (Fin f) I))
      (walk : RefinedBiUniversalWalk R₁ g (L+1) (chordSource g tail) (chordTarget tail)
        (fun j => R.side (proj j.1))),
      (∀ x, R₀.Adj x (s x)) ∧ (∀ x, R.side (s x) = !R.side x) ∧
      (∀ x y, R₁.Adj x y → R.side (proj y) = !R.side (proj x)) ∧
      (∀ x y, g.SameCycle x y) ∧ (∀ x, g x = next s (finRotate f) start x) ∧
      (∀ x y, required s (finRotate f) start x y → R₁.Adj x y) ∧
      (∀ j, DirectedListRoutes.Route (reindexSources R₁ g.symm) j (g (g j)) (tail j) ∧
        4*(tail j).length*(tail j).length ≤ 2*(L+1)) ∧
      AssembledRecutReserveCertificate (T := T) (Q := Q) walk G a R.side s start support labels
        ω mass share weightError εFinal d₀ := by
  intro s τ proj R₀ R₁ support hN hAnchored
  obtain ⟨hHalf,hThreshold,hPay⟩ := hp.cleaned_profiles profileError cleanTol hProfMax hCleanMax
  have hηOne : p.η ≤ 1 := by
    obtain ⟨_,_,hAdjust,_,_,_,_,_,_⟩ := hp.transfer_budgets γ hγ hγMax
    have hDiv : 0 ≤ 2*γ/p.ε₀ := div_nonneg (by positivity) hp.early_pos.le
    linarith only [hAdjust,hDiv,hp.early_le,hp.eps_le_one]
  have hFull := R.enrich_anchored_recut_for_sampling G start (outProfile (retainedDigraph G)) O El labels
    p.κ cleanTol profileError p.ηProfile θMove γ weightError d ω mass share
    (hη.trans hηOne) hf hProfile hHalf hp.profile_nonneg hThreshold hPay hAnchored
  obtain ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,C,lost,
    hA,hDisA,hIn,hCover,hDisL,hExc,hSize,hLost,hPos,hLoss,hC,hDisC,hSuper,hAssembly,hGeom⟩ := hFull
  refine ⟨g,tail,w,hCycle,hSide,hBip,hSame,hNext,hReq,fun j => ⟨(hRoute j).1,(hRoute j).2.2⟩,?_⟩
  exact R.sample_assembled_recut_with_tolerances G w start (recutWalkCell O) C labels lost ω mass share
    θMove μ σ ηMove εTest cleanTol profileError weightError p γ εFinal d d₀
    hp hγ hγMax hCore hSides hCross hMargins hLoss hHalf hLost (fun b z => (hC b z).2.1)
    hDisC hCover (fun _ _ h => h) hη hDensity hNext hLoop hReq hN hSuper hGeom hAssembly.2

set_option maxHeartbeats 1500000 in
/-- Choose all error bounds before the host. Once regularity bounds the
reduced order, enlarge only the shore threshold for the five-reserve sampler. -/
theorem exists_uniform_assembled_recut_with_reserve_schedule
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (β θ₀ C degreeRate ηMax weightError d₀ εFinal : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax) (hWeight : 0 < weightError)
    (hFinal : 0 < εFinal) (hFinalOne : εFinal ≤ 1)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    let congestion := ⌈3/(ν/4)⌉₊
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    let θ := α/4
    let μ := min (densityCut/4) (θ/4)
    let dTest := μ/4
    let lower := max kMin (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
    ∃ p : RecutReserveTolerances,
      p.Valid f (visits*Fintype.card T) dTest d₀ εFinal ∧ dTest ≤ densityCut/2 ∧
      ∃ σ η εTest γ tol cleanTol profileError θMax ε δ cap : ℝ,
        0 < ε ∧ ε ≤ p.η ∧ 0 < δ ∧ 0 < cap ∧ 0 < profileError ∧ profileError ≤ p.profileMax ∧
        0 < cleanTol ∧ cleanTol ≤ p.cleanMax ∧ 0 ≤ γ ∧ γ ≤ p.γMax ∧
        ∃ N K Nk Nnum : ℕ,
        RoutedTransferScales (Fintype.card Labels) f (Fintype.card (Fin visits × T))
          congestion (congestion+3) visits 1 (α/2-θ) μ σ ηMax p.γMax weightError η εTest γ tol Nnum ∧
        biSetupReserveSamplingOrder (3*f*K) visits (Fintype.card T)
          (recutReserveFraction K f L (Fintype.card T)) p.θ p.ε p.δ εFinal p.δReserve ≤ N ∧
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V)
          (group : Fin q → Fin 7),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          let profile (x : W) := (univ : Finset V).filter (H.Adj (emb x))
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k → Function.Surjective group →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ (I : Type u) (hI : Fintype I), letI := hI
            ∃ minCell ≥ cellMin,
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              lower K f q L minCell bOther m₀,
            SampledRecutAssembly (Labels := Labels) (T := T) emb H M special R profile group
              p.κ cleanTol profileError β θmin θ₀ δ θ γ weightError dTest (k := k) (z := z) ∧
            (∀ x : W, ((univ : Finset W).filter (fun y => emb y ∈ profile x)) = outProfile D x) ∧
            SampledRecutTransferMargins R θ μ σ η εTest γ cleanTol profileError weightError := by
  intro L q visits congestion θmin θ μ dTest lower
  have hdTest : 0 < dTest := by
    apply div_pos _ (by norm_num)
    exact lt_min (by positivity) (by dsimp only [θ]; positivity)
  have hdOne : dTest ≤ 1 := by
    have h := min_le_right (densityCut/4) (θ/4)
    dsimp only [dTest,μ,θ] at h ⊢
    linarith only [h,hαOne]
  obtain ⟨p,hp⟩ :=
    exists_recut_reserve_tolerances f (visits*Fintype.card T) dTest d₀ εFinal
      hf hdTest hdOne hFloor hFinal hFinalOne
  have hCtor := exists_sampled_anchored_recut_with_assembly.{u,v}
    ν τ α densityCut kMin f cellMin bClean bOther z Labels T
    p.κ p.η p.profileMax p.cleanMax β θ₀ C degreeRate ηMax p.γMax weightError
    hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther
    hp.cleaning_pos hp.cleaning_le_one hp.regularity_pos hp.profile_cap_pos hp.clean_cap_pos
    hβ hβOne hθ hθβ hC hDegreeRate hηMax hp.edit_cap_pos hWeight
  obtain ⟨σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,δ,cap,
    hε,hεMax,hδ,hCap,hProf,hProfMax,hClean,hCleanMax,N,K,Nk,Nnum,hScales,hHost⟩ := hCtor
  have hTestDensity : dTest ≤ densityCut/2 := by
    have h := min_le_left (densityCut/4) (θ/4)
    dsimp only [dTest,μ]
    linarith only [h,hd.le]
  have hγ : 0 < γ ∧ γ ≤ p.γMax := by
    unfold RoutedTransferScales at hScales
    tauto
  let cutoff := biSetupReserveSamplingOrder (3*f*K) visits (Fintype.card T)
    (recutReserveFraction K f L (Fintype.card T)) p.θ p.ε p.δ εFinal p.δReserve
  refine ⟨p,hp,hTestDensity,σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,δ,cap,
    hε,hεMax,hδ,hCap,hProf,hProfMax,hClean,hCleanMax,hγ.1.le,hγ.2,
    max N cutoff,K,Nk,Nnum,hScales,le_max_right _ _,?_⟩
  intro W V _ _ emb H _ M side m₀ k a special group D A profile
    hN hNk ha hSides hCross hExp hMin hDegree hOrder hGroup hEven hReg hCore hColour hRows hSpecial
  exact hHost emb H M side m₀ k a special group ((le_max_left N cutoff).trans hN)
    hNk ha hSides hCross hExp hMin hDegree hOrder hGroup hEven hReg hCore hColour hRows hSpecial

end OverfullWork.ChenShan.ExpandedCycleVisit
