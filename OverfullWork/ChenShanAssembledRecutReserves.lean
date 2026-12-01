module

public import OverfullWork.ChenShanRecutSamplerInputs
public import OverfullWork.ChenShanRetainedReserveSampling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs DirectedClusterQuotient
open scoped Classical

/-- The five reserves on the adjusted recut, together with its partition,
side membership and both forms of the weighted boundary estimate. -/
def AssembledRecutReserveCertificate
    {V I J Q : Type*} {T : Type} [Fintype V] [Fintype I] [Fintype Q] [Fintype T]
    {f L : ℕ} {R₁ : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (walk : RefinedBiUniversalWalk R₁ g (L+1) src dst part)
    (G : SimpleGraph V) (a : V → Bool) (side : I → Bool)
    (s : Equiv.Perm I) (start : I) (support : Finset V)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (ω : V → ℝ) (mass share weightError εFinal d₀ : ℝ) : Prop :=
    let _ : DecidableEq support := Classical.decEq _
    ∃ (P : Copy (Fin f) I → Finset V) (m : ℕ)
      (F : ∀ b, ProductRefinement (J := Fin (2*(L+1))) (K := T) (P b) m)
      (hP : ∀ b, P b ⊆ support),
      RecutPaletteCells side labels (fun b => (F b).cells) ∧
      Pairwise (fun b c => Disjoint (P b) (P c)) ∧ univ.biUnion P = support ∧
      (∀ b x, x ∈ P b → a x = side b.2.1) ∧
      (∑ x ∈ (univ : Finset (Fin f)).biUnion (fun w => P (w,start,.forward)), ω x)
        ≤ share+weightError*mass ∧
      let G' : SimpleGraph support := G.comap Subtype.val
      let P' k := (P k).subtype (· ∈ support)
      let F' k := (F k).onSupport support (hP k)
      let A' (i : Copy (Fin f) I × Fin (2*(L+1))) := (F' i.1).row i.2
      let requiredPair := required s (finRotate f) start
      (∑ x ∈ (univ : Finset (Fin f)).biUnion (fun w => P' (w,start,.forward)), ω x.val)
        ≤ share+weightError*mass ∧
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
        (∀ i b c, R₁.Adj b c → IsUniform (reserve i) εFinal (P' b) (P' c) ∧
          d₀ ≤ density (reserve i) (P' b) (P' c)) ∧
        (∀ i k j, UniformProfileCell (outProfile (reserve i)) (P' k)
            ((F' k).row j) (2*(L+1)) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P' k) ((F' k).row j) (2*(L+1)) εFinal) ∧
        (∀ i k t, UniformProfileCell (outProfile (reserve i)) (P' k)
            ((F' k).column t) (Fintype.card T) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P' k) ((F' k).column t) (Fintype.card T) εFinal)

set_option maxHeartbeats 1600000 in
/-- Sample on the adjusted partition carried by the assembled recut.
The retained partition and the weighted forward boundary are kept in the
conclusion on the same product cells as the five sampled reserves. -/
theorem FixedDensityRecut.sample_assembled_recut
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
    (θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ)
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
    (hRegScale : baseError ≤ η) (hDensity : d ≤ baseDensity+baseError)
    (hCellScale : 2*((2*(L+1)*Fintype.card T:ℕ):ℝ)*η ≤ ε₀-γ)
    (hη : 0 ≤ η) :
    let s := R.order.permCongr (finRotate (Fintype.card I))
    let τ := recutReserveFraction K f L (Fintype.card T)
    let support := R.shore false ∪ R.shore true
    let initial b := univ.biUnion (A b)
    let clean b := univ.biUnion (C b)
    (∀ b, g b = next s (finRotate f) start b) →
    (∀ b, ¬R₁.Adj b b) →
    (∀ b c, required s (finRotate f) start b c → R₁.Adj b c) →
    biSetupReserveSamplingOrder (3*f*K) (2*(L+1)) (Fintype.card T)
      τ θ ε δ εFinal δReserve ≤ m₀ →
    (∀ b c, (required s (finRotate f) start b c ∨ (walkPairs walk).Adj b c) →
      IsSuperregularPair (retainedDigraph G) κ
        (density (retainedDigraph G) (initial b) (initial c)) (clean b) (clean c)) →
    RecutSamplerGeometry R (outProfile (retainedDigraph G)) A C lost ηProfile →
    RecutAssembly G R start labels C walk.mark lost θMove γ weightError d ω mass share →
    AssembledRecutReserveCertificate (T := T) (Q := Q) walk G a R.side s start support labels
      ω mass share weightError εFinal d₀ := by
  intro s τ support initial clean hg hNoLoop hReq hN hSuper hGeom hAssembly
  unfold AssembledRecutReserveCertificate
  intro _
  obtain ⟨hInitial,hReg,F₀,hF₀,hProfile,_,_⟩ := hGeom
  obtain ⟨growth,hTarget,hEdit,cells,hWeight,hTests,hDis,hSpan,hSide,hLabelDis,hOldSub,
    adjusted,hFineCover,hAdjSub,hAdjLoss,F,hCells,hMarked⟩ := hAssembly
  let old (l : Q) (p : Copy (Fin f) I × (Fin (2*(L+1)) × T)) := C p.1 (l,p.2)
  let P (b : Copy (Fin f) I) := univ.biUnion (fun t => labelledCell cells (b,t))
  let boxed (b : Copy (Fin f) I) := univ.biUnion (fun z => labelledCell old (b,z))
  let congestion := ⌈3/(ν/4)⌉₊
  let visits := 2*(L+1)
  let startCap := ⌈4*((3*R.h*(visits*growth):ℕ):ℝ)/((αCore/2-θMove)*R.h)⌉₊+1
  let cap := 3*congestion*(congestion+3)*(visits*growth)+1+startCap+2*(visits*growth)
  have hBox (b : Copy (Fin f) I) : boxed b = clean b := by
    ext x
    simp only [boxed,clean,old,labelledCell,mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨z,l,h⟩ => ⟨(l,z),h⟩,fun ⟨⟨l,z⟩,h⟩ => ⟨z,l,h⟩⟩
  have hP (b : Copy (Fin f) I) : P b ⊆ support :=
    (subset_biUnion_of_mem P (mem_univ b)).trans_eq hSpan
  have hPackedSupp (l : Q) : packedRecutLabels labels l ⊆ support := by
    intro x hx
    obtain ⟨⟨t,i,b⟩,_,hx⟩ := mem_biUnion.mp hx
    have hm : x ∈ R.shore b := (hLabels b) ▸ mem_biUnion.mpr ⟨_,mem_univ _,hx⟩
    cases b
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  have hOldDis' (l : Q) : Pairwise (fun i j => Disjoint (old l i) (old l j)) := by
    intro i j hij
    exact hOldDis (show (i.1,(l,i.2)) ≠ (j.1,(l,j.2)) from
      fun h => hij (congrArg (fun x : Copy (Fin f) I × (Q × (Fin (2*(L+1)) × T)) =>
        (x.1,x.2.2)) h))
  have hWithin (k x y) (hx : x ∈ P k) (hy : y ∈ P k) : ¬G.Adj x y := by
    intro hxy
    have h := hCross x y hxy
    rw [hSide k x hx,hSide k y hy] at h
    cases hb : R.side k.2.1 <;> simp [hb] at h
  obtain ⟨hτ,hRetained,hRelative⟩ := R.retained_reserve_sampling_scales (T := T)
    hSides hCore θMove μ σ ηMove εTest γ cleanTol profileError weightError θ ε δ εFinal δReserve
    hMargins hN
  have hGrowthScale (b : Copy (Fin f) I) :
      ((initial b).card:ℝ)*η ≤ (ε₀-γ)*(∑ _ : Q, ((R.cell-lost)+growth) : ℕ) := by
    rw [(hInitial b).1]
    have hCard : Fintype.card (Q × (Fin (2*(L+1)) × T)) =
        Fintype.card Q*(2*(L+1)*Fintype.card T) := by
      simp only [Fintype.card_prod,Fintype.card_fin]
    have hHalfLoss : (lost:ℝ) ≤ (R.cell:ℝ)/2 := by
      linarith only [hLoss,mul_le_mul_of_nonneg_right hHalf (Nat.cast_nonneg (α := ℝ) R.cell)]
    rw [hCard]
    simpa only [sum_const,card_univ,Nat.nsmul_eq_mul,mul_assoc] using
      recut_initial_cell_scale (Fintype.card Q) (2*(L+1)*Fintype.card T)
        R.cell lost growth η ε₀ γ hLost hHalfLoss hη hCellScale
  refine ⟨P,_,F,hP,⟨adjusted,hCells,hFineCover⟩,hDis,hSpan,hSide,hWeight,?_⟩
  intro G' P' F' A' requiredPair
  have hBoundarySub :
      ((univ : Finset (Fin f)).biUnion (fun w => P' (w,start,.forward))) =
        ((univ : Finset (Fin f)).biUnion (fun w => P (w,start,.forward))).subtype (· ∈ support) := by
    ext x
    simp only [P',mem_biUnion,mem_subtype,mem_univ,true_and]
  have hBoundarySupp :
      ((univ : Finset (Fin f)).biUnion (fun w => P (w,start,.forward))) ⊆ support := by
    intro x hx
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hx
    exact hP (w,start,.forward) hw
  refine ⟨?_,?_⟩
  · rw [hBoundarySub,sum_weight_on_support support _ hBoundarySupp]
    exact hWeight
  intro order
  obtain ⟨hDis',hSpan',_⟩ := spanning_on_retained_support support P hDis hSpan
  have hFrac := hRelative (fun b => (P b).subtype (· ∈ support)) _
    (fun b => (F b).onSupport support (hP b)) hDis' hSpan'
  refine exists_spanning_walk_reserves_on_support (Q := Q) (T := T)
    walk s start (by omega) hg hNoLoop hReq
    τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀
    hτ hθ hδ hε₀ hε hεOne hεOrder hα hγ hκ hηProfile hd hdOne hdFloor
    hDegreeBudget hCleanBudget hRequiredBudget hAdjustmentBudget hCenterBudget
    hWalkBudget hWalkDensity hFinalOne hFinalOrder hδReserve hFinalError hReducedError
    εProfile hCentered hProfileOrder hProfileFinal hOrdError hReserveThreshold hReserveError
    hInitialOrder hEditError hProduct hCombined hProductBudget (3*f*K) R.expanded_cluster_card_le
    support hRetained G initial P (packedRecutLabels labels) old adjusted
    (fun _ => R.cell-lost) (fun _ => growth) (fun _ _ => cap) F
    (fun b => (hInitial b).2.2) hPackedSupp hP hLabelDis hOldSub (fun l i => hAdjSub l i.1 i.2) hOldDis'
    (fun l i => hOldSize i.1 (l,i.2)) hCells ?_ ?_ ?_ hDis hSpan ?_ hWithin hFrac
    hGrowthScale ?_ ?_ ?_ ?_ order
  · intro l k j t
    simpa only [Fintype.card_fin] using hAdjLoss l k (j,t)
  · intro l t
    simpa only [Fintype.card_fin] using hEdit
  · intro k
    change boxed k ⊆ initial k
    rw [hBox]
    exact (hInitial k).2.1
  · intro k j hj
    exact hMarked k j hj
  · intro b c hb
    obtain ⟨hu,hdens⟩ := hReg b c (hCopy b c hb)
    refine ⟨?_,hDensity.trans hdens⟩
    intro X hX Y hY hx hy
    exact (hu X hX Y hY
      ((mul_le_mul_of_nonneg_left hRegScale (Nat.cast_nonneg _)).trans hx)
      ((mul_le_mul_of_nonneg_left hRegScale (Nat.cast_nonneg _)).trans hy)).trans_le hRegScale
  · intro b c hb
    change IsSuperregularPair (retainedDigraph G) κ
      (density (retainedDigraph G) (initial b) (initial c)) (boxed b) (boxed c)
    rw [hBox b,hBox c]
    exact hSuper b c hb
  · intro x hx b c j t hb hc l
    have hFilter : @Finset.filter V (G.Adj x) (decG x) (C c (l,j,t)) =
        @Finset.filter V (G.Adj x) (fun y => Classical.propDecidable (G.Adj x y)) (old l (c,(j,t))) := by
      ext y
      simp only [mem_filter,old]
    have hQuota := hTests x hx b c (j,t) hb hc l
    rw [hFilter] at hQuota
    simpa only [Fintype.card_fin,Nat.cast_sub hLost] using hQuota
  · intro k q
    change UniformProfileCell (outProfile (retainedDigraph G)) (boxed k)
      (labelledCell old (k,q)) _ _
    rw [hBox,← hF₀]
    exact hProfile k q

end OverfullWork.ChenShan.ExpandedCycleVisit
