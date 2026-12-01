module

public import OverfullWork.ChenShanPhysicalRecutMargins
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedClusterQuotient
  DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- The recut-specific inputs for the insertion and transfer
certificates, with a common cap for every labelled batch. -/
def SampledRecutTransferMargins
    {W I : Type*} [Fintype W] [Fintype I]
    {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (θ μ σ η εTest γ cleanTol profileError weightError : ℝ) : Prop :=
  let visits := 2*(L+1)
  let congestion := ⌈3/(ν/4)⌉₊
  2 ≤ ⌈(ν/4)*(R.h:ℝ)⌉₊ ∧ 2 ≤ (α/2-θ)*(R.h:ℝ) ∧
  8*θMax ≤ α/4 ∧ profileError ≤ min 1 θ ∧ μ+cleanTol ≤ (1-profileError)*θ ∧
  ((K*(bOther*(12*K*q*visits)+6*q*visits):ℕ):ℝ) ≤ α*m₀/4 ∧
  R.reg ≤ η ∧ 2*μ ≤ R.densityFloor ∧
  ∀ lost growth : ℕ, lost ≤ R.cell → (lost:ℝ) ≤ cleanTol*R.cell →
    R.m/(3*R.h*q) = visits*((R.cell-lost)+growth) →
    let startCap := ⌈4*((3*R.h*(visits*growth):ℕ):ℝ)/((α/2-θ)*R.h)⌉₊+1
    RoutedTransferBounds congestion visits (congestion+3) (R.cell-lost) growth startCap μ γ weightError ∧
    ∀ j, ((cluster R.retained j).card:ℝ)*εTest ≤ (R.cell-lost:ℕ) ∧
      ((cluster R.retained j).card:ℝ)*σ ≤ (visits:ℝ)*(R.cell-lost:ℕ)

set_option maxHeartbeats 1000000 in
/-- Fix the transfer and insertion tolerances before regularity, and
increase only the shore threshold once its bound on the reduced order
is known. The sampled profiles include every original core vertex. -/
theorem exists_sampled_anchored_recut_with_transfer_margins
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ εMax profileMax cleanMax β θ₀ C degreeRate ηMax γMax weightError : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (hεMax : 0 < εMax) (hProfileMax : 0 < profileMax)
    (hCleanMax : 0 < cleanMax)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax) (hγMax : 0 < γMax) (hWeight : 0 < weightError) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    let congestion := ⌈3/(ν/4)⌉₊
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    let θ := α/4
    let μ := min (densityCut/4) (θ/4)
    let lower := max kMin (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
    ∃ σ η εTest γ tol cleanTol profileError θMax ε δ cap : ℝ,
      0 < ε ∧ ε ≤ εMax ∧ 0 < δ ∧ 0 < cap ∧ 0 < profileError ∧ profileError ≤ profileMax ∧
      0 < cleanTol ∧ cleanTol ≤ cleanMax ∧
      ∃ N K Nk Nnum : ℕ,
      RoutedTransferScales (Fintype.card Labels) f (Fintype.card (Fin visits × T))
        congestion (congestion+3) visits 1 (α/2-θ) μ σ ηMax γMax weightError η εTest γ tol Nnum ∧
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
          SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
            κ cleanTol profileError β θmin θ₀ δ (k := k) (z := z) ∧
          (∀ x : W, ((univ : Finset W).filter (fun y => emb y ∈ profile x)) = outProfile D x) ∧
          SampledRecutTransferMargins R θ μ σ η εTest γ cleanTol profileError weightError := by
  intro L q visits congestion θmin θ μ lower
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  have hVisits : 4 ≤ visits := by
    have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
    dsimp only [visits]
    omega
  let slots := q*(3*visits)
  have hSlots : 0 < slots := Nat.mul_pos hq (by omega)
  let σ : ℝ := 1/(2*(slots:ℝ))
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσOne : σ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(slots:ℝ))).mpr
    have h : (1:ℝ) ≤ slots := by exact_mod_cast hSlots
    linarith
  have hSlice : (slots:ℝ)*σ ≤ 1/2 := by
    dsimp only [σ]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(slots:ℝ))).mpr
    exact le_of_eq (by ring)
  have hθPos : 0 < θ := by dsimp only [θ]; positivity
  have hβRoute : 0 < α/2-θ := by dsimp only [θ]; linarith
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hScale := exists_common_routed_transfer_scales (W := Fin f) (L := Labels)
    (Q := Fin visits × T) congestion (congestion+3) visits 1 (α/2-θ) μ σ
      ηMax γMax weightError hVisits hβRoute hμ hσ hσOne hηMax hγMax hWeight
  obtain ⟨η,εTest,γ,tol,Nnum,hScales₀⟩ := hScale
  have hScales : RoutedTransferScales (Fintype.card Labels) f (Fintype.card (Fin visits × T))
      congestion (congestion+3) visits 1 (α/2-θ) μ σ ηMax γMax weightError η εTest γ tol Nnum := by
    simpa only [Fintype.card_fin] using hScales₀
  have hη : 0 < η := hScales.1
  have hTol : 0 < tol := by unfold RoutedTransferScales at hScales; tauto
  have hTolUpper : tol ≤ 1/4 := by unfold RoutedTransferScales at hScales; tauto
  let θMax := min (tol/64) (α/32)
  let cleanTol := min (min tol (θ/4)) cleanMax
  have hCleanTol₁ : cleanTol ≤ tol := (min_le_left _ _).trans (min_le_left _ _)
  have hCleanTol₂ : cleanTol ≤ θ/4 := (min_le_left _ _).trans (min_le_right _ _)
  let profileError : ℝ := min (min θ (1/4)) profileMax
  have hθMax : 0 < θMax := lt_min (by positivity) (by positivity)
  have hClean : 0 < cleanTol := lt_min (lt_min hTol (by positivity)) hCleanMax
  have hProf : 0 < profileError := lt_min (lt_min hθPos (by norm_num)) hProfileMax
  have hProfQuarter : profileError ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hProfθ : profileError ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  let regCap := min εMax (2*η)
  have hRegCap : 0 < regCap := lt_min hεMax (by positivity)
  have hSampleCtor := exists_sampled_anchored_recut.{u,u}
    ν τ α densityCut θMax lower f cellMin bClean bOther z Labels T
    κ cleanTol regCap profileError β θ₀ C degreeRate C
    hν hα hαOne hντ hτα hd hdν hdα hθMax hf hbClean hbOther hκ hκOne hClean hRegCap
    hProf (hProfQuarter.trans (by norm_num)) hβ hβOne hθ hθβ hC hDegreeRate hC.le
  dsimp only at hSampleCtor
  obtain ⟨ε,δ,cap,hε,hεCap,hδ,hcap,N,K,Nk,hK,hSample⟩ := hSampleCtor
  have hθQuarter : 8*θMax ≤ 1/4 := by
    have h := min_le_right (tol/64) (α/32)
    linarith only [h,hαOne]
  have hθTol : 16*θMax ≤ tol/2 := by
    have h := min_le_left (tol/64) (α/32)
    linarith only [h,hTol]
  have hMarginsCtor := exists_common_physical_recut_margins K q L bOther f
    (Fintype.card Labels) (Fintype.card (Fin visits × T)) 1 Nnum
    ν (α/2-θ) μ σ ηMax γMax weightError η εTest γ tol θMax
    hK hq hTol (hTolUpper.trans (by norm_num)) hθQuarter hθTol hθMax.le hSlice hScales
  obtain ⟨Nmargin,hMargins⟩ := hMarginsCtor
  let B := K*(bOther*(12*K*q*visits)+6*q*visits)
  let Ninsertion := ⌈4*(B:ℝ)/α⌉₊
  refine ⟨σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,δ,cap,hε,
    hεCap.trans (min_le_left _ _),hδ,hcap,hProf,min_le_right _ _,hClean,min_le_right _ _,
    max (max N Nmargin) Ninsertion,K,Nk,Nnum,hScales,?_⟩
  intro W V _ _ emb H _ M side m₀ k a special group D A profile hBig hNk ha hSide
    hCross hExp hDegree hk hHost hGroup hEven hRegular hCap hColour hOld hz
  have hProfileCount : (Fintype.card W:ℝ) ≤ C*k :=
    (by exact_mod_cast Fintype.card_le_of_injective emb emb.injective :
      (Fintype.card W:ℝ) ≤ Fintype.card V).trans hHost
  have hN := (le_max_left (max N Nmargin) Ninsertion).trans hBig
  obtain ⟨I,hI,minCell,hCell,R,hCert⟩ := hSample emb H M side m₀ k a special profile group
    ((le_max_left _ _).trans hN) hNk ha hSide hCross hExp hDegree hk hHost hProfileCount
    hGroup hEven hRegular hCap hColour hOld hz
  let _ := hI
  have hMargin := hMargins R ((le_max_right _ _).trans hN) (hSide false)
    hε.le (hεCap.trans (min_le_right _ _)) (by dsimp only [μ]; have := min_le_left (densityCut/4) (θ/4); linarith)
  have hOrder : lower ≤ 2*R.h := by
    have hs := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hs
    have h := R.cluster_lower
    omega
  have hCeil (x : ℝ) (hx : ⌈16/x⌉₊ ≤ lower) : 16/x ≤ 2*(R.h:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx.trans hOrder)
  have hGap : 2 ≤ (α/2-θ)*(R.h:ℝ) := by
    have h := (div_le_iff₀ hα).mp (hCeil α ((le_max_left _ _).trans (le_max_right _ _)))
    dsimp only [θ]
    nlinarith only [h]
  have hr : 2 ≤ ⌈(ν/4)*(R.h:ℝ)⌉₊ := by
    have h := (div_le_iff₀ hν).mp (hCeil ν ((le_max_right _ _).trans (le_max_right _ _)))
    have hR : (2:ℝ) ≤ (ν/4)*(R.h:ℝ) := by nlinarith only [h]
    exact_mod_cast hR.trans (Nat.le_ceil _)
  have hInsert : (B:ℝ) ≤ α*m₀/4 := by
    have hNi : Ninsertion ≤ m₀ := (le_max_right (max N Nmargin) Ninsertion).trans hBig
    have hn := (Nat.le_ceil _).trans (show (Ninsertion:ℝ) ≤ m₀ by exact_mod_cast hNi)
    nlinarith only [(div_le_iff₀ hα).mp hn]
  have hTestMargin : μ+cleanTol ≤ (1-profileError)*θ := by
    have h₁ := min_le_right (densityCut/4) (θ/4)
    have h₂ := min_le_right tol (θ/4)
    have h₃ := mul_le_mul_of_nonneg_right hProfQuarter hθPos.le
    nlinarith only [h₁,hCleanTol₂,h₃,hθPos.le]
  have hEst := R.transfer_pair_margins η μ hε.le (hεCap.trans (min_le_right _ _))
    (by dsimp only [μ]; have := min_le_left (densityCut/4) (θ/4); linarith)
  have hProfiles (x : W) :
      ((univ : Finset W).filter (fun y => emb y ∈ profile x)) = outProfile D x := by
    ext y
    simp [profile,outProfile,D]
  refine ⟨I,hI,minCell,hCell,R,hCert,hProfiles,hr,hGap,?_,?_,hTestMargin,hInsert,hEst.1,hEst.2,?_⟩
  · have h := min_le_right (tol/64) (α/32)
    linarith only [h]
  · exact le_min (hProfQuarter.trans (by norm_num)) hProfθ
  · intro lost growth hLost hLoss hTarget
    have hc := mul_le_mul_of_nonneg_right hCleanTol₁
      (Nat.cast_nonneg (α := ℝ) R.cell)
    obtain ⟨hCosts,_,hSizes⟩ := hMargin lost growth hLost (hLoss.trans hc) hTarget
    exact ⟨hCosts,hSizes⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
