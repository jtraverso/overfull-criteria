module

public import OverfullWork.ChenShanSampledAbsorberRounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedClusterQuotient
  DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

set_option maxHeartbeats 1000000 in
/-- A uniform anchored recut with transfer margins and palette sizes
prescribed by the absorber rounds of that same recut. -/
theorem exists_sampled_anchored_recut_with_rounds_and_transfer_margins
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z g : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ εMax profileMax cleanMax β θ₀ C degreeRate ηMax γMax weightError ρ : ℝ) (hρ : 0 < ρ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (hεMax : 0 < εMax) (hProfileMax : 0 < profileMax)
    (hCleanMax : 0 < cleanMax)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax) (hγMax : 0 < γMax) (hWeight : 0 < weightError)
    (ξCap : ℕ → {x : ℝ // 0 < x} := fun _ => ⟨1, by norm_num⟩)
    (extraCell : ℕ → ℝ → ℕ := fun _ _ => 0) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    let congestion := ⌈3/(ν/4)⌉₊
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    let θ := α/4
    let μ := min (densityCut/4) (θ/4)
    let lower := max kMin (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
    ∃ σ η εTest γ tol cleanTol profileError θMax ε ξ δ cap : ℝ,
      0 < ε ∧ ε ≤ εMax ∧ 0 < ξ ∧ 0 < δ ∧ 0 < cap ∧ 0 < profileError ∧ profileError ≤ profileMax ∧
      0 < cleanTol ∧ cleanTol ≤ cleanMax ∧
      ∃ N K Nk Nnum : ℕ,
      0 < K ∧ ξ ≤ (ξCap K).val ∧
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
          ∃ minCell ≥ max cellMin (extraCell K ξ),
          ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
            (max lower (coarsePaletteClusterThreshold ρ α (β/2) θmin)) K f q L minCell bOther m₀,
          SampledAnchoredRecutWithRounds (Labels := Labels) (T := T) R emb H M special profile group
            κ cleanTol profileError β θmin θ₀ δ ρ ξ (k := k) (z := z) (g := g) ∧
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
  have hSampleCtor := exists_sampled_anchored_recut_with_absorber_rounds.{u,u}
    ν τ α densityCut θMax lower f cellMin bClean bOther z g Labels T
    κ cleanTol regCap profileError β θ₀ C degreeRate C ρ hρ
    hν hα hαOne hντ hτα hd hdν hdα hθMax hf hbClean hbOther hκ hκOne hClean hRegCap
    hProf (hProfQuarter.trans (by norm_num)) hβ hβOne hθ hθβ hC hDegreeRate hC.le (ξCap := ξCap) (extraCell := extraCell)
  dsimp only at hSampleCtor
  obtain ⟨ε,ξ,δ,cap,hε,hεCap,hξ,hδ,hcap,N,K,Nk,hK,hξCap,hSample⟩ := hSampleCtor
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
  refine ⟨σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,ξ,δ,cap,hε,
    hεCap.trans (min_le_left _ _),hξ,hδ,hcap,hProf,min_le_right _ _,hClean,min_le_right _ _,
    max (max N Nmargin) Ninsertion,K,Nk,Nnum,hK,hξCap,hScales,?_⟩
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
    have h : lower ≤ Fintype.card I := (le_max_left _ _).trans R.cluster_lower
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

set_option maxHeartbeats 1000000 in
/-- From the original host, construct both matching families and all
five reserves using round-dependent palettes and consecutive coarse groups. -/
theorem exists_sampled_recut_matching_families_with_rounds
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z g : ℕ)
    (Labels : Type*) (T : Type) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (β θ₀ C degreeRate ηMax d₀ εFinal ρ : ℝ) (hρ : 0 < ρ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax)
    (hFinal : 0 < εFinal) (hFinalOne : εFinal ≤ 1)
    (hSeven : 7 ∣ f)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40)
    (ξCap : ℕ → {x : ℝ // 0 < x} := fun _ => ⟨1, by norm_num⟩)
    (extraCell : ℕ → ℝ → ℕ := fun _ _ => 0) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ Hmin : ℕ, 0 < Hmin ∧
      let lower := max (max kMin (2*Hmin)) (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
      ∃ θMax ε ξ cap : ℝ,
        0 < ε ∧ 0 < ξ ∧ 0 < cap ∧
        ∃ (N K Nk : ℕ) (group : Fin q → Fin 7),
        0 < K ∧ ξ ≤ (ξCap K).val ∧
        (∀ l w t, (group (recutLabelIndex Labels T f (l,w,t))).val = w.val/(f/7)) ∧
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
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
            ∃ minCell ≥ max cellMin (extraCell K ξ),
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              (max lower (coarsePaletteClusterThreshold ρ α (β/2) θmin)) K f q L minCell bOther m₀,
            SampledRecutMatchingFamiliesWithRounds (Labels := Labels) (T := T) emb H M special R group
              β θmin εFinal d₀ ρ ξ (k := k) (g := g) := by
  intro L q θmin
  let visits := 2*(L+1)
  let θ := α/4
  let μ := min (densityCut/4) (θ/4)
  let dTest := μ/4
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  have hqSeven : 7 ≤ q := by
    rw [show q = Fintype.card Labels*(f*Fintype.card T) by simp [q]]
    exact (Nat.le_of_dvd hf hSeven).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans
        (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  obtain ⟨group,hSurj,hGroups,hCanonical⟩ := exists_canonical_recut_palette_groups Labels T f hf hSeven
  have hθmin : 0 < θmin := by dsimp only [θmin]; positivity
  have hp₁ : 0 < 1/(q:ℝ) := by positivity
  obtain ⟨Hmin,hHmin,weightError,hWeight,hBoundary⟩ :=
    exists_common_boundary_scales z α (β/2) (1/(q:ℝ)) (1/7) θmin hα (by positivity)
      hp₁ (by norm_num) hθmin
  let startMin := max kMin (2*Hmin)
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
  have hCtor := exists_sampled_anchored_recut_with_rounds_and_transfer_margins.{u,v}
    ν τ α densityCut startMin f cellMin bClean bOther z g Labels T
    p.κ p.η p.profileMax p.cleanMax β θ₀ C degreeRate ηMax p.γMax weightError ρ hρ
    hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther
    hp.cleaning_pos hp.cleaning_le_one hp.regularity_pos hp.profile_cap_pos hp.clean_cap_pos
    hβ hβOne hθ hθβ hC hDegreeRate hηMax hp.edit_cap_pos hWeight (ξCap := ξCap) (extraCell := extraCell)
  obtain ⟨σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,ξ,δ,cap,
    hε,hεMax,hξ,hδ,hCap,hProf,hProfMax,hClean,hCleanMax,N,K,Nk,Nnum,hK,hξCap,hScales,hHost⟩ := hCtor
  have hTestDensity : dTest ≤ densityCut/2 := by
    have h := min_le_left (densityCut/4) (θ/4)
    dsimp only [dTest,μ]
    linarith only [h,hd.le]
  have hγ : 0 < γ ∧ γ ≤ p.γMax := by
    unfold RoutedTransferScales at hScales
    tauto
  let cutoff := biSetupReserveSamplingOrder (3*f*K) visits (Fintype.card T)
    (recutReserveFraction K f L (Fintype.card T)) p.θ p.ε p.δ εFinal p.δReserve
  refine ⟨Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,max N cutoff,K,Nk,group,hK,hξCap,hCanonical,?_⟩
  intro W V _ _ emb H _ M side m₀ k a special D A
    hN hNk ha hSides hCross hExp hMin hDegree hOrder hEven hReg hCore hColour hRows hSpecial
  obtain ⟨I,hI,minCell,hCell,R,hCert,hProfiles,hMargins⟩ := hHost
    emb H M side m₀ k a special group ((le_max_left N cutoff).trans hN) hNk ha hSides
      hCross hExp hMin hDegree hOrder hSurj hEven hReg hCore hColour hRows hSpecial
  let _ := hI
  let profile (x : W) := (univ : Finset V).filter (H.Adj (emb x))
  have hSideOf {x : W} {b : Bool} (hx : emb x ∈ A b) : side x = b := by
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    simpa only [emb.injective he] using (mem_filter.mp hy).2
  have hCross' x y (hxy : H.Adj (emb x) (emb y)) : side y = !side x := by
    rcases hCross _ _ hxy with h | h
    · simp [hSideOf h.1,hSideOf h.2]
    · simp [hSideOf h.1,hSideOf h.2]
  have hH : Hmin ≤ R.h := by
    have hCard := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hCard
    have hLower := R.cluster_lower
    have hs : 2*Hmin ≤ startMin := le_max_right _ _
    have ht : startMin ≤ Fintype.card I :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hLower)
    omega
  obtain ⟨hBudget,hBoundaryOrder⟩ := hBoundary R.h z hH le_rfl
  have hDeg : α*(m₀:ℝ) ≤ k := by
    cases isEmpty_or_nonempty W with
    | inl hEmpty =>
      let _ := hEmpty
      have hZero : Fintype.card (Side side false) = 0 := Fintype.card_eq_zero
      rw [hSides false] at hZero
      simp [hZero]
    | inr hNonempty =>
      obtain ⟨x⟩ := hNonempty
      have hIn : inDegree D x ≤ H.degree (emb x) := by
        rw [←H.card_neighborFinset_eq_degree]
        unfold inDegree inNeighbours
        rw [← card_map emb]
        apply card_le_card
        intro v hv
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
        simp only [mem_filter,mem_univ,true_and] at hy
        exact (H.mem_neighborFinset _ _).mpr (show H.Adj (emb y) (emb x) from hy).symm
      have hk : H.degree (emb x) ≤ k := by
        have hh := hReg (emb x)
        rw [MultiGraph.degree_addCopies, MultiGraph.degree_ofSimpleGraph] at hh
        omega
      exact (hMin x).trans (by exact_mod_cast hIn.trans hk)
  refine ⟨I,hI,minCell,hCell,R,?_⟩
  exact R.complete_anchored_matching_families_with_rounds emb H M special profile group p
    cleanTol profileError β θmin θ₀ δ θ μ σ η εTest γ weightError dTest εFinal d₀
    hp hf hα hαOne hγ.1.le hγ.2 hSides hCross' hDeg hεMax
    (hTestDensity.trans (le_add_of_nonneg_right hε.le)) hProf.le hProfMax hCleanMax
    hProfiles hMargins hν (by dsimp only [θ]; positivity) hdTest.le le_rfl
    hWeight.le hβ.le hβOne hθmin (by linarith) hδ ηMax p.γMax tol Nnum hMin ρ ξ
    ((le_max_right N cutoff).trans hN) hBudget hBoundaryOrder hqSeven hGroups hScales hCert

end OverfullWork.ChenShan.ExpandedCycleVisit
