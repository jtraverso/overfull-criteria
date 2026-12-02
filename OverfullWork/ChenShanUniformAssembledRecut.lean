module

public import OverfullWork.ChenShanAssembledSampledRecut
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedClusterQuotient
  DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

set_option maxHeartbeats 1400000 in
/-- Choose the scales before the host and assemble its sampled recut with those scales. -/
theorem exists_sampled_anchored_recut_with_assembly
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
    let dTest := μ/4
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
          SampledRecutAssembly (Labels := Labels) (T := T) emb H M special R profile group
            κ cleanTol profileError β θmin θ₀ δ θ γ weightError dTest (k := k) (z := z) ∧
          (∀ x : W, ((univ : Finset W).filter (fun y => emb y ∈ profile x)) = outProfile D x) ∧
          SampledRecutTransferMargins R θ μ σ η εTest γ cleanTol profileError weightError := by
  intro L q visits congestion θmin θ μ dTest lower
  have hCtor := exists_sampled_anchored_recut_with_transfer_margins.{u,v}
    ν τ α densityCut kMin f cellMin bClean bOther z Labels T
    κ εMax profileMax cleanMax β θ₀ C degreeRate ηMax γMax weightError
    hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther hκ hκOne hεMax hProfileMax hCleanMax
    hβ hβOne hθ hθβ hC hDegreeRate hηMax hγMax hWeight
  obtain ⟨σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,δ,cap,
    hε,hεMax',hδ,hCap,hProfile,hProfileMax',hClean,hCleanMax',N,K,Nk,Nnum,hScales,hHost⟩ := hCtor
  refine ⟨σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,δ,cap,
    hε,hεMax',hδ,hCap,hProfile,hProfileMax',hClean,hCleanMax',N,K,Nk,Nnum,hScales,?_⟩
  intro W V hW hV emb H hAdj M side m₀ k a special group D A profile
    hN hNk ha hSides hCross hExpand hMin hDegree hOrder hGroup hEven hReg hCore hColour hRows hSpecial
  obtain ⟨I,hI,minCell,hCell,R,hCert,hProfiles,hMargins⟩ := hHost
    emb H M side m₀ k a special group hN hNk ha hSides hCross hExpand hMin
      hDegree hOrder hGroup hEven hReg hCore hColour hRows hSpecial
  let _ := hI
  have hSideOf {x : W} {b : Bool} (hx : emb x ∈ A b) : side x = b := by
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    simpa only [emb.injective he] using (mem_filter.mp hy).2
  have hCross' x y (hxy : H.Adj (emb x) (emb y)) : side y = !side x := by
    rcases hCross _ _ hxy with h | h
    · simp [hSideOf h.1,hSideOf h.2]
    · simp [hSideOf h.1,hSideOf h.2]
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  have hθ' : 0 ≤ θ := by dsimp only [θ]; positivity
  have hdTest : 0 ≤ dTest := by
    dsimp only [dTest,μ]
    exact div_nonneg (le_min (by positivity) (by positivity)) (by norm_num)
  refine ⟨I,hI,minCell,hCell,R,?_,hProfiles,hMargins⟩
  exact R.assemble_sampled_anchored_recut emb H M special profile group
    κ cleanTol profileError β θmin θ₀ δ θ μ σ η εTest γ weightError ηMax γMax tol dTest
    Nnum hν hα.le hθ' hdTest le_rfl hWeight.le hSides hCross' hMin hProfiles hMargins (paletteSizes := fun _ _ => True) hq hScales hCert

end OverfullWork.ChenShan.ExpandedCycleVisit
