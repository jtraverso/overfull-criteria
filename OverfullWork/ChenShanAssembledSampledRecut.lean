module

public import OverfullWork.ChenShanAssembledRecut
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedClusterQuotient
  DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

/-- The sampled palette and walk certificate with its final transferred partition. -/
def SampledRecutAssembly
    {W V I Labels T : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (profile : W → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (κ cleanTol profileError β θmin θ₀ δ θ γ weightError dTest : ℝ)
    (paletteSizes : ℕ → ℕ → Prop := fun _ _ => True) : Prop :=
  SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
    κ cleanTol profileError β θmin θ₀ δ (k := k) (z := z)
    (paletteSizes := paletteSizes) (assembled := fun start labels ω mark C lost =>
      RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*Fintype.card (Labels × Fin f × T)))
        labels C lost ∧
      RecutAssembly (H.comap emb) R start labels C mark lost θ γ weightError dTest ω
        (4+(z:ℝ)) ((4+(z:ℝ))/R.h))

set_option maxHeartbeats 1200000 in
/-- Assemble the very cells selected by the anchored palette sample.
The palette tests, walk, cleaning, and its marked visits are all kept
on the same witnesses. The final boundary uses the original weight. -/
theorem FixedDensityRecut.assemble_sampled_anchored_recut
    {W V I Labels T : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (profile : W → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (κ cleanTol profileError β θmin θ₀ δ θ μ σ η εTest γ weightError ηMax γMax tol dTest : ℝ)
    (Nnum : ℕ) (hν : 0 < ν) (hα : 0 ≤ α) (hθ : 0 ≤ θ)
    (hdTest : 0 ≤ dTest) (hdTestUpper : dTest ≤ μ/4) (hWeight : 0 ≤ weightError)
    (hSides : ∀ bit, Fintype.card (Side side bit) = m₀)
    (hCross : ∀ x y, H.Adj (emb x) (emb y) → side y = !side x)
    (hMin : ∀ x, α*(m₀:ℝ) ≤ (inDegree (retainedDigraph (H.comap emb)) x:ℝ))
    (hProfiles : ∀ x, ((univ : Finset W).filter (fun y => emb y ∈ profile x)) =
      outProfile (retainedDigraph (H.comap emb)) x)
    (hMargins : SampledRecutTransferMargins R θ μ σ η εTest γ cleanTol profileError weightError)
    (paletteSizes : ℕ → ℕ → Prop := fun _ _ => True) :
    let visits := 2*(L+1)
    let q := Fintype.card (Labels × Fin f × T)
    let congestion := ⌈3/(ν/4)⌉₊
    0 < q →
    RoutedTransferScales (Fintype.card Labels) f (Fintype.card (Fin visits × T))
      congestion (congestion+3) visits 1 (α/2-θ) μ σ ηMax γMax weightError η εTest γ tol Nnum →
    SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
      κ cleanTol profileError β θmin θ₀ δ (k := k) (z := z) (paletteSizes := paletteSizes) →
    SampledRecutAssembly (Labels := Labels) (T := T) emb H M special R profile group
      κ cleanTol profileError β θmin θ₀ δ θ γ weightError dTest (k := k) (z := z) (paletteSizes := paletteSizes) := by
  intro visits q congestion hq hScales hSample
  unfold SampledRecutAssembly
  have hProfileEq : (fun x => (univ : Finset W).filter (fun y => emb y ∈ profile x)) =
      outProfile (retainedDigraph (H.comap emb)) := funext hProfiles
  obtain ⟨hDegrees,palTheta,low,balanced,colour,k₁,k₂,P,hSizes,hPalette,hNonneg,hMass,
    start,core,seed,π,blocks,labels,hLeast,hAvg,hCore,hSpan,hFine,hCoarse,hOrd,hSpecial,hCap,hBlocks,hLabels,
    hShare,O₀,El₀,labels₀,hO,hEl,hLabelMap,hAnchored⟩ := hSample
  have hMargins₀ := hMargins
  obtain ⟨_,hGap,hθMax,hProfile,hMargin,hRound,_,_,_⟩ := hMargins₀
  rw [hProfileEq] at hAnchored
  have hμ : 0 ≤ μ := by linarith only [hdTest,hdTestUpper]
  have hEligible := R.anchored_with_eligible_insertion_profiles start κ cleanTol profileError θ μ
    hSides hCross (fun x y h => (show H.Adj (emb x) (emb y) from h).symm) hMin hα hθMax
      hProfile hθ hμ hMargin hGap hRound hq O₀ El₀ labels₀ hAnchored
  obtain ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,
    C,lost,hCell,hDis,hIn,hCover,hLabelDis,hExceptional,hSize,hLost,hPos,hLoss,hSub,hSep,hSuper,
    hPools,_,hPlacement⟩ := hEligible
  let M' := M.addCopies (MultiGraph.ofSimpleGraph
    (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
  let shore (b : Bool) := (R.shore b).map emb
  let role := exteriorPaletteRole (shore false) (shore true) low (rextPreferredSide M' shore)
  let ω (x : W) := exteriorSpecialPaletteBoundaryWeight M' role special ⌈palTheta*k/2^16⌉₊ (emb x)
  have hCoreMass : (∑ x ∈ R.shore false ∪ R.shore true, ω x) ≤ 4+(z:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hNonneg x)).trans hMass
  have hAssembled := R.assemble_cleaned_batches (H.comap emb) start hν lost θ μ σ η εTest γ
    cleanTol profileError weightError ηMax γMax tol dTest Nnum hMargins hdTest hdTestUpper hWeight
    hLost hLoss hScales labels₀ C w.mark ω (4+(z:ℝ)) ((4+(z:ℝ))/R.h)
    hNonneg hCoreMass hShare hCover hLabelDis hSep
    (fun b z => (hSub b z).1.trans (hCell b z).2.1)
    (fun b z => (hSub b z).2.1) hPools hPlacement
  refine ⟨hDegrees,palTheta,low,balanced,colour,k₁,k₂,P,hSizes,hPalette,hNonneg,hMass,
    start,core,seed,π,blocks,labels,hLeast,hAvg,hCore,hSpan,hFine,hCoarse,hOrd,hSpecial,hCap,hBlocks,hLabels,
    hShare,O₀,El₀,labels₀,hO,hEl,hLabelMap,?_⟩
  rw [hProfileEq]
  exact ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,
    C,lost,hCell,hDis,hIn,hCover,hLabelDis,hExceptional,hSize,hLost,hPos,hLoss,hSub,hSep,hSuper,
    hPools,hAssembled⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
