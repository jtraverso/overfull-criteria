module

public import OverfullWork.ChenShanFixedDensityAmbientPalettes
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies
  DirectedClusterQuotient DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- The fixed recut and its sampled palette witness, augmented by the
anchored walk on exactly the same cells. -/
def SampledAnchoredRecut
    {W V I X Labels T : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
    [Fintype Labels] [Fintype T]
    {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    (profile : X → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (κ tol profileError β θmin θ₀ δ : ℝ)
    (paletteSizes : ℕ → ℕ → Prop := fun _ _ => True)
    (assembled : Side R.side false →
      (Bool → Fin (Fintype.card (Labels × Fin f × T)) → Finset W) →
      (W → ℝ) → (Copy (Fin f) I → Fin (2*(L+1))) →
      (Copy (Fin f) I → Labels × (Fin (2*(L+1)) × T) → Finset W) → ℕ → Prop :=
        fun _ labels _ _ => RecutInsertionPools R.side R.cell R.h
          (R.m/(3*R.h*Fintype.card (Labels × Fin f × T))) labels) : Prop :=
  let q := Fintype.card (Labels × Fin f × T)
  let J := ExpandedCycleVisit × Fin (2*(L+1))
  let shore (b : Bool) := (R.shore b).map emb
  let E (b : Bool) := (R.pool b).map emb
  let base (i : I) := (cluster R.retained i).map emb
  let Y := (R.del false ∪ R.del true).map emb
  let M' := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
  let profiles (j : X) := (univ : Finset W).filter (fun x => emb x ∈ profile j)
  ExteriorMatchingDegrees M' (shore false) (shore true) k θmin δ ∧
  ∃ (θ : ℝ) (low : Finset V) (balanced : M'.EdgeColoring k)
    (colour : Copies M' → Fin k) (k₁ k₂ : ℕ) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
    paletteSizes k₁ k₂ ∧
    ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ M'
      (shore false) (shore true) θ low balanced colour k₁ k₂ P ∧
    let role := exteriorPaletteRole (shore false) (shore true) low (rextPreferredSide M' shore)
    let ω (x : W) := exteriorSpecialPaletteBoundaryWeight M' role special ⌈θ*k/2^16⌉₊ (emb x)
    (∀ x, 0 ≤ ω x) ∧ (∑ x, ω x) ≤ 4+(z:ℝ) ∧
    PreparedRecutLabellingWith (J := J) M' shore E base R.side q special low P θ (β/2)
      profileError profile z R.cell R.extra R.h group (fun start O El labels =>
      (∑ x ∈ cluster R.retained start, ω x) ≤ (4+(z:ℝ))/R.h ∧
      ∃ (O₀ : I → Fin q × J → Finset W) (El₀ labels₀ : Bool → Fin q → Finset W),
        (∀ i t, (O₀ i t).map emb = O i t) ∧
        (∀ b l, (El₀ b l).map emb = El b l) ∧
        (∀ b l, (labels₀ b l).map emb = labels b l) ∧
        AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
          (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
          profiles O₀ El₀ labels₀ R.cell R.extra R.h κ tol profileError
          (atMark := assembled start labels₀ ω))

/-- Anchor and clean one prepared sample while keeping its prescribed palette sizes. -/
theorem FixedDensityRecut.sampled_anchored_of_palettes
    {W V I X Labels T : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
    [Fintype Labels] [Fintype T]
    {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k z k₁ k₂ : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    (profile : X → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (κ tol profileError β θmin θ₀ δ θ : ℝ)
    (hz : special.card ≤ z) (hq : 0 < Fintype.card (Labels × Fin f × T))
    {paletteSizes : ℕ → ℕ → Prop} (hSizes : paletteSizes k₁ k₂) :
    let q := Fintype.card (Labels × Fin f × T)
    let J := ExpandedCycleVisit × Fin (2*(L+1))
    let profiles (j : X) := (univ : Finset W).filter (fun v => emb v ∈ profile j)
    let shore (b : Bool) := (R.shore b).map emb
    let E (b : Bool) := (R.pool b).map emb
    let base (i : I) := (cluster R.retained i).map emb
    let N := M.addCopies (MultiGraph.ofSimpleGraph
      (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
    ∀ (low : Finset V) (balanced : N.EdgeColoring k) (colour : Copies N → Fin k)
      (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
    ExteriorMatchingDegrees N (shore false) (shore true) k θmin δ →
    ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ N
      (shore false) (shore true) θ low balanced colour k₁ k₂ P →
    PreparedRecutLabelling (J := J) N shore E base R.side q special low P θ (β/2)
      profileError profile z R.cell R.extra R.h group →
    (∀ (ready : Side R.side false → (I → Fin q × J → Finset W) →
        (Bool → Fin q → Finset W) → (Bool → Fin q → Finset W) → Prop),
      (∃ start O El labels, ready start O El labels ∧
        RecutLabelledCore profiles R.shore R.pool (cluster R.retained) R.side q
          R.cell R.extra R.h profileError O El labels) →
      ∃ (start : Side R.side false), ∃ O El labels, ready start O El labels ∧
        AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
          (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
          profiles O El labels R.cell R.extra R.h κ tol profileError) →
    SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
      κ tol profileError β θmin θ₀ δ (k := k) (z := z) (paletteSizes := paletteSizes) := by
  intro q J profiles shore E base N low balanced colour P hDegrees hCertificate hSample hClean
  have hWithPools := FixedDensityRecut.clean_sampled_palette_labelling (Labels := Labels) (T := T)
    κ tol profileError emb profile _ special low θ (β/2) R P group hClean hSample hq
  obtain ⟨start,core,seed,π,blocks,labels,hLeast,hAvg,hCore,hSpan,hFine,hCoarse,
    hOrd,hSpecial,hCapacity,hBlocks,hLabels,hPools⟩ := hWithPools
  let M' := M.addCopies (MultiGraph.ofSimpleGraph
    (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
  let role := exteriorPaletteRole (shore false) (shore true) low (rextPreferredSide M' shore)
  let weight := exteriorSpecialPaletteBoundaryWeight M' role special ⌈θ*k/2^16⌉₊
  have hNonneg (x : W) : 0 ≤ weight (emb x) :=
    exteriorSpecialPaletteBoundaryWeight_nonneg M' role special _ _
  have hMass : (∑ x : W, weight (emb x)) ≤ 4+(z:ℝ) := by
    rw [← sum_map]
    have hCount : ((special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)).card:ℝ) ≤ z := by
      exact_mod_cast (card_filter_le _ _).trans hz
    exact (exteriorSpecialPaletteBoundaryWeight_mass M' role special _ _).trans
      (add_le_add (le_refl (4:ℝ)) hCount)
  have hBoundary : (∑ x ∈ cluster R.retained start, weight (emb x)) ≤ (4+(z:ℝ))/R.h := by
    have hAmbient := hAvg
    change (∑ x ∈ (cluster R.retained start).map emb, weight x) ≤
      (4+(z:ℝ))/Fintype.card (Side R.side false) at hAmbient
    simpa only [sum_map,R.side_card false] using hAmbient
  exact ⟨hDegrees,θ,low,balanced,colour,k₁,k₂,P,hSizes,hCertificate,
    hNonneg,hMass,start,core,seed,π,blocks,labels,hLeast,hAvg,hCore,hSpan,hFine,hCoarse,
      hOrd,hSpecial,hCapacity,hBlocks,hLabels,hBoundary,hPools⟩

set_option maxHeartbeats 900000 in
/-- Start with the ambient exterior and its simple bipartite core,
then recut, choose palettes and a boundary, and clean the anchored walk
on those same sampled cells. The digraph used for cleaning is the
restriction of the ambient simple core along its given embedding. -/
theorem exists_sampled_anchored_recut
    (ν τ α densityCut θMax : ℝ) (kMin f cellMin bClean bOther z : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ tol εMax profileError β θ₀ C degreeRate profileRate : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol) (hεMax : 0 < εMax)
    (hProfile : 0 < profileError) (hProfileOne : profileError ≤ 1)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hProfileRate : 0 ≤ profileRate) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ ε δ cap : ℝ, 0 < ε ∧ ε ≤ εMax ∧ 0 < δ ∧ 0 < cap ∧
    ∃ N K Nk : ℕ, 0 < K ∧
    ∀ {W : Type u} {V : Type*} {X : Type v} [Fintype W] [Fintype V] [Fintype X]
      (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V)
      (profile : X → Finset V) (group : Fin q → Fin 7),
      let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
      let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
      N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
      (∀ bit, Fintype.card (Side side bit) = m₀) →
      (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
      BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
      (Fintype.card X:ℝ) ≤ profileRate*k → Function.Surjective group →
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
          kMin K f q L minCell bOther m₀,
        SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
          κ tol profileError β θmin θ₀ δ (k := k) (z := z) := by
  intro L q θmin
  let cells := max 2 cellMin
  have hRecutFull :=
    exists_labelled_cleaned_recut_at_fixed_density.{u,v}
      ν τ α densityCut θMax kMin f cells bClean bOther Labels T κ tol εMax profileError
      hν hα hαOne hντ hτα hd hdν hdα hθMax hf hbClean hbOther hκ hκOne htol hεMax
  dsimp only at hRecutFull
  obtain ⟨ε,hε,hεUpper,N,K,hK,hRecut⟩ := hRecutFull
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  obtain ⟨δ,cap,hδ,hCap,Nk,hPalette⟩ :=
    exists_ambient_palettes_of_fixed_density_recut K q L bOther z hK hq
      β θ₀ C degreeRate profileRate profileError hβ hβOne hθ hθβ
      hC hDegreeRate hProfileRate hProfile hProfileOne
  refine ⟨ε,δ,cap,hε,hεUpper,hδ,hCap,N,K,Nk,hK,?_⟩
  intro W V X _ _ _ emb H _ M side m₀ k a special profile group D A
    hN hNk ha hSides hCross hExp hDeg hk hHost hProfileCount hGroup hEven hRegular
    hSmall hColour hOld hz
  have hSideMap {x : W} {b : Bool} (hx : emb x ∈ A b) : side x = b := by
    obtain ⟨y,hy,hyx⟩ := mem_map.mp hx
    exact (emb.injective hyx) ▸ (mem_filter.mp hy).2
  have hCrossD (x y : W) (hxy : D.Adj x y) : side y = !side x := by
    rcases hCross (emb x) (emb y) hxy with h | h
    · rw [hSideMap h.1,hSideMap h.2]
      rfl
    · rw [hSideMap h.1,hSideMap h.2]
      rfl
  obtain ⟨I,hI,minCell,hMin,R,hClean⟩ :=
    hRecut D side m₀ hN hSides hCrossD (fun x y hxy => (show H.Adj (emb x) (emb y) from hxy).symm) hExp hDeg
  let _ := hI
  obtain ⟨hDegrees,θ,low,balanced,colour,k₁,k₂,P,hCertificate,hSample⟩ :=
    hPalette R emb M H special a profile group hNk ha
      ((le_max_left _ _).trans hMin) hk hHost hProfileCount hGroup hCross hEven
      hRegular hSmall hColour hOld hz
  exact ⟨I,hI,minCell,(le_max_right _ _).trans hMin,R,
    R.sampled_anchored_of_palettes emb H M special profile group κ tol profileError β θmin θ₀ δ θ
      hz hq trivial low balanced colour P hDegrees hCertificate hSample (hClean _)⟩

/-- Select a fixed-size sample on the given recut and carry both
sizes through the anchored walk and label-preserving cleaning. -/
theorem exists_ambient_anchored_recut_with_sizes
    (K f L bOther z : ℕ) (hK : 0 < K)
    (Labels T : Type*) [Fintype Labels] [Fintype T]
    (hq : 0 < Fintype.card (Labels × Fin f × T))
    (κ tol β θ₀ C degreeRate profileRate ε δ : ℝ) (hδ : 0 < δ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hProfileRate : 0 ≤ profileRate)
    (hε : 0 < ε) (hεOne : ε ≤ 1) :
    let q := Fintype.card (Labels × Fin f × T)
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    let J := ExpandedCycleVisit × Fin (2*(L+1))
    ∃ cap : ℝ, 0 < cap ∧ ∃ N : ℕ,
    ∀ {W V I X : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
      {D : Digraph W} {side : W → Bool} {ν τ α d regε θMax : ℝ}
      {kMin cellMin m₀ k k₁ k₂ : ℕ}
      (R : FixedDensityRecut (I := I) D side ν τ α d regε θMax kMin K f q L cellMin bOther m₀)
      (emb : W ↪ V) (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (special : Finset V) (a : ℕ) (profile : X → Finset V) (group : Fin q → Fin 7),
      let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
      ExteriorPaletteSizes q k k₁ k₂ (β/2) θmin δ → N ≤ k → (a:ℝ) ≤ cap*k → 2 ≤ cellMin →
      (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
      (Fintype.card X:ℝ) ≤ profileRate*k → Function.Surjective group →
      (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
      Even (Fintype.card V) →
      (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
      (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
      (∀ x ∉ A false ∪ A true, x ∉ special →
        β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
        (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
          β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
            ((M.neighboursInto (A true) x).card:ℝ))) →
      special.card ≤ z →
      let profiles (j : X) := (univ : Finset W).filter (fun v => emb v ∈ profile j)
      (∀ (ready : Side R.side false → (I → Fin q × J → Finset W) →
          (Bool → Fin q → Finset W) → (Bool → Fin q → Finset W) → Prop),
        (∃ start O El labels, ready start O El labels ∧
          RecutLabelledCore profiles R.shore R.pool (cluster R.retained) R.side q
            R.cell R.extra R.h ε O El labels) →
        ∃ (start : Side R.side false), ∃ O El labels, ready start O El labels ∧
          AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
            (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
            profiles O El labels R.cell R.extra R.h κ tol ε) →
      SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
        κ tol ε β θmin θ₀ δ (k := k) (z := z)
        (paletteSizes := fun s₁ s₂ => s₁ = k₁ ∧ s₂ = k₂) := by
  intro q θmin J
  obtain ⟨cap,hCap,N,hHost⟩ := exists_ambient_palettes_of_fixed_density_recut_with_sizes
    K q L bOther z hK hq β θ₀ C degreeRate profileRate ε δ hδ
    hβ hβOne hθ hθβ hC hDegreeRate hProfileRate hε hεOne
  refine ⟨cap,hCap,N,?_⟩
  intro W V I X _ _ _ _ D side ν τ α d regε θMax kMin cellMin m₀ k k₁ k₂ R emb M H _
    special a profile group A hSizes hN ha hCell hk hBound hCount hGroup
    hCross hEven hReg hDegree hColour hOrd hSpecial profiles hClean
  obtain ⟨hDegrees,θ,low,balanced,colour,P,hPalette,hLabels⟩ :=
    hHost R emb M H special a profile group hSizes hN ha hCell hk hBound hCount
      hGroup hCross hEven hReg hDegree hColour hOrd hSpecial
  exact R.sampled_anchored_of_palettes emb H M special profile group κ tol ε β θmin θ₀ δ θ
    hSpecial hq (And.intro rfl rfl) low balanced colour P hDegrees hPalette hLabels hClean

end OverfullWork.ChenShan.ExpandedCycleVisit
