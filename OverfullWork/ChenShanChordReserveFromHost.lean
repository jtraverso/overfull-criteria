module

public import OverfullWork.ChenShanSpecialPathsFromHost
public import OverfullWork.ChenShanChordRecutScales
public import OverfullWork.ChenShanChordAndReplacementReserves
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- The same witnesses carry the exterior palettes, the chord reserve,
and the three families of equivalent paths. -/
def RecutSpecialPathsWithChord
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax d₀ : ℝ} {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
    (param : ChordReserveParameters (d₀/2)) (εFinal ξ : ℝ) : Prop :=
  let mB := R.m/(3*R.h*f)
  ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g mB param.ρ ξ,
  ∃ paths : RecutSpecialPathRealization emb H M R k rounds.r₃ rounds.rDiamond εFinal d₀,
    RecutChordOnCore param paths.finePaths paths.coarsePaths (paths.reserve 0)
      (mB/(4*(2*(L+1)))) rounds.r₁ rounds.r₂ rounds.r

set_option maxHeartbeats 2600000 in
/-- Start at the original host, choose the chord margins before the
recut, and construct the chord reserve and all three replacements on
the same palette paths. -/
theorem exists_sampled_recut_chord_reserve_from_host
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z g : ℕ)
    (T : Type) [Fintype T] [Nonempty T]
    (β θ₀ C degreeRate ηMax d₀ ηBMax ρMax : ℝ) (hηB : 0 < ηBMax)
    (hρMax : 0 < ρMax) (hρSmall : ρMax ≤ d₀^2/2048)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax)
    (hSeven : 7 ∣ f) (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (hReducedDensity : 512 ≤ d₀^2*((f*(kMin*3):ℕ):ℝ))
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40)
    (extraCell : ℕ → ℕ := fun _ => 0) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Unit × Fin f × T)
    ∃ param : ChordReserveParameters (d₀/2),
      param.ρ = chordReserveBaseDensity (d₀/2) ρMax
        (paletteReplacementFraction (d₀/2)) (4*(2*(L+1))) ∧
      param.ηB ≤ ηBMax ∧ param.ηB ≤ param.ρ/1024 ∧
      ∃ εFinal : ℝ, 0 < εFinal ∧
      ∃ Hmin : ℕ, 0 < Hmin ∧
        let lower := max (max kMin (2*Hmin)) (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
        ∃ θMax ε ξ cap : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < cap ∧
        ∃ N K Nk : ℕ,
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [Nonempty V]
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
            ∃ minCell ≥ cellMin, extraCell K ≤ minCell ∧
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              (max lower (coarsePaletteClusterThreshold param.ρ α (β/2) (θ₀/(2^16*((z:ℝ)+1))^z))) K f q L minCell bOther m₀,
            k ≤ 2*R.m ∧
            RecutSpecialPathsWithChord (T := T) emb H M R param εFinal ξ (k := k) (g := g) := by
  intro L q
  let refinement := Fintype.card T
  let visits := 2*(L+1)
  let tMax (K : ℕ) := 3*f*K
  let tests (K : ℕ) := (refinement+1+visits)*tMax K
  let chordSize (K : ℕ) := 2*((tMax K*visits:ℕ):ℝ)
  let splitRate (K : ℕ) := 1/(C*(tMax K:ℝ)*((max refinement visits:ℕ):ℝ))
  have hRef : 0 < refinement := Fintype.card_pos
  have hVisits : 0 < visits := by dsimp [visits]; positivity
  have htMax (K : ℕ) (hK : 0 < K) : 0 < tMax K := by dsimp [tMax]; positivity
  have hTests (K : ℕ) (hK : 0 < K) : 0 < tests K :=
    Nat.mul_pos (by omega) (htMax K hK)
  have hChordSize (K : ℕ) (hK : 0 < K) : 0 < chordSize K := by
    have ht := htMax K hK
    dsimp only [chordSize]
    positivity
  have hRate (K : ℕ) (hK : 0 < K) : 0 < splitRate K := by
    have ht := htMax K hK
    have hi : 0 < max refinement visits := hRef.trans_le (le_max_left _ _)
    dsimp only [splitRate]
    positivity
  obtain ⟨param,hρEq,hρBound,hηBound,hηSmall,hNumerical⟩ := exists_chord_margins_on_fixed_density_recut.{u,u}
    d₀ ρMax ηBMax f L g refinement hd₀ hd₀One hρMax hηB hf hRef hSeven
  obtain ⟨δ,hδ,cellFloor,hChord⟩ :=
    exists_recut_chord_and_replacement_reserves.{u,v,u} d₀ hd₀ hd₀One param
  have hChordAt (K : ℕ) (hK : 0 < K) := hChord (chordSize K) (hChordSize K hK)
  choose baseMin walkMin hChordK using hChordAt
  have hSplitAt (K : ℕ) (hK : 0 < K) :=
    hChordK K hK (tests K) (splitRate K) (hTests K hK) (hRate K hK)
  choose hostMin hBuild using hSplitAt
  choose ξMax hξMax hNumberChoice using hNumerical
  have hNumbersAt (K : ℕ) (hK : 0 < K) :=
    hNumberChoice K hK (baseMin K hK) (max 1 (walkMin K hK)) (max cellFloor (hostMin K hK))
  choose cellCut hNumbers using hNumbersAt
  let ξCap (K : ℕ) : {x : ℝ // 0 < x} :=
    if h : 0 < K then ⟨ξMax K h,hξMax K h⟩ else ⟨1,by norm_num⟩
  let extra (K : ℕ) (_ξ : ℝ) := max (extraCell K) (if h : 0 < K then cellCut K h else 0)
  let εFine := min (d₀/64) (δ/4)
  let scale := max (2:ℝ) (refinement:ℝ)
  let εFinal := εFine/scale
  have hFine : 0 < εFine := lt_min (by positivity) (by positivity)
  have hScale : 0 < scale := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  have hFinal : 0 < εFinal := div_pos hFine hScale
  have hScaleEq : scale*εFinal = εFine := by dsimp only [εFinal]; field_simp
  have hFinalScale : max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine := by
    apply max_le
    · exact (mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) (refinement:ℝ)) hFinal.le).trans_eq hScaleEq
    · exact (mul_le_mul_of_nonneg_right (le_max_right (2:ℝ) (refinement:ℝ)) hFinal.le).trans_eq hScaleEq
  have hFineD : εFine ≤ d₀/64 := min_le_left _ _
  have hFinalD : εFinal ≤ d₀/64 := by
    have hTwo := (le_max_left (2*εFinal) _).trans hFinalScale
    linarith only [hTwo,hFineD,hFinal]
  obtain ⟨Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,hK,hξCap,hHost⟩ :=
    exists_sampled_recut_special_paths_from_host.{u,v}
      ν τ α densityCut kMin f cellMin bClean bOther z g T
      β θ₀ C degreeRate ηMax d₀ εFinal εFine param.ρ param.rho_pos
      hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther hβ hβOne hθ hθβ hC hDegreeRate hηMax
      hFinal (by linarith only [hFinalD,hd₀One]) hSeven hd₀ hd₀One (hρBound.trans hρSmall) hFinalD
      hFinalScale hFineD hReducedDensity hFloor (ξCap := ξCap) (extraCell := extra)
  refine ⟨param,hρEq,hηBound,hηSmall,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,?_⟩
  intro W V _ _ _ emb H _ M side m₀ k a special D A
    hm₀ hk ha hSides hCross hExp hMin hUpper hHostSize hEven hRegular hCore hColour hRows hz
  obtain ⟨I,hI,minCell,hCell,R,hkCore,rounds,⟨paths⟩⟩ :=
    hHost emb H M side m₀ k a special hm₀ hk ha hSides hCross hExp hMin hUpper hHostSize
      hEven hRegular hCore hColour hRows hz
  let _ := hI
  have hExtra : extra K ξ ≤ minCell := (le_max_right cellMin (extra K ξ)).trans hCell
  have hExtraCell : extraCell K ≤ minCell := (le_max_left _ _).trans hExtra
  have hCut : cellCut K hK ≤ minCell := by
    have h := (le_max_right (extraCell K) _).trans hExtra
    simpa only [dite_eq_left hK] using h
  have hRound : ξ ≤ ξMax K hK := by simpa only [ξCap,dite_eq_left hK] using hξCap
  have hq : q = f*refinement := by simp [q,refinement]
  obtain ⟨ht,htBound,hFineWidth,hCoarseWidth,hBase,hWalk,hFineMin,hSizeB,hSizeF,hSizeCore,
    hSizeWalk,⟨margins⟩⟩ := hNumbers K hK R hq hCut ξ hRound rounds
  let t := Fintype.card (Copy (Fin f) I)
  let mB := R.m/(3*R.h*f)
  let m := mB/(4*visits)
  let nF := mB/refinement
  have hHostCore : (Fintype.card V:ℝ) ≤ C*((t:ℝ)*mB) := by
    have hEq : 2*(R.m:ℝ) = (t:ℝ)*mB := by exact_mod_cast hSizeCore
    have hCoreR : (k:ℝ) ≤ 2*(R.m:ℝ) := by exact_mod_cast hkCore
    rw [←hEq]
    exact hHostSize.trans (mul_le_mul_of_nonneg_left hCoreR hC.le)
  have hRowSize : mB = visits*(4*m) := hSizeB.trans (by ring)
  obtain ⟨_,_,hCount,hMassF,hMassC⟩ := chord_recut_sampling_sizes (tMax K) refinement visits
    t mB nF (4*m) (Fintype.card V) C hC (htMax K hK) hRef hVisits htBound hSizeF hRowSize hHostCore
  have hLen : 2*((t*visits:ℕ):ℝ) ≤ chordSize K := by
    dsimp only [chordSize]
    have h : t*visits ≤ tMax K*visits := Nat.mul_le_mul_right _ htBound
    gcongr
  have hFinite : hostMin K hK ≤ Fintype.card V := by
    have hp : 0 < f*(2*(t/(2*f))) := hFineWidth.symm ▸ ht
    let i : Fin refinement × Fin (f*(2*(t/(2*f)))) := (⟨0,hRef⟩,⟨0,hp⟩)
    exact ((le_max_right cellFloor _).trans hFineMin).trans
      ((paths.fine.cluster_size i).symm.trans_le (card_le_univ _))
  have hFineFloor : cellFloor ≤ nF := (le_max_left _ _).trans hFineMin
  have hBaseFloor : cellFloor ≤ mB := by
    change mB = refinement*nF at hSizeF
    rw [hSizeF]
    exact hFineFloor.trans (Nat.le_mul_of_pos_left _ hRef)
  have hmPos : 0 < m := (le_max_left 1 _).trans hWalk
  have hWalkFloor : walkMin K hK ≤ 4*m :=
    ((le_max_right 1 _).trans hWalk).trans (Nat.le_mul_of_pos_left _ (by decide))
  let retained := (R.shore false).map emb ∪ (R.shore true).map emb
  let Z := retainedᶜ
  let e : retained = Zᶜ := (compl_compl retained).symm
  have hAbsorber : RecutPathsAbsorber (T := T) emb (D := retainedDigraph (H.comap emb)) R
      (paletteInputCastCore e paths.fine).clusters (paletteInputCastCore e paths.coarse).clusters
      (paths.reserve 0) εFinal d₀ := by
    exact (congrArg₂
      (fun F C => RecutPathsAbsorber (T := T) emb (D := retainedDigraph (H.comap emb)) R
        F C (paths.reserve 0) εFinal d₀)
      (paletteInputCastCore_clusters e paths.fine)
      (paletteInputCastCore_clusters e paths.coarse)).mpr paths.absorber
  refine ⟨I,hI,minCell,(le_max_left _ _).trans hCell,hExtraCell,R,hkCore,rounds,paths,?_⟩
  exact hBuild K hK emb R Z (paletteWitnessCastCore e paths.finePaths)
    (paletteWitnessCastCore e paths.coarsePaths) (paths.reserve 0) εFinal εFine m
    rounds.r₁ rounds.r₂ rounds.r hFinal.le (by linarith only [hFinalD,hd₀]) hFinalScale
    (min_le_right _ _) (by simpa only [hFineWidth,hCoarseWidth] using hCount) hLen hFinite
    hMassF (by simpa only [visits,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hMassC)
    hFineFloor hBaseFloor hBase hWalkFloor hmPos hRowSize margins rfl rfl hAbsorber

end OverfullWork.ChenShan.ExpandedCycleVisit
