module

public import OverfullWork.ChenShanUniformAbsorberRounds
public import OverfullWork.ChenShanRecutSpecialPaths
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- Special paths using the two exact round counts of the original
recut, together with the exterior remainder and the absorber setup. -/
def RecutSpecialPathsWithRounds
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
    (εFinal d₀ ρ ξ : ℝ) : Prop :=
  ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ,
    RecutSpecialPaths (T := T) emb H M R (k := k) rounds.r₃ rounds.rDiamond εFinal d₀

set_option maxHeartbeats 1200000 in
/-- Choose the special-path thresholds after the regularity bound and
round fraction, and before taking the recut of the original host. -/
theorem exists_sampled_recut_special_paths_from_host
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z g : ℕ)
    (T : Type) [Fintype T] [Nonempty T]
    (β θ₀ C degreeRate ηMax d₀ εFinal εFine ρ : ℝ) (hρ : 0 < ρ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax)
    (hFinal : 0 < εFinal) (hFinalOne : εFinal ≤ 1)
    (hSeven : 7 ∣ f) (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1) (hρSmall : ρ ≤ d₀^2/2048)
    (hCoarseError : εFinal ≤ d₀/64)
    (hFineScale : max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine) (hFineError : εFine ≤ d₀/64)
    (hReducedDensity : 512 ≤ d₀^2*((f*(kMin*3):ℕ):ℝ))
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40)
    (ξCap : ℕ → {x : ℝ // 0 < x} := fun _ => ⟨1, by norm_num⟩)
    (extraCell : ℕ → ℝ → ℕ := fun _ _ => 0) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Unit × Fin f × T)
    ∃ Hmin : ℕ, 0 < Hmin ∧
      let lower := max (max kMin (2*Hmin)) (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
      ∃ θMax ε ξ cap : ℝ,
        0 < ε ∧ 0 < ξ ∧ 0 < cap ∧
        ∃ N K Nk : ℕ, 0 < K ∧ ξ ≤ (ξCap K).val ∧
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
            ∃ minCell ≥ max cellMin (extraCell K ξ),
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              (max lower (coarsePaletteClusterThreshold ρ α (β/2) (θ₀/(2^16*((z:ℝ)+1))^z))) K f q L minCell bOther m₀,
            k ≤ 2*R.m ∧
            RecutSpecialPathsWithRounds (T := T) emb H M R εFinal d₀ ρ ξ (k := k) (g := g) := by
  intro L q
  have hPlan (K : ℕ) (ξ : ℝ) (hK : 0 < K) (hξ : 0 < ξ) :=
    exists_uniform_recut_special_paths.{u,v,u} K f L g T d₀ ρ ξ hK hf hSeven
      hd₀ hd₀One hρ hξ hρSmall
  choose δ threshold hδ hThreshold hPaths using hPlan
  let target (K : ℕ) (ξ : ℝ) :=
    if h : 0 < K ∧ 0 < ξ then max ⌈2048/d₀^2⌉₊ ⌈threshold K ξ h.1 h.2⌉₊ else 0
  let extra (K : ℕ) (ξ : ℝ) := max (extraCell K ξ) (target K ξ)
  obtain ⟨Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,group,hK,hξCap,hCanonical,hHost⟩ :=
    exists_sampled_recut_matching_families_with_rounds.{u,v}
      ν τ α densityCut kMin f cellMin bClean bOther z g Unit T
      β θ₀ C degreeRate ηMax d₀ εFinal ρ hρ
      hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther
      hβ hβOne hθ hθβ hC hDegreeRate hηMax hFinal hFinalOne hSeven hFloor
      (ξCap := ξCap) (extraCell := extra)
  let budget := δ K ξ hK hξ
  have hBudget : 0 < budget := hδ K ξ hK hξ
  let cap' := min cap (min (1/6) (budget/4))
  let B := 2*(bOther*(12*K*q*(2*(L+1))))
  let deletionCut := max (4*B) (max (⌈12*(B:ℝ)/α⌉₊+1) ⌈4*(B:ℝ)/budget⌉₊)
  refine ⟨Hmin,hHmin,θMax,ε,ξ,cap',hε,hξ,lt_min hCap (lt_min (by norm_num) (by positivity)),
    max N deletionCut,K,Nk,hK,hξCap,?_⟩
  intro W V _ _ _ emb H _ M side m₀ k a special D A
    hm₀ hk ha hSides hCross hExp hMin hUpper hHostSize hEven hRegular hCore hColour hRows hz
  have hNatCut := (le_max_right N deletionCut).trans hm₀
  have hFour : 4*B ≤ m₀ := (le_max_left _ _).trans hNatCut
  have ha' : (a:ℝ) ≤ cap*k :=
    ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  obtain ⟨I,hI,minCell,hCell,R,hMatch⟩ := hHost emb H M side m₀ k a special
    ((le_max_left _ _).trans hm₀) hk ha' hSides hCross hExp hMin hUpper hHostSize hEven
      hRegular hCore hColour hRows hz
  let _ := hI
  have hExt : extra K ξ ≤ minCell := (le_max_right _ _).trans hCell
  have hCuts : max ⌈2048/d₀^2⌉₊ ⌈threshold K ξ hK hξ⌉₊ ≤ minCell := by
    have hTarget : target K ξ ≤ minCell := (le_max_right _ _).trans hExt
    simpa only [target,dite_eq_left (show 0 < K ∧ 0 < ξ from ⟨hK,hξ⟩)] using hTarget
  have hLarge : 2048 ≤ d₀^2*(minCell:ℝ) := by
    have h := (Nat.le_ceil (2048/d₀^2)).trans
      (show (⌈2048/d₀^2⌉₊:ℝ) ≤ minCell by exact_mod_cast (le_max_left _ _).trans hCuts)
    nlinarith only [(div_le_iff₀ (by positivity : 0 < d₀^2)).mp h]
  have hThreshold' : threshold K ξ hK hξ ≤ (minCell:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hCuts)
  let Y := (R.del false ∪ R.del true).map emb
  obtain ⟨_,_,hY,_,_,hPartition⟩ := R.ambient_partition emb
  have hACard : (A false).card = m₀ := by
    rw [show A false = _ from rfl,card_map,← Fintype.card_subtype]
    exact hSides false
  have hHalfNat : m₀ ≤ 2*R.m := by
    have he := card_sdiff_add_card_inter (A false) Y
    rw [hACard,(hPartition false).2.1] at he
    have hle : (A false ∩ Y).card ≤ B :=
      (card_le_card inter_subset_right).trans hY
    omega
  have hHalf : (m₀:ℝ) ≤ 2*R.m := by exact_mod_cast hHalfNat
  have hMinA : (a:ℝ) ≤ (1/6:ℝ)*k :=
    ha.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (Nat.cast_nonneg _))
  have hOne : 0 < m₀ := by
    have hs := ((le_max_left _ _).trans (le_max_right (4*B) _)).trans hNatCut
    omega
  obtain ⟨hKPos,hKLow,hKUpper⟩ := R.absorber_degree_range emb H M hOne hα hSides hMin
    hRegular (by linarith only [hMinA,Nat.cast_nonneg (α := ℝ) k]) hFour hCross hCore
  have hDropN : ⌈12*(B:ℝ)/α⌉₊+1 ≤ m₀ := ((le_max_left _ _).trans (le_max_right (4*B) _)).trans hNatCut
  have hDrop : 12*(B:ℝ) < α*m₀ := by
    have he := (Nat.le_ceil (12*(B:ℝ)/α)).trans_lt
      (show (⌈12*(B:ℝ)/α⌉₊:ℝ) < m₀ by exact_mod_cast (show ⌈12*(B:ℝ)/α⌉₊ < m₀ by omega))
    exact (by nlinarith only [(div_lt_iff₀ hα).mp he])
  have hCapSlack : 3*(a+Y.card) < k := by
    have hDel : (Y.card:ℝ) ≤ B := by exact_mod_cast hY
    have hComparison := mul_le_mul_of_nonneg_left hHalf hα.le
    exact_mod_cast (show 3*((a:ℝ)+Y.card) < k by
      linarith only [hDel,hMinA,hKLow,hComparison,hDrop])
  have hDropBound : (B:ℝ) ≤ budget*R.m/2 := by
    have hceil : ⌈4*(B:ℝ)/budget⌉₊ ≤ m₀ :=
      ((le_max_right _ _).trans (le_max_right (4*B) _)).trans hNatCut
    have he : 4*(B:ℝ)/budget ≤ m₀ :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hh := mul_le_mul_of_nonneg_left hHalf hBudget.le
    nlinarith only [(div_le_iff₀ hBudget).mp he,hh]
  have hSupport x y (hxy : H.Adj x y) : x ∈ A false ∪ A true ∧ y ∈ A false ∪ A true := by
    rcases hCross x y hxy with h | h
    · exact ⟨mem_union_left _ h.1,mem_union_right _ h.2⟩
    · exact ⟨mem_union_right _ h.1,mem_union_left _ h.2⟩
  have hExterior := R.exterior_cap_fits_target_budget emb H M k a budget hBudget
    hRegular hSupport hCore hColour hCapSlack (by exact_mod_cast hKUpper)
    (ha.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (Nat.cast_nonneg _))) hDropBound
  obtain ⟨rounds,hIntervals⟩ := hMatch.exists_matching_intervals emb H M special R group
    β _ εFinal d₀ ρ ξ hf hSeven hCanonical
  refine ⟨I,hI,minCell,max_le ((le_max_left _ _).trans hCell)
    ((le_max_left _ _).trans hExt),R,hKUpper,rounds,?_⟩
  apply hPaths K ξ hK hξ emb H M R group εFinal εFine hFinal.le hCoarseError hFineScale
    hFineError ?_ hLarge hThreshold' hExterior rounds hIntervals
  apply hReducedDensity.trans
  gcongr
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

end OverfullWork.ChenShan.ExpandedCycleVisit
