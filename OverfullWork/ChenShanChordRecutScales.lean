module

public import OverfullWork.ChenShanRecutSpecialFactorTargets
public import OverfullWork.ChenShanChordParameterChoice
public import OverfullWork.ChenShanResidualSpecialFactors
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

/-- The modulus of the retained recut makes each walk row divisible
into four equal parts. A single lower bound on the recut cell size
pays the coarse, fine, and walk cutoffs. -/
theorem FixedDensityRecut.chord_reserve_scales
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {side : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ refinement : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f (f*refinement) L cellMin bOther m₀)
    (hf : 0 < f) (hRef : 0 < refinement) (hSeven : 7 ∣ f)
    (baseMin walkMin fineMin : ℕ)
    (hSize : max baseMin (max (4*(2*(L+1))*walkMin) (refinement*fineMin)) ≤ cellMin) :
    let t := Fintype.card (Copy (Fin f) I)
    let v := 2*(L+1)
    let mB := R.m/(3*R.h*f)
    let nF := mB/refinement
    let m := mB/(4*v)
    0 < t ∧ t ≤ 3*f*K ∧ mB = (4*v)*m ∧ mB = refinement*nF ∧
      2*R.m = t*mB ∧ 2*R.m = (t*v)*(4*m) ∧
      baseMin ≤ mB ∧ walkMin ≤ m ∧ fineMin ≤ nF := by
  intro t v mB nF m
  obtain ⟨ht,hT,hCell,hCore⟩ := R.special_factor_dimensions hf (Nat.mul_pos hf hRef)
    (dvd_mul_right f refinement)
  obtain ⟨_,_,_,hFine,_,_,_⟩ := R.special_factor_partition_scales hf hRef hSeven
  have hDivF : refinement ∣ mB := ⟨_,hFine⟩
  obtain ⟨j,hj⟩ := R.modulus
  have hMass : R.m = (3*R.h*f)*((4*v)*(refinement*(bOther*j))) := by
    calc
      R.m = bOther*(12*R.h*(f*refinement)*(2*(L+1)))*j := hj
      _ = _ := by dsimp only [v]; ring
  have hmB : mB = (4*v)*(refinement*(bOther*j)) := by
    dsimp only [mB]
    rw [hMass,Nat.mul_div_cancel_left _ (by have := R.h_pos; positivity)]
  have hWalk : mB = (4*v)*m := (Nat.mul_div_cancel' (show 4*v ∣ mB from ⟨_,hmB⟩)).symm
  have hFine' : mB = refinement*nF := (Nat.mul_div_cancel' hDivF).symm
  have hN := hSize.trans hCell
  refine ⟨ht,hT,hWalk,hFine',hCore,?_,(le_max_left _ _).trans hN,?_,?_⟩
  · change 2*R.m = t*mB at hCore
    rw [hCore,hWalk]
    ring
  · have he := ((le_max_left _ _).trans (le_max_right baseMin _)).trans hN
    change (4*v)*walkMin ≤ mB at he
    rw [hWalk] at he
    exact (Nat.le_of_mul_le_mul_left he (by dsimp [v]; positivity))
  · have he := ((le_max_right _ _).trans (le_max_right baseMin _)).trans hN
    change refinement*fineMin ≤ mB at he
    rw [hFine'] at he
    exact Nat.le_of_mul_le_mul_left he hRef

/-- A bound on the regularity order supplies a bound on all sampling
tests. The same calculation gives a common positive lower fraction
for the fine clusters and the walk rows in the ambient vertex set. -/
theorem chord_recut_sampling_sizes (T refinement visits t mB nF mW host : ℕ)
    (C : ℝ) (hC : 0 < C) (hT : 0 < T) (hRef : 0 < refinement)
    (hVisits : 0 < visits) (ht : t ≤ T)
    (hFine : mB = refinement*nF) (hWalk : mB = visits*mW)
    (hHost : (host:ℝ) ≤ C*((t:ℝ)*mB)) :
    let tests := (refinement+1+visits)*T
    let β := 1/(C*(T:ℝ)*((max refinement visits:ℕ):ℝ))
    0 < tests ∧ 0 < β ∧
      refinement*t+t+t*visits ≤ tests ∧
      β*host ≤ nF ∧ β*host*((visits:ℝ)) ≤ mB := by
  intro tests β
  have hPos : 0 < max refinement visits := hRef.trans_le (le_max_left _ _)
  have hTR : (0:ℝ) < T := by exact_mod_cast hT
  have hMax : (0:ℝ) < max refinement visits := by exact_mod_cast hPos
  have hDen : 0 < C*(T:ℝ)*((max refinement visits:ℕ):ℝ) := by positivity
  have hT' : (t:ℝ) ≤ T := by exact_mod_cast ht
  have hU : (host:ℝ) ≤ C*((T:ℝ)*mB) :=
    hHost.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT' (Nat.cast_nonneg _)) hC.le)
  have hFrac : β*(host:ℝ) ≤ (mB:ℝ)/((max refinement visits:ℕ):ℝ) := by
    dsimp only [β]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hDen).mpr
    have he : (mB:ℝ)/((max refinement visits:ℕ):ℝ)*(C*(T:ℝ)*((max refinement visits:ℕ):ℝ)) =
        C*((T:ℝ)*mB) := by field_simp
    rwa [he]
  have hF : (mB:ℝ) = (refinement:ℝ)*nF := by exact_mod_cast hFine
  have hW : (mB:ℝ) = (visits:ℝ)*mW := by exact_mod_cast hWalk
  have hFine' : (mB:ℝ)/((max refinement visits:ℕ):ℝ) ≤ nF := by
    apply (div_le_iff₀ hMax).mpr
    rw [hF,mul_comm (refinement:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left refinement visits) (Nat.cast_nonneg _)
  have hWalk' : (mB:ℝ)/((max refinement visits:ℕ):ℝ) ≤ mW := by
    apply (div_le_iff₀ hMax).mpr
    rw [hW,mul_comm (visits:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right refinement visits) (Nat.cast_nonneg _)
  refine ⟨Nat.mul_pos (by omega) hT,by dsimp only [β]; positivity,?_,hFrac.trans hFine',?_⟩
  · calc
      _ = (refinement+1+visits)*t := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  · rw [hW,mul_comm (β*(host:ℝ))]
    exact mul_le_mul_of_nonneg_left (hFrac.trans hWalk') (Nat.cast_nonneg _)

universe u v

/-- The base coefficient can be fixed before regularity. Once a bound
on the number of clusters is known, the common round cap and the
single cell cutoff certify all inequalities on the actual recut. -/
theorem exists_chord_margins_on_fixed_density_recut
    (d₀ ρMax ηBMax : ℝ) (f L g refinement : ℕ)
    (hd : 0 < d₀) (hdOne : d₀ ≤ 1) (hρ : 0 < ρMax) (hη : 0 < ηBMax)
    (hf : 0 < f) (hRef : 0 < refinement) (hSeven : 7 ∣ f) :
    let γ := paletteReplacementFraction (d₀/2)
    ∃ P : ChordReserveParameters (d₀/2),
      P.ρ = chordReserveBaseDensity (d₀/2) ρMax γ (4*(2*(L+1))) ∧ P.ρ ≤ ρMax ∧
      P.ηB ≤ ηBMax ∧ P.ηB ≤ P.ρ/1024 ∧
      ∀ (K : ℕ), 0 < K → ∃ ξMax : ℝ, 0 < ξMax ∧
        ∀ baseMin walkMin fineMin : ℕ, ∃ cutoff : ℕ,
        ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] {D : Digraph V} {side : V → Bool}
          {ν τ α d ε θMax : ℝ} {kMin q cellMin bOther m₀ : ℕ}
          (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L
            cellMin bOther m₀),
          let t := Fintype.card (Copy (Fin f) I)
          let mB := R.m/(3*R.h*f)
          let m := mB/(4*(2*(L+1)))
          let nF := mB/refinement
          q = f*refinement → cutoff ≤ cellMin → ∀ ξ : ℝ, ξ ≤ ξMax →
          ∀ rounds : SpecialFactorRounds t f q (2*(L+1)) g mB P.ρ ξ,
            0 < t ∧ t ≤ 3*f*K ∧
            f*(2*(t/(2*f))) = t ∧ 7*(2*(t/14)) = t ∧
            baseMin ≤ mB ∧ walkMin ≤ m ∧ fineMin ≤ nF ∧
            mB = (4*(2*(L+1)))*m ∧ mB = refinement*nF ∧
            2*R.m = t*mB ∧ 2*R.m = (t*(2*(L+1)))*(4*m) ∧
            Nonempty (ChordReserveRoundMargins P mB m nF
              rounds.r₁ rounds.r₂ rounds.r₃ rounds.r rounds.rDiamond γ) := by
  let γ := paletteReplacementFraction (d₀/2)
  obtain ⟨P,hρEq,hP,hηP,hηSmall,M,hChoose⟩ := exists_chord_reserve_round_margins
    (d₀/2) ρMax ηBMax γ (4*(2*(L+1))) refinement (by positivity)
    (by linarith only [hdOne]) hρ hη (paletteReplacementFraction_pos (by positivity))
    (by positivity) hRef
  refine ⟨P,hρEq,hP,hηP,hηSmall,?_⟩
  intro K hK
  obtain ⟨ξMax,hξMax,hMargins⟩ := hChoose (3*f*K) f (2*(L+1)) g (by positivity) hf
  refine ⟨ξMax,hξMax,?_⟩
  intro baseMin walkMin fineMin
  refine ⟨max (max M baseMin) (max (4*(2*(L+1))*walkMin) (refinement*fineMin)),?_⟩
  intro V I _ _ D side ν τ α d ε θMax kMin q cellMin bOther m₀ R t mB m nF hq hCut ξ hξ rounds
  subst q
  obtain ⟨ht,hT,hBase,hFine,hCore,hWalk,hmB,hm,hnF⟩ :=
    R.chord_reserve_scales hf hRef hSeven (max M baseMin) walkMin fineMin hCut
  obtain ⟨hCount,_,_,_,_,hFineSize,hCoarseSize⟩ := R.special_factor_partition_scales hf hRef hSeven
  have hActualFine : f*(2*(t/(2*f))) = t := by
    change 2*(t/(2*f)) = Fintype.card I*3 at hFineSize
    rw [hFineSize]
    exact hCount.symm
  have hActualCoarse : 7*(2*(t/14)) = t := by
    change 2*(t/14) = (f/7)*(Fintype.card I*3) at hCoarseSize
    rw [hCoarseSize,←Nat.mul_assoc,Nat.mul_div_cancel' hSeven]
    exact hCount.symm
  exact ⟨ht,hT,hActualFine,hActualCoarse,(le_max_right _ _).trans hmB,hm,hnF,hBase,hFine,hCore,hWalk,
    hMargins t (f*refinement) mB m nF hT (Nat.mul_pos hf hRef)
      ((le_max_left _ _).trans hmB) hBase hFine ξ hξ rounds⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
