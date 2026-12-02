module

public import OverfullWork.ChenShanSpecialFactorScales
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

/-- Error tolerances and density floors for the two components of
the chord reserve. The coarse cluster size is \(w\) times the size
of a quarter of a walk row. -/
structure ChordReserveParameters (d : ℝ) where
  ρ : ℝ
  ε₀ : ℝ
  εD : ℝ
  εB : ℝ
  ηB : ℝ
  δB : ℝ
  εW : ℝ
  ηW : ℝ
  dB : ℝ
  aD : ℝ
  aW : ℝ
  rho_pos : 0 < ρ
  initial_pos : 0 < ε₀
  base_delete_pos : 0 < εD
  base_delete_one : εD ≤ 1
  base_sample_pos : 0 < εB
  base_sample_one : εB ≤ 1
  base_final_pos : 0 < ηB
  base_final_one : ηB ≤ 1
  base_loss_nonneg : 0 ≤ δB
  base_sample_error : εD ≤ εB/4
  base_final_error : 2*(εB+δB) ≤ ηB
  base_density_pos : 0 < dB
  base_density_le : dB ≤ d
  walk_sample_pos : 0 < εW
  walk_final_pos : 0 < ηW
  walk_final_one : ηW ≤ 1
  walk_density : 2*εW ≤ d
  walk_input_error : ε₀ ≤ εW
  base_delete_nonneg : 0 ≤ aD
  walk_delete_nonneg : 0 ≤ aW
  base_delete_error : 2*(ε₀+aD) ≤ εD
  walk_delete_error : 2*(4*εW+aW) ≤ ηW

/-- Integer cutoffs for the base and walk reserve lemmas and the
compatibility conditions for the three palette replacements. -/
structure ChordReserveRoundMargins
    {d : ℝ} (P : ChordReserveParameters d)
    (mB m nF r₁ r₂ r₃ r rDiamond : ℕ) (γ : ℝ) where
  cutBase : ℕ
  cutWalk : ℕ
  loss : ℕ
  base_delete : (r₃:ℝ) ≤ P.aD*((mB:ℝ)*P.εD)
  base_cut : (mB:ℝ)*P.εB ≤ cutBase
  base_demand : (((r₁+2*cutBase : ℕ):ℝ) ≤ (P.dB-P.εB)*(mB:ℝ))
  base_rectangles : (r₁:ℝ) ≤ (P.dB-2*P.εB)*(mB:ℝ)
  base_loss : (P.dB+P.εB)*(mB:ℝ) ≤ (r₁:ℝ)+loss
  base_loss_budget : (loss:ℝ) ≤ P.δB*((mB:ℝ)*P.ηB)
  walk_delete : ((r₁+r₃:ℕ):ℝ) ≤ P.aW*((m:ℝ)*P.ηW)
  walk_cut_pos : 0 < cutWalk
  walk_cut : (m:ℝ)*P.ηW ≤ cutWalk
  walk_demand : (r₂:ℝ) < (d-2*P.ηW)*(cutWalk:ℝ)
  walk_degree : ((cutWalk+r₂:ℕ):ℝ) ≤ (d-P.ηW)*(m:ℝ)
  fine_rounds : (r₃:ℝ) ≤ γ*nF
  fine_delete : (r:ℝ) ≤ γ*nF
  coarse_rounds : (rDiamond:ℝ) ≤ γ*mB
  coarse_delete : ((r₁+r₂+r₃:ℕ):ℝ) ≤ γ*mB

/-- The density of the base-cycle reserve is fixed before the winding
and the number of styles are chosen. -/
noncomputable def chordReserveBaseDensity (d ρMax γ : ℝ) (w : ℕ) : ℝ :=
  let ηW := d/16
  let aW := ηW/8
  min ρMax (min (d/4) (min (aW*ηW/(8*w)) (γ/8)))

theorem chordReserveBaseDensity_pos (d ρMax γ : ℝ) (w : ℕ)
    (hd : 0 < d) (hρMax : 0 < ρMax) (hγ : 0 < γ) (hw : 0 < w) :
    0 < chordReserveBaseDensity d ρMax γ w := by
  unfold chordReserveBaseDensity
  exact lt_min hρMax (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem chordReserveBaseDensity_le (d ρMax γ : ℝ) (w : ℕ) :
    chordReserveBaseDensity d ρMax γ w ≤ d/4 :=
  (min_le_right _ _).trans (min_le_left _ _)

set_option maxHeartbeats 1200000 in
/-- Choose the base density near the prescribed coefficient of \(r_1\),
and the walk density at the available density floor. After the number
of clusters is bounded, one upper bound on the round fraction pays for
both deletions and all the palette replacement budgets. -/
theorem exists_chord_reserve_round_margins
    (d ρMax ηBMax γ : ℝ) (w refinement : ℕ)
    (hd : 0 < d) (hdOne : d ≤ 1) (hρMax : 0 < ρMax) (hηBMax : 0 < ηBMax)
    (hγ : 0 < γ) (hw : 0 < w) (hRef : 0 < refinement) :
    ∃ P : ChordReserveParameters d,
      P.ρ = chordReserveBaseDensity d ρMax γ w ∧ P.ρ ≤ ρMax ∧
      P.ηB ≤ ηBMax ∧ P.ηB ≤ P.ρ/1024 ∧
      ∃ M : ℕ, ∀ T f visits g : ℕ, 0 < T → 0 < f →
        ∃ ξMax : ℝ, 0 < ξMax ∧
          ∀ t q mB m nF : ℕ, t ≤ T → 0 < q → M ≤ mB →
            mB = w*m → mB = refinement*nF →
            ∀ ξ : ℝ, ξ ≤ ξMax →
            ∀ rounds : SpecialFactorRounds t f q visits g mB P.ρ ξ,
              Nonempty (ChordReserveRoundMargins P mB m nF
                rounds.r₁ rounds.r₂ rounds.r₃ rounds.r rounds.rDiamond γ) := by
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hRefR : (0:ℝ) < refinement := by exact_mod_cast hRef
  let ηW := d/16
  let εW := ηW/32
  let aW := ηW/8
  let ρ := min ρMax (min (d/4) (min (aW*ηW/(8*w)) (γ/8)))
  have hηW : 0 < ηW := by dsimp [ηW]; positivity
  have haW : 0 < aW := by dsimp [aW]; positivity
  have hεW : 0 < εW := by dsimp [εW]; positivity
  have hρ : 0 < ρ := lt_min hρMax (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρd : ρ ≤ d/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρW : ρ ≤ aW*ηW/(8*w) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hργ : ρ ≤ γ/8 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let ηB := min ηBMax (ρ/1024)
  let δB := ηB/8
  let εB := min (ρ/16) (δB*ηB/8)
  let εD := εB/8
  let aD := εD/8
  let ε₀ := min (εD/8) εW
  have hηB : 0 < ηB := lt_min hηBMax (by positivity)
  have hδB : 0 < δB := by dsimp [δB]; positivity
  have hεB : 0 < εB := lt_min (by positivity) (by positivity)
  have hεD : 0 < εD := by dsimp [εD]; positivity
  have haD : 0 < aD := by dsimp [aD]; positivity
  have hηBOne : ηB ≤ 1 := by
    have hp : ρ ≤ 1 := by linarith only [hρd,hdOne]
    have hh' : ηB ≤ ρ/1024 := min_le_right _ _
    linarith only [hh',hp]
  have hεBr : εB ≤ ρ/16 := min_le_left _ _
  have hεBδ : εB ≤ δB*ηB/8 := min_le_right _ _
  have hεBη : εB ≤ ηB/64 := by
    dsimp only [δB] at hεBδ
    nlinarith only [hεBδ,mul_le_mul_of_nonneg_right hηBOne hηB.le]
  have hεBOne : εB ≤ 1 := by linarith only [hεBη,hηBOne]
  have hεDOne : εD ≤ 1 := by dsimp [εD]; linarith only [hεBOne]
  have hdB : ρ+5*εB ≤ d := by linarith only [hρd,hεBr,hd]
  let P : ChordReserveParameters d :=
    ⟨ρ,ε₀,εD,εB,ηB,δB,εW,ηW,ρ+5*εB,aD,aW,hρ,
      lt_min (by positivity) hεW,hεD,hεDOne,hεB,hεBOne,hηB,hηBOne,hδB.le,
      by dsimp [εD]; linarith only [hεB],
      by dsimp [δB]; linarith only [hεBη,hηB],
      by positivity,hdB,hεW,hηW,by dsimp [ηW]; linarith only [hdOne],
      by dsimp [εW,ηW]; linarith only [hd],
      min_le_right _ _,haD.le,haW.le,
      by
        have h := min_le_left (εD/8) εW
        dsimp [ε₀,aD]
        linarith only [h,hεD],
      by dsimp [εW,aW]; linarith only [hηW]⟩
  let M := ⌈max (3/εB) (max (1/ρ) (8*(w:ℝ)/d))⌉₊
  refine ⟨P,rfl,min_le_left _ _,min_le_left _ _,min_le_right _ _,M,?_⟩
  intro T f visits g hT hf
  let S := 1+96*visits*g^2*T
  let ξMax := min (min (aD*εD/(2*(f:ℝ)*T)) (d*ηW/(8*(w:ℝ)*S)))
    (γ/(2*(refinement:ℝ)*f*T))
  have hS : (0:ℝ) < S := by exact_mod_cast (show 0 < S by dsimp [S]; omega)
  have hfR : (0:ℝ) < f := by exact_mod_cast hf
  have hTR : (0:ℝ) < T := by exact_mod_cast hT
  refine ⟨ξMax,lt_min (lt_min (by positivity) (by positivity)) (by positivity),?_⟩
  intro t q mB m nF ht hq hM hm hFine ξ hξ R
  have hMReal : (M:ℝ) ≤ (mB:ℝ) := by exact_mod_cast hM
  have hMax : max (3/εB) (max (1/ρ) (8*(w:ℝ)/d)) ≤ (mB:ℝ) :=
    (Nat.le_ceil _).trans hMReal
  have hER : 3 ≤ εB*(mB:ℝ) := by
    have he := (div_le_iff₀ hεB).mp ((le_max_left _ _).trans hMax)
    nlinarith only [he]
  have hρR : 1 ≤ ρ*(mB:ℝ) := by
    have he := (div_le_iff₀ hρ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hMax))
    nlinarith only [he]
  have hmR : (mB:ℝ) = (w:ℝ)*m := by exact_mod_cast hm
  have hFineR : (mB:ℝ) = (refinement:ℝ)*nF := by exact_mod_cast hFine
  have hmD : 8 ≤ d*(m:ℝ) := by
    have h := (div_le_iff₀ hd).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hMax))
    rw [hmR] at h
    apply (mul_le_mul_iff_right₀ hwR).mp
    nlinarith only [h]
  have hmPos : (0:ℝ) < m := by
    by_contra! hn
    linarith only [hmD,mul_nonpos_of_nonneg_of_nonpos hd.le hn]
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hSlack : 100*((R.r₂:ℝ)+R.r+q*R.r₃) ≤ R.r₁ := by exact_mod_cast R.slack
  have hR₁ : (R.r₁:ℝ) ≤ 2*ρ*mB := by
    have h := R.r₁_upper
    change (R.r₁:ℝ) ≤ ρ*mB+1 at h
    linarith only [h,hρR]
  have hqFine : (R.r₃:ℝ) ≤ (q:ℝ)*R.r₃ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hqR (Nat.cast_nonneg (α := ℝ) R.r₃)
  have hPairLimit : (R.r₁:ℝ)+R.r₂+R.r+R.r₃ ≤ 4*ρ*mB := by
    nlinarith only [hSlack,hR₁,hqFine,Nat.cast_nonneg (α := ℝ) R.r₂,
      Nat.cast_nonneg (α := ℝ) R.r,Nat.cast_nonneg (α := ℝ) R.r₃]
  have hWCap : 4*ρ*mB ≤ aW*((m:ℝ)*ηW) := by
    have he := (le_div_iff₀ (by positivity : 0 < 8*(w:ℝ))).mp hρW
    rw [hmR]
    nlinarith only [mul_le_mul_of_nonneg_right he hmPos.le,
      show 0 ≤ aW * ηW * (m:ℝ) by positivity]
  have hCoarseCap : 4*ρ*mB ≤ γ*mB := by
    have he := (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp hργ
    nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) mB),
      show 0 ≤ γ*(mB:ℝ) by positivity]
  have hDiamond : (R.rDiamond:ℝ) ≤ (R.r₁:ℝ)+R.r₂+R.r := by
    have he := R.coarse_eq
    exact_mod_cast (show R.rDiamond ≤ R.r₁+R.r₂+R.r by omega)
  have hUpper := R.r_upper
  have hξNonneg : 0 ≤ ξ := by
    have hR : (0:ℝ) < R.r := by exact_mod_cast R.r_pos
    have hmB : (0:ℝ) ≤ mB := Nat.cast_nonneg _
    by_contra! he
    have hlo := mul_nonpos_of_nonpos_of_nonneg he.le hmB
    linarith only [hR,hlo,hUpper]
  have hξA := (le_div_iff₀ (by positivity : 0 < 2*(f:ℝ)*T)).mp
    (hξ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξW := (le_div_iff₀ (by positivity : 0 < 8*(w:ℝ)*S)).mp
    (hξ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξFine := (le_div_iff₀ (by positivity : 0 < 2*(refinement:ℝ)*f*T)).mp
    (hξ.trans (min_le_right _ _))
  have hFineCost : (2*ξ*(mB:ℝ))*f*T ≤ γ*nF := by
    rw [hFineR]
    nlinarith only [mul_le_mul_of_nonneg_right hξFine (Nat.cast_nonneg (α := ℝ) nF)]
  have hFineRounds : (R.r₃:ℝ) ≤ γ*nF := by
    have he : (q:ℝ)*R.r₃ = (R.r:ℝ)*f*t := by exact_mod_cast R.fine_eq
    have hMult : (R.r:ℝ)*f*t ≤ (2*ξ*(mB:ℝ))*f*T := by gcongr
    linarith only [he,hMult,hqFine,hFineCost]
  have hFineDelete : (R.r:ℝ) ≤ γ*nF := by
    have hF : (1:ℝ) ≤ f := by exact_mod_cast hf
    have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
    have hUp : (2*ξ*(mB:ℝ)) ≤ (2*ξ*(mB:ℝ))*f*T := by
      have hnon : 0 ≤ 2*ξ*(mB:ℝ) := by positivity
      calc
        _ ≤ (2*ξ*(mB:ℝ))*f := le_mul_of_one_le_right hnon hF
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hT'
    exact hUpper.trans (hUp.trans hFineCost)
  have hr₃ : (R.r₃:ℝ) ≤ aD*((mB:ℝ)*εD) := by
    have he : (q:ℝ)*R.r₃ = (R.r:ℝ)*f*t := by exact_mod_cast R.fine_eq
    have hMult : (R.r:ℝ)*f*t ≤ (2*ξ*(mB:ℝ))*f*T := by
      gcongr
    nlinarith only [he,hMult,hqFine,mul_le_mul_of_nonneg_right hξA (Nat.cast_nonneg (α := ℝ) mB)]
  have hr₂ : (R.r₂:ℝ) ≤ (d*ηW/4)*(m:ℝ) := by
    have he : (R.r₂:ℝ) = 96*(visits:ℝ)*g^2*t*R.r := by exact_mod_cast R.second_eq
    have hgrow : (96:ℝ)*(visits:ℝ)*g^2*t ≤ S := by
      have hz : 96*visits*g^2*t ≤ S := (Nat.mul_le_mul_left _ ht).trans (by dsimp [S]; omega)
      exact_mod_cast hz
    have hUp : (R.r₂:ℝ) ≤ (S:ℝ)*(2*ξ*(mB:ℝ)) := by
      rw [he]
      exact mul_le_mul hgrow hUpper (Nat.cast_nonneg _) hS.le
    rw [hmR] at hUp
    nlinarith only [hUp,mul_le_mul_of_nonneg_right hξW hmPos.le]
  let cB := ⌈εB*(mB:ℝ)⌉₊
  let cW := ⌈ηW*(m:ℝ)⌉₊
  let loss := ⌈6*εB*(mB:ℝ)⌉₊
  have hcB : εB*(mB:ℝ) ≤ (cB:ℝ) := Nat.le_ceil _
  have hcW : ηW*(m:ℝ) ≤ (cW:ℝ) := Nat.le_ceil _
  have hcBUp : (cB:ℝ) < εB*(mB:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hcWUp : (cW:ℝ) < ηW*(m:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hLoss : 6*εB*(mB:ℝ) ≤ (loss:ℝ) := Nat.le_ceil _
  have hLossUp : (loss:ℝ) < 6*εB*(mB:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hcB' : (mB:ℝ)*εB ≤ (cB:ℝ) := (mul_comm _ _).trans_le hcB
  have hcW' : (m:ℝ)*ηW ≤ (cW:ℝ) := (mul_comm _ _).trans_le hcW
  have hBaseUpper := R.r₁_upper
  have hBaseLower := R.r₁_lower
  change (R.r₁:ℝ) ≤ ρ*mB+1 at hBaseUpper
  change ρ*mB ≤ (R.r₁:ℝ) at hBaseLower
  refine ⟨⟨cB,cW,loss,hr₃,hcB',?_,?_,?_,?_,?_,
    Nat.ceil_pos.mpr (mul_pos hηW hmPos),hcW',?_,?_,?_,?_,?_,?_⟩⟩
  · change ((R.r₁+2*cB:ℕ):ℝ) ≤ ((ρ+5*εB)-εB)*(mB:ℝ)
    push_cast
    nlinarith only [hBaseUpper,hcBUp,hER]
  · change (R.r₁:ℝ) ≤ ((ρ+5*εB)-2*εB)*(mB:ℝ)
    nlinarith only [hBaseUpper,hER]
  · change ((ρ+5*εB)+εB)*(mB:ℝ) ≤ (R.r₁:ℝ)+loss
    nlinarith only [hBaseLower,hLoss]
  · change (loss:ℝ) ≤ δB*((mB:ℝ)*ηB)
    nlinarith only [hLossUp,hER,mul_le_mul_of_nonneg_right hεBδ (Nat.cast_nonneg (α := ℝ) mB)]
  · push_cast
    exact (show (R.r₁:ℝ)+R.r₃ ≤ 4*ρ*mB by
      linarith only [hPairLimit,Nat.cast_nonneg (α := ℝ) R.r₂,Nat.cast_nonneg (α := ℝ) R.r]).trans hWCap
  · change (R.r₂:ℝ) < (d-2*ηW)*(cW:ℝ)
    have hGap : (d/2) ≤ d-2*ηW := by dsimp [ηW]; linarith only [hd]
    have hlo := mul_le_mul_of_nonneg_right hGap (Nat.cast_nonneg (α := ℝ) cW)
    have hCu := mul_le_mul_of_nonneg_left hcW (show 0 ≤ d/2 by positivity)
    nlinarith only [hr₂,hlo,hCu,mul_pos hd (mul_pos hηW hmPos)]
  · change ((cW+R.r₂:ℕ):ℝ) ≤ (d-ηW)*(m:ℝ)
    push_cast
    have hLow := mul_le_mul_of_nonneg_right hdOne (mul_nonneg hηW.le hmPos.le)
    dsimp only [ηW] at hcWUp hr₂ hLow ⊢
    nlinarith only [hmD,hcWUp,hr₂,hLow]
  · exact hFineRounds
  · exact hFineDelete
  · exact (by linarith only [hPairLimit,hDiamond,Nat.cast_nonneg (α := ℝ) R.r₃] :
      (R.rDiamond:ℝ) ≤ 4*ρ*mB).trans hCoarseCap
  · push_cast
    exact (by linarith only [hPairLimit,Nat.cast_nonneg (α := ℝ) R.r] :
      (R.r₁:ℝ)+R.r₂+R.r₃ ≤ 4*ρ*mB).trans hCoarseCap

end OverfullWork.ChenShan
