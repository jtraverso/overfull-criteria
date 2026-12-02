module

public import OverfullWork.ChenShanChordParameterChoice
public import OverfullWork.KuhnOsthusParityRoutingScales

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

/-- The tolerance for the parity routing can be chosen before the base
density and the reduced order. All reserved paths use the same value. -/
noncomputable def parityRoutingTolerance (d : ℝ) : ℝ := (d/2)^15/56

theorem parityRoutingTolerance_bounds (d : ℝ) (hd : 0 < d) (hdOne : d ≤ 1) :
    0 < parityRoutingTolerance d ∧ 2*parityRoutingTolerance d < d ∧
    28*parityRoutingTolerance d <
      (d-2*parityRoutingTolerance d)^14*(d-parityRoutingTolerance d) := by
  let θ := parityRoutingTolerance d
  have hPos : 0 < θ := by unfold θ parityRoutingTolerance; positivity
  have hPow : (d/2)^15 ≤ d/2 := by
    have h₁ : 0 ≤ d/2 := by positivity
    have h₂ : d/2 ≤ 1 := by linarith only [hdOne]
    calc
      (d/2)^15 = (d/2)^14*(d/2) := by ring
      _ ≤ 1*(d/2) := mul_le_mul_of_nonneg_right (pow_le_one₀ h₁ h₂) h₁
      _ = d/2 := one_mul _
  have hb : θ ≤ d/112 := by unfold θ parityRoutingTolerance; linarith only [hPow]
  have hD : d/2 ≤ d-2*θ := by linarith only [hd,hb]
  have hD' : d/2 ≤ d-θ := by linarith only [hd,hb]
  refine ⟨hPos,by linarith only [hb,hd],?_⟩
  have hFloor : (d/2)^15 ≤ (d-2*θ)^14*(d-θ) := by
    rw [show (d/2)^15 = (d/2)^14*(d/2) by ring]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hD _) hD'
      (by positivity) (pow_nonneg ((by positivity : (0:ℝ) ≤ d/2).trans hD) _)
  exact (show 28*θ < (d/2)^15 by
    unfold θ parityRoutingTolerance
    linarith only [pow_pos (show 0 < d/2 by positivity) 15]).trans_le hFloor

/-- An upper bound on the base regularity error also controls the
initial regularity error used to construct the parity reserve. -/
theorem chord_initial_error_le_base_error {d : ℝ} (P : ChordReserveParameters d) :
    P.ε₀ ≤ P.ηB := by
  linarith only [P.base_delete_error,P.base_sample_error,P.base_final_error,
    P.base_delete_nonneg,P.base_loss_nonneg,P.base_final_pos]

/-- The degree paid by the early chord reserves fits the parity budgets
on the actual cluster, even when the rounds are defined at the larger
scale `t*m`. The base-density cap pays for the subdivision factor. -/
theorem parity_reserve_budget_of_subdivided_chord_rounds
    {k f q ell g n t m : ℕ} {ρ ξ a : ℝ} (R : SpecialFactorRounds k f q ell g n ρ ξ)
    (hn : n = t*m) (hq : 0 < q) (ha : 0 < a) (hρ : 0 < ρ)
    (hSmall : ρ*t ≤ a^2/64)
    (hLarge : ⌈1/ρ⌉₊ ≤ n) (hCluster : ⌈3/a^2⌉₊ ≤ m) :
    (((R.r₁+R.r₂+R.r₃:ℕ):ℝ) ≤ a*((m:ℝ)*(4*a))) ∧
      ((R.rDiamond:ℝ) ≤ a*((m:ℝ)*(10*a))) ∧
      (((6*R.rDiamond:ℕ):ℝ) ≤ a*((m:ℝ)*(22*a))) ∧
      3 ≤ a^2*(m:ℝ) := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hLarge' : (1:ℝ) ≤ ρ*(n:ℝ) := by
    have hCast : (⌈1/ρ⌉₊:ℝ) ≤ n := by exact_mod_cast hLarge
    have h := (Nat.le_ceil (1/ρ)).trans hCast
    have he := (div_le_iff₀ hρ).mp h
    linarith only [he,mul_comm (n:ℝ) ρ]
  have hInt : (3:ℝ) ≤ a^2*(m:ℝ) := by
    have hCast : (⌈3/a^2⌉₊:ℝ) ≤ m := by exact_mod_cast hCluster
    have h := (Nat.le_ceil (3/a^2)).trans hCast
    have he := (div_le_iff₀ (sq_pos_of_pos ha)).mp h
    linarith only [he,mul_comm (m:ℝ) (a^2)]
  have hTop : (R.r₁:ℝ) ≤ 2*ρ*n := by linarith only [R.r₁_upper,hLarge']
  have hQ : (R.r₃:ℝ) ≤ (q:ℝ)*R.r₃ := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hq'
  have hSlack : 100*((R.r₂:ℝ)+R.r+q*R.r₃) ≤ R.r₁ := by exact_mod_cast R.slack
  have hLoss : (R.r₁:ℝ)+R.r₂+R.r₃ ≤ 4*ρ*n := by
    linarith only [hTop,hQ,hSlack,Nat.cast_nonneg (α := ℝ) R.r,
      Nat.cast_nonneg (α := ℝ) R.r₂,Nat.cast_nonneg (α := ℝ) R.r₃]
  have hCoarse : (R.rDiamond:ℝ) ≤ 4*ρ*n := by
    have hC : R.rDiamond ≤ R.r₁+R.r₂+R.r := by have h := R.coarse_eq; omega
    have hC' : (R.rDiamond:ℝ) ≤ (R.r₁:ℝ)+R.r₂+R.r := by exact_mod_cast hC
    linarith only [hC',hTop,hQ,hSlack,Nat.cast_nonneg (α := ℝ) R.r,
      Nat.cast_nonneg (α := ℝ) R.r₂,Nat.cast_nonneg (α := ℝ) R.r₃]
  have hMul : ρ*(n:ℝ) ≤ (a^2/64)*m := by
    rw [hn,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSmall hm
  push_cast
  exact ⟨by nlinarith only [hLoss,hMul,mul_nonneg (sq_nonneg a) hm],
    by nlinarith only [hCoarse,hMul,mul_nonneg (sq_nonneg a) hm],
    by nlinarith only [hCoarse,hMul,mul_nonneg (sq_nonneg a) hm],hInt⟩

/-- The unsubdivided case uses the same size for the rounds and routing. -/
theorem parity_reserve_budget_of_chord_rounds
    {k f q ell g m : ℕ} {ρ ξ a : ℝ} (R : SpecialFactorRounds k f q ell g m ρ ξ)
    (hq : 0 < q) (ha : 0 < a) (hρ : 0 < ρ) (hSmall : ρ ≤ a^2/64)
    (hM : max ⌈1/ρ⌉₊ ⌈3/a^2⌉₊ ≤ m) :
    (((R.r₁+R.r₂+R.r₃:ℕ):ℝ) ≤ a*((m:ℝ)*(4*a))) ∧
      ((R.rDiamond:ℝ) ≤ a*((m:ℝ)*(10*a))) ∧
      (((6*R.rDiamond:ℕ):ℝ) ≤ a*((m:ℝ)*(22*a))) ∧
      3 ≤ a^2*(m:ℝ) :=
  parity_reserve_budget_of_subdivided_chord_rounds (t := 1) R (one_mul _).symm
    hq ha hρ (by simpa only [Nat.cast_one,mul_one] using hSmall)
    ((le_max_left _ _).trans hM) ((le_max_right _ _).trans hM)

end OverfullWork.ChenShan.ExpandedCycleVisit
