module

public import OverfullWork.ChenShanOrdinaryRoundExtension
public import OverfullWork.ChenShanOrdinaryReserveHistoryBudget

@[expose] public section

namespace OverfullWork.ChenShan

/-- A common omission tolerance makes the available reserve repair
applicable to every prefix below the global incidence budget. -/
theorem exists_ordinary_prefix_margins (δ μ ν γ C : ℝ)
    (hδ : 0 < δ) (hμ : 0 < μ) (hν : 0 < ν) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ γ/40 ∧ ε ≤ ν/2 ∧ ε ≤ 1/2 ∧
      ∀ n w T : ℝ, 0 < n → n/2 ≤ w → 1 ≤ ε*n → 0 ≤ T → T ≤ C*ε*n^2 →
      ∀ cap : ℕ, μ*n/2 ≤ (cap:ℝ) →
        T < (cap:ℝ)*((2*γ/5)*n) ∧
        2*T ≤ (cap:ℝ)*(w/2) ∧ 2*T ≤ (cap:ℝ)*((ν/2)*w/2) ∧
        ∃ b : ℕ, Even b ∧ (30/γ)*(ε*n+T/n) ≤ b ∧ (b:ℝ) ≤ δ*w ∧
          (b:ℝ) ≤ (30/γ+2)*(ε*n+T/n) := by
  let A := (30/γ+2)*(1+C)
  have hA : 0 < A := by dsimp [A]; positivity
  let ε := min (γ/40) (min (ν/2) (min (1/2) (min (δ/(2*A))
    (min (μ*γ/(10*(C+1))) (min (μ/(16*(C+1))) (μ*ν/(32*(C+1))))))))
  have hε : 0 < ε := by
    dsimp only [ε]
    repeat' apply lt_min
    all_goals positivity
  refine ⟨ε,hε,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  intro n w T hn hw hMass hT₀ hT cap hCap
  have hCut (x : ℝ) (hx : ε ≤ x/(C+1)) : C*ε ≤ x := by
    have h := (le_div_iff₀ (show 0 < C+1 by positivity)).mp hx
    linarith only [h,hε]
  have hSatRate : C*ε ≤ μ*γ/10 := by
    apply hCut
    rw [div_div]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hHalfRate : C*ε ≤ μ/16 := by
    apply hCut
    rw [div_div]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hLossRate : C*ε ≤ μ*ν/32 := by
    apply hCut
    rw [div_div]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hProtectRate : ε ≤ δ/(2*A) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCap₀ : (0:ℝ) ≤ cap := Nat.cast_nonneg _
  have hw₀ : 0 ≤ w := by linarith only [hn,hw]
  have hSat₁ := mul_le_mul_of_nonneg_right hSatRate (sq_nonneg n)
  have hSat₂ := mul_le_mul_of_nonneg_right hCap (show 0 ≤ (2*γ/5)*n by positivity)
  have hSatPos : 0 < μ*γ*n^2 := by positivity
  have hHalf₁ := mul_le_mul_of_nonneg_right hHalfRate (sq_nonneg n)
  have hHalf₀ : n/4 ≤ w/2 := by linarith only [hw]
  have hHalf₂ := mul_le_mul hCap hHalf₀ (show 0 ≤ n/4 by positivity) hCap₀
  have hLoss₁ := mul_le_mul_of_nonneg_right hLossRate (sq_nonneg n)
  have hLoss₀ : ν*n/8 ≤ (ν/2)*w/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hw hν.le]
  have hLoss₂ := mul_le_mul hCap hLoss₀ (by positivity : 0 ≤ ν*n/8) hCap₀
  refine ⟨by nlinarith only [hT,hSat₁,hSat₂,hSatPos],
    by nlinarith only [hT,hHalf₁,hHalf₂],by nlinarith only [hT,hLoss₁,hLoss₂],?_⟩
  let X := (30/γ)*(ε*n+T/n)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let b := 2*⌈X/2⌉₊
  have hB₁ : X ≤ (b:ℝ) := by
    have h := Nat.le_ceil (X/2)
    simp only [b,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  have hB₂ : (b:ℝ) ≤ (30/γ+2)*(ε*n+T/n) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ X/2 by positivity)
    have hB : (b:ℝ) ≤ X+2 := by
      simp only [b,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [h]
    have hOne : 1 ≤ ε*n+T/n := by linarith only [hMass,div_nonneg hT₀ hn.le]
    dsimp [X] at hB
    nlinarith only [hB,hOne]
  have hT₁ : T/n ≤ C*ε*n := by
    apply (div_le_iff₀ hn).mpr
    nlinarith only [hT]
  have hB₃ : (b:ℝ) ≤ A*ε*n := by
    have h := mul_le_mul_of_nonneg_left hT₁ (show 0 ≤ 30/γ+2 by positivity)
    dsimp [A]
    nlinarith only [h,hB₂]
  have hPay := (le_div_iff₀ (show 0 < 2*A by positivity)).mp hProtectRate
  have hPay' := mul_le_mul_of_nonneg_right hPay hn.le
  have hw' := mul_le_mul_of_nonneg_left hw hδ.le
  exact ⟨b,even_two_mul _,hB₁,by nlinarith only [hB₃,hPay',hw'],hB₂⟩

end OverfullWork.ChenShan
