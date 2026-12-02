module

public import OverfullWork.ChenShanOrientedPackingRemainder

@[expose] public section

namespace OverfullWork.ChenShan

open scoped Classical

/-- The crossing packing has a uniform reserve fraction. This uses
the upper bound on the number of clusters and the lower bound on the
ordinary semidegree, both fixed before choosing the recut. -/
theorem exists_recut_crossing_reserve_rate (ξ : ℝ) (K : ℕ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ γ p : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < p ∧ p < γ/8 ∧ γ*K < 4*ξ := by
  let γ := min (1/2:ℝ) (2*ξ/K)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγK : γ*(K:ℝ) ≤ 2*ξ :=
    (le_div_iff₀ (by exact_mod_cast hK)).mp (min_le_right _ _)
  exact ⟨γ,γ/16,hγ,(min_le_left _ _).trans_lt (by norm_num),by positivity,
    by linarith only [hγ],by linarith only [hγK,hξ]⟩

/-- The nominal degree and omission bounds of Theorem 3.15. The
surviving palette has a linear number of colors, so a linear exterior
degree bound gives both per-vertex and per-color omission bounds. -/
theorem crossing_recut_margins {t f q visits g mcl m k cap : ℕ} {ρ ξ α ν ε : ℝ}
    (R : SpecialFactorRounds t f q visits g mcl ρ ξ)
    (hq : 0 < q) (hm : 0 < m) (hε : 0 < ε) (hα : 0 < α)
    (hνα : ν ≤ α) (hk : α*(m:ℝ) ≤ k) (hkUpper : k ≤ 2*m)
    (hMass : t*mcl = 2*m) (hRound : 1 ≤ ρ*(mcl:ℝ)) (hLoss : 240*ρ ≤ ν*(t:ℝ))
    (hCap : (cap:ℝ) ≤ ε*(3*α/4)*(m:ℝ)/2) (hSize : 4 ≤ ε*(m:ℝ)) :
    let s := q*R.r₃+7*R.rDiamond
    let k' := k-(q*(2*R.r₃)+7*(2*R.rDiamond))
    k-2*(s-R.r) = k'+2*R.r ∧
      (3*α/4)*(m:ℝ) ≤ (k':ℝ) ∧ (cap:ℝ) ≤ ε*m ∧
      ((m*cap:ℕ):ℝ)/k'+2 ≤ ε*m := by
  intro s k'
  have hDelete : ((2*s:ℕ):ℝ) ≤ (ν/4)*(m:ℝ) :=
    special_rounds_used_degree_bound R hRound hMass (by linarith only [hLoss])
  have hDelete' : ((2*s:ℕ):ℝ) ≤ (α/4)*(m:ℝ) :=
    hDelete.trans (mul_le_mul_of_nonneg_right (by linarith only [hνα]) (by positivity))
  have hk2 : 2*s ≤ k := by
    exact_mod_cast hDelete'.trans (le_trans
      (mul_le_mul_of_nonneg_right (by linarith only [hα]) (by positivity)) hk)
  have hBudget := special_rounds_remaining_color_budget R hq hk2
  have hReindex : k' = k-2*s := by
    dsimp only [k']
    rw [hBudget.1]
  have hLower : (3*α/4)*(m:ℝ) ≤ (k':ℝ) := by
    rw [hReindex,Nat.cast_sub hk2]
    linarith only [hDelete',hk]
  have hPos : 0 < (k':ℝ) := (by positivity : 0 < (3*α/4)*(m:ℝ)).trans_le hLower
  have hCapK : (cap:ℝ) ≤ (ε/2)*(k':ℝ) := by
    have h := mul_le_mul_of_nonneg_left hLower (by positivity : 0 ≤ ε/2)
    nlinarith only [h,hCap]
  have hk' : k' ≤ 2*m := by
    rw [hReindex]
    exact (Nat.sub_le _ _).trans hkUpper
  have hk'R : (k':ℝ) ≤ 2*m := by exact_mod_cast hk'
  have hPoint : (cap:ℝ) ≤ ε*m := hCapK.trans (by
    have h := mul_le_mul_of_nonneg_left hk'R (by positivity : 0 ≤ ε/2)
    linarith only [h])
  have hColor : ((m*cap:ℕ):ℝ)/k' ≤ ε*m/2 := by
    apply (div_le_iff₀ hPos).mpr
    have h := mul_le_mul_of_nonneg_right hCapK (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    nlinarith only [h]
  refine ⟨?_,hLower,hPoint,by linarith only [hColor,hSize]⟩
  rw [hReindex]
  exact hBudget.2.2

end OverfullWork.ChenShan
