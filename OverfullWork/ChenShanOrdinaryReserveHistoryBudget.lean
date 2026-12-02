module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace OverfullWork.ChenShan

/-- The global incidence bound in (3.13). A round pays for the holes
in the preliminary matching through the previous used degree
and the common omission budget. -/
theorem ordinary_reserve_history_budget (T : ℕ → ℝ) (n ε C : ℝ) (r : ℕ)
    (hn : 0 < n) (hε : 0 ≤ ε) (hC : 0 ≤ C) (h0 : T 0 = 0)
    (hStep : ∀ j < r, T (j+1) ≤ T j+C*(ε*n+T j/n)) :
    T r ≤ (Real.exp (C*(r:ℝ)/n)-1)*(ε*n^2) := by
  let B := ε*n^2
  have hB : 0 ≤ B := mul_nonneg hε (sq_nonneg n)
  have hFactor : 0 ≤ 1+C/n := by positivity
  have hBScale : (C/n)*B = C*(ε*n) := by
    dsimp [B]
    field_simp [hn.ne']
  have hPower (j : ℕ) (hj : j ≤ r) :
      T j+B ≤ (1+C/n)^j*B := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have hlt : j < r := by omega
      have h := hStep j hlt
      have hPay : T (j+1)+B ≤ (1+C/n)*(T j+B) := by
        have hRewrite : C*(T j/n) = (C/n)*(T j) := by ring
        rw [mul_add, hRewrite] at h
        nlinarith only [h,hBScale]
      calc
        _ ≤ (1+C/n)*(T j+B) := hPay
        _ ≤ (1+C/n)*((1+C/n)^j*B) := mul_le_mul_of_nonneg_left (ih hlt.le) hFactor
        _ = _ := by rw [pow_succ]; ring
  have hExp : (1+C/n)^r ≤ Real.exp (C*(r:ℝ)/n) := by
    have h := pow_le_pow_left₀ hFactor (by simpa only [add_comm] using Real.add_one_le_exp (C/n)) r
    have hExpEq : (Real.exp (C/n))^r = Real.exp (C*(r:ℝ)/n) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact h.trans_eq hExpEq
  have h := (hPower r le_rfl).trans (mul_le_mul_of_nonneg_right hExp hB)
  change T r ≤ (Real.exp (C*(r:ℝ)/n)-1)*B
  nlinarith only [h]

/-- Convert the bound for the current round into the uniform budget
used throughout the matching iteration. -/
theorem ordinary_reserve_history_budget_of_two_orders
    (T : ℕ → ℝ) (n ε C : ℝ) (r : ℕ)
    (hn : 0 < n) (hε : 0 ≤ ε) (hC : 0 ≤ C) (h0 : T 0 = 0)
    (hRounds : (r:ℝ) ≤ 2*n)
    (hStep : ∀ j < r, T (j+1) ≤ T j+C*(ε*n+T j/n)) :
    T r ≤ (Real.exp (2*C)-1)*(ε*n^2) := by
  apply (ordinary_reserve_history_budget T n ε C r hn hε hC h0 hStep).trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hε (sq_nonneg n))
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  exact (div_le_iff₀ hn).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hRounds hC])

end OverfullWork.ChenShan
