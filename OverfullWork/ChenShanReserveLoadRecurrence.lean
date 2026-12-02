module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

/-- The total reserve-incidence recurrence of Theorem 3.15 gives the
paper's bound \(c_0\varepsilon m^2\) at every prefix of at most \(2m\)
rounds. The pointwise reserve limit is maintained separately. -/
theorem reserve_load_bound_of_round_recurrence
    (m q ℓ : ℕ) (γ ε : ℝ) (load : ℕ → ℝ)
    (hm : 0 < m) (hγ : 0 < γ) (hε : 0 ≤ ε) (hRounds : q ≤ 2*m)
    (hZero : load 0 = 0) (hNonneg : ∀ s ≤ q, 0 ≤ load s)
    (hStep : ∀ s < q, load (s+1) ≤
      (1+4*ℓ/(γ*m))*load s+32*ℓ*ε*m/γ) :
    ∀ s ≤ q, load s ≤
      8*(Real.exp (8*ℓ/γ)-1)*ε*m^2 := by
  let a := 4*(ℓ:ℝ)/(γ*m)
  let C := 8*ε*(m:ℝ)^2
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hExact : 32*(ℓ:ℝ)*ε*m/γ = a*C := by
    dsimp only [a,C]
    field_simp
    ring
  have hGrow (s : ℕ) (hs : s < q) : load (s+1)+C ≤ (1+a)*(load s+C) := by
    have he := hStep s hs
    change load (s+1) ≤ (1+a)*load s+32*(ℓ:ℝ)*ε*m/γ at he
    rw [hExact] at he
    linarith only [he]
  have hBound (s : ℕ) (hs : s ≤ q) : load s + C ≤ C*Real.exp (a*s) := by
    induction s with
    | zero => simp [hZero]
    | succ s ih =>
      have hs' : s ≤ q := by omega
      have hNext := hGrow s (by omega)
      have hExp : 1+a ≤ Real.exp a := by simpa only [add_comm] using Real.add_one_le_exp a
      calc
        _ ≤ (1+a)*(load s+C) := hNext
        _ ≤ Real.exp a*(load s+C) :=
          mul_le_mul_of_nonneg_right hExp (add_nonneg (hNonneg s hs') hC)
        _ ≤ Real.exp a*(C*Real.exp (a*s)) := mul_le_mul_of_nonneg_left (ih hs') (by positivity)
        _ = C*Real.exp (a*(s+1:ℕ)) := by
          rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add]
          ring
  intro s hs
  have hsCap : (s:ℝ) ≤ 2*m := by exact_mod_cast hs.trans hRounds
  have hMax : a*(2*m) = 8*(ℓ:ℝ)/γ := by
    dsimp only [a]
    field_simp
    ring
  have hExp := Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hsCap ha).trans_eq hMax)
  have hb := (hBound s hs).trans (mul_le_mul_of_nonneg_left hExp hC)
  dsimp only [C] at hb
  linarith only [hb]

end OverfullWork.ChenShan
