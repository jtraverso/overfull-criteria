module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open scoped Classical

/-- Upper endpoint of the (j)-th dyadic band in the proof of
Theorem 1.1. -/
noncomputable def quarterDyadic (τ : ℝ) (j : ℕ) : ℝ := τ/(2:ℝ)^j

private noncomputable def prefixMinimum (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | j+1 => min (prefixMinimum b j) (b (j+1))

private theorem prefixMinimum_pos (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) :
    ∀ j, 0 < prefixMinimum b j := by
  intro j
  induction j with
  | zero => exact hb 0
  | succ j ih => exact lt_min ih (hb (j+1))

private theorem prefixMinimum_antitone (b : ℕ → ℝ) : Antitone (prefixMinimum b) := by
  apply antitone_nat_of_succ_le
  intro j
  change min (prefixMinimum b j) (b (j+1)) ≤ prefixMinimum b j
  exact min_le_left _ _

private theorem prefixMinimum_bound (b : ℕ → ℝ) (j : ℕ) : prefixMinimum b j ≤ b j := by
  cases j with
  | zero => rfl
  | succ j => exact min_le_right _ _

private theorem quarterDyadic_below (τ x : ℝ) (hx : 0 < x) :
    ∃ j : ℕ, quarterDyadic τ (j+1) < x := by
  obtain ⟨j,hj⟩ := exists_nat_gt (τ/x)
  have hNat : j ≤ 2^(j+1) := (Nat.le_succ j).trans (show j+1 < 2^(j+1) from Nat.lt_two_pow_self).le
  have hPow : (j:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast hNat
  refine ⟨j,(div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(j+1))).mpr ?_⟩
  have h := (div_lt_iff₀ hx).mp (hj.trans_le hPow)
  simpa only [mul_comm] using h

/-- The graph-independent monotone function used in the proof of
Theorem 1.1. Its value on each band pays simultaneously for that
band's colorability error, order threshold, and robust margin. -/
theorem exists_quarter_partition_schedule (θ τ : ℝ) (ξ : ℕ → ℝ) (n₀ : ℕ → ℕ)
    (hθ : 0 < θ) (hτ : 0 < τ) (hξ : ∀ j, 0 < ξ j) (hN : ∀ j, 0 < n₀ j) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x > 0, 0 < f x) ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ τ →
        ∃ j : ℕ, quarterDyadic τ (j+1) < ν ∧ ν ≤ quarterDyadic τ j ∧
          f ν ≤ (θ/100)^3 ∧ f ν ≤ quarterDyadic τ (j+1)/100 ∧
          f ν ≤ (ξ j/16)^2 ∧ f ν ≤ 1/(n₀ j:ℝ) := by
  let b (j : ℕ) := min ((θ/100)^3) (min (quarterDyadic τ (j+1)/100)
    (min ((ξ j/16)^2) (1/(n₀ j:ℝ))))
  have hB (j : ℕ) : 0 < b j := by
    unfold b quarterDyadic
    have hX := hξ j
    have hn : (0:ℝ) < n₀ j := by exact_mod_cast hN j
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let index (x : ℝ) (hx : 0 < x) := Nat.find (quarterDyadic_below τ x hx)
  let f (x : ℝ) := if hx : 0 < x then prefixMinimum b (index x hx) else 0
  have hF (x : ℝ) (hx : 0 < x) : f x = prefixMinimum b (index x hx) := dite_eq_left hx
  have hIndex (x : ℝ) (hx : 0 < x) : quarterDyadic τ (index x hx+1) < x :=
    Nat.find_spec (quarterDyadic_below τ x hx)
  have hPos (x : ℝ) (hx : 0 < x) : 0 < f x := by
    rw [hF x hx]
    exact prefixMinimum_pos b hB _
  refine ⟨f,?_,hPos,?_⟩
  · intro x y hxy
    by_cases hx : 0 < x
    · have hy := hx.trans_le hxy
      have hi : index y hy ≤ index x hx :=
        Nat.find_min' (quarterDyadic_below τ y hy) ((hIndex x hx).trans_le hxy)
      rw [hF x hx,hF y hy]
      exact prefixMinimum_antitone b hi
    · rw [show f x = 0 from dite_eq_right hx]
      by_cases hy : 0 < y
      · exact (hPos y hy).le
      · rw [show f y = 0 from dite_eq_right hy]
  · intro ν hν hντ
    let j := index ν hν
    have hUp : ν ≤ quarterDyadic τ j := by
      cases hj : j with
      | zero => simpa [hj,quarterDyadic] using hντ
      | succ j' =>
        apply le_of_not_gt
        intro hBad
        have hSmall : j ≤ j' := Nat.find_min' (quarterDyadic_below τ ν hν)
          (by simpa only [hj,Nat.succ_eq_add_one] using hBad)
        omega
    have hCap : f ν ≤ b j := (hF ν hν).trans_le (prefixMinimum_bound b j)
    exact ⟨j,hIndex ν hν,hUp,hCap.trans (min_le_left _ _),
      hCap.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- The bounds read from the actual parameters returned by the
partition theorem, with the band index chosen after the partition. -/
theorem exists_quarter_partition_budget (θ τ : ℝ) (ξ : ℕ → ℝ) (n₀ : ℕ → ℕ)
    (hθ : 0 < θ) (hτ : 0 < τ) (hξ : ∀ j, 0 < ξ j) (hN : ∀ j, 0 < n₀ j) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x > 0, 0 < f x) ∧
      ∀ (ρ ν : ℝ) (N : ℕ), 0 < N → 0 ≤ ρ → 0 < ν → ρ ≤ ν → ν ≤ τ →
        ρ ≤ f ν → 1/(N:ℝ) ≤ f ρ →
        ∃ j : ℕ, quarterDyadic τ (j+1) < ν ∧
          ρ ≤ (θ/100)^3 ∧ ρ < ν/100 ∧ 16*Real.sqrt ρ ≤ ξ j ∧ n₀ j ≤ N := by
  obtain ⟨f,hf,hPos,hBand⟩ := exists_quarter_partition_schedule θ τ ξ n₀ hθ hτ hξ hN
  refine ⟨f,hf,hPos,?_⟩
  intro ρ ν N hNpos hρ hν hρν hντ hρf hOrder
  obtain ⟨j,hj,_,hθCut,hRobust,hError,hTime⟩ := hBand ν hν hντ
  have hSquare := Real.sqrt_le_sqrt (hρf.trans hError)
  have hXi := hξ j
  rw [Real.sqrt_sq (by positivity : 0 ≤ ξ j/16)] at hSquare
  have hTime' : 1/(N:ℝ) ≤ 1/(n₀ j:ℝ) := (hOrder.trans (hf hρν)).trans hTime
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  have hNj : (0:ℝ) < n₀ j := by exact_mod_cast hN j
  refine ⟨j,hj,hρf.trans hθCut,?_,by linarith only [hSquare],?_⟩
  · have h := hρf.trans hRobust
    linarith only [h,hj]
  · have h := (div_le_div_iff₀ hNR hNj).mp hTime'
    exact_mod_cast (show (n₀ j:ℝ) ≤ N by simpa only [one_mul] using h)

end OverfullWork.ChenShan
