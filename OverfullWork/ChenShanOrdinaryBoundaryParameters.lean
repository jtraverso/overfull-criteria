module

public import OverfullWork.ChenShanOrdinaryBoundaryAbsorption

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- The two contributions to the discard bound in (5.25). -/
def ordinaryDiscardCoefficient (t : ℕ) : ℕ :=
  (4*t+6)*(t+8) + 2^(t+4)*2

/-- Choose the rounding loss and the degree error before the graph.
The excess residual degree above the reserved mass, plus the original
core error, can be made an arbitrary fraction of the residual degree. -/
theorem exists_ordinary_boundary_error_parameters (t : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ η ε K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ε ∧ 0 < K ∧
      ∀ (k h a r₀ : ℕ), K ≤ (k : ℝ) → (a : ℝ) ≤ ε*k →
      (k : ℝ) / (3 * ordinaryBoundaryPatternBound t) ≤ r₀ →
      r₀ ≤ h →
      (h : ℝ) ≤ r₀ +
        (η*k + ordinaryBoundaryPatternBound t + (ordinaryDiscardCoefficient t : ℝ)*a/η) →
      (h : ℝ) - r₀ + a ≤ θ*h := by
  let B : ℝ := ordinaryBoundaryPatternBound t
  let D : ℝ := ordinaryDiscardCoefficient t
  have hB : 0 < B := by dsimp [B,ordinaryBoundaryPatternBound]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let ρ := θ / (3 * B)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let η := min (1/2 : ℝ) (ρ/4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηρ : η ≤ ρ/4 := min_le_right _ _
  have hη₁ : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let L := D + η + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let ε := ρ * η / (4 * L)
  let K := 4 * B / ρ
  refine ⟨η,ε,K,hη,hη₁,by dsimp [ε]; positivity,by dsimp [K]; positivity,?_⟩
  intro k h a r₀ hK ha hReserve hhr hErr
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have ha₀ : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hRound : η*k ≤ (ρ/4)*k := mul_le_mul_of_nonneg_right hηρ hk
  have hBterm : B ≤ (ρ/4)*k := by
    have he := (div_le_iff₀ hρ).mp hK
    linarith only [he]
  have hSmall : D*a/η + a ≤ (ρ/4)*k := by
    have hεL : L*ε = ρ*η/4 := by
      dsimp [ε]
      field_simp
    have hBound : (D+η)*a ≤ (ρ*η/4)*k := calc
      _ ≤ L*a := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) ha₀
      _ ≤ L*(ε*k) := mul_le_mul_of_nonneg_left ha hL.le
      _ = _ := by rw [← mul_assoc,hεL]
    apply le_of_mul_le_mul_right _ hη
    calc
      (D*a/η+a)*η = (D+η)*a := by field_simp
      _ ≤ _ := hBound
      _ = (ρ/4*k)*η := by ring
  have hRho : ρ*k ≤ θ*h := by
    have hRes : (k : ℝ) / (3*B) ≤ h := hReserve.trans (by exact_mod_cast hhr)
    calc
      ρ*k = θ*((k : ℝ)/(3*B)) := by dsimp [ρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRes hθ.le
  change (h : ℝ) ≤ r₀ + (η*k+B+D*a/η) at hErr
  have hRho₀ : 0 ≤ ρ*k := mul_nonneg hρ.le hk
  linarith only [hRound,hBterm,hSmall,hRho,hErr,hRho₀]

/-- A fixed positive fraction of the retained degree pays for the
degree reserve in each application of Lemma 3.22. -/
theorem ordinary_boundary_palette_margin {I Z : Type*} [Fintype I] [Fintype Z]
    (count : OrdinaryBoundaryPattern I Z → ℕ) (t k r₀ m : ℕ) (α : ℝ)
    (hDensity : α * m ≤ k)
    (hReserved : (k : ℝ) / (3 * ordinaryBoundaryPatternBound t) ≤ r₀)
    (hCount : r₀ + ∑ p, count p ≤ k) :
    (Fintype.card (OrdinaryPatternColor count) : ℝ) ≤
      (k : ℝ) - (α / (3 * ordinaryBoundaryPatternBound t)) * m := by
  have hB : 0 < (3 * ordinaryBoundaryPatternBound t : ℝ) := by
    unfold ordinaryBoundaryPatternBound
    positivity
  have hM : (α / (3 * ordinaryBoundaryPatternBound t : ℝ)) * m ≤ r₀ := by
    calc
      _ = (α * m) / (3 * ordinaryBoundaryPatternBound t : ℝ) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right hDensity hB.le).trans hReserved
  have hCard : Fintype.card (OrdinaryPatternColor count) = ∑ p, count p := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
  have hk : (r₀ : ℝ) + ((∑ p, count p : ℕ) : ℝ) ≤ k := by exact_mod_cast hCount
  rw [hCard]
  linarith only [hM,hk]

/-- Absolute requirements on core orders and the quadratic expansion
scale all hold beyond a single order threshold. -/
theorem exists_ordinary_boundary_order_threshold
    (t P : ℕ) (α δ τ ν : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hτ : 0 < τ) (hν : 0 < ν)
    (K : ℝ) :
    ∃ N : ℕ, ∀ (n m k : ℕ), N ≤ n → α * n ≤ m → α * n ≤ k → k ≤ n →
      P ≤ m ∧ K ≤ (k : ℝ) ∧ (t + 3 : ℝ) ≤ δ*m ∧
      4 * (t : ℝ) ≤ τ*m ∧ 8 * (t : ℝ) ≤ ν*m ∧
      (k : ℝ) < (ν*m)^2 := by
  let L := max (max (P : ℝ) K)
    (max ((t+3 : ℝ)/δ) (max (4*t/τ) (8*t/ν)))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (L/α) (1/(ν*α)^2))
  refine ⟨N,?_⟩
  intro n m k hn hm hk hkn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hLm : L ≤ m := by
    have h := (div_lt_iff₀ hα).mp ((lt_of_le_of_lt (le_max_left _ _) hN).trans_le hn')
    exact (by linarith only [h] : L ≤ α*n).trans hm
  have hLk : L ≤ k := by
    have h := (div_lt_iff₀ hα).mp ((lt_of_le_of_lt (le_max_left _ _) hN).trans_le hn')
    exact (by linarith only [h] : L ≤ α*n).trans hk
  have hP : (P : ℝ) ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hLm)
  refine ⟨by exact_mod_cast hP,(le_max_right _ _).trans ((le_max_left _ _).trans hLk),?_,?_,?_,?_⟩
  · rw [mul_comm δ]
    apply (div_le_iff₀ hδ).mp
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hLm)
  · rw [mul_comm τ]
    apply (div_le_iff₀ hτ).mp
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLm))
  · rw [mul_comm ν]
    apply (div_le_iff₀ hν).mp
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLm))
  · have hLower : 1/(ν*α)^2 < (n : ℝ) :=
      (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hn'
    have hQ : 1 < (ν*α)^2 * n := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < (ν*α)^2)).mp hLower
    have hnPos : 0 < (n : ℝ) := (by positivity : 0 < 1/(ν*α)^2).trans hLower
    have hSq : (ν*α*n)^2 ≤ (ν*m)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm hν.le
    have hlt : (n : ℝ) < (ν*α*n)^2 := by
      have he := mul_lt_mul_of_pos_right hQ hnPos
      nlinarith only [he]
    exact (show (k : ℝ) ≤ n by exact_mod_cast hkn).trans_lt (hlt.trans_le hSq)

end OverfullWork.ChenShan
