module

public import OverfullWork.ChenShanBoundaryPackingMargins

@[expose] public section

namespace OverfullWork.ChenShan

theorem boundaryPatternBound_mono : Monotone boundaryPatternBound := by
  intro z t hzt
  unfold boundaryPatternBound
  gcongr

/-- Uniform choices for (5.19) and the second deletion in Lemma 5.18.
The color budget includes the endpoint exclusions for pairing paths,
and also leaves room when adding the exceptional edges. -/
theorem exists_boundary_second_deletion_parameters (α c κ : ℝ) (t : ℕ)
    (hα : 0 < α) (hc : 0 < c) (hκ : 0 < κ) (hκsmall : κ ≤ 1 / 8) :
    ∃ (η ε : ℝ) (N : ℕ), 0 < η ∧ η ≤ 1 ∧ 0 < ε ∧
      ∀ (n k h r₀ a z : ℕ), N ≤ n → α * (n : ℝ) ≤ k →
        c * k / 3 ≤ (r₀ : ℝ) → r₀ ≤ h → z ≤ t → (a : ℝ) + 1 ≤ ε * n →
        (h : ℝ) ≤ r₀ + (η * k + boundaryPatternBound z +
          (((2 * z : ℕ) : ℝ) * (((t : ℝ) + 2) * a + (2 : ℝ) ^ (z + 2) * (2 * a)) / η)) →
        let r₁ := ⌈κ * (h : ℝ)⌉₊
        8 * a < r₁ ∧
        z * (h - r₀) + 8 * max a (h - r₀) + r₁ < h ∧
        z * (h - r₀) + r₁ + (t + 16) * a < r₀ ∧
        2 * (z * (h - r₀) + r₁) ≤ h := by
  let D : ℝ := boundaryPatternBound t
  let L : ℝ := 2 * t * ((t : ℝ) + 2 + 2 ^ (t + 2) * 2)
  let δ : ℝ := κ / (32 * ((t : ℝ) + 16))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδscale : 32 * ((t : ℝ) + 16) * δ = κ := by
    dsimp [δ]
    field_simp
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let η := min 1 (δ * c / 9)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  let ε := min (δ * c * α / 9) (δ * c * α * η / (9 * (L + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (9 * (D + 1) / (δ * c * α))
  refine ⟨η,ε,N,hη,min_le_left _ _,hε,?_⟩
  intro n k h r₀ a z hn hk hr hRh hz ha hh r₁
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hRh' : (r₀ : ℝ) ≤ h := by exact_mod_cast hRh
  have hLower : c * α * (n : ℝ) / 3 ≤ h := by
    have := mul_le_mul_of_nonneg_left hk hc.le
    linarith
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hSize := (div_le_iff₀ (by positivity : 0 < δ * c * α)).mp (hN.trans hn')
  have hD : D + 1 ≤ δ * (h : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_left hLower hδ.le
    nlinarith only [hSize,this]
  have hDnonneg : 0 ≤ D := by dsimp [D]; positivity
  have hhpos : (0 : ℝ) < h := by
    by_contra! hn
    have heq : (h : ℝ) = 0 := le_antisymm hn hh0
    rw [heq] at hD
    linarith
  have hηk : η * (k : ℝ) ≤ δ * h / 3 := by
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (δ * c / 9))
      (Nat.cast_nonneg k)
    have h₂ := mul_le_mul_of_nonneg_left (hr.trans hRh') hδ.le
    dsimp [η]
    nlinarith only [h₁,h₂]
  have hA : (a : ℝ) ≤ δ * h := by
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (δ * c * α / 9)
      (δ * c * α * η / (9 * (L + 1)))) (Nat.cast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left hLower hδ.le
    change (a : ℝ) + 1 ≤ min _ _ * n at ha
    nlinarith only [h₁,h₂,ha,mul_nonneg hδ.le hh0]
  have hLterm : L * (a : ℝ) / η ≤ δ * h / 3 := by
    have hDen : 0 < 9 * (L + 1) := by positivity
    have hSmall := mul_le_mul_of_nonneg_right
      (show ε ≤ δ * c * α * η / (9 * (L + 1)) from min_le_right _ _) (Nat.cast_nonneg n)
    have hAN : (a : ℝ) ≤ (δ * c * α * η / (9 * (L + 1))) * n :=
      (show (a : ℝ) ≤ ε * n by linarith).trans hSmall
    have h₂ : (a : ℝ) * (9 * (L + 1)) ≤ (δ * c * α * η) * n := by
      calc
        _ ≤ (δ * c * α * η / (9 * (L + 1)) * n) * (9 * (L + 1)) :=
          mul_le_mul_of_nonneg_right hAN hDen.le
        _ = _ := by field_simp
    apply (div_le_iff₀ hη).mpr
    have h₃ := mul_le_mul_of_nonneg_left hLower (show 0 ≤ δ * η by positivity)
    nlinarith only [h₂,h₃,Nat.cast_nonneg (α := ℝ) a]
  have hZL :
      (((2 * z : ℕ) : ℝ) * (((t : ℝ) + 2) * a + (2 : ℝ) ^ (z + 2) * (2 * a)) / η)
        ≤ L * (a : ℝ) / η := by
    gcongr ?_ / η
    push_cast
    calc
      _ ≤ 2 * (t : ℝ) * (((t : ℝ) + 2) * a + (2 : ℝ) ^ (t + 2) * (2 * a)) := by
        gcongr
        norm_num
      _ = _ := by dsimp [L]; ring
  have hZD : (boundaryPatternBound z : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast boundaryPatternBound_mono hz
  have hB : ((h - r₀ : ℕ) : ℝ) ≤ δ * h := by
    rw [Nat.cast_sub hRh]
    linarith
  have hMax : ((max a (h - r₀) : ℕ) : ℝ) ≤ δ * h := by
    rw [Nat.cast_max]
    exact max_le hA hB
  have hRlo : κ * (h : ℝ) ≤ r₁ := Nat.le_ceil _
  have hRhi : (r₁ : ℝ) < κ * h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hz' : (z : ℝ) ≤ t := by exact_mod_cast hz
  have hBudget : ((t : ℝ) + 16) * (δ * h) = κ * h / 32 := by
    linear_combination h * hδscale / 32
  have hκh := mul_le_mul_of_nonneg_right hκsmall hh0
  have hδh : 0 ≤ δ * (h : ℝ) := by positivity
  have hδh₈ := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hδh
  have hκhpos : 0 < κ * (h : ℝ) := mul_pos hκ hhpos
  have hbz := (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) z)).trans
    (mul_le_mul_of_nonneg_right hz' hδh)
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (8 : ℝ) * a < r₁ by linarith)
  · exact_mod_cast (show (z : ℝ) * ((h - r₀ : ℕ) : ℝ) + 8 * ((max a (h - r₀) : ℕ) : ℝ) + r₁ < h by
      nlinarith only [hbz,hMax,hRhi,hBudget,hD,hDnonneg,hκh,hhpos,hδh₈,hδh])
  · exact_mod_cast (show (z : ℝ) * ((h - r₀ : ℕ) : ℝ) + r₁ + ((t : ℝ) + 16) * a < r₀ by
      have h₁ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (t : ℝ) + 16)
      rw [Nat.cast_sub hRh] at hB
      nlinarith only [hbz,h₁,hB,hRhi,hBudget,hD,hDnonneg,hκh,hhpos,hδh₈,hδh])

  · exact_mod_cast (show 2 * ((z : ℝ) * ((h - r₀ : ℕ) : ℝ) + r₁) ≤ h by
      nlinarith only [hbz,hRhi,hBudget,hD,hDnonneg,hκh,hhpos,hδh₈,hδh])

end OverfullWork.ChenShan
