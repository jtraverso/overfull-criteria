module

public import OverfullWork.ChenShanQuarterScales

@[expose] public section

namespace OverfullWork.ChenShan

/-- The cap on the partition error is small enough for both kinds of
core cleanup in the proof of Theorem 1.1. -/
theorem quarter_partition_error_for_core_trim {θ ρ : ℝ}
    (hθ : 0 < θ) (hθOne : θ ≤ 1) (_hρ : 0 ≤ ρ) (hCap : ρ ≤ (θ/100)^3) :
    ρ ≤ 1 ∧ 3*ρ ≤ θ ∧ 8*Real.sqrt ρ ≤ θ := by
  let x := θ/100
  have hx : 0 ≤ x := by positivity
  have hxOne : x ≤ 1 := by dsimp [x]; linarith only [hθOne]
  have h₁ : x^3 ≤ x^2 := by
    have h := mul_le_mul_of_nonneg_right hxOne (sq_nonneg x)
    nlinarith only [h]
  have h₂ : x^2 ≤ x := by
    have h := mul_le_mul_of_nonneg_right hxOne hx
    nlinarith only [h]
  have hRoot : Real.sqrt ρ ≤ x := Real.sqrt_le_iff.mpr ⟨hx,hCap.trans h₁⟩
  exact ⟨(hCap.trans (h₁.trans h₂)).trans hxOne,
    by dsimp [x] at h₂; nlinarith only [h₁,h₂,hCap,hθ],
    by dsimp [x] at hRoot; linarith only [hRoot,hθ]⟩

/-- The final budget for retained cores and exceptions in the proof
of Theorem 1.1. Each ordinary part costs at most `ρ n` deletions
and each bipartite part costs at most `5 √ρ n`. -/
theorem quarter_exception_budget {ρ ξ : ℝ} {n q l z : ℕ}
    (_hρ : 0 ≤ ρ) (hρOne : ρ ≤ 1) (hMass : 1 ≤ ρ*(n:ℝ))
    (hCount : q+2*l ≤ 3) (hScale : 16*Real.sqrt ρ ≤ ξ)
    (hDeleted : (z:ℝ) ≤ ((q:ℝ)+1)*ρ*(n:ℝ)+5*(l:ℝ)*Real.sqrt ρ*(n:ℝ)) :
    (z:ℝ) ≤ 7*Real.sqrt ρ*(n:ℝ) ∧
      8*Real.sqrt ρ*(n:ℝ)+(z:ℝ)+1 ≤ ξ*(n:ℝ) := by
  have hRoot : ρ ≤ Real.sqrt ρ := Real.le_sqrt_self_iff.mpr hρOne
  have hRootN := mul_le_mul_of_nonneg_right hRoot (Nat.cast_nonneg (α := ℝ) n)
  have hWeights : (q:ℝ)+1+5*(l:ℝ) ≤ 7 := by
    have hNat : q+1+5*l ≤ 7 := by omega
    exact_mod_cast hNat
  have hA := mul_le_mul_of_nonneg_left hRootN (show 0 ≤ (q:ℝ)+1 by positivity)
  have hB := mul_le_mul_of_nonneg_right hWeights (show 0 ≤ Real.sqrt ρ*(n:ℝ) by positivity)
  have hz : (z:ℝ) ≤ 7*Real.sqrt ρ*(n:ℝ) := by nlinarith only [hDeleted,hA,hB]
  refine ⟨hz,?_⟩
  have hC := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hC,hz,hRootN,hMass]

end OverfullWork.ChenShan
