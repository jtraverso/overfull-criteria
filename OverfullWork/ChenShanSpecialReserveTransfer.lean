module

public import OverfullWork.ChenShanSpecialReservePairs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

variable {V J : Type*}

/-- Convert an incidence error proportional to the rectangle area into
a density error. Empty rectangles have zero density in Lean. -/
theorem scaled_density_of_incidence_discrepancy (D R : Digraph V) (X Y : Finset V)
    {p δ : ℝ} (hδ : 0 ≤ δ)
    (h : |(incidences R X Y : ℝ)-p*incidences D X Y| ≤ δ*(X.card*Y.card : ℝ)) :
    |density R X Y-p*density D X Y| ≤ δ := by
  let m : ℝ := (X.card : ℝ)*Y.card
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hEq :
      density R X Y-p*density D X Y =
        ((incidences R X Y : ℝ)-p*incidences D X Y)/m := by
    simp only [density,m,mul_div_assoc,sub_div]
  rw [hEq,abs_div,abs_of_nonneg hm]
  rcases hm.eq_or_lt with h0 | hpos
  · simpa [← h0] using hδ
  · exact (div_le_iff₀ hpos).mpr (by simpa [m,mul_comm δ] using h)

/-- Regularity and its lower density bound survive scaled sampling of
the full block and its large subrectangles. -/
theorem uniform_and_density_of_scaled_discrepancies (D R : Digraph V) (A B : Finset V)
    {p δ ε₀ ε d d₀ : ℝ} (hp : 0 < p) (hε : ε₀ ≤ ε) (hεOne : ε ≤ 1)
    (hTol : 2*δ+p*ε₀ ≤ ε) (hFloor : d₀+δ ≤ p*d)
    (hBase : IsUniform D ε₀ A B) (hDensity : d ≤ density D A B)
    (hRect : ∀ X ⊆ A, ∀ Y ⊆ B, (A.card:ℝ)*ε ≤ (X.card:ℝ) →
      (B.card:ℝ)*ε ≤ (Y.card:ℝ) → |density R X Y-p*density D X Y| ≤ δ) :
    IsUniform R ε A B ∧ d₀ ≤ density R A B := by
  have hFull := hRect A Subset.rfl B Subset.rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
  refine ⟨?_,?_⟩
  · intro X hX Y hY hx hy
    have hDev := hBase X hX Y hY
      ((mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)).trans hx)
      ((mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)).trans hy)
    have hScaled : |p*(density D X Y-density D A B)| < p*ε₀ := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_lt_mul_of_pos_left hDev hp
    calc
      _ = |(density R X Y-p*density D X Y) +
          p*(density D X Y-density D A B) - (density R A B-p*density D A B)| := by congr 1; ring
      _ ≤ |(density R X Y-p*density D X Y) +
          p*(density D X Y-density D A B)| + |density R A B-p*density D A B| := abs_sub _ _
      _ ≤ |density R X Y-p*density D X Y| +
          |p*(density D X Y-density D A B)| + |density R A B-p*density D A B| :=
        add_le_add_left (abs_add_le _ _) _
      _ < ε := by linarith only [hRect X hX Y hY hx hy,hFull,hScaled,hTol]
  · have hScaled := mul_le_mul_of_nonneg_left hDensity hp.le
    linarith only [hScaled,hFloor,(abs_le.mp hFull).1]

/-- Transport a relative profile test through changes to both the profiles
and the partition cells. Errors are measured against the new cell sizes. -/
theorem uniformProfileCell_of_adjusted_scaled_discrepancies
    (profiles sampled : J → Finset V) (Pold Aold P A : Finset V) {ℓ : ℕ}
    {p δ ε₀ ε : ℝ} (hℓ : 0 < ℓ) (hSize : P.card = ℓ*A.card)
    (hp : 0 < p) (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε)
    (hThreshold : p*(ε₀*(Pold.card:ℝ))+δ*P.card ≤ ε*P.card) (hError : (2+ε₀)*δ ≤ (ε-ε₀)*ε)
    (hBase : UniformProfileCell profiles Pold Aold ℓ ε₀)
    (hParent : ∀ j, |profileCount P (sampled j)-p*profileCount Pold (profiles j)| ≤
      δ*(P.card : ℝ))
    (hCell : ∀ j, |profileCount A (sampled j)-p*profileCount Aold (profiles j)| ≤
      δ*(A.card : ℝ)) :
    UniformProfileCell sampled P A ℓ ε := by
  have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hSizeR : (P.card : ℝ) = (ℓ:ℝ)*A.card := by exact_mod_cast hSize
  let m : ℝ := (P.card : ℝ)
  let l : ℝ := ℓ
  intro j hj
  let q := profileCount Pold (profiles j)
  let qr := profileCount P (sampled j)
  let a := profileCount Aold (profiles j)
  let ar := profileCount A (sampled j)
  change ε*m ≤ qr at hj
  have hP : |qr-p*q| ≤ δ*m := hParent j
  have hpq : p*(ε₀*(Pold.card:ℝ)) ≤ p*q := by
    change p*(ε₀*(Pold.card:ℝ))+δ*m ≤ ε*m at hThreshold
    linarith only [hThreshold,hj,(abs_le.mp hP).2]
  have hA : |ar-p*a| ≤ δ*(m/l) := by
    have hm : m/l = A.card := by
      change (P.card : ℝ)/(ℓ : ℝ) = _
      rw [hSizeR,mul_comm,mul_div_cancel_right₀ _ hℓR.ne']
    rw [hm]
    exact hCell j
  have hRaw : |a-q/l| ≤ ε₀*(q/l) := hBase j (le_of_mul_le_mul_left hpq hp)
  have hD : |p*(a-q/l)| ≤ ε₀*(p*q/l) := by
    rw [abs_mul,abs_of_pos hp]
    calc
      _ ≤ p*(ε₀*(q/l)) := mul_le_mul_of_nonneg_left hRaw hp.le
      _ = _ := by ring
  have hQ : p*q ≤ qr+δ*m := by linarith only [(abs_le.mp hP).1]
  calc
    |ar-qr/l| = |(ar-p*a) + p*(a-q/l) - (qr-p*q)/l| := by congr 1; ring
    _ ≤ |(ar-p*a) + p*(a-q/l)| + |(qr-p*q)/l| := abs_sub _ _
    _ ≤ |ar-p*a| + |p*(a-q/l)| + |(qr-p*q)/l| := add_le_add_left (abs_add_le _ _) _
    _ ≤ δ*(m/l)+ε₀*(p*q/l)+(δ*m)/l := by
      rw [abs_div,abs_of_pos hℓR]
      exact add_le_add (add_le_add hA hD) (div_le_div_of_nonneg_right hP hℓR.le)
    _ = (δ*m+ε₀*(p*q)+δ*m)/l := by ring
    _ ≤ (ε*qr)/l := by
      apply div_le_div_of_nonneg_right _ hℓR.le
      have h1 := mul_le_mul_of_nonneg_left hQ hε₀
      have h2 := mul_le_mul_of_nonneg_right hError (Nat.cast_nonneg P.card)
      have h3 := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hε)
      change (2+ε₀)*δ*m ≤ (ε-ε₀)*ε*m at h2
      nlinarith only [h1,h2,h3]
    _ = ε*(qr/l) := by ring


/-- The two neighborhood tests of Definition 5.5 (one for each direction)
transfer separately. Both cell and parent discrepancies are measured
against their own sizes. -/
theorem uniformProfileCell_of_scaled_discrepancies
    (profiles sampled : J → Finset V) (P A : Finset V) {ℓ : ℕ}
    {p δ ε₀ ε : ℝ} (hℓ : 0 < ℓ) (hSize : P.card = ℓ*A.card)
    (hp : 0 < p) (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε)
    (hThreshold : p*ε₀+δ ≤ ε) (hError : (2+ε₀)*δ ≤ (ε-ε₀)*ε)
    (hBase : UniformProfileCell profiles P A ℓ ε₀)
    (hParent : ∀ j, |profileCount P (sampled j)-p*profileCount P (profiles j)| ≤
      δ*(P.card : ℝ))
    (hCell : ∀ j, |profileCount A (sampled j)-p*profileCount A (profiles j)| ≤
      δ*(A.card : ℝ)) :
    UniformProfileCell sampled P A ℓ ε := by
  apply uniformProfileCell_of_adjusted_scaled_discrepancies profiles sampled P A P A
    hℓ hSize hp hε₀ hε _ hError hBase hParent hCell
  have h := mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg (α := ℝ) P.card)
  nlinarith only [h]

end OverfullWork.ChenShan
