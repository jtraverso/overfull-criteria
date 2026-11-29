module

public import OverfullWork.DirectedPairEnergy
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs DirectedPairEnergy
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem incidences_of_indexed_cells {I J : Type*} [Fintype I] [Fintype J]
    (D : Digraph V) (A : I → Finset V) (B : J → Finset V)
    (hA : Pairwise (fun i i' => Disjoint (A i) (A i')))
    (hB : Pairwise (fun j j' => Disjoint (B j) (B j'))) :
    incidences D (univ.biUnion A) (univ.biUnion B) = ∑ i, ∑ j, incidences D (A i) (B j) := by
  have hIn (v : V) : inNeighbours D (univ.biUnion A) v = ∑ i, inNeighbours D (A i) v := by
    unfold inNeighbours
    simp only [card_filter]
    exact sum_biUnion (fun i _ i' _ h => hA h)
  unfold incidences
  rw [sum_biUnion (fun j _ j' _ h => hB h)]
  simp_rw [hIn]
  calc
    _ = ∑ j, ∑ i, ∑ v ∈ B j, inNeighbours D (A i) v := by
      exact sum_congr rfl (fun j _ => sum_comm)
    _ = _ := sum_comm

private theorem weighted_density_of_indexed_cells {I J : Type*} [Fintype I] [Fintype J]
    (D : Digraph V) (A : I → Finset V) (B : J → Finset V)
    (hA : Pairwise (fun i i' => Disjoint (A i) (A i')))
    (hB : Pairwise (fun j j' => Disjoint (B j) (B j'))) :
    mass (univ.biUnion A) (univ.biUnion B) * density D (univ.biUnion A) (univ.biUnion B) =
      ∑ i, ∑ j, mass (A i) (B j)*density D (A i) (B j) := by
  simp only [density_mass]
  exact_mod_cast incidences_of_indexed_cells D A B hA hB

private theorem sum_rectangle_products {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) :
    (∑ i, ∑ j, x i*y j) = (∑ i, x i)*(∑ j, y j) := by
  simp_rw [← mul_sum, ← sum_mul]

/-- Lift a scaled density estimate from a common refinement to its
union. In a large rectangle the small pieces have combined weight at
most `2 * theta / epsilon`. No density estimate is required there. -/
theorem density_discrepancy_of_partition_rectangles {I J : Type*} [Fintype I] [Fintype J]
    (D R : Digraph V) (A : I → Finset V) (B : J → Finset V)
    (hA : Pairwise (fun i i' => Disjoint (A i) (A i')))
    (hB : Pairwise (fun j j' => Disjoint (B j) (B j')))
    {p δ θ ε : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hδ : 0 ≤ δ)
    (hθ : 0 ≤ θ) (hε : 0 < ε)
    (hLocal : ∀ i j, ∀ S ⊆ A i, ∀ T ⊆ B j,
      θ*((A i).card:ℝ) ≤ S.card → θ*((B j).card:ℝ) ≤ T.card →
      |density R S T-p*density D S T| ≤ δ)
    (X Y : Finset V) (hX : X ⊆ univ.biUnion A) (hY : Y ⊆ univ.biUnion B)
    (hXLarge : ε*((univ.biUnion A).card:ℝ) ≤ X.card)
    (hYLarge : ε*((univ.biUnion B).card:ℝ) ≤ Y.card) :
    |density R X Y-p*density D X Y| ≤ δ+2*θ/ε := by
  let S i := X ∩ A i
  let T j := Y ∩ B j
  have hS : univ.biUnion S = X := by
    have h := inter_biUnion X (univ : Finset I) A
    rw [inter_eq_left.mpr hX] at h
    exact h.symm
  have hT : univ.biUnion T = Y := by
    have h := inter_biUnion Y (univ : Finset J) B
    rw [inter_eq_left.mpr hY] at h
    exact h.symm
  have hSD : Pairwise (fun i i' => Disjoint (S i) (S i')) :=
    fun _ _ h => (hA h).mono inter_subset_right inter_subset_right
  have hTD : Pairwise (fun j j' => Disjoint (T j) (T j')) :=
    fun _ _ h => (hB h).mono inter_subset_right inter_subset_right
  let x (i : I) : ℝ := (S i).card
  let y (j : J) : ℝ := (T j).card
  let smallX i := if θ*((A i).card:ℝ) ≤ x i then 0 else x i
  let smallY j := if θ*((B j).card:ℝ) ≤ y j then 0 else y j
  have hx (i : I) : 0 ≤ x i := Nat.cast_nonneg _
  have hy (j : J) : 0 ≤ y j := Nat.cast_nonneg _
  have hx₀ (i : I) : 0 ≤ smallX i := by unfold smallX; split_ifs; exacts [le_rfl,hx i]
  have hy₀ (j : J) : 0 ≤ smallY j := by unfold smallY; split_ifs; exacts [le_rfl,hy j]
  have hSizeX : (∑ i, x i) = (X.card:ℝ) := by
    rw [← hS, card_biUnion (fun i _ j _ h => hSD h),Nat.cast_sum]
  have hSizeY : (∑ j, y j) = (Y.card:ℝ) := by
    rw [← hT, card_biUnion (fun i _ j _ h => hTD h),Nat.cast_sum]
  have hSmallX : (∑ i, smallX i) ≤ (θ/ε)*X.card := by
    calc
      _ ≤ ∑ i, θ*((A i).card:ℝ) := by
        apply sum_le_sum
        intro i _
        unfold smallX
        split_ifs with hi
        · positivity
        · exact (lt_of_not_ge hi).le
      _ = θ*((univ.biUnion A).card:ℝ) := by
        rw [card_biUnion (fun i _ j _ h => hA h),Nat.cast_sum,mul_sum]
      _ = (θ/ε)*(ε*((univ.biUnion A).card:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hXLarge (div_nonneg hθ hε.le)
  have hSmallY : (∑ j, smallY j) ≤ (θ/ε)*Y.card := by
    calc
      _ ≤ ∑ j, θ*((B j).card:ℝ) := by
        apply sum_le_sum
        intro j _
        unfold smallY
        split_ifs with hj
        · positivity
        · exact (lt_of_not_ge hj).le
      _ = θ*((univ.biUnion B).card:ℝ) := by
        rw [card_biUnion (fun i _ j _ h => hB h),Nat.cast_sum,mul_sum]
      _ = (θ/ε)*(ε*((univ.biUnion B).card:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hYLarge (div_nonneg hθ hε.le)
  let dev i j := density R (S i) (T j)-p*density D (S i) (T j)
  have hUncontrolled (i : I) (j : J) : |dev i j| ≤ 1 := by
    have hR₀ := density_nonneg R (S i) (T j)
    have hR₁ := density_le_one R (S i) (T j)
    have hD₀ := mul_nonneg hp (density_nonneg D (S i) (T j))
    have hD₁ := (mul_le_of_le_one_left (density_nonneg D (S i) (T j)) hp₁).trans
      (density_le_one D (S i) (T j))
    exact abs_le.mpr ⟨by dsimp [dev]; linarith only [hR₀,hD₁],
      by dsimp [dev]; linarith only [hR₁,hD₀]⟩
  have hRect (i : I) (j : J) :
      |x i*y j*dev i j| ≤ δ*(x i*y j)+smallX i*y j+x i*smallY j := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hx i) (hy j))]
    by_cases hi : θ*((A i).card:ℝ) ≤ x i
    · by_cases hj : θ*((B j).card:ℝ) ≤ y j
      · have h := mul_le_mul_of_nonneg_left
          (hLocal i j (S i) inter_subset_right (T j) inter_subset_right hi hj)
          (mul_nonneg (hx i) (hy j))
        simpa only [dev,smallX,smallY,hi,hj,ite_true,zero_mul,mul_zero,add_zero,mul_comm _ δ] using h
      · have h := mul_le_mul_of_nonneg_left (hUncontrolled i j) (mul_nonneg (hx i) (hy j))
        simp only [mul_one] at h
        rw [show smallY j = y j from ite_eq_right hj]
        linarith only [h,mul_nonneg hδ (mul_nonneg (hx i) (hy j)),mul_nonneg (hx₀ i) (hy j)]
    · have h := mul_le_mul_of_nonneg_left (hUncontrolled i j) (mul_nonneg (hx i) (hy j))
      simp only [mul_one] at h
      rw [show smallX i = x i from ite_eq_right hi]
      linarith only [h,mul_nonneg hδ (mul_nonneg (hx i) (hy j)),mul_nonneg (hx i) (hy₀ j)]
  have hMass (H : Digraph V) :
      mass X Y*density H X Y = ∑ i, ∑ j, x i*y j*density H (S i) (T j) := by
    simpa only [hS,hT,mass,x,y] using weighted_density_of_indexed_cells H S T hSD hTD
  have hSum : mass X Y*(density R X Y-p*density D X Y) = ∑ i, ∑ j, x i*y j*dev i j := by
    rw [mul_sub, mul_left_comm _ p, hMass, hMass]
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [dev]
    ring
  have hBound :
      |mass X Y*(density R X Y-p*density D X Y)| ≤ (δ+2*θ/ε)*mass X Y := by
    rw [hSum]
    calc
      _ ≤ ∑ i, ∑ j, |x i*y j*dev i j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, (δ*(x i*y j)+smallX i*y j+x i*smallY j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hRect i j
      _ = δ*mass X Y + (∑ i, smallX i)*Y.card + (X.card:ℝ)*(∑ j, smallY j) := by
        simp only [sum_add_distrib,show ∀ i j, δ*(x i*y j) = (δ*x i)*y j from
          fun i j => (mul_assoc _ _ _).symm]
        rw [sum_rectangle_products,sum_rectangle_products,sum_rectangle_products,
          ← mul_sum,hSizeX,hSizeY]
        unfold mass
        ring
      _ ≤ (δ+2*θ/ε)*mass X Y := by
        have h1 := mul_le_mul_of_nonneg_right hSmallX (Nat.cast_nonneg (α := ℝ) Y.card)
        have h2 := mul_le_mul_of_nonneg_left hSmallY (Nat.cast_nonneg (α := ℝ) X.card)
        calc
          _ ≤ δ*mass X Y + ((θ/ε)*X.card)*Y.card +
              (X.card:ℝ)*((θ/ε)*Y.card) := add_le_add (add_le_add_right h1 _) h2
          _ = _ := by unfold mass; ring
  have hArea : 0 ≤ mass X Y := by dsimp [mass]; positivity
  rcases hArea.eq_or_lt with hz | hz
  · have hd (H : Digraph V) : density H X Y = 0 := by
      change (incidences H X Y:ℝ)/mass X Y = 0
      rw [← hz,div_zero]
    rw [hd,hd,mul_zero,sub_zero,abs_zero]
    positivity
  · rw [abs_mul,abs_of_pos hz] at hBound
    exact (mul_le_mul_iff_right₀ hz).mp (hBound.trans_eq (mul_comm _ _))

end OverfullWork.ChenShan
