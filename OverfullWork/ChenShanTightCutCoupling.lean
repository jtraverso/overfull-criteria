module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {I J E : Type*} [Fintype I] [Fintype J]

/-- Couple two laws across a tight cut. A matching on a contracted
side is tagged by its unique edge at the contracted vertex. Its
weight is coupled only with matchings carrying the same edge tag. -/
noncomputable def tightCutCoupledWeight (a : I → E) (b : J → E)
    (p : I → ℝ) (q : J → ℝ) (mass : E → ℝ) (i : I) (j : J) : ℝ :=
  if a i = b j then p i * q j / mass (a i) else 0

private theorem tightCutCoupling_row (a : I → E) (b : J → E)
    (p : I → ℝ) (q : J → ℝ) (mass : E → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hLeft : ∀ e, (∑ i ∈ univ.filter (fun i => a i = e), p i) = mass e)
    (hRight : ∀ e, (∑ j ∈ univ.filter (fun j => b j = e), q j) = mass e) (i : I) :
    (∑ j, tightCutCoupledWeight a b p q mass i j) = p i := by
  have hi : p i ≤ mass (a i) := (single_le_sum (fun j _ => hp j)
    (show i ∈ univ.filter (fun j => a j = a i) from
      mem_filter.mpr ⟨mem_univ _,rfl⟩)).trans_eq (hLeft (a i))
  calc
    _ = ∑ j ∈ univ.filter (fun j => b j = a i), p i * q j / mass (a i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      simp only [tightCutCoupledWeight,show a i = b j ↔ b j = a i from eq_comm]
    _ = p i * (mass (a i)) / mass (a i) := by rw [← sum_div,← mul_sum,hRight]
    _ = p i := by
      by_cases h : mass (a i) = 0
      · have hz : p i = 0 := le_antisymm (hi.trans_eq h) (hp i)
        rw [hz,zero_mul,zero_div]
      · exact mul_div_cancel_right₀ _ h

/-- The coupling keeps both original marginal laws and gives zero
weight to pairs with different crossing-edge labels. -/
theorem tightCutCoupling_marginals (a : I → E) (b : J → E)
    (p : I → ℝ) (q : J → ℝ) (mass : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hLeft : ∀ e, (∑ i ∈ univ.filter (fun i => a i = e), p i) = mass e)
    (hRight : ∀ e, (∑ j ∈ univ.filter (fun j => b j = e), q j) = mass e) :
    (∀ i, (∑ j, tightCutCoupledWeight a b p q mass i j) = p i) ∧
    (∀ j, (∑ i, tightCutCoupledWeight a b p q mass i j) = q j) ∧
    (∀ i j, 0 ≤ tightCutCoupledWeight a b p q mass i j) ∧
    (∀ i j, a i ≠ b j → tightCutCoupledWeight a b p q mass i j = 0) := by
  have hCol (j : J) := tightCutCoupling_row b a q p mass hq hRight hLeft j
  refine ⟨tightCutCoupling_row a b p q mass hp hLeft hRight,?_,?_,?_⟩
  · intro j
    rw [← hCol j]
    apply sum_congr rfl
    intro i _
    by_cases h : a i = b j
    · simp [tightCutCoupledWeight,h,mul_comm]
    · simp [tightCutCoupledWeight,h,Ne.symm h]
  · intro i j
    have hm : 0 ≤ mass (a i) := by rw [← hLeft]; exact sum_nonneg (fun j _ => hp j)
    unfold tightCutCoupledWeight
    split_ifs
    · exact div_nonneg (mul_nonneg (hp i) (hq j)) hm
    · exact le_rfl
  · intro i j h
    simp [tightCutCoupledWeight,h]

end OverfullWork.ChenShan
