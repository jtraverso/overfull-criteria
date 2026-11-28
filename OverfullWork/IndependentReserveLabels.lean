module

public import OverfullWork.IndependentBernoulliSampling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.IndependentReserveLabels

open Finset IndependentBernoulliSampling
open scoped Classical

variable {E L : Type*} [Fintype E] [Fintype L] [Nonempty L]

/-- Each edge chooses an independent uniform label from a finite alphabet. -/
noncomputable def weight (_ : E → L) : ℝ :=
  ∏ _ : E, (Fintype.card L : ℝ)⁻¹

/-- The probability that a uniform label passes the given test. -/
noncomputable def rate (accept : L → Bool) : ℝ :=
  ∑ _ ∈ univ.filter (fun a => accept a = true), (Fintype.card L : ℝ)⁻¹

private theorem uniform_sum : (∑ _ : L, (Fintype.card L : ℝ)⁻¹) = 1 := by
  have h : (Fintype.card L : ℝ) ≠ 0 := by positivity
  simp [h]

private theorem weight_nonneg (w : E → L) : 0 ≤ weight w :=
  prod_nonneg fun _ _ => by positivity

private theorem sum_weight : (∑ w : E → L, weight w) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : E => L) (fun _ _ => (Fintype.card L : ℝ)⁻¹)]
  simp only [uniform_sum,prod_const_one]

private theorem rate_nonneg (accept : L → Bool) : 0 ≤ rate accept :=
  sum_nonneg fun _ _ => by positivity

private theorem rate_le_one (accept : L → Bool) : rate accept ≤ 1 := by
  rw [← uniform_sum (L := L)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private theorem coordinate_mass (accept : L → Bool) (b : Bool) :
    (∑ a : L, if accept a = b then (Fintype.card L : ℝ)⁻¹ else 0) =
      if b then rate accept else 1 - rate accept := by
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    have h := sum_filter_add_sum_filter_not (s := (univ : Finset L))
      (p := fun a => accept a = true) (f := fun _ => (Fintype.card L : ℝ)⁻¹)
    rw [uniform_sum] at h
    rw [← sum_filter]
    simp only [Bool.not_eq_true] at h
    unfold rate
    linarith only [h]
  · rw [← sum_filter]
    rfl

private theorem fiber_mass (accept : E → L → Bool) (b : E → Bool) :
    (∑ w ∈ univ.filter (fun w : E → L => (fun e => accept e (w e)) = b), weight w) =
      mass (fun e => rate (accept e)) b := by
  let f (e : E) (a : L) := if accept e a = b e then (Fintype.card L : ℝ)⁻¹ else 0
  rw [sum_filter, mass]
  have h (w : E → L) :
      (if (fun e => accept e (w e)) = b then weight w else 0) = ∏ e, f e (w e) := by
    split_ifs with hw
    · have he (e : E) : accept e (w e) = b e := congrFun hw e
      simp [f,he,weight]
    · obtain ⟨e,he⟩ := not_forall.mp (fun h => hw (funext h))
      exact (prod_eq_zero (mem_univ e) (by simp [f,he])).symm
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : E => L) f]
  simp_rw [f,coordinate_mass]

/-- For any one test, the indicators of label acceptance have the
independent Bernoulli law with their coordinatewise acceptance rates. -/
theorem event_mass (accept : E → L → Bool) (bad : (E → Bool) → Prop) :
    (∑ w ∈ univ.filter (fun w : E → L => bad (fun e => accept e (w e))), weight w) =
      ∑ b ∈ univ.filter bad, mass (fun e => rate (accept e)) b := by
  let g (w : E → L) (e : E) := accept e (w e)
  change (∑ w ∈ univ.filter (fun w => bad (g w)), weight w) = _
  calc
    _ = ∑ b ∈ univ.filter bad, ∑ w ∈ univ.filter (fun w : E → L => g w = b), weight w := by
      simp_rw [sum_filter]
      have hSplit (b : E → Bool) :
          (if bad b then ∑ w, if g w=b then weight w else 0 else 0) =
            ∑ w, if g w=b ∧ bad b then weight w else 0 := by
        by_cases hb : bad b <;> simp [hb]
      simp_rw [hSplit]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [sum_eq_single (g w)]
      · simp
      · intro b _ hne
        simp [Ne.symm hne]
      · simp
    _ = _ := sum_congr rfl fun b _ => fiber_mass accept b

/-- Different tests may accept different subsets of labels on the same
edge. One assignment controls every count when the sum of their
two-sided tail bounds is below one. -/
theorem exists_labels_of_count_budget {J : Type*} [Fintype J]
    (S : J → Finset E) (accept : J → E → L → Bool) (M D : J → ℝ)
    (hM : ∀ j, 0 < M j)
    (hMean : ∀ j, mean (fun e => rate (accept j e)) (S j) ≤ M j)
    (hD : ∀ j, 0 ≤ D j) (hD' : ∀ j, D j ≤ 2 * M j)
    (hUnion : (∑ j, 2 * Real.exp (-(D j ^ 2 / (4 * M j)))) < 1) :
    ∃ w : E → L, ∀ j, |count (S j) (fun e => accept j e (w e)) -
      mean (fun e => rate (accept j e)) (S j)| < D j := by
  let bad (j : J) (b : E → Bool) :=
    D j ≤ |count (S j) b - mean (fun e => rate (accept j e)) (S j)|
  have hTail (j : J) :
      (∑ w ∈ univ.filter (fun w : E → L => bad j (fun e => accept j e (w e))), weight w) ≤
        2 * Real.exp (-(D j ^ 2 / (4 * M j))) := by
    rw [event_mass (accept j) (bad j)]
    exact abs_tail_bound_of_mean_le _ (fun _ => rate_nonneg _) (fun _ => rate_le_one _)
      (S j) (hM j) (hMean j) (hD j) (hD' j)
  obtain ⟨w,hw⟩ := exists_avoiding_finite_events weight weight_nonneg sum_weight
    (fun j w => bad j (fun e => accept j e (w e))) _ hTail hUnion
  exact ⟨w,fun j => lt_of_not_ge (hw j)⟩

end OverfullWork.IndependentReserveLabels
