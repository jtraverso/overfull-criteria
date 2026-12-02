module

public import OverfullWork.KahnConcentration
import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

section Influence

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)] {T E : Type*}

/-- Interchanging the sums in Kahn's (68). Each copy in the path tree
is charged the total marginal of its projected edge over the late colors. -/
theorem weighted_matching_expectation_sum
    (q : ∀ j, A j → ℝ) (hit : ∀ j, A j → E → Prop)
    [∀ j a e, Decidable (hit j a e)] (J : Finset (Fin n))
    (P : Finset T) (π : T → E) (w : T → ℝ) :
    (∑ j ∈ J, ∑ a, q j a * (∑ t ∈ P, if hit j a (π t) then w t else 0)) =
      ∑ t ∈ P, w t * (∑ j ∈ J, ∑ a, if hit j a (π t) then q j a else 0) := by
  simp_rw [mul_sum]
  conv_lhs =>
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  by_cases h : hit j a (π t) <;> simp [h,mul_comm]

/-- The concentration step in (52) from the weighted influence
estimates (61) and (63)–(69). The weights used by late colors are
determined by the first block. The total late marginal at each projected
edge and the sum of its weighted path copies pay for all late colors. -/
theorem edge_marginal_exp_moment_of_weighted_influences
    (q : ∀ j, A j → ℝ) (x₀ : ∀ j, A j) (X : (∀ j, A j) → ℝ)
    (m : ℕ) (cap H M η : ℝ)
    (hit : ∀ j, A j → E → Prop) [∀ j a e, Decidable (hit j a e)]
    (P : Finset T) (π : T → E) (w : (∀ j, A j) → T → ℝ)
    (hq : ∀ j a, 0 ≤ q j a) (hNorm : ∀ j, ∑ a, q j a = 1)
    (hCap : 0 ≤ cap) (hη : |η| * cap ≤ 1) (hM : 0 ≤ M)
    (hW : ∀ x t, t ∈ P → 0 ≤ w x t) (hTotalWeight : ∀ x, ∑ t ∈ P, w x t ≤ H)
    (hPrefix : ∀ x y, (∀ j : Fin n, (j:ℕ) < m → x j = y j) → w x = w y)
    (hLateMass : ∀ t ∈ P, (∑ j ∈ univ.filter (fun j : Fin n => m ≤ (j:ℕ)),
      ∑ a, if hit j a (π t) then q j a else 0) ≤ M)
    (hLateCap : ∀ x (j : Fin n) a, m ≤ (j:ℕ) →
      (∑ t ∈ P, if hit j a (π t) then w x t else 0) ≤ cap)
    (hChange : ∀ j (x y : ∀ k, A k), x j = x₀ j → (∀ k, k ≠ j → x k = y k) →
      |X y-X x| ≤ if (j:ℕ) < m then cap else ∑ t ∈ P, if hit j (y j) (π t) then w x t else 0) :
    productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤
      Real.exp (2*η^2*(cap*((m:ℝ)*cap+M*H))) := by
  let b (x : ∀ j, A j) (j : Fin n) (a : A j) :=
    if (j:ℕ) < m then cap else ∑ t ∈ P, if hit j a (π t) then w x t else 0
  apply fin_product_adaptive_exp_moment_le q b x₀ (fun _ => cap) X η _ hq hNorm
    (hη := fun _ => hη)
  · intro x j a
    by_cases hj : (j:ℕ) < m
    · simpa only [b,hj,ite_true] using And.intro hCap (le_refl cap)
    · simp only [b,hj,ite_false]
      refine ⟨sum_nonneg (fun t ht => ?_),hLateCap x j a (Nat.le_of_not_gt hj)⟩
      split
      · exact hW x t ht
      · exact le_rfl
  · intro j x y hxy
    by_cases hj : (j:ℕ) < m
    · simp [b,hj]
    · have hj' : m ≤ j.val := Nat.le_of_not_gt hj
      have h := hPrefix x y (fun k hk => hxy k
        (show k.val < j.val from hk.trans_le hj'))
      simp [b,hj,h]
  · exact hChange
  · intro x
    let S := univ.filter (fun j : Fin n => (j:ℕ) < m)
    let J := univ.filter (fun j : Fin n => m ≤ (j:ℕ))
    have hJ : J = univ \ S := by
      ext j
      simp [S,J]
    have hCapSum : (∑ j ∈ S, ∑ a, q j a*b x j a) ≤ (m:ℝ)*cap := by
      have hEach (j : Fin n) (hj : j ∈ S) : (∑ a, q j a*b x j a) = cap := by
        have hj' := (mem_filter.mp hj).2
        simp only [b,hj',ite_true,← sum_mul,hNorm,one_mul]
      calc
        _ = ∑ _j ∈ S, cap := sum_congr rfl hEach
        _ = (S.card:ℝ)*cap := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by
          dsimp only [S]
          rw [Fin.card_filter_val_lt]
          exact min_le_right _ _)) hCap
    have hLateSum : (∑ j ∈ J, ∑ a, q j a*b x j a) ≤ M*H := by
      have hEach (j : Fin n) (hj : j ∈ J) :
          (∑ a, q j a*b x j a) =
          ∑ a, q j a*(∑ t ∈ P, if hit j a (π t) then w x t else 0) := by
        have hj' := Nat.not_lt.mpr (mem_filter.mp hj).2
        simp only [b,hj',ite_false]
      rw [sum_congr rfl hEach,weighted_matching_expectation_sum q hit J P π (w x)]
      calc
        _ ≤ ∑ t ∈ P, w x t*M := sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hLateMass t ht) (hW x t ht)
        _ ≤ _ := by
          rw [← sum_mul,mul_comm]
          exact mul_le_mul_of_nonneg_left (hTotalWeight x) hM
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left ?_ hCap
    have hSplit := sum_sdiff (s₁ := S) (f := fun j => ∑ a, q j a*b x j a) (subset_univ S)
    rw [← hJ] at hSplit
    rw [← hSplit]
    linarith only [hCapSum,hLateSum]

/-- The scale conversion in (52): a linear number of early colors
with per-coordinate cap at most `A₀/D`, plus a constant total
weighted contribution from the late colors. -/
theorem edge_marginal_budget_scale (m : ℕ) (cap D A₀ B₀ M H : ℝ)
    (hD : 0 < D) (hCap : 0 ≤ cap) (hCapD : cap ≤ A₀/D)
    (hm : (m:ℝ) ≤ B₀*D) (hB : 0 ≤ B₀) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    2*(cap*((m:ℝ)*cap+M*H)) ≤ (2*A₀*(B₀*A₀+M*H))/D := by
  have hA : 0 ≤ A₀ := by
    have := (le_div_iff₀ hD).mp hCapD
    exact (mul_nonneg hCap hD.le).trans this
  have hEarly : (m:ℝ)*cap ≤ B₀*A₀ := by
    calc
      _ ≤ (B₀*D)*cap := mul_le_mul_of_nonneg_right hm hCap
      _ ≤ (B₀*D)*(A₀/D) := mul_le_mul_of_nonneg_left hCapD (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ 2*((A₀/D)*(B₀*A₀+M*H)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hCapD (add_le_add hEarly le_rfl) (by positivity) (by positivity)
    _ = _ := by ring

/-- The two-sided tail (53) at the scale of (52). -/
theorem edge_marginal_tail_of_moment
    (q : ∀ j, A j → ℝ) (X : (∀ j, A j) → ℝ) (D C β : ℝ)
    (hq : ∀ j a, 0 ≤ q j a) (hD : 0 < D) (hC : 0 < C)
    (hβ : 0 ≤ β) (hβ₂ : β ≤ 2)
    (hMoment : ∀ η, |η| ≤ D/C →
      productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤ Real.exp (C*η^2/D)) :
    (∑ x : ∀ j, A j, if β ≤ |X x-productMean q X| then ∏ j, q j (x j) else 0) ≤
      2*Real.exp (-β^2*D/(4*C)) := by
  have hRange : β ≤ (D/C)*(2*C/D) := by
    rw [show (D/C)*(2*C/D) = 2 by field_simp]
    exact hβ₂
  have h := two_sided_tail_of_exp_moment (fun x : ∀ j, A j => ∏ j, q j (x j))
    (fun x => X x-productMean q X) (fun x => prod_nonneg fun j _ => hq j (x j))
    (D/C) (2*C/D) β (by positivity) hβ hRange (by
      intro η hη
      have hExponent : η^2*(2*C/D)/2 = C*η^2/D := by ring
      rw [hExponent]
      exact hMoment η hη)
  exact h.trans_eq (by
    congr 2
    field_simp
    norm_num)

end Influence

end OverfullWork.Kahn
