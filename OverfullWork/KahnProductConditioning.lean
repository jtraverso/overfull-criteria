module

public import OverfullWork.KahnConcentration

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Fintype (A i)]

/-- The mass of the event that each coordinate satisfies its own
restriction is the product of the separate event masses. -/
theorem product_restriction_mass
    (q : ∀ i, A i → ℝ) (P : ∀ i, A i → Prop) [∀ i a, Decidable (P i a)] :
    (∑ x : ∀ i, A i, if ∀ i, P i (x i) then ∏ i, q i (x i) else 0) =
      ∏ i, ∑ a, if P i a then q i a else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ i, P i (x i)
  · simp only [ite_eq_left hx,ite_eq_left (hx _)]
  · rw [ite_eq_right hx]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

/-- Conditioning a finite product law on separate restrictions keeps
the coordinates independent. This returns the normalized factor
laws, the factorization of each conditional point mass, and the
corresponding identity for the conditional expectation. -/
theorem product_condition_on_restrictions
    (q : ∀ i, A i → ℝ) (P : ∀ i, A i → Prop) [∀ i a, Decidable (P i a)]
    (hMass : ∀ i, 0 < ∑ a, if P i a then q i a else 0) :
    let z := fun i => ∑ a, if P i a then q i a else 0
    let p := fun i a => (if P i a then q i a else 0) / z i
    (∀ i, ∑ a, p i a = 1) ∧
    (∀ x : ∀ i, A i, (∏ i, p i (x i)) =
      (if ∀ i, P i (x i) then ∏ i, q i (x i) else 0) / ∏ i, z i) ∧
    ∀ X : (∀ i, A i) → ℝ, productMean p X =
      (∑ x : ∀ i, A i, if ∀ i, P i (x i) then (∏ i, q i (x i))*X x else 0) /
        (∑ x : ∀ i, A i, if ∀ i, P i (x i) then ∏ i, q i (x i) else 0) := by
  intro z p
  have hNorm (i : ι) : (∑ a, p i a) = 1 := by
    simp only [p,div_eq_mul_inv,← sum_mul]
    exact div_self (hMass i).ne'
  have hPoint (x : ∀ i, A i) : (∏ i, p i (x i)) =
      (if ∀ i, P i (x i) then ∏ i, q i (x i) else 0) / ∏ i, z i := by
    simp only [p,prod_div_distrib]
    congr 1
    by_cases hx : ∀ i, P i (x i)
    · simp only [ite_eq_left hx,ite_eq_left (hx _)]
    · rw [ite_eq_right hx]
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  refine ⟨hNorm,hPoint,?_⟩
  intro X
  rw [product_restriction_mass q P]
  unfold productMean
  simp_rw [hPoint,div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ i, P i (x i)
  · rw [ite_eq_left hx,ite_eq_left hx]
    dsimp only [z]
    ring
  · simp [hx]

/-- Mapping the coordinates separately preserves the product law. -/
theorem productMean_map {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (q : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (X : (∀ i, B i) → ℝ) :
    productMean q (fun x => X (fun i => f i (x i))) =
      productMean (fun i b => ∑ a, if f i a = b then q i a else 0) X := by
  classical
  unfold productMean
  have h (x : ∀ i, A i) :
      (∏ i, q i (x i))*X (fun i => f i (x i)) =
        ∑ y : ∀ i, B i, if ∀ i, f i (x i) = y i then (∏ i, q i (x i))*X y else 0 := by
    rw [sum_eq_single (fun i => f i (x i))]
    · simp
    · intro y _ hy
      rw [ite_eq_right (fun he => hy (funext he).symm)]
    · simp
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← product_restriction_mass q (fun i a => f i a = y i),sum_mul]
  apply sum_congr rfl
  intro x _
  split <;> simp_all

end OverfullWork.Kahn
