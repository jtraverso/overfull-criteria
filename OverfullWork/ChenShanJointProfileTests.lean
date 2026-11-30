module

public import OverfullWork.ChenShanPaletteBlockSelection

@[expose] public section

namespace OverfullWork.ChenShan

open Finset UniformSubsetSampling
open scoped Classical

private theorem uniformPermutationMass_sum {W : Type*} [Fintype W] :
    (∑ π : Equiv.Perm W, uniformPermutationMass π) = 1 := by
  have h : (Fintype.card (Equiv.Perm W):ℝ) ≠ 0 := by positivity
  simp only [uniformPermutationMass, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

private theorem uniformPermutationMass_event {W : Type*} [Fintype W]
    (seed : Finset W) (bad : Finset W → Prop) :
    blockMean uniformPermutationMass
      (fun π => eventIndicator (bad (permutationImage seed π))) = probability seed.card bad := by
  have h : (Fintype.card (Equiv.Perm W):ℝ) ≠ 0 := by positivity
  calc
    _ = (Fintype.card (Equiv.Perm W):ℝ)⁻¹ *
        ((univ : Finset (Equiv.Perm W)).filter (fun π => bad (permutationImage seed π))).card := by
      simp only [blockMean, uniformPermutationMass, ← mul_sum]
      congr 1
      simp only [eventIndicator, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      exact sum_congr rfl (fun i _ => by split <;> norm_num)
    _ = _ := by
      rw [permutation_probability, mul_left_comm, inv_mul_cancel₀ h, mul_one]

/-- The uniform finite sum is independent of the enumeration instance. -/
theorem blockMean_le_of_fintype {Ω : Type*} {F G : Fintype Ω}
    {mass test : Ω → ℝ} {r : ℝ} (h : @blockMean Ω F mass test ≤ r) :
    @blockMean Ω G mass test ≤ r := by
  rwa [Subsingleton.elim G F]

/-- Failure of an absolute neighborhood-deviation test under part permutations. -/
noncomputable def jointProfileFailure {I J : Type*} {V : I → Type*}
    [∀ i, Fintype (V i)] (part : J → I) (seed profile : ∀ j, Finset (V (part j)))
    (η : ℝ) (π : ∀ i, Equiv.Perm (V i)) : Prop :=
  ∃ j, η*(seed j).card ≤ |((profile j ∩ permutationImage (seed j) (π (part j))).card:ℝ)-
    (((seed j).card:ℝ)/Fintype.card (V (part j)))*(profile j).card|

/-- A union of profile tests on seeds inside the fine blocks has the sum
of its hypergeometric failure bounds under the very same part permutations. -/
theorem joint_profile_tests_risk {I J : Type*} [Fintype I] [Fintype J]
    {V : I → Type*} [∀ i, Fintype (V i)]
    (part : J → I) (seed profile : ∀ j, Finset (V (part j)))
    (η : ℝ) (hη : 0 ≤ η) (hηTwo : η ≤ 2) :
    blockMean (partProductMass (fun _ => uniformPermutationMass))
      (fun π => eventIndicator (jointProfileFailure part seed profile η π)) ≤
        ∑ j, 2*Real.exp (-(η^2*(seed j).card)/4) := by
  let bad (j : J) (T : Finset (V (part j))) :=
    η*(seed j).card ≤ |((profile j ∩ T).card:ℝ)-
      (((seed j).card:ℝ)/Fintype.card (V (part j)))*(profile j).card|
  let p (i : I) : Equiv.Perm (V i) → ℝ := uniformPermutationMass
  let fails (j : J) (π : ∀ i, Equiv.Perm (V i)) :=
    bad j (permutationImage (seed j) (π (part j)))
  have hNonneg (P : Prop) : 0 ≤ eventIndicator P := by
    unfold eventIndicator
    split <;> norm_num
  have hPoint (π : ∀ i, Equiv.Perm (V i)) :
      eventIndicator (∃ j, fails j π) ≤ ∑ j, eventIndicator (fails j π) := by
    by_cases h : ∃ j, fails j π
    · obtain ⟨j,hj⟩ := h
      rw [eventIndicator, ite_eq_left ⟨j,hj⟩]
      exact (show 1 = eventIndicator (fails j π) by simp [eventIndicator,hj]).le.trans
        (single_le_sum (f := fun l => eventIndicator (fails l π))
          (fun l _ => hNonneg (fails l π)) (mem_univ j))
    · rw [eventIndicator, ite_eq_right h]
      exact sum_nonneg (fun j _ => hNonneg (fails j π))
  have hLocal (j : J) :
      blockMean (partProductMass p) (fun π => eventIndicator (fails j π)) ≤
        2*Real.exp (-(η^2*(seed j).card)/4) := by
    change blockMean (partProductMass p)
      (fun π => eventIndicator (bad j (permutationImage (seed j) (π (part j))))) ≤ _
    rw [blockMean_one_part p (fun _ => uniformPermutationMass_sum) (part j)
      (fun σ => eventIndicator (bad j (permutationImage (seed j) σ))),
      uniformPermutationMass_event]
    exact fixed_size_intersection_two_sided (card_le_univ (seed j)) (profile j) η hη hηTwo
  calc
    _ ≤ blockMean (partProductMass p) (fun π => ∑ j, eventIndicator (fails j π)) :=
      sum_le_sum (fun π _ => mul_le_mul_of_nonneg_left (hPoint π)
        (prod_nonneg (fun i _ => by unfold p uniformPermutationMass; positivity)))
    _ = ∑ j, blockMean (partProductMass p) (fun π => eventIndicator (fails j π)) := by
      simp only [blockMean, mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum (fun j _ => hLocal j)

/-- A linear number of profile tests on cells of linear size fits
the reserved quarter of the probability budget. -/
theorem exists_joint_profile_risk_threshold (C δ η : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (k : ℕ), N ≤ k → ∀ {J : Type*} [Fintype J] (size : J → ℕ),
      (Fintype.card J:ℝ) ≤ C*k → (∀ j, δ*k ≤ (size j:ℝ)) →
      (∑ j, 2*Real.exp (-(η^2*(size j))/4)) ≤ 1/4 := by
  let γ := η^2*δ/4
  obtain ⟨N,hN⟩ := exists_nested_sampling_budget (2*C) γ (1/4)
    (by positivity) (by positivity) (by norm_num)
  refine ⟨N,?_⟩
  intro k hk J _ size hCount hSize
  have hLocal (j : J) : Real.exp (-(η^2*(size j))/4) ≤ Real.exp (-γ*k) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hSize j) (sq_nonneg η)
    dsimp only [γ]
    nlinarith only [h]
  calc
    _ ≤ ∑ _j : J, 2*Real.exp (-γ*k) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLocal j) (by norm_num))
    _ = (Fintype.card J:ℝ)*(2*Real.exp (-γ*k)) := by simp [nsmul_eq_mul]
    _ ≤ (2*C)*k*Real.exp (-γ*k) := by
      have h := mul_le_mul_of_nonneg_right hCount (show 0 ≤ 2*Real.exp (-γ*k) by positivity)
      linarith only [h]
    _ ≤ _ := (show (2*C)*k*Real.exp (-γ*k) < 1/4 by
      simpa only [sum_singleton] using
        hN {k} (fun n hn => (mem_singleton.mp hn).symm ▸ hk)).le

/-- A profile above the relative size cutoff obtains the relative error
used for the ordinary walk cells when its seed occupies one equal share. -/
theorem uniform_profile_of_joint_test {W : Type*} [Fintype W]
    (A S T : Finset W) (parts : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hSize : Fintype.card W = parts*S.card)
    (hProfile : ε*(Fintype.card W:ℝ) ≤ A.card)
    (hTest : |((A ∩ T).card:ℝ)-((S.card:ℝ)/Fintype.card W)*A.card| ≤ ε^2*S.card) :
    |((A ∩ T).card:ℝ)-(A.card:ℝ)/parts| ≤ ε*((A.card:ℝ)/parts) := by
  by_cases hS : S.card = 0
  · have hW : Fintype.card W = 0 := by simp [hSize,hS]
    have hA : A.card = 0 := Nat.eq_zero_of_le_zero (hW ▸ card_le_univ A)
    simpa [hA,hS] using hTest
  have hP : parts ≠ 0 := by
    intro hp
    have hz : Fintype.card W = 0 := by simp [hSize,hp]
    exact hS (Nat.eq_zero_of_le_zero (hz ▸ card_le_univ S))
  have hs : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS
  have hp : (parts:ℝ) ≠ 0 := by exact_mod_cast hP
  have hN : (Fintype.card W:ℝ) = (parts:ℝ)*S.card := by exact_mod_cast hSize
  have hCenter : ((S.card:ℝ)/Fintype.card W)*A.card = (A.card:ℝ)/parts := by
    rw [hN]
    field_simp
  rw [hCenter] at hTest
  apply hTest.trans
  have h := mul_le_mul_of_nonneg_left hProfile hε
  rw [hN] at h
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hp.symm)).mpr
  nlinarith only [h]

end OverfullWork.ChenShan
