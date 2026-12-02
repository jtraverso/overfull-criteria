module

public import OverfullWork.KahnResampling
public import OverfullWork.KahnConcentration
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace OverfullWork.Kahn

open Finset Set
open scoped Classical Interval

variable {C : Type*} [DecidableEq C]

private theorem prod_difference_le_sum (S : Finset C) (a b : C → ℝ)
    (ha : ∀ c ∈ S, 0 ≤ a c) (hab : ∀ c ∈ S, a c ≤ b c)
    (hb : ∀ c ∈ S, b c ≤ 1) :
    (∏ c ∈ S, b c) - (∏ c ∈ S, a c) ≤ ∑ c ∈ S, (b c-a c) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c S hc ih =>
    have hcS : c ∈ insert c S := mem_insert_self c S
    have haS : ∀ d ∈ S, 0 ≤ a d := fun d hd => ha d (mem_insert_of_mem hd)
    have habS : ∀ d ∈ S, a d ≤ b d := fun d hd => hab d (mem_insert_of_mem hd)
    have hbS : ∀ d ∈ S, b d ≤ 1 := fun d hd => hb d (mem_insert_of_mem hd)
    have hProdA : (∏ d ∈ S, a d) ≤ ∏ d ∈ S, b d := prod_le_prod₀ haS habS
    have hProdB : (∏ d ∈ S, b d) ≤ 1 := prod_le_one₀ (f := b) (fun d hd => (haS d hd).trans (habS d hd)) hbS
    rw [prod_insert hc,prod_insert hc,sum_insert hc]
    calc
      _ = (b c-a c)*(∏ d ∈ S, b d) + a c*((∏ d ∈ S, b d)-(∏ d ∈ S, a d)) := by ring
      _ ≤ (b c-a c)*1 + 1*((∏ d ∈ S, b d)-(∏ d ∈ S, a d)) :=
        add_le_add (mul_le_mul_of_nonneg_left hProdB (sub_nonneg.mpr (hab c hcS)))
          (mul_le_mul_of_nonneg_right ((hab c hcS).trans (hb c hcS)) (sub_nonneg.mpr hProdA))
      _ ≤ _ := by simpa only [mul_one,one_mul] using add_le_add_right (ih haS habS hbS) (b c-a c)

private theorem exp_neg_difference_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)| ≤ |x-y| := by
  have hOneSided (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      Real.exp (-x)-Real.exp (-y) ≤ y-x := by
    rw [show -y = -x + -(y-x) by ring,Real.exp_add]
    have hRewrite : Real.exp (-x)-Real.exp (-x)*Real.exp (-(y-x)) =
        Real.exp (-x)*(1-Real.exp (-(y-x))) := by ring
    rw [hRewrite]
    have hAux : 1-Real.exp (-(y-x)) ≤ y-x := by linarith only [Real.add_one_le_exp (-(y-x))]
    calc
      _ ≤ Real.exp (-x)*(y-x) := mul_le_mul_of_nonneg_left hAux (Real.exp_pos _).le
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sub_nonneg.mpr hxy)
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using hOneSided x y hx h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonneg (sub_nonneg.mpr h),neg_sub]
    exact hOneSided y x hy h

/-- An explicit error estimate for the product which occurs both in
the probability of an empty competing set and in uniform tie-breaking. -/
theorem bernoulli_product_approx (S : Finset C) (p : C → ℝ)
    (hp : ∀ c ∈ S, p c ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |(∏ c ∈ S, (1-t*p c))-Real.exp (-t)| ≤
      |(∑ c ∈ S, p c)-1| + ∑ c ∈ S, (p c)^2 := by
  have hRange (c : C) (hc : c ∈ S) : 0 ≤ t*p c ∧ t*p c ≤ 1 := by
    refine ⟨mul_nonneg ht.1 (hp c hc).1,?_⟩
    exact (mul_le_mul_of_nonneg_right ht.2 (hp c hc).1).trans (by simpa using (hp c hc).2)
  have hCompare (c : C) (_ : c ∈ S) : 1-t*p c ≤ Real.exp (-(t*p c)) := Real.one_sub_le_exp_neg _
  have hProd := prod_le_prod₀ (fun c hc => sub_nonneg.mpr (hRange c hc).2) hCompare
  have hDiff := prod_difference_le_sum S (fun c => 1-t*p c) (fun c => Real.exp (-(t*p c)))
    (fun c hc => sub_nonneg.mpr (hRange c hc).2) hCompare
    (fun c hc => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hRange c hc).1))
  have hErr : (∑ c ∈ S, (Real.exp (-(t*p c))-(1-t*p c))) ≤ ∑ c ∈ S, (p c)^2 := by
    apply sum_le_sum
    intro c hc
    have hR := Real.abs_exp_sub_one_sub_id_le (x := -(t*p c)) (by
      rw [abs_neg,abs_of_nonneg (hRange c hc).1]
      exact (hRange c hc).2)
    have hSquare : (t*p c)^2 ≤ (p c)^2 := pow_le_pow_left₀ (hRange c hc).1
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (hp c hc).1) _
    have h := (le_abs_self _).trans hR
    nlinarith only [h,hSquare]
  have hExp : (∏ c ∈ S, Real.exp (-(t*p c))) = Real.exp (-(t*(∑ c ∈ S, p c))) := by
    rw [← Real.exp_sum,sum_neg_distrib,← mul_sum]
  have hMass : 0 ≤ ∑ c ∈ S, p c := sum_nonneg fun c hc => (hp c hc).1
  have hScale := exp_neg_difference_le (mul_nonneg ht.1 hMass) ht.1
  have hScaleErr : |t*(∑ c ∈ S, p c)-t| ≤ |(∑ c ∈ S, p c)-1| := by
    rw [show t*(∑ c ∈ S, p c)-t = t*((∑ c ∈ S, p c)-1) by ring,abs_mul,abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  calc
    _ ≤ |(∏ c ∈ S, (1-t*p c))-(∏ c ∈ S, Real.exp (-(t*p c)))| +
        |(∏ c ∈ S, Real.exp (-(t*p c)))-Real.exp (-t)| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hProd),neg_sub,hExp]
      rw [hExp] at hDiff
      exact (add_le_add (hDiff.trans hErr) (hScale.trans hScaleErr)).trans_eq (add_comm _ _)

/-- The probability of at least one competitor, as in (71) and (73). -/
theorem competitor_hit_approx (S : Finset C) (p : C → ℝ)
    (hp : ∀ c ∈ S, p c ∈ Icc (0:ℝ) 1) :
    |(1-∏ c ∈ S, (1-p c))-(1-Real.exp (-1))| ≤
      |(∑ c ∈ S, p c)-1| + ∑ c ∈ S, (p c)^2 := by
  rw [show (1-∏ c ∈ S, (1-p c))-(1-Real.exp (-1)) =
    -((∏ c ∈ S, (1-p c))-Real.exp (-1)) by ring,abs_neg]
  simpa only [one_mul] using bernoulli_product_approx S p hp 1 (by simp)


/-- The probability-generating polynomial of the independently
sampled competing colors. -/
theorem competitor_count_generating (S : Finset C) (p : C → ℝ) (x : ℝ) :
    (∏ c ∈ S, (1-(1-x)*p c)) = ∑ A ∈ S.powerset, maskMass S p A * x^A.card := by
  have hFactor (c : C) : 1-(1-x)*p c = x*p c+(1-p c) := by ring
  simp_rw [hFactor]
  rw [prod_add]
  apply sum_congr rfl
  intro A _
  unfold maskMass
  rw [prod_mul_distrib,prod_const]
  ring

/-- Equation (72) as a scalar integral. If the distinguished color
competes with `Z` others, its winning chance is `1/(1+Z)`. -/
theorem tie_break_expectation_integral (S : Finset C) (p : C → ℝ) :
    (∑ A ∈ S.powerset, maskMass S p A / ((A.card:ℝ)+1)) =
    ∫ x in (0:ℝ)..1, ∏ c ∈ S, (1-(1-x)*p c) := by
  simp_rw [competitor_count_generating S p]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro A _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num [div_eq_mul_inv]
  · intro A _
    exact (continuous_const.mul (continuous_id.pow A.card)).intervalIntegrable _ _

private theorem integral_exp_one_sub : (∫ x in (0:ℝ)..1, Real.exp (-(1-x))) = 1-Real.exp (-1) := by
  have hFun : (fun x : ℝ => Real.exp (-(1-x))) = fun x => Real.exp (x+(-1)) := by
    ext x
    congr 1
    ring
  rw [hFun]
  rw [intervalIntegral.integral_comp_add_right,integral_exp]
  simp

/-- A quantitative version of (74), with explicit error and no
appeal to a limiting Poisson law. -/
theorem tie_break_expectation_approx (S : Finset C) (p : C → ℝ)
    (hp : ∀ c ∈ S, p c ∈ Icc (0:ℝ) 1) :
    |(∑ A ∈ S.powerset, maskMass S p A / ((A.card:ℝ)+1))-(1-Real.exp (-1))| ≤
      |(∑ c ∈ S, p c)-1| + ∑ c ∈ S, (p c)^2 := by
  let f (x : ℝ) := ∏ c ∈ S, (1-(1-x)*p c)
  let g (x : ℝ) := Real.exp (-(1-x))
  have hf : Continuous f := continuous_finsetProd _ fun _ _ => by fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  rw [tie_break_expectation_integral,← integral_exp_one_sub]
  change |(∫ x in (0:ℝ)..1, f x)-(∫ x in (0:ℝ)..1, g x)| ≤ _
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x-g x) (a := (0:ℝ)) (b := 1)
    (C := |(∑ c ∈ S, p c)-1| + ∑ c ∈ S, (p c)^2)
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hBound (by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs]
    exact bernoulli_product_approx S p hp (1-x)
      ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1.le⟩)

/-- The error in both coin probabilities is at most the error in
total competing marginal mass plus the maximum marginal times the
total mass. -/
theorem competing_color_errors (S : Finset C) (p : C → ℝ)
    (hp : ∀ c ∈ S, p c ∈ Icc (0:ℝ) 1) (b : ℝ) (hCap : ∀ c ∈ S, p c ≤ b) :
    let error := |(∑ c ∈ S, p c)-1| + b*(∑ c ∈ S, p c)
    |(1-∏ c ∈ S, (1-p c))-(1-Real.exp (-1))| ≤ error ∧
    |(∑ A ∈ S.powerset, maskMass S p A / ((A.card:ℝ)+1))-(1-Real.exp (-1))| ≤ error := by
  intro error
  have hSquare : (∑ c ∈ S, (p c)^2) ≤ b*∑ c ∈ S, p c := by
    rw [mul_sum]
    apply sum_le_sum
    intro c hc
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hCap c hc) (hp c hc).1
  have hError : |(∑ c ∈ S, p c)-1| + ∑ c ∈ S, (p c)^2 ≤ error :=
    add_le_add_right hSquare _
  exact ⟨(competitor_hit_approx S p hp).trans hError,(tie_break_expectation_approx S p hp).trans hError⟩


/-- The empty outcome of the competing colors has product mass. -/
theorem competitor_hit_mass (S : Finset C) (p : C → ℝ) :
    (∑ A ∈ S.powerset.filter (fun A => A ≠ ∅), maskMass S p A) =
      1 - ∏ c ∈ S, (1-p c) := by
  have hFilter : S.powerset.filter (fun A => A ≠ ∅) = S.powerset.erase ∅ := by
    ext A
    simp only [mem_filter,mem_erase]
    tauto
  have h := sum_erase_add (s := S.powerset) (f := maskMass S p) (by simp : ∅ ∈ S.powerset)
  rw [maskMass_sum] at h
  rw [hFilter]
  have hEmpty : maskMass S p ∅ = ∏ c ∈ S, (1-p c) := by simp [maskMass]
  linarith only [h,hEmpty]


private theorem bernoulli_product_one_coordinate (S : Finset C) (p q : C → ℝ)
    (hp : ∀ c ∈ S, p c ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (j : C) (hj : j ∈ S) (hSame : ∀ c ∈ S, c ≠ j → p c = q c) :
    |(∏ c ∈ S, (1-t*p c))-(∏ c ∈ S, (1-t*q c))| ≤ |p j-q j| := by
  let R := ∏ c ∈ S.erase j, (1-t*p c)
  have hR : 0 ≤ R ∧ R ≤ 1 := by
    have hPer (c : C) (hc : c ∈ S.erase j) : 0 ≤ 1-t*p c ∧ 1-t*p c ≤ 1 := by
      have h := hp c (mem_erase.mp hc).2
      exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ht.2 h.1).trans (by simpa using h.2)),
        sub_le_self _ (mul_nonneg ht.1 h.1)⟩
    exact ⟨prod_nonneg (fun c hc => (hPer c hc).1),
      prod_le_one₀ (fun c hc => (hPer c hc).1) (fun c hc => (hPer c hc).2)⟩
  have hR' : (∏ c ∈ S.erase j, (1-t*q c)) = R := by
    apply prod_congr rfl
    intro c hc
    rw [hSame c (mem_erase.mp hc).2 (mem_erase.mp hc).1]
  have hFactor (u : C → ℝ) :
      (∏ c ∈ S, (1-t*u c)) = (1-t*u j) * ∏ c ∈ S.erase j, (1-t*u c) := by
    rw [← insert_erase hj,prod_insert (notMem_erase _ _)]
    rw [insert_erase hj]
  rw [hFactor p,hFactor q,hR']
  have hDiff : (1-t*p j)*R-(1-t*q j)*R = -(t*(p j-q j)*R) := by ring
  rw [hDiff,abs_neg,abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg hR.1]
  have hTp := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (p j-q j))
  rw [one_mul] at hTp
  exact (mul_le_mul_of_nonneg_right hTp hR.1).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR.2 (abs_nonneg (p j-q j)))

/-- The reveal probability when the distinguished color did not
sample the edge. -/
noncomputable def competitorHit (S : Finset C) (p : C → ℝ) : ℝ :=
  1 - ∏ c ∈ S, (1-p c)

/-- The reveal probability when the distinguished color sampled
the edge, so the uniform assignment may select it. -/
noncomputable def competitorWin (S : Finset C) (p : C → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, maskMass S p A / ((A.card:ℝ)+1)

/-- When one competing color changes its conditional marginal,
each of the two reveal probabilities changes by at most that amount.
This is the coordinate estimate used in Lemma 7.1. -/
theorem competing_reveal_one_coordinate (S : Finset C) (p q : C → ℝ)
    (hp : ∀ c ∈ S, p c ∈ Icc (0:ℝ) 1)
    (j : C) (hj : j ∈ S) (hSame : ∀ c ∈ S, c ≠ j → p c = q c) :
    |competitorHit S p-competitorHit S q| ≤ |p j-q j| ∧
    |competitorWin S p-competitorWin S q| ≤ |p j-q j| := by
  constructor
  · unfold competitorHit
    rw [show (1-∏ c ∈ S, (1-p c))-(1-∏ c ∈ S, (1-q c)) =
      -((∏ c ∈ S, (1-p c))-(∏ c ∈ S, (1-q c))) by ring,abs_neg]
    simpa only [one_mul] using bernoulli_product_one_coordinate S p q hp 1 (by simp) j hj hSame
  · unfold competitorWin
    rw [tie_break_expectation_integral,tie_break_expectation_integral]
    let f (x : ℝ) := ∏ c ∈ S, (1-(1-x)*p c)
    let g (x : ℝ) := ∏ c ∈ S, (1-(1-x)*q c)
    have hf : Continuous f := continuous_finsetProd _ fun _ _ => by fun_prop
    have hg : Continuous g := continuous_finsetProd _ fun _ _ => by fun_prop
    change |(∫ x in (0:ℝ)..1, f x)-(∫ x in (0:ℝ)..1, g x)| ≤ _
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => f x-g x) (a := (0:ℝ)) (b := 1) (C := |p j-q j|)
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hBound (by
      intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs]
      exact bernoulli_product_one_coordinate S p q hp (1-x)
        ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1.le⟩ j hj hSame)


/-- The conditional reveal chance in either of the two cases of §7. -/
noncomputable def revealChance (selected : Bool) (S : Finset C) (p : C → ℝ) : ℝ :=
  if selected then competitorWin S p else competitorHit S p

/-- For one queried edge, the conditional reveal chance concentrates
over the independent histories of its competing colors. Each history
changes only its own conditional marginal, which is in `[0,c i]`.
This is the product concentration input to Kahn's Lemma 7.1. -/
theorem revealChance_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (q p : ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : ι → ℝ) (selected : Bool)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (hp : ∀ i a, p i a ∈ Icc (0:ℝ) 1) (hPc : ∀ i a, p i a ≤ c i)
    (B s l : ℝ) (hB : 0 < B) (hl : 0 ≤ l)
    (hSquares : ∑ i, (c i)^2 ≤ B) (hCap : ∀ i, s*c i ≤ 1) (hRange : l ≤ s*(4*B)) :
    let X := fun x : ∀ i, A i => revealChance selected univ (fun i => p i (x i))
    (∑ x : ∀ i, A i, if l ≤ |X x-productMean q X| then ∏ i, q i (x i) else 0) ≤
      2*Real.exp (-l^2/(8*B)) := by
  intro X
  have hc (i : ι) : 0 ≤ c i := (hp i (a₀ i)).1.trans (hPc i (a₀ i))
  refine product_bounded_difference_tail q a₀ c X hq hNorm hc ?_ B s l hB hl hSquares hCap hRange
  intro i x y hSame
  let px (j : ι) := p j (x j)
  let py (j : ι) := p j (y j)
  have hDiff := competing_reveal_one_coordinate (univ : Finset ι) py px
    (fun j _ => hp j (y j)) i (mem_univ i)
    (fun j _ hj => congrArg (p j) (hSame j hj).symm)
  have hPay : |py i-px i| ≤ c i := by
    apply abs_le.mpr
    dsimp [py,px]
    constructor
    · linarith only [(hp i (y i)).1,hPc i (x i)]
    · linarith only [(hp i (x i)).1,hPc i (y i)]
  change |revealChance selected univ py-revealChance selected univ px| ≤ c i
  cases selected
  · exact hDiff.1.trans hPay
  · exact hDiff.2.trans hPay

end OverfullWork.Kahn
