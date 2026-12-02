module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

private theorem exp_le_quadratic {x : ℝ} (hx : |x| ≤ 2) :
    Real.exp x ≤ 1+x+2*x^2 := by
  let y := x/2
  have hy : |y| ≤ 1 := by dsimp [y]; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hUpper : Real.exp y ≤ 1+y+y^2 := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hy)
    linarith only [h]
  have hY : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy
  have hSquare := mul_le_mul hUpper hUpper (Real.exp_pos y).le ((Real.exp_pos y).le.trans hUpper)
  rw [← Real.exp_add] at hSquare
  have hSplit : y+y = x := by dsimp [y]; ring
  rw [hSplit] at hSquare
  have hX : x = 2*y := by dsimp [y]; ring
  rw [hX] at hSquare ⊢
  have hCube := mul_nonneg (sq_nonneg y) (show 0 ≤ 1-y by linarith only [hY.2])
  have hYsq : 0 ≤ 1-y^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-y by linarith only [hY.2])
      (show 0 ≤ 1+y by linarith only [hY.1])]
  have hFourth := mul_nonneg (sq_nonneg y) hYsq
  nlinarith only [hSquare,hCube,hFourth,sq_nonneg y]

/-- The one-coordinate moment estimate of Kahn's Lemma 5.2, expressed
for the conditional means after the previous coordinates are fixed.
A quadratic remainder suffices on the full range `|η| * c ≤ 1`. -/
theorem centered_exp_moment_le
    (q m b : Ω → ℝ) (m₀ c η : ℝ)
    (hq : ∀ x, 0 ≤ q x) (hNorm : ∑ x, q x = 1)
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ c)
    (hChange : ∀ x, |m x - m₀| ≤ b x) (hη : |η| * c ≤ 1) :
    let mean := ∑ x, q x * m x
    (∑ x, q x * Real.exp (η*(m x-mean))) ≤
      Real.exp (2*η^2*c*(∑ x, q x*b x)) := by
  intro mean
  let d (x : Ω) := m x-m₀
  let a := ∑ x, q x*d x
  have hMean : a = mean-m₀ := by
    dsimp [a,d,mean]
    simp only [mul_sub,sum_sub_distrib, ← sum_mul,hNorm,one_mul]
  have ha : |a| ≤ c := by
    calc
      |a| ≤ ∑ x, |q x*d x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, q x*c := by
        apply sum_le_sum
        intro x _
        rw [abs_mul,abs_of_nonneg (hq x)]
        exact mul_le_mul_of_nonneg_left ((hChange x).trans (hb x).2) (hq x)
      _ = c := by rw [← sum_mul,hNorm,one_mul]
  have hCenter (x : Ω) : m x-mean = d x-a := by dsimp only [d]; rw [hMean]; ring
  have hFirst : ∑ x, q x*(d x-a) = 0 := by
    simp only [mul_sub,sum_sub_distrib, ← sum_mul,hNorm,one_mul,sub_self,a]
  have hSecond : (∑ x, q x*(d x-a)^2) ≤ c*(∑ x, q x*b x) := by
    have hIdentity : (∑ x, q x*(d x-a)^2) = (∑ x, q x*(d x)^2)-a^2 := by
      have hExpand (x : Ω) : q x*(d x-a)^2 =
          q x*(d x)^2 - q x*d x*(2*a) + q x*a^2 := by ring
      simp_rw [hExpand]
      rw [sum_add_distrib,sum_sub_distrib, ← sum_mul, ← sum_mul,hNorm,one_mul]
      change (∑ x, q x*d x^2) - a*(2*a) + a^2 = _
      ring
    rw [hIdentity]
    calc
      _ ≤ ∑ x, q x*(d x)^2 := sub_le_self _ (sq_nonneg _)
      _ ≤ ∑ x, q x*(b x*c) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hq x)
        have hAbs : |d x| ≤ b x := hChange x
        rw [← sq_abs]
        calc
          _ = |d x| *|d x| := by ring
          _ ≤ b x*c := mul_le_mul hAbs (hAbs.trans (hb x).2) (abs_nonneg _) (hb x).1
      _ = _ := by simp_rw [← mul_assoc]; rw [← sum_mul,mul_comm]
  have hExp (x : Ω) : Real.exp (η*(d x-a)) ≤ 1+η*(d x-a)+2*(η*(d x-a))^2 := by
    have hRange : |η*(d x-a)| ≤ 2 := by
      rw [abs_mul]
      have hBound : |d x-a| ≤ 2*c := (abs_sub _ _).trans
        (by linarith only [(hChange x).trans (hb x).2,ha])
      have hm := mul_le_mul_of_nonneg_left hBound (abs_nonneg η)
      linarith only [hm,hη]
    exact exp_le_quadratic hRange
  simp_rw [hCenter]
  calc
    _ ≤ ∑ x, q x*(1+η*(d x-a)+2*(η*(d x-a))^2) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hExp x) (hq x)
    _ = 1+(2*η^2)*(∑ x, q x*(d x-a)^2) := by
      have hExpand (x : Ω) : q x*(1+η*(d x-a)+2*(η*(d x-a))^2) =
          q x + η*(q x*(d x-a)) + (2*η^2)*(q x*(d x-a)^2) := by ring
      simp_rw [hExpand]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hNorm,hFirst,mul_zero,add_zero]
    _ ≤ 1+(2*η^2)*(c*(∑ x, q x*b x)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hSecond (by positivity)) _
    _ ≤ _ := by
      calc
        _ = 2*η^2*c*(∑ x, q x*b x)+1 := by ring
        _ ≤ _ := Real.add_one_le_exp _

/-- The finite weighted form of the two-sided Chernoff step (34). -/
theorem two_sided_tail_of_exp_moment (q z : Ω → ℝ)
    (hq : ∀ x, 0 ≤ q x) (S T l : ℝ)
    (hT : 0 < T) (hl : 0 ≤ l) (hRange : l ≤ S*T)
    (hMoments : ∀ s, |s| ≤ S →
      (∑ x, q x*Real.exp (s*z x)) ≤ Real.exp (s^2*T/2)) :
    (∑ x, if l ≤ |z x| then q x else 0) ≤ 2*Real.exp (-l^2/(2*T)) := by
  let s := l/T
  have hs : 0 ≤ s := div_nonneg hl hT.le
  have hsS : |s| ≤ S := by
    rw [abs_of_nonneg hs]
    exact (div_le_iff₀ hT).mpr hRange
  have hneg : |-s| ≤ S := by simpa only [abs_neg] using hsS
  have hWeight (x : Ω) : (if l ≤ |z x| then q x else 0) ≤
      q x*(Real.exp (s*z x)+Real.exp (-s*z x))*Real.exp (-(s*l)) := by
    by_cases hx : l ≤ |z x|
    · rw [ite_eq_left hx]
      have hAux : Real.exp (s*l) ≤ Real.exp (s*z x)+Real.exp (-s*z x) := by
        calc
          _ ≤ Real.exp |s*z x| := by
            apply Real.exp_le_exp.mpr
            rw [abs_mul,abs_of_nonneg hs]
            exact mul_le_mul_of_nonneg_left hx hs
          _ ≤ _ := by simpa only [neg_mul] using Real.exp_abs_le (s*z x)
      have hPay := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAux (hq x)) (Real.exp_pos (-(s*l))).le
      rw [mul_assoc (q x), ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hPay
      exact hPay
    · rw [ite_eq_right hx]
      exact mul_nonneg (mul_nonneg (hq x) (by positivity)) (by positivity)
  calc
    _ ≤ ∑ x, q x*(Real.exp (s*z x)+Real.exp (-s*z x))*Real.exp (-(s*l)) :=
      sum_le_sum fun x _ => hWeight x
    _ = ((∑ x, q x*Real.exp (s*z x))+
        (∑ x, q x*Real.exp (-s*z x)))*Real.exp (-(s*l)) := by
      rw [← sum_mul]
      simp only [mul_add,sum_add_distrib]
    _ ≤ (Real.exp (s^2*T/2)+Real.exp (s^2*T/2))*Real.exp (-(s*l)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact add_le_add (hMoments s hsS) (by simpa only [neg_sq] using hMoments (-s) hneg)
    _ = _ := by
      rw [← two_mul, mul_assoc,← Real.exp_add]
      congr 2
      dsimp [s]
      field_simp
      ring

section Product

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

/-- The expectation on a finite product of independently sampled coordinates. -/
noncomputable def productMean {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*} [∀ i, Fintype (B i)]
    (q : ∀ i, B i → ℝ) (X : (∀ i, B i) → ℝ) : ℝ :=
  ∑ x, (∏ i, q i (x i))*X x

private theorem productMean_split {n : ℕ} {A : Fin (n+1) → Type*} [∀ i, Fintype (A i)]
    (q : ∀ i, A i → ℝ) (X : (∀ i, A i) → ℝ) :
    productMean q X =
      ∑ a, q 0 a * productMean (fun i : Fin n => q i.succ) (fun x => X (Fin.cons a x)) := by
  unfold productMean
  have h := Fintype.sum_equiv (Fin.consEquiv A)
    (fun (p : A 0 × (∀ i : Fin n, A i.succ)) => (∏ i, q i ((Fin.cons p.1 p.2) i)) * X (Fin.cons p.1 p.2))
    (fun x => (∏ i, q i (x i))*X x) (fun _ => rfl)
  rw [← h,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,mul_assoc]

private theorem productMean_abs_difference (q : ∀ i, A i → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (X Y : (∀ i, A i) → ℝ) (d : ℝ) (h : ∀ x, |X x - Y x| ≤ d) :
    |productMean q X - productMean q Y| ≤ d := by
  unfold productMean
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ x : (i : Fin n) → A i, |(∏ i, q i (x i))*(X x-Y x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : (i : Fin n) → A i, (∏ i, q i (x i))*d := by
      apply sum_le_sum
      intro x _
      have hx : 0 ≤ ∏ i, q i (x i) := prod_nonneg fun i _ => hq i (x i)
      rw [abs_mul,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (h x) hx
    _ = _ := by
      rw [← sum_mul,← Fintype.prod_sum q]
      simp only [hNorm,prod_const_one,one_mul]

/-- The finite compensated moment form of Kahn's Lemma 5.3.
Each coordinate's weighted change budget is allowed to depend on the
strict prefix. The exponential compensator charges the actual prefix
on each path. -/
theorem fin_product_compensated_exp_moment_le {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (q : ∀ i, A i → ℝ)
    (b : (∀ i, A i) → ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : Fin n → ℝ)
    (X : (∀ i, A i) → ℝ) (η : ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (hb : ∀ x i a, 0 ≤ b x i a ∧ b x i a ≤ c i)
    (hη : ∀ i, |η| * c i ≤ 1)
    (hPrefix : ∀ i x y, (∀ j, j < i → x j = y j) → b x i = b y i)
    (hX : ∀ i (x y : ∀ j, A j), x i = a₀ i → (∀ j, j ≠ i → x j = y j) →
      |X y-X x| ≤ b x i (y i)) :
    productMean q (fun x => Real.exp (η*(X x-productMean q X) -
      2*η^2*(∑ i, c i*(∑ a, q i a*b x i a)))) ≤ 1 := by
  induction n with
  | zero =>
    have hUnique : Unique (∀ i : Fin 0, A i) := ⟨⟨fun i => i.elim0⟩, fun x => funext fun i => i.elim0⟩
    simp [productMean]
  | succ n ih =>
    let qs : ∀ i : Fin n, A i.succ → ℝ := fun i => q i.succ
    let Xs (a : A 0) (x : ∀ i : Fin n, A i.succ) := X (Fin.cons a x)
    let m (a : A 0) := productMean qs (Xs a)
    let bs (a : A 0) (x : ∀ i : Fin n, A i.succ) (i : Fin n) := b (Fin.cons a x) i.succ
    let B₀ := c 0 * ∑ a, q 0 a*b a₀ 0 a
    let Bs (a : A 0) (x : ∀ i : Fin n, A i.succ) :=
      ∑ i, c i.succ*(∑ t, qs i t*bs a x i t)
    have hSplit : productMean q X = ∑ a, q 0 a*m a := productMean_split q X
    have hZero (x : ∀ i, A i) : b x 0 = b a₀ 0 := hPrefix 0 x a₀ (by simp)
    have hHead (a : A 0) : |m a-m (a₀ 0)| ≤ b a₀ 0 a := by
      apply productMean_abs_difference qs (fun i => hq i.succ) (fun i => hNorm i.succ)
      intro x
      have h := hX 0 (Fin.cons (a₀ 0) x) (Fin.cons a x) (Fin.cons_zero _ _)
        (fun j hj => Fin.cases (fun h => (h rfl).elim) (fun i _ => by simp) j hj)
      simpa only [Xs,Fin.cons_zero,hZero] using h
    have hTail (a : A 0) :
        productMean qs (fun x => Real.exp (η*(Xs a x-m a)-2*η^2*Bs a x)) ≤ 1 := by
      refine ih qs (bs a) (fun i => a₀ i.succ) (fun i => c i.succ)
        (Xs a) (fun i => hq i.succ) (fun i => hNorm i.succ)
        (fun x i => hb (Fin.cons a x) i.succ) (fun i => hη i.succ) ?_ ?_
      · intro i x y hxy
        apply hPrefix
        intro j hj
        refine Fin.cases (motive := fun j => j < i.succ → Fin.cons a x j = Fin.cons a y j)
          (fun _ => by simp) (fun j hj => ?_) j hj
        simpa only [Fin.cons_succ] using hxy j (Fin.succ_lt_succ_iff.mp hj)
      · intro i x y hx hxy
        have hSame (j : Fin (n+1)) (hj : j ≠ i.succ) : Fin.cons a x j = Fin.cons a y j := by
          refine Fin.cases (fun _ => by simp) (fun j hj => ?_) j hj
          simp only [Fin.cons_succ]
          exact hxy j (fun he => hj (congrArg Fin.succ he))
        simpa only [Xs,bs,Fin.cons_succ] using
          hX i.succ (Fin.cons a x) (Fin.cons a y) (by simpa using hx) hSame
    have hBudget (a : A 0) (x : ∀ i : Fin n, A i.succ) :
        (∑ i, c i*(∑ t, q i t*b (Fin.cons a x) i t)) = B₀+Bs a x := by
      rw [Fin.sum_univ_succ,hZero]
    let g := fun a : A 0 => Real.exp (η*(m a-productMean q X)-2*η^2*B₀)
    let Y := fun (a : A 0) (x : ∀ i : Fin n, A i.succ) =>
      Real.exp (η*(Xs a x-m a)-2*η^2*Bs a x)
    have hFactor (a : A 0) (x : ∀ i : Fin n, A i.succ) :
        Real.exp (η*(X (Fin.cons a x)-productMean q X) -
          2*η^2*(∑ i, c i*(∑ t, q i t*b (Fin.cons a x) i t))) = g a * Y a x := by
      rw [hBudget]
      dsimp only [g,Y,Xs]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [productMean_split]
    simp_rw [hFactor]
    have hPull (a : A 0) : productMean qs (fun x => g a * Y a x) =
        g a * productMean qs (Y a) := by
      unfold productMean
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    calc
      _ ≤ ∑ a, q 0 a * g a := by
        refine sum_le_sum fun a _ => ?_
        change q 0 a * productMean qs (fun x => g a * Y a x) ≤ q 0 a * g a
        rw [hPull a]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.exp_pos _).le (hTail a)) (hq 0 a)
      _ ≤ 1 := by
        have hMoment := centered_exp_moment_le (q 0) m (b a₀ 0) (m (a₀ 0)) (c 0) η
          (hq 0) (hNorm 0) (hb a₀ 0) hHead (hη 0)
        rw [← hSplit] at hMoment
        dsimp only [g]
        simp_rw [Real.exp_sub,← mul_div_assoc,div_eq_mul_inv]
        rw [← sum_mul,← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr (by simpa only [B₀,mul_assoc] using hMoment)

/-- If the sum of the predictable budgets is uniformly bounded along
each path, (35) bounds the centered moment with that same budget.
It need not bound the sum of the individual worst-case budgets. -/
theorem fin_product_adaptive_exp_moment_le {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (q : ∀ i, A i → ℝ)
    (b : (∀ i, A i) → ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : Fin n → ℝ)
    (X : (∀ i, A i) → ℝ) (η B : ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (hb : ∀ x i a, 0 ≤ b x i a ∧ b x i a ≤ c i)
    (hη : ∀ i, |η| * c i ≤ 1)
    (hPrefix : ∀ i x y, (∀ j, j < i → x j = y j) → b x i = b y i)
    (hX : ∀ i (x y : ∀ j, A j), x i = a₀ i → (∀ j, j ≠ i → x j = y j) →
      |X y-X x| ≤ b x i (y i))
    (hBudget : ∀ x, (∑ i, c i*(∑ a, q i a*b x i a)) ≤ B) :
    productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤ Real.exp (2*η^2*B) := by
  have hComp := fin_product_compensated_exp_moment_le q b a₀ c X η hq hNorm hb hη hPrefix hX
  calc
    _ ≤ productMean q (fun x => Real.exp (η*(X x-productMean q X) -
        2*η^2*(∑ i, c i*(∑ a, q i a*b x i a)))) * Real.exp (2*η^2*B) := by
      unfold productMean
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (prod_nonneg fun i _ => hq i (x i))
      have hPay := mul_le_mul_of_nonneg_left (hBudget x) (show 0 ≤ 2*η^2 by positivity)
      linarith only [hPay]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hComp (Real.exp_pos _).le

private theorem fin_product_centered_exp_moment_le {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (q b : ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : Fin n → ℝ)
    (X : (∀ i, A i) → ℝ) (η : ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (_hc : ∀ i, 0 ≤ c i) (hb : ∀ i a, 0 ≤ b i a ∧ b i a ≤ c i)
    (hη : ∀ i, |η| * c i ≤ 1)
    (hX : ∀ i (x y : ∀ j, A j), x i = a₀ i → (∀ j, j ≠ i → x j = y j) →
      |X y-X x| ≤ b i (y i)) :
    productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤
      Real.exp (2*η^2*(∑ i, c i*(∑ a, q i a*b i a))) :=
  fin_product_adaptive_exp_moment_le q (fun _ => b) a₀ c X η _ hq hNorm
    (fun _ => hb) hη (fun _ _ _ _ => rfl) hX (fun _ => le_rfl)

end Product

/-- The product-space exponential bound with arbitrary finite coordinates. -/
theorem product_centered_exp_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (q b : ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : ι → ℝ)
    (X : (∀ i, A i) → ℝ) (η : ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (hc : ∀ i, 0 ≤ c i) (hb : ∀ i a, 0 ≤ b i a ∧ b i a ≤ c i)
    (hη : ∀ i, |η| * c i ≤ 1)
    (hX : ∀ i (x y : ∀ j, A j), x i = a₀ i → (∀ j, j ≠ i → x j = y j) →
      |X y-X x| ≤ b i (y i)) :
    productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤
      Real.exp (2*η^2*(∑ i, c i*(∑ a, q i a*b i a))) := by
  let e := (Fintype.equivFin ι).symm
  let φ := Equiv.piCongrLeft A e
  let q' (i : Fin (Fintype.card ι)) := q (e i)
  have hMean (Y : (∀ i, A i) → ℝ) : productMean q' (fun x => Y (φ x)) = productMean q Y := by
    unfold productMean
    apply Fintype.sum_equiv φ
    intro x
    congr 1
    exact Fintype.prod_equiv e _ _ (fun i => by rw [Equiv.piCongrLeft_apply_apply])
  have hBudget := Fintype.sum_equiv e
    (fun i => c (e i)*(∑ a, q (e i) a*b (e i) a))
    (fun i => c i*(∑ a, q i a*b i a)) (fun _ => rfl)
  have hBound := fin_product_centered_exp_moment_le q' (fun i => b (e i))
    (fun i => a₀ (e i)) (fun i => c (e i)) (fun x => X (φ x)) η
    (fun i => hq (e i)) (fun i => hNorm (e i)) (fun i => hc (e i))
    (fun i => hb (e i)) (fun i => hη (e i)) (by
      intro i x y hx hxy
      have hBase : (φ x) (e i) = a₀ (e i) := by
        rw [show (φ x) (e i) = x i from Equiv.piCongrLeft_apply_apply A e x i,hx]
      have hSame (j : ι) (hj : j ≠ e i) : (φ x) j = (φ y) j := by
        obtain ⟨k,rfl⟩ := e.surjective j
        simp only [φ,Equiv.piCongrLeft_apply_apply]
        exact hxy k (fun hk => hj (congrArg e hk))
      simpa only [φ,Equiv.piCongrLeft_apply_apply] using hX (e i) (φ x) (φ y) hBase hSame)
  rw [hMean X,hBudget] at hBound
  exact (hMean (fun x => Real.exp (η*(X x-productMean q X)))) ▸ hBound


/-- A bounded-differences tail on a finite product. The allowed
deviation range is determined by the largest coordinate budget. -/
theorem product_bounded_difference_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (q : ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : ι → ℝ) (X : (∀ i, A i) → ℝ)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1) (hc : ∀ i, 0 ≤ c i)
    (hX : ∀ i (x y : ∀ j, A j), (∀ j, j ≠ i → x j = y j) → |X y-X x| ≤ c i)
    (B s l : ℝ) (hB : 0 < B) (hl : 0 ≤ l)
    (hSquares : ∑ i, (c i)^2 ≤ B) (hCap : ∀ i, s*c i ≤ 1) (hRange : l ≤ s*(4*B)) :
    (∑ x : ∀ i, A i, if l ≤ |X x-productMean q X| then ∏ i, q i (x i) else 0) ≤
      2*Real.exp (-l^2/(8*B)) := by
  have hw (x : ∀ i, A i) : 0 ≤ ∏ i, q i (x i) := prod_nonneg fun i _ => hq i (x i)
  have hTail := two_sided_tail_of_exp_moment (fun x : ∀ i, A i => ∏ i, q i (x i))
    (fun x => X x-productMean q X) hw s (4*B) l (by positivity) hl hRange
  rw [show 2*(4*B)=8*B by ring] at hTail
  apply hTail
  intro η hη
  have hMoment := product_centered_exp_moment_le q (fun i _ => c i) a₀ c X η
    hq hNorm hc (fun i _ => ⟨hc i,le_rfl⟩)
    (fun i => (mul_le_mul_of_nonneg_right hη (hc i)).trans (hCap i))
    (fun i x y _ => hX i x y)
  have hFactor (i : ι) : (∑ a, q i a*c i) = c i := by rw [← sum_mul,hNorm,one_mul]
  simp_rw [hFactor,← pow_two] at hMoment
  refine hMoment.trans (Real.exp_le_exp.mpr ?_)
  have hPay := mul_le_mul_of_nonneg_left hSquares (show 0 ≤ 2*η^2 by positivity)
  linarith only [hPay]

end OverfullWork.Kahn
