module

public import OverfullWork.KahnResampling
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset Set
open scoped Classical

/-- The mass of one Boolean outcome of a Bernoulli law. -/
def bernoulliMass (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1-p

/-- Joint masses for Kahn's coupling of a real and an ideal reveal bit.
Only the excess mass of the more frequent outcome is reassigned. -/
noncomputable def bernoulliJoint (p q : ℝ) : Bool → Bool → ℝ
  | true, true => min p q
  | true, false => max (p-q) 0
  | false, true => max (q-p) 0
  | false, false => 1-max p q

theorem bernoulliJoint_nonneg (p q : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (x y : Bool) : 0 ≤ bernoulliJoint p q x y := by
  cases x <;> cases y
  · exact sub_nonneg.mpr (max_le hp.2 hq.2)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min hp.1 hq.1

theorem bernoulliJoint_left (p q : ℝ) (x : Bool) :
    ∑ y, bernoulliJoint p q x y = bernoulliMass p x := by
  rcases le_total p q with h | h
  all_goals
    cases x <;> simp only [Fintype.sum_bool,bernoulliJoint,bernoulliMass]
  · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h),zero_add]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

theorem bernoulliJoint_right (p q : ℝ) (y : Bool) :
    ∑ x, bernoulliJoint p q x y = bernoulliMass q y := by
  have h (x : Bool) : bernoulliJoint p q x y = bernoulliJoint q p y x := by
    cases x <;> cases y <;> simp [bernoulliJoint,min_comm,max_comm]
  simp_rw [h]
  exact bernoulliJoint_left q p y

/-- The conditional flip probabilities used in Kahn §7. On an
impossible input bit the kernel may be chosen as the ideal law. -/
noncomputable def bernoulliFlip (p q : ℝ) (x y : Bool) : ℝ :=
  if bernoulliMass p x = 0 then bernoulliMass q y
  else bernoulliJoint p q x y / bernoulliMass p x

theorem bernoulliFlip_sum (p q : ℝ) (x : Bool) : ∑ y, bernoulliFlip p q x y = 1 := by
  by_cases hx : bernoulliMass p x = 0
  · simp only [bernoulliFlip,ite_eq_left hx]
    simp only [Fintype.sum_bool,bernoulliMass]
    ring
  · simp only [bernoulliFlip,ite_eq_right hx,div_eq_mul_inv,← sum_mul,bernoulliJoint_left]
    exact mul_inv_cancel₀ hx

theorem bernoulliMass_mul_flip (p q : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (x y : Bool) : bernoulliMass p x * bernoulliFlip p q x y = bernoulliJoint p q x y := by
  by_cases hx : bernoulliMass p x = 0
  · have h := single_le_sum (s := (univ : Finset Bool))
      (f := bernoulliJoint p q x) (fun z _ => bernoulliJoint_nonneg p q hp hq x z) (mem_univ y)
    rw [bernoulliJoint_left,hx] at h
    simp [hx,le_antisymm h (bernoulliJoint_nonneg p q hp hq x y)]
  · rw [bernoulliFlip,ite_eq_right hx]
    field_simp

/-- The coupled bits disagree with probability exactly `|p-q|`. -/
theorem bernoulliJoint_disagreement (p q : ℝ) :
    bernoulliJoint p q true false + bernoulliJoint p q false true = |p-q| := by
  rcases le_total p q with h | h
  · rw [bernoulliJoint,bernoulliJoint,max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h),zero_add,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · rw [bernoulliJoint,bernoulliJoint,max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h),add_zero,abs_of_nonneg (sub_nonneg.mpr h)]


private theorem sum_bool_observation {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (flag : Ω → Bool) (f : Bool → ℝ) :
    (∑ x, w x * f (flag x)) =
      (∑ x ∈ univ.filter (fun a => flag a = true), w x)*f true +
        (∑ x ∈ univ.filter (fun a => flag a = false), w x)*f false := by
  rw [sum_mul,sum_mul]
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases flag x <;> simp

/-- A conditional step may carry an arbitrary finite observation in
addition to the real bit. The flip preserves that observation, gives
the ideal bit its prescribed law, and pays exactly the difference
between the two probabilities. The parameters can be chosen separately
at each fixed history in §7. -/
theorem couple_reveal_step {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hNorm : ∑ x, w x = 1)
    (flag : Ω → Bool) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    let p := ∑ x ∈ univ.filter (fun x => flag x = true), w x
    let joint := fun x y => w x*bernoulliFlip p q (flag x) y
    (∀ x y, 0 ≤ joint x y) ∧
    (∀ x, ∑ y, joint x y = w x) ∧
    (∀ y, ∑ x, joint x y = bernoulliMass q y) ∧
    (∑ x, joint x (!(flag x))) = |p-q| := by
  intro p joint
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨sum_nonneg (fun x _ => hw x), by
    have h := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => flag x = true) univ)
      (fun x _ _ => hw x)
    rw [hNorm] at h
    exact h⟩
  have hFalse : (∑ x ∈ univ.filter (fun x => flag x = false), w x) = 1-p := by
    have h := sum_filter_add_sum_filter_not (s := (univ : Finset Ω)) (fun x => flag x = true) w
    rw [hNorm] at h
    have hSet : univ.filter (fun x => ¬flag x = true) =
        univ.filter (fun x => flag x = false) := by
      ext x
      cases hx : flag x <;> simp [hx]
    rw [hSet] at h
    change p+_ = 1 at h
    linarith only [h]
  have hGrouped (f : Bool → ℝ) :
      (∑ x, w x*f (flag x)) = ∑ b, bernoulliMass p b*f b := by
    rw [sum_bool_observation,hFalse,Fintype.sum_bool]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    apply mul_nonneg (hw x)
    unfold bernoulliFlip
    split
    · cases y
      · exact sub_nonneg.mpr hq.2
      · exact hq.1
    · apply div_nonneg (bernoulliJoint_nonneg p q hp hq _ _)
      cases flag x
      · exact sub_nonneg.mpr hp.2
      · exact hp.1
  · intro x
    dsimp only [joint]
    rw [← mul_sum,bernoulliFlip_sum,mul_one]
  · intro y
    dsimp only [joint]
    rw [hGrouped (fun b => bernoulliFlip p q b y)]
    simp_rw [bernoulliMass_mul_flip p q hp hq]
    exact bernoulliJoint_right p q y
  · dsimp only [joint]
    rw [hGrouped (fun b => bernoulliFlip p q b (!b))]
    simp_rw [bernoulliMass_mul_flip p q hp hq]
    rw [Fintype.sum_bool]
    exact bernoulliJoint_disagreement p q


/-- Extending a joint history by one reveal step preserves the
transition of the real history and appends an independent Bernoulli
bit to the ideal history. This gives the consistency identities for
iterating the coupling in §7. -/
theorem extend_reveal_coupling {H J : Type*} [Fintype H] [Fintype J]
    {A : H → Type*} [∀ h, Fintype (A h)]
    (μ : H → J → ℝ) (w : ∀ h, A h → ℝ) (flag : ∀ h, A h → Bool)
    (hw : ∀ h a, 0 ≤ w h a) (hNorm : ∀ h, ∑ a, w h a = 1)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    let p := fun h => ∑ a ∈ univ.filter (fun a => flag h a = true), w h a
    let extended := fun h j a b => μ h j*(w h a*bernoulliFlip (p h) q (flag h a) b)
    (∀ h a, (∑ j, ∑ b, extended h j a b) = (∑ j, μ h j)*w h a) ∧
    (∀ j b, (∑ h, ∑ a, extended h j a b) = (∑ h, μ h j)*bernoulliMass q b) ∧
    (∑ h, ∑ j, ∑ a, extended h j a (!(flag h a))) =
      ∑ h, (∑ j, μ h j)*|p h-q| := by
  intro p extended
  have hStep (h : H) := couple_reveal_step (w h) (hw h) (hNorm h) (flag h) q hq
  refine ⟨?_,?_,?_⟩
  · intro h a
    dsimp only [extended]
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    exact congrArg (fun z : ℝ => μ h j*z) ((hStep h).2.1 a)
  · intro j b
    dsimp only [extended]
    rw [sum_mul]
    apply sum_congr rfl
    intro h _
    rw [← mul_sum]
    exact congrArg (fun z : ℝ => μ h j*z) ((hStep h).2.2.1 b)
  · dsimp only [extended]
    apply sum_congr rfl
    intro h _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    exact congrArg (fun z : ℝ => μ h j*z) (hStep h).2.2.2

end OverfullWork.Kahn
