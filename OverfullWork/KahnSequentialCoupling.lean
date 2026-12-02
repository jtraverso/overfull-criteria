module

public import OverfullWork.KahnBernoulliCoupling
public import OverfullWork.KahnProductConditioning
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]

/-- The weight of a fixed history in a finite sampling process. -/
noncomputable def historyFiberMass (w : Ω → ℝ) (obs : Ω → H) (h : H) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => obs x = h), w x

/-- The conditional chance of a reveal in a fixed history. The
zero-mass histories are assigned an arbitrary Bernoulli parameter. -/
noncomputable def historyCoin (w : Ω → ℝ) (obs : Ω → H) (bit : Ω → Bool) (h : H) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x => obs x = h ∧ bit x = true), w x) /
    historyFiberMass w obs h

omit [Fintype H] in
private theorem conditional_fiber_flip (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (obs : Ω → H) (bit : Ω → Bool) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (h : H) :
    let S := Finset.univ.filter (fun x => obs x = h)
    let m := historyFiberMass w obs h
    let p := historyCoin w obs bit h
    (∀ y, (∑ x ∈ S, w x*bernoulliFlip p q (bit x) y) = m*bernoulliMass q y) ∧
    (∑ x ∈ S, w x*bernoulliFlip p q (bit x) (!(bit x))) = m*|p-q| := by
  intro S m p
  have hm : 0 ≤ m := sum_nonneg fun x _ => hw x
  by_cases hZero : m = 0
  · have hEach (x : Ω) (hx : x ∈ S) : w x = 0 :=
      le_antisymm ((single_le_sum (fun x _ => hw x) hx).trans_eq hZero) (hw x)
    constructor
    · intro y
      rw [hZero,zero_mul]
      exact sum_eq_zero fun x hx => by simp [hEach x hx]
    · rw [hZero,zero_mul]
      exact sum_eq_zero fun x hx => by simp [hEach x hx]
  have hPos : 0 < m := lt_of_le_of_ne hm (Ne.symm hZero)
  let a (x : ↥S) := w x.val/m
  let f (x : ↥S) := bit x.val
  have ha (x : ↥S) : 0 ≤ a x := div_nonneg (hw x.val) hm
  have hNorm : ∑ x, a x = 1 := by
    change (∑ x ∈ S.attach, w x.val/m) = 1
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_attach]
    exact div_self hZero
  have hMean : (∑ x ∈ Finset.univ.filter (fun x : ↥S => f x = true), a x) = p := by
    rw [sum_filter]
    change (∑ x ∈ S.attach, if bit x.val = true then w x.val/m else 0) = _
    have hTerm (x : Ω) : (if bit x = true then w x/m else 0) =
        (if bit x = true then w x else 0)/m := by
      cases bit x <;> simp
    simp_rw [hTerm, div_eq_mul_inv,← sum_mul]
    rw [sum_attach S (fun x => if bit x = true then w x else 0),← sum_filter]
    have hEq : S.filter (fun x => bit x = true) =
        Finset.univ.filter (fun x => obs x = h ∧ bit x = true) := by
      ext x
      simp [S]
    rw [hEq]
    rfl
  have hStep := couple_reveal_step a ha hNorm f q hq
  have hConvert (g : Ω → ℝ) :
      m*(∑ x : ↥S, a x*g x.val) = ∑ x ∈ S, w x*g x := by
    rw [mul_sum]
    have hTerm (x : ↥S) : m*(a x*g x.val) = w x.val*g x.val := by
      dsimp [a]
      field_simp
    simp_rw [hTerm]
    exact sum_attach S (fun x => w x*g x)
  constructor
  · intro y
    have h := hStep.2.2.1 y
    change (∑ x : ↥S, a x*bernoulliFlip
      (∑ x ∈ Finset.univ.filter (fun x : ↥S => f x = true), a x) q (f x) y) = _ at h
    rw [hMean] at h
    rw [← hConvert (fun x => bernoulliFlip p q (bit x) y)]
    rw [h]
  · have h := hStep.2.2.2
    change (∑ x : ↥S, a x*bernoulliFlip
      (∑ x ∈ Finset.univ.filter (fun x : ↥S => f x = true), a x) q (f x) (!(f x))) = _ at h
    rw [hMean] at h
    rw [← hConvert (fun x => bernoulliFlip p q (bit x) (!(bit x)))]
    exact congrArg (fun t : ℝ => m*t) h

/-- The next ideal bit has its prescribed law even with any weighting
which depends only on the real prefix. -/
theorem conditional_flip_preserves_ideal (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (obs : Ω → H) (bit : Ω → Bool) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (a : Ω → ℝ) (hPrefix : ∀ x y, obs x = obs y → a x = a y) (b : Bool) :
    (∑ x, w x*a x*bernoulliFlip (historyCoin w obs bit (obs x)) q (bit x) b) =
      (∑ x, w x*a x)*bernoulliMass q b := by
  let S (h : H) := Finset.univ.filter fun x => obs x = h
  rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) obs,← Finset.sum_fiberwise (Finset.univ : Finset Ω) obs]
  apply sum_congr rfl
  intro h _
  change (∑ x ∈ S h, w x*a x*bernoulliFlip (historyCoin w obs bit (obs x)) q (bit x) b) =
    ∑ x ∈ S h, w x*a x*bernoulliMass q b
  by_cases hEmpty : (S h).Nonempty
  · obtain ⟨z,hz⟩ := hEmpty
    have hz' := (mem_filter.mp hz).2
    have hLeft : (∑ x ∈ S h, w x*a x*bernoulliFlip (historyCoin w obs bit (obs x)) q (bit x) b) =
        a z*∑ x ∈ S h, w x*bernoulliFlip (historyCoin w obs bit h) q (bit x) b := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      have hx' := (mem_filter.mp hx).2
      rw [hPrefix x z (hx'.trans hz'.symm),hx']
      ring
    have hRight : (∑ x ∈ S h, w x*a x*bernoulliMass q b) =
        a z*(historyFiberMass w obs h*bernoulliMass q b) := by
      unfold historyFiberMass
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [hPrefix x z ((mem_filter.mp hx).2.trans hz'.symm)]
      ring
    rw [hLeft,hRight]
    exact congrArg (fun t : ℝ => a z*t) ((conditional_fiber_flip w hw obs bit q hq h).1 b)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hEmpty]


/-- Averaging the mismatched bit over the whole process gives the
weighted absolute difference between its real and ideal coin chances. -/
theorem conditional_flip_disagreement (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (obs : Ω → H) (bit : Ω → Bool) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∑ x, w x*bernoulliFlip (historyCoin w obs bit (obs x)) q (bit x) (!(bit x))) =
      ∑ x, w x*|historyCoin w obs bit (obs x)-q| := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) obs,← Finset.sum_fiberwise (Finset.univ : Finset Ω) obs]
  apply sum_congr rfl
  intro h _
  have hSub (x : Ω) (hx : x ∈ Finset.univ.filter (fun x => obs x = h)) : obs x = h := (mem_filter.mp hx).2
  have hL : (∑ x ∈ Finset.univ.filter (fun x => obs x = h),
      w x*bernoulliFlip (historyCoin w obs bit (obs x)) q (bit x) (!(bit x))) =
      ∑ x ∈ Finset.univ.filter (fun x => obs x = h),
        w x*bernoulliFlip (historyCoin w obs bit h) q (bit x) (!(bit x)) := by
    apply sum_congr rfl
    intro x hx
    rw [hSub x hx]
  rw [hL,(conditional_fiber_flip w hw obs bit q hq h).2]
  unfold historyFiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [hSub x hx]

omit [Fintype H] in
private theorem historyCoin_mem_Icc (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (obs : Ω → H) (bit : Ω → Bool) (h : H) :
    historyCoin w obs bit h ∈ Set.Icc (0:ℝ) 1 := by
  unfold historyCoin historyFiberMass
  have hNum := sum_nonneg (s := Finset.univ.filter (fun x => obs x = h ∧ bit x = true))
    (fun x _ => hw x)
  have hDen := sum_nonneg (s := Finset.univ.filter (fun x => obs x = h)) (fun x _ => hw x)
  refine ⟨div_nonneg hNum hDen,?_⟩
  rcases hDen.eq_or_lt with h0 | hpos
  · rw [← h0,div_zero]
    exact zero_le_one
  · apply (div_le_one hpos).mpr
    exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩) (fun x _ _ => hw x)

/-- The joint mass of a full real outcome and a sequence of ideal
reveal bits, obtained by applying the appropriate flip at every
prefix. -/
noncomputable def sequentialRevealMass {n : ℕ}
    (w : Ω → ℝ) (obs : Fin n → Ω → H) (bit : Fin n → Ω → Bool) (q : ℝ)
    (x : Ω) (y : Fin n → Bool) : ℝ :=
  w x*∏ i, bernoulliFlip (historyCoin w (obs i) (bit i) (obs i x)) q (bit i x) (y i)

omit [Fintype H] in
theorem sequentialRevealMass_nonneg {n : ℕ}
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (obs : Fin n → Ω → H) (bit : Fin n → Ω → Bool) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (x : Ω) (y : Fin n → Bool) : 0 ≤ sequentialRevealMass w obs bit q x y := by
  unfold sequentialRevealMass
  apply mul_nonneg (hw x)
  apply prod_nonneg
  intro i _
  have hp := historyCoin_mem_Icc w hw (obs i) (bit i) (obs i x)
  generalize historyCoin w (obs i) (bit i) (obs i x) = p at hp ⊢
  unfold bernoulliFlip
  split
  · cases y i
    · exact sub_nonneg.mpr hq.2
    · exact hq.1
  · apply div_nonneg (bernoulliJoint_nonneg p q hp hq _ _)
    cases bit i x
    · exact sub_nonneg.mpr hp.2
    · exact hp.1

omit [Fintype H] in
/-- Summing over the ideal sequence leaves the real law unchanged. -/
theorem sequentialRevealMass_real {n : ℕ}
    (w : Ω → ℝ) (obs : Fin n → Ω → H) (bit : Fin n → Ω → Bool) (q : ℝ) (x : Ω) :
    ∑ y : Fin n → Bool, sequentialRevealMass w obs bit q x y = w x := by
  unfold sequentialRevealMass
  rw [← mul_sum,← Fintype.prod_sum]
  simp only [bernoulliFlip_sum,prod_const_one,mul_one]

/-- If each real prefix determines all previous flip probabilities
and outcomes, the ideal bits in the full coupling are independent
Bernoulli bits. -/
theorem sequentialRevealMass_ideal {n : ℕ}
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hNorm : ∑ x, w x = 1)
    (obs : Fin n → Ω → H) (bit : Fin n → Ω → Bool) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hCausal : ∀ i j : Fin n, j < i → ∀ x z, obs i x = obs i z →
      obs j x = obs j z ∧ bit j x = bit j z)
    (y : Fin n → Bool) :
    ∑ x, sequentialRevealMass w obs bit q x y = ∏ i, bernoulliMass q (y i) := by
  let f (i : Fin n) (x : Ω) :=
    bernoulliFlip (historyCoin w (obs i) (bit i) (obs i x)) q (bit i x) (y i)
  let T (k : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hSplit (k : ℕ) (hk : k < n) : T (k+1) = insert ⟨k,hk⟩ (T k) := by
    ext i
    simp only [T,mem_filter,mem_univ,true_and,mem_insert]
    rw [← Fin.val_inj]
    change i.val < k+1 ↔ i.val = k ∨ i.val < k
    omega
  have hMain (k : ℕ) (hk : k ≤ n) :
      (∑ x, w x*∏ i ∈ T k, f i x) = ∏ i ∈ T k, bernoulliMass q (y i) := by
    induction k with
    | zero =>
      have hEmpty : T 0 = ∅ := by simp [T]
      simpa only [hEmpty,prod_empty,mul_one] using hNorm
    | succ k ih =>
      have hk' : k < n := by omega
      let j : Fin n := ⟨k,hk'⟩
      have hNot : j ∉ T k := by simp [T,j]
      rw [hSplit k hk']
      change (∑ x, w x*∏ i ∈ insert j (T k), f i x) =
        ∏ i ∈ insert j (T k), bernoulliMass q (y i)
      simp_rw [prod_insert hNot]
      have hPrefix (x z : Ω) (heq : obs j x = obs j z) :
          (∏ i ∈ T k, f i x) = ∏ i ∈ T k, f i z := by
        apply prod_congr rfl
        intro i hi
        have hij : i < j := (mem_filter.mp hi).2
        obtain ⟨hObs,hBit⟩ := hCausal j i hij x z heq
        simp only [f,hObs,hBit]
      have hOrder (x : Ω) : w x*(f j x*(∏ i ∈ T k, f i x)) =
          w x*(∏ i ∈ T k, f i x)*f j x := by ring
      simp_rw [hOrder]
      change (∑ x, w x*(∏ i ∈ T k, f i x)*
          bernoulliFlip (historyCoin w (obs j) (bit j) (obs j x)) q (bit j x) (y j)) = _
      rw [conditional_flip_preserves_ideal w hw (obs j) (bit j) q hq _ hPrefix,
        ih (by omega),mul_comm]
  have hFull : T n = univ := by ext i; simp [T]
  change (∑ x, w x*∏ i, f i x) = ∏ i, bernoulliMass q (y i)
  simpa only [hFull] using hMain n le_rfl


/-- Under the complete sequential coupling, the disagreement mass
at a single coordinate is exactly the average mismatch of the
conditional real coin with the ideal coin. -/
theorem sequentialRevealMass_disagreement {n : ℕ}
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (obs : Fin n → Ω → H) (bit : Fin n → Ω → Bool) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (i : Fin n) :
    (∑ x, ∑ y : Fin n → Bool, if y i ≠ bit i x then sequentialRevealMass w obs bit q x y else 0) =
      ∑ x, w x*|historyCoin w (obs i) (bit i) (obs i x)-q| := by
  rw [← conditional_flip_disagreement w hw (obs i) (bit i) q hq]
  apply sum_congr rfl
  intro x _
  let p (j : Fin n) (b : Bool) := bernoulliFlip (historyCoin w (obs j) (bit j) (obs j x)) q (bit j x) b
  let a (j : Fin n) (b : Bool) := if j = i ∧ b = bit i x then 0 else p j b
  have hFactor (y : Fin n → Bool) : (if y i ≠ bit i x then sequentialRevealMass w obs bit q x y else 0) =
      w x*(∏ j, a j (y j)) := by
    by_cases h : y i = bit i x
    · have hZero : (∏ j, a j (y j)) = 0 := prod_eq_zero (mem_univ i) (by simp [a,h])
      simp [h,hZero]
    · rw [ite_eq_left h]
      unfold sequentialRevealMass
      congr 1
      apply prod_congr rfl
      intro j _
      simp [a,p]
      intro hj hy
      subst j
      exact (h hy).elim
  simp_rw [hFactor]
  rw [← mul_sum,← Fintype.prod_sum a]
  congr 1
  rw [prod_eq_single i]
  · rw [Fintype.sum_bool]
    cases h : bit i x <;> simp [a,p,h]
  · intro j _ hj
    simp only [a,hj,false_and,ite_false,p,bernoulliFlip_sum]
  · simp

end OverfullWork.Kahn
