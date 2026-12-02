module

public import OverfullWork.KahnProductConditioning
public import OverfullWork.KahnTieBreaking
public import OverfullWork.KahnBernoulliCoupling

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

/-- A uniform assignment gives the distinguished sampled color
one share. When that color did not sample the edge, revelation
occurs precisely when at least one other color sampled it. -/
noncomputable def revealPayoff {ι : Type*} [DecidableEq ι] (selected : Bool) (M : Finset ι) : ℝ :=
  if selected then 1/((M.card:ℝ)+1) else if M = ∅ then 0 else 1

private theorem revealChance_eq_payoff {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (selected : Bool) :
    revealChance selected S p = ∑ M ∈ S.powerset, maskMass S p M*revealPayoff selected M := by
  cases selected
  · simp only [revealChance,Bool.false_eq_true,ite_false,competitorHit,revealPayoff]
    rw [← competitor_hit_mass, sum_filter]
    apply sum_congr rfl
    intro M _
    by_cases h : M = ∅ <;> simp [h]
  · simp only [revealChance,ite_true,competitorWin,revealPayoff,mul_one_div]

private theorem maskMass_univ_eq_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (M : Finset ι) :
    maskMass univ p M = ∏ i, if i ∈ M then p i else 1-p i := by
  rw [prod_ite,filter_mem_eq_inter,univ_inter,← sdiff_eq_filter]
  rfl

section Histories

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- If each history is sampled independently, averaging the reveal
chance gives the same reveal chance with the averaged marginals. -/
theorem revealChance_mean (q p : ∀ i, A i → ℝ)
    (hNorm : ∀ i, ∑ a, q i a = 1) (selected : Bool) :
    productMean q (fun x => revealChance selected univ (fun i => p i (x i))) =
      revealChance selected univ (fun i => ∑ a, q i a*p i a) := by
  simp only [productMean,revealChance_eq_payoff]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  simp_rw [← mul_assoc,← sum_mul,maskMass_univ_eq_product,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => q i a*(if i ∈ M then p i a else 1-p i a))]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ M
  · simp [hi]
  · simp only [hi,ite_false,mul_sub,mul_one,sum_sub_distrib,hNorm]

/-- The exact conditional reveal law under a product history. The
competitor set, conditioned on those histories, consists of independent
membership bits with the corresponding posterior marginals. -/
theorem conditional_revealChance
    (q : ∀ i, A i → ℝ) (P T : ∀ i, A i → Prop)
    [∀ i a, Decidable (P i a)] [∀ i a, Decidable (T i a)]
    (hMass : ∀ i, 0 < ∑ a, if P i a then q i a else 0) (selected : Bool) :
    let z := fun i => ∑ a, if P i a then q i a else 0
    let posterior := fun i => (∑ a, if P i a ∧ T i a then q i a else 0)/z i
    let competing := fun x : ∀ i, A i => univ.filter fun i => T i (x i)
    (∑ x : ∀ i, A i, if ∀ i, P i (x i) then
      (∏ i, q i (x i))*revealPayoff selected (competing x) else 0) /
      (∑ x : ∀ i, A i, if ∀ i, P i (x i) then ∏ i, q i (x i) else 0) =
      revealChance selected univ posterior := by
  intro z posterior competing
  let p := fun i a => (if P i a then q i a else 0)/z i
  obtain ⟨hNorm,_,hExpect⟩ := product_condition_on_restrictions q P hMass
  rw [← hExpect (fun x => revealPayoff selected (competing x)),revealChance_eq_payoff]
  have hMarginal (i : ι) :
      (∑ a, if T i a then p i a else 0) = posterior i := by
    dsimp only [p,posterior]
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases h₁ : P i a <;> by_cases h₂ : T i a <;> simp [h₁,h₂,div_eq_mul_inv]
  have hMassSet (M : Finset ι) :
      (∑ x : ∀ i, A i, if competing x = M then ∏ i, p i (x i) else 0) =
        maskMass univ posterior M := by
    let R (i : ι) (a : A i) : Prop := if i ∈ M then T i a else ¬ T i a
    have hCond (x : ∀ i, A i) : competing x = M ↔ ∀ i, R i (x i) := by
      rw [Finset.ext_iff]
      simp only [competing,mem_filter,mem_univ,true_and]
      constructor
      · intro h i
        by_cases hi : i ∈ M
        · simpa [R,hi] using (h i).mpr hi
        · simpa [R,hi] using (fun hT => hi ((h i).mp hT) : ¬T i (x i))
      · intro h i
        by_cases hi : i ∈ M
        · have hT : T i (x i) := by simpa [R,hi] using h i
          simp [hi,hT]
        · have hT : ¬T i (x i) := by simpa [R,hi] using h i
          simp [hi,hT]
    simp_rw [hCond]
    rw [product_restriction_mass p R,maskMass_univ_eq_product]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ M
    · simpa only [R,hi,ite_true] using hMarginal i
    · simp only [R,hi,ite_false]
      rw [← hMarginal i,← hNorm i,← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      by_cases h : T i a <;> simp [h,p,z]
  unfold productMean
  change (∑ x : ∀ i, A i, (∏ i, p i (x i))*revealPayoff selected (competing x)) = _
  have hPoint (x : ∀ i, A i) :
      (∏ i, p i (x i))*revealPayoff selected (competing x) =
        ∑ M ∈ (univ : Finset ι).powerset, if competing x = M then
          (∏ i, p i (x i))*revealPayoff selected M else 0 := by
    rw [sum_eq_single_of_mem (competing x) (mem_powerset.mpr (subset_univ _))]
    · simp
    · intro M _ hne
      exact ite_eq_right (Ne.symm hne)
  simp_rw [hPoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  rw [← hMassSet, sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : competing x = M <;> simp [h]

end Histories


/-- Both reveal probabilities lie in the unit interval. -/
theorem revealChance_mem_Icc {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (p : ι → ℝ) (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℝ) 1) (selected : Bool) :
    revealChance selected S p ∈ Set.Icc (0:ℝ) 1 := by
  rw [revealChance_eq_payoff]
  have hWeight (M : Finset ι) (hM : M ∈ S.powerset) : 0 ≤ maskMass S p M := by
    unfold maskMass
    exact mul_nonneg (prod_nonneg fun i hi => (hp i (mem_powerset.mp hM hi)).1)
      (prod_nonneg fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2)
  have hPay (M : Finset ι) : revealPayoff selected M ∈ Set.Icc (0:ℝ) 1 := by
    unfold revealPayoff
    cases selected
    · simp only [Bool.false_eq_true,ite_false]
      split <;> norm_num
    · simp only [ite_true,Set.mem_Icc]
      constructor
      · positivity
      · apply (div_le_one (show 0 < (M.card:ℝ)+1 by positivity)).mpr
        linarith only [show (0:ℝ) ≤ M.card by positivity]
  constructor
  · exact sum_nonneg fun M hM => mul_nonneg (hWeight M hM) (hPay M).1
  · calc
      _ ≤ ∑ M ∈ S.powerset, maskMass S p M * 1 :=
        sum_le_sum fun M hM => mul_le_mul_of_nonneg_left (hPay M).2 (hWeight M hM)
      _ = 1 := by simp only [mul_one,maskMass_sum]

/-- A tail estimate for a bounded coin gives an expected disagreement
bound when maximally coupled to an ideal coin. -/
theorem expected_coin_disagreement_le {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1) (hX : ∀ x, X x ∈ Set.Icc (0:ℝ) 1)
    (ideal l T : ℝ) (hl : 0 ≤ l)
    (hTail : (∑ x, if l ≤ |X x-(∑ y, w y*X y)| then w x else 0) ≤ T) :
    (∑ x, w x*|X x-ideal|) ≤ |(∑ x, w x*X x)-ideal|+l+T := by
  let m := ∑ x, w x*X x
  have hm : m ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact sum_nonneg fun x _ => mul_nonneg (hw x) (hX x).1
    · calc
        m ≤ ∑ x, w x*1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hX x).2 (hw x)
        _ = 1 := by simp only [mul_one,hn]
  have hCenter (x : Ω) : |X x-m| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [(hX x).1,(hX x).2,hm.1,hm.2]
  have hSplit (x : Ω) : w x*|X x-m| ≤ w x*l+(if l ≤ |X x-m| then w x else 0) := by
    by_cases hx : l ≤ |X x-m|
    · rw [ite_eq_left hx]
      have h := mul_le_mul_of_nonneg_left (hCenter x) (hw x)
      nlinarith only [h,mul_nonneg (hw x) hl]
    · rw [ite_eq_right hx,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (hw x)
  have hDeviation : (∑ x, w x*|X x-m|) ≤ l+T := by
    have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset Ω)) => hSplit x)
    rw [sum_add_distrib,← sum_mul,hn,one_mul] at h
    exact h.trans (add_le_add_right hTail l)
  calc
    _ ≤ ∑ x, w x*(|X x-m|+|m-ideal|) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hw x)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
      linarith only [hDeviation]


/-- The expected mismatch between the real reveal coin and the ideal
coin. The departure of the mean is paid using the original competing
marginals and the fluctuating history is paid by concentration. -/
theorem reveal_history_disagreement_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (q p : ∀ i, A i → ℝ) (a₀ : ∀ i, A i) (c : ι → ℝ) (selected : Bool)
    (hq : ∀ i a, 0 ≤ q i a) (hNorm : ∀ i, ∑ a, q i a = 1)
    (hp : ∀ i a, p i a ∈ Set.Icc (0:ℝ) 1) (hPc : ∀ i a, p i a ≤ c i)
    (B s l : ℝ) (hB : 0 < B) (hl : 0 ≤ l)
    (hSquares : ∑ i, (c i)^2 ≤ B) (hCap : ∀ i, s*c i ≤ 1) (hRange : l ≤ s*(4*B)) :
    let X := fun x : ∀ i, A i => revealChance selected univ (fun i => p i (x i))
    let μ := fun i => ∑ a, q i a*p i a
    (∑ x : ∀ i, A i, (∏ i, q i (x i))*|X x-(1-Real.exp (-1))|) ≤
      |(∑ i, μ i)-1|+(∑ i, (μ i)^2)+l+2*Real.exp (-l^2/(8*B)) := by
  intro X μ
  let w (x : ∀ i, A i) := ∏ i, q i (x i)
  have hw (x : ∀ i, A i) : 0 ≤ w x := prod_nonneg fun i _ => hq i (x i)
  have hn : ∑ x, w x = 1 := by
    dsimp [w]
    rw [← Fintype.prod_sum q]
    simp only [hNorm,prod_const_one]
  have hX (x : ∀ i, A i) : X x ∈ Set.Icc (0:ℝ) 1 :=
    revealChance_mem_Icc univ _ (fun i _ => hp i (x i)) selected
  have hTail := revealChance_tail q p a₀ c selected hq hNorm hp hPc B s l hB hl hSquares hCap hRange
  have hDis := expected_coin_disagreement_le w X hw hn hX (1-Real.exp (-1)) l _ hl hTail
  have hMean : (∑ x, w x*X x) = revealChance selected univ μ :=
    revealChance_mean q p hNorm selected
  have hμ (i : ι) : μ i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨sum_nonneg (fun a _ => mul_nonneg (hq i a) (hp i a).1),?_⟩
    calc
      μ i ≤ ∑ a, q i a*1 := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hp i a).2 (hq i a)
      _ = 1 := by simp only [mul_one,hNorm]
  have hApprox : |revealChance selected univ μ-(1-Real.exp (-1))| ≤
      |(∑ i, μ i)-1|+∑ i, (μ i)^2 := by
    cases selected
    · exact competitor_hit_approx univ μ (fun i _ => hμ i)
    · exact tie_break_expectation_approx univ μ (fun i _ => hμ i)
  rw [hMean] at hDis
  exact hDis.trans (by linarith only [hApprox])


section HardCore

variable {E : Type*} [DecidableEq E]

/-- The normalized mass of a sampled hard-core matching. -/
noncomputable def historyMatchingMass (conflict : E → E → Prop) (activity : E → ℝ)
    (U : Finset E) (M : ↥(matchings conflict U)) : ℝ :=
  weight activity M.val / partition conflict activity U

omit [DecidableEq E] in
theorem historyMatchingMass_pos (conflict : E → E → Prop) (activity : E → ℝ)
    (hAct : ∀ f, 0 < activity f) (U : Finset E) (M : ↥(matchings conflict U)) :
    0 < historyMatchingMass conflict activity U M :=
  div_pos (prod_pos fun f _ => hAct f) (partition_pos _ _ _ (fun f => (hAct f).le))

omit [DecidableEq E] in
theorem historyMatchingMass_nonnegative (conflict : E → E → Prop) (a : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (S : Finset E) (x : ↥(matchings conflict S)) :
    0 ≤ historyMatchingMass conflict a S x :=
  div_nonneg (prod_nonneg fun e _ => ha e) (partition_pos conflict a S ha).le

omit [DecidableEq E] in
theorem historyMatchingMass_sum_of_nonnegative (conflict : E → E → Prop)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (S : Finset E) :
    (∑ x, historyMatchingMass conflict a S x) = 1 := by
  change (∑ x ∈ (matchings conflict S).attach, weight a x.val / partition conflict a S) = 1
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_attach]
  exact div_self (partition_pos conflict a S ha).ne'

theorem sum_historyMatchingMass_of_mem (conflict : E → E → Prop) (a : E → ℝ)
    (S : Finset E) (e : E) :
    (∑ x, if e ∈ x.val then historyMatchingMass conflict a S x else 0) =
      marginal conflict a S e := by
  let M := matchings conflict S
  let Z := partition conflict a S
  change (∑ x ∈ M.attach, if e ∈ x.val then weight a x.val / Z else 0) =
    (∑ x ∈ M.filter (fun x => e ∈ x), weight a x) / Z
  rw [sum_filter]
  simp only [div_eq_mul_inv,sum_mul]
  rw [← sum_attach M (fun x => (if e ∈ x then weight a x else 0)*Z⁻¹)]
  apply sum_congr rfl
  intro x _
  by_cases he : e ∈ x.val <;> simp [he]

omit [DecidableEq E] in
theorem historyMatchingMass_sum (conflict : E → E → Prop) (activity : E → ℝ)
    (hAct : ∀ f, 0 < activity f) (U : Finset E) :
    ∑ M, historyMatchingMass conflict activity U M = 1 :=
  historyMatchingMass_sum_of_nonnegative conflict activity (fun f => (hAct f).le) U

/-- The posterior marginal of an unexposed edge after the membership
of the earlier edges has been revealed. -/
noncomputable def historyMarginal (conflict : E → E → Prop) (activity : E → ℝ)
    (U mask : Finset E) (e : E) (M : ↥(matchings conflict U)) : ℝ :=
  marginal conflict activity (residual conflict (U \ (mask \ M.val)) (M.val ∩ mask)) e

private theorem hard_core_marginal_mem_Icc (conflict : E → E → Prop) (activity : E → ℝ)
    (hAct : ∀ f, 0 ≤ activity f) (U : Finset E) (e : E) :
    marginal conflict activity U e ∈ Set.Icc (0:ℝ) 1 := by
  unfold marginal
  have hPos := partition_pos conflict activity U hAct
  refine ⟨div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => hAct f) hPos.le,?_⟩
  apply (div_le_one hPos).mpr
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun M _ _ =>
    prod_nonneg fun f _ => hAct f)

private theorem hard_core_history_posterior (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hAct : ∀ f, 0 < activity f) (U mask : Finset E) (e : E) (he : e ∉ mask)
    (N : ↥(matchings conflict U)) :
    let q := historyMatchingMass conflict activity U
    (∑ M, if M.val ∩ mask = N.val ∩ mask ∧ e ∈ M.val then q M else 0) /
      (∑ M, if M.val ∩ mask = N.val ∩ mask then q M else 0) =
      historyMarginal conflict activity U mask e N := by
  intro q
  unfold historyMarginal
  rw [← resampleKernel_hard_core_marginal conflict hSymm activity hAct U mask N.val N.property e he]
  simp only [resampleKernel,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro M _
  by_cases hP : M.val ∩ mask = N.val ∩ mask <;> by_cases hT : e ∈ M.val <;> simp [hP,hT,q,historyMatchingMass,div_eq_mul_inv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditioning on the actual fixed observations of the earlier
edges gives the tie-breaking formula with hard-core residual marginals. -/
theorem hard_core_history_revealChance
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : ι → Finset E) (activity : ι → E → ℝ) (hAct : ∀ i f, 0 < activity i f)
    (mask : Finset E) (e : E) (he : e ∉ mask)
    (N : ∀ i, ↥(matchings conflict (U i))) (selected : Bool) :
    let q := fun i => historyMatchingMass conflict (activity i) (U i)
    let agreeing := fun x : ∀ i, ↥(matchings conflict (U i)) => ∀ i, (x i).val ∩ mask = (N i).val ∩ mask
    let competing := fun x : ∀ i, ↥(matchings conflict (U i)) => univ.filter fun i => e ∈ (x i).val
    (∑ x, if agreeing x then (∏ i, q i (x i))*revealPayoff selected (competing x) else 0) /
      (∑ x, if agreeing x then ∏ i, q i (x i) else 0) =
      revealChance selected univ (fun i => historyMarginal conflict (activity i) (U i) mask e (N i)) := by
  intro q agreeing competing
  have hObs (i : ι) : 0 < ∑ M, if M.val ∩ mask = (N i).val ∩ mask then q i M else 0 := by
    let S := matchings conflict (U i)
    have hOne := single_le_sum (s := (univ : Finset ↥S))
      (f := fun M => if M.val ∩ mask = (N i).val ∩ mask then q i M else 0)
      (fun M _ => by
        split
        · exact (historyMatchingMass_pos conflict (activity i) (hAct i) (U i) M).le
        · exact le_rfl) (mem_univ (N i))
    have hPos := historyMatchingMass_pos conflict (activity i) (hAct i) (U i) (N i)
    exact hPos.trans_le (by simpa only [ite_true] using (by simpa using hOne : q i (N i) ≤ _))
  have h := conditional_revealChance q
    (fun i M => M.val ∩ mask = (N i).val ∩ mask) (fun _ M => e ∈ M.val) hObs selected
  refine h.trans ?_
  congr 1
  funext i
  exact hard_core_history_posterior conflict hSymm (activity i) (hAct i) (U i) mask e he (N i)

/-- The L¹ difference from the ideal reveal coin in the actual
hard-core history model. The mean is paid by the original marginals. -/
theorem hard_core_history_disagreement_le
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : ι → Finset E) (activity : ι → E → ℝ) (hAct : ∀ i f, 0 < activity i f)
    (mask : Finset E) (e : E) (he : e ∉ mask) (selected : Bool)
    (B s l : ℝ) (hB : 0 < B) (hl : 0 ≤ l)
    (hSquares : ∑ i, (activity i e)^2 ≤ B) (hCap : ∀ i, s*activity i e ≤ 1)
    (hRange : l ≤ s*(4*B)) :
    let q := fun i => historyMatchingMass conflict (activity i) (U i)
    let p := fun i => historyMarginal conflict (activity i) (U i) mask e
    let μ := fun i => marginal conflict (activity i) (U i) e
    (∑ x : ∀ i, ↥(matchings conflict (U i)), (∏ i, q i (x i))*
      |revealChance selected univ (fun i => p i (x i))-(1-Real.exp (-1))|) ≤
      |(∑ i, μ i)-1|+(∑ i, (μ i)^2)+l+2*Real.exp (-l^2/(8*B)) := by
  intro q p μ
  let base (i : ι) : ↥(matchings conflict (U i)) := ⟨∅,by simp [matchings]⟩
  have hq (i : ι) (a : ↥(matchings conflict (U i))) : 0 ≤ q i a :=
    (historyMatchingMass_pos conflict (activity i) (hAct i) (U i) a).le
  have hNorm (i : ι) : ∑ a, q i a = 1 := historyMatchingMass_sum conflict (activity i) (hAct i) (U i)
  have hp (i : ι) (a : ↥(matchings conflict (U i))) : p i a ∈ Set.Icc (0:ℝ) 1 :=
    hard_core_marginal_mem_Icc conflict (activity i) (fun f => (hAct i f).le) _ e
  have hPc (i : ι) (a : ↥(matchings conflict (U i))) : p i a ≤ activity i e :=
    marginal_le_activity hSymm (activity i) (fun f => (hAct i f).le) _ e
  have hMean (i : ι) : (∑ a, q i a*p i a) = μ i :=
    expected_residual_marginal_of_reveal conflict hSymm (activity i) (hAct i) (U i) mask e he
  have h := reveal_history_disagreement_le q p base (fun i => activity i e) selected
    hq hNorm hp hPc B s l hB hl hSquares hCap hRange
  exact h.trans_eq (by
    change |(∑ i, ∑ a, q i a*p i a)-1|+(∑ i, (∑ a, q i a*p i a)^2)+l+2*Real.exp (-l^2/(8*B)) = _
    simp_rw [hMean])


universe u v

omit [DecidableEq E] [Fintype ι] [DecidableEq ι] in
/-- The history mismatch becomes uniformly small when the total
competing marginal is close to one, the total competing activity
is bounded, and each individual activity is small. The thresholds
are fixed before seeing the host, the palette or the history. -/
theorem exists_hard_core_history_disagreement_margins (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ b > (0:ℝ),
    ∀ (E : Type u) (ι : Type v) [DecidableEq E] [Fintype ι] [DecidableEq ι]
      (conflict : E → E → Prop) (_hSymm : Std.Symm conflict)
      (U : ι → Finset E) (activity : ι → E → ℝ) (_hAct : ∀ i f, 0 < activity i f)
      (mask : Finset E) (e : E) (_he : e ∉ mask) (selected : Bool),
      (∑ i, activity i e) ≤ L →
      (∀ i, activity i e ≤ b) →
      let μ := fun i => marginal conflict (activity i) (U i) e
      |(∑ i, μ i)-1| ≤ δ →
      let q := fun i => historyMatchingMass conflict (activity i) (U i)
      let p := fun i => historyMarginal conflict (activity i) (U i) mask e
      (∑ x : ∀ i, ↥(matchings conflict (U i)), (∏ i, q i (x i))*
        |revealChance selected univ (fun i => p i (x i))-(1-Real.exp (-1))|) ≤ ε := by
  let δ := min 1 (ε/4)
  let l := δ
  let b := min (ε/8) (ε*l^2/(64*L))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hl : 0 < l := hδ
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hδ₄ : δ ≤ ε/4 := min_le_right _ _
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hb₈ : b ≤ ε/8 := min_le_left _ _
  have hbTail : b ≤ ε*l^2/(64*L) := min_le_right _ _
  refine ⟨δ,hδ,b,hb,?_⟩
  intro E ι _ _ _ conflict hSymm U activity hAct mask e he selected hTotal hCap μ hMass q p
  let B := b*L
  let s := 1/b
  have hB : 0 < B := mul_pos hb hLpos
  have hSquares : ∑ i, (activity i e)^2 ≤ B := by
    calc
      _ ≤ ∑ i, b*activity i e := sum_le_sum fun i _ => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hCap i) (hAct i e).le
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hTotal hb.le
  have hsCap (i : ι) : s*activity i e ≤ 1 := by
    dsimp [s]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one hb).mpr (hCap i)
  have hRange : l ≤ s*(4*B) := by
    have hEq : s*(4*B) = 4*L := by dsimp [s,B]; field_simp
    rw [hEq]
    change δ ≤ 4*L
    linarith only [hδ₁,hL]
  have hBound := hard_core_history_disagreement_le conflict hSymm U activity hAct mask e he selected
    B s l hB hl.le hSquares hsCap hRange
  have hμ (i : ι) : 0 ≤ μ i := (hard_core_marginal_mem_Icc conflict (activity i)
    (fun f => (hAct i f).le) (U i) e).1
  have hμCap (i : ι) : μ i ≤ b :=
    (marginal_le_activity hSymm (activity i) (fun f => (hAct i f).le) (U i) e).trans (hCap i)
  have hMass₂ : (∑ i, μ i) ≤ 2 := by
    have h := (abs_le.mp hMass).2
    linarith only [h,hδ₁]
  have hμSquares : ∑ i, (μ i)^2 ≤ ε/4 := by
    calc
      _ ≤ ∑ i, b*μ i := sum_le_sum fun i _ => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hμCap i) (hμ i)
      _ ≤ b*2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hMass₂ hb.le
      _ ≤ _ := by linarith only [hb₈]
  have hTail : 2*Real.exp (-l^2/(8*B)) ≤ ε/4 := by
    have hZ : 0 < l^2/(8*B) := by positivity
    have hZExp : l^2/(8*B) ≤ Real.exp (l^2/(8*B)) := by
      linarith only [Real.add_one_le_exp (l^2/(8*B))]
    have hInv := one_div_le_one_div_of_le hZ hZExp
    rw [one_div,one_div,← Real.exp_neg, inv_div] at hInv
    have hBpay : B ≤ ε*l^2/64 := by
      have h := (le_div_iff₀ (show 0 < 64*L by positivity)).mp hbTail
      dsimp [B]
      nlinarith only [h]
    have hRatio : 8*B/l^2 ≤ ε/8 := by
      apply (div_le_iff₀ (show 0 < l^2 by positivity)).mpr
      nlinarith only [hBpay]
    rw [neg_div]
    linarith only [hInv,hRatio]
  refine hBound.trans ?_
  change |(∑ i, μ i)-1|+(∑ i, (μ i)^2)+l+2*Real.exp (-l^2/(8*B)) ≤ ε
  change |(∑ i, μ i)-1| ≤ δ at hMass
  have hl₄ : l ≤ ε/4 := hδ₄
  linarith only [hMass,hδ₄,hμSquares,hl₄,hTail]

end HardCore

end OverfullWork.Kahn
