module

public import Mathlib.Data.Finset.Powerset
public import OverfullWork.KahnHardCore
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- The conditional resampling kernel on a fiber of an observation.
The value on a fiber of zero mass is zero. -/
noncomputable def resampleKernel {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (observe : Ω → S) (x y : Ω) : ℝ :=
  if observe y = observe x then p y / (∑ z, if observe z = observe x then p z else 0) else 0

/-- Resampling from the law conditioned on the observed fiber preserves
the original law. This is the finite identity behind Kahn's Lemma 4.8. -/
theorem resampleKernel_stationary {S : Type*} [DecidableEq S] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (observe : Ω → S) (y : Ω) :
    (∑ x, p x*resampleKernel p observe x y) = p y := by
  by_cases hZero : p y = 0
  · simp [resampleKernel,hZero]
  let Z := ∑ z, if observe z = observe y then p z else 0
  have hPositive : 0 < Z := by
    have hy : 0 < p y := lt_of_le_of_ne (hp y) (Ne.symm hZero)
    have hSingle := single_le_sum (s := (univ : Finset Ω))
      (f := fun z => if observe z = observe y then p z else 0)
      (fun x _ => by split <;> simp only [hp,le_refl]) (mem_univ y)
    exact hy.trans_le (by simpa using hSingle)
  have hTerm (x : Ω) : p x*resampleKernel p observe x y =
      (if observe x = observe y then p x else 0)*(p y/Z) := by
    by_cases hx : observe x = observe y
    · simp [resampleKernel,hx,Z]
    · simp [resampleKernel,hx,Ne.symm hx]
  simp_rw [hTerm]
  rw [← sum_mul]
  change Z*(p y/Z) = p y
  field_simp

variable {E : Type*} [DecidableEq E]

/-- The weight of a specified set of independently marked edges. -/
noncomputable def maskMass (U : Finset E) (q : E → ℝ) (mask : Finset E) : ℝ :=
  (∏ e ∈ mask, q e)*(∏ e ∈ U \ mask, (1-q e))

/-- The independently marked subsets of the support have total mass one. -/
theorem maskMass_sum (U : Finset E) (q : E → ℝ) :
    ∑ mask ∈ U.powerset, maskMass U q mask = 1 := by
  rw [show (1:ℝ) = ∏ e ∈ U, (q e + (1-q e)) by simp]
  exact (prod_add q (fun e => 1-q e) U).symm

/-- Sample a matching with law `p`, mark edges independently, reveal
which marked edges occur in the matching, and resample conditionally
on that information. The final matching has the original law.
The observation is its intersection with the marked set. -/
theorem marking_resample_stationary (U : Finset E) (q : E → ℝ)
    (M : Ω → Finset E) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (y : Ω) :
    (∑ mask ∈ U.powerset, maskMass U q mask *
      ∑ x, p x*resampleKernel p (fun z => M z ∩ mask) x y) = p y := by
  simp_rw [resampleKernel_stationary p hp]
  rw [← sum_mul,maskMass_sum,one_mul]

/-- The weighted marginal after conditional resampling. It is
unchanged even when the independently drawn mask is conditioned
to avoid a specified set, as in Kahn's Corollary 4.9. -/
theorem marginal_of_resampling_given_mask_event (U : Finset E) (q : E → ℝ)
    (M : Ω → Finset E) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (P : Finset E → Prop) [DecidablePred P] (e : E)
    (hMass : 0 < ∑ mask ∈ U.powerset.filter P, maskMass U q mask) :
    (∑ mask ∈ U.powerset.filter P, maskMass U q mask *
      ∑ y ∈ univ.filter (fun y => e ∈ M y),
        ∑ x, p x*resampleKernel p (fun z => M z ∩ mask) x y) /
      (∑ mask ∈ U.powerset.filter P, maskMass U q mask) =
      ∑ y ∈ univ.filter (fun y => e ∈ M y), p y := by
  simp_rw [resampleKernel_stationary p hp]
  rw [← sum_mul]
  field_simp


/-- A fixed edge remains unmarked with its original Bernoulli
probability, independently of the other mask coordinates. -/
theorem maskMass_unmarked (U : Finset E) (q : E → ℝ) (e : E) (he : e ∈ U) :
    ∑ mask ∈ U.powerset.filter (fun mask => e ∉ mask), maskMass U q mask = 1-q e := by
  have hFilter : U.powerset.filter (fun mask => e ∉ mask) = (U.erase e).powerset := by
    ext mask
    simp only [mem_filter,mem_powerset,subset_iff,mem_erase]
    constructor
    · rintro ⟨hU,hne⟩ f hf
      exact ⟨fun h => hne (h ▸ hf),hU hf⟩
    · intro h
      exact ⟨fun f hf => (h hf).2,fun hf => (h hf).1 rfl⟩
  rw [hFilter]
  have hTerm (mask : Finset E) (hm : mask ∈ (U.erase e).powerset) :
      maskMass U q mask = (1-q e)*maskMass (U.erase e) q mask := by
    have hm' := mem_powerset.mp hm
    have hNo : e ∉ mask := fun h => (mem_erase.mp (hm' h)).1 rfl
    have hCut : U \ mask = insert e (U.erase e \ mask) := by
      ext f
      by_cases hf : f = e
      · subst f
        simp [he,hNo]
      · simp [hf]
    rw [maskMass,maskMass,hCut,prod_insert (by simp)]
    ring
  rw [sum_congr rfl hTerm,← mul_sum,maskMass_sum,mul_one]

/-- Corollary 4.9. Given that an edge was not marked, its inclusion
probability in the resampled matching equals its original marginal. -/
theorem marginal_of_resampling_given_unmarked (U : Finset E) (q : E → ℝ)
    (M : Ω → Finset E) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (e : E)
    (he : e ∈ U) (hq : q e < 1) :
    (∑ mask ∈ U.powerset.filter (fun mask => e ∉ mask), maskMass U q mask *
      ∑ y ∈ univ.filter (fun y => e ∈ M y),
        ∑ x, p x*resampleKernel p (fun z => M z ∩ mask) x y) / (1-q e) =
      ∑ y ∈ univ.filter (fun y => e ∈ M y), p y := by
  have hZ := maskMass_unmarked U q e he
  have h := marginal_of_resampling_given_mask_event U q M p hp (fun mask => e ∉ mask) e
    (hZ.symm ▸ sub_pos.mpr hq)
  rwa [hZ] at h


omit [DecidableEq E] in
theorem sum_normalized_weight_filter
    (S : Finset (Finset E)) (activity : E → ℝ) (P : Finset E → Prop) [DecidablePred P] (Z : ℝ) :
    (∑ M ∈ S.attach, if P M.val then weight activity M.val / Z else 0) =
      (∑ M ∈ S.filter P, weight activity M) / Z := by
  rw [sum_filter]
  simp only [div_eq_mul_inv,sum_mul]
  rw [← sum_attach S (fun M => (if P M then weight activity M else 0)*Z⁻¹)]
  apply sum_congr rfl
  intro M _
  by_cases h : P M.val <;> simp [h]

/-- After the membership of the marked copies is observed, the
probability of an unmarked copy in the resampled hard-core matching
is the marginal on precisely the residual support from §4.2. -/
theorem resampleKernel_hard_core_marginal
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hAct : ∀ e, 0 < activity e)
    (U mask N : Finset E) (hN : N ∈ matchings conflict U)
    (e : E) (he : e ∉ mask) :
    let S := matchings conflict U
    let p := fun M : ↥S => weight activity M.val / partition conflict activity U
    (∑ M : ↥S, if e ∈ M.val then
      resampleKernel p (fun M : ↥S => M.val ∩ mask) ⟨N,hN⟩ M else 0) =
      marginal conflict activity (residual conflict (U \ (mask \ N)) (N ∩ mask)) e := by
  intro S p
  let F := N ∩ mask
  let H := mask \ N
  let W := U \ H
  have hObservation (M : Finset E) :
      M ∩ mask = N ∩ mask ↔ F ⊆ M ∧ Disjoint H M := by
    constructor
    · intro h
      constructor
      · intro f hf
        rw [show F = N ∩ mask by rfl,← h] at hf
        exact (mem_inter.mp hf).1
      · apply Finset.disjoint_left.mpr
        intro f hf hfM
        have hfm : f ∈ M ∩ mask := mem_inter.mpr ⟨hfM,(mem_sdiff.mp hf).1⟩
        rw [h] at hfm
        exact (mem_sdiff.mp hf).2 (mem_inter.mp hfm).1
    · rintro ⟨hF,hD⟩
      ext f
      simp only [mem_inter]
      refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨hF (mem_inter.mpr h),h.2⟩⟩
      by_contra hf
      exact Finset.disjoint_left.mp hD (mem_sdiff.mpr ⟨h.2,hf⟩) h.1
  have hSupport (M : Finset E) :
      M ∈ matchings conflict U ∧ Disjoint H M ↔ M ∈ matchings conflict W := by
    simp only [mem_matchings,Finset.disjoint_left,W,subset_iff,mem_sdiff]
    grind only
  have hFilter : S.filter (fun M => M ∩ mask = N ∩ mask) =
      (matchings conflict W).filter (fun M => F ⊆ M) := by
    ext M
    simp only [mem_filter,hObservation,S,← hSupport]
    tauto
  have hFilterE : S.filter (fun M => e ∈ M ∧ M ∩ mask = N ∩ mask) =
      (matchings conflict W).filter (fun M => F ⊆ M ∧ e ∈ M) := by
    ext M
    simp only [mem_filter,hObservation,S,← hSupport]
    tauto
  let T := partition conflict activity U
  let Z := ∑ M ∈ (matchings conflict W).filter (fun M => F ⊆ M), weight activity M
  have hT : T ≠ 0 := (partition_pos _ _ _ (fun f => (hAct f).le)).ne'
  have hDen : (∑ z : ↥S, if z.val ∩ mask = N ∩ mask then p z else 0) = Z/T := by
    change (∑ z ∈ S.attach, if z.val ∩ mask = N ∩ mask then weight activity z.val / T else 0) = _
    rw [sum_normalized_weight_filter S activity (fun M => M ∩ mask = N ∩ mask) T,hFilter]
  have hNum : (∑ z : ↥S, if e ∈ z.val ∧ z.val ∩ mask = N ∩ mask then p z else 0) =
      (∑ M ∈ (matchings conflict W).filter (fun M => F ⊆ M ∧ e ∈ M), weight activity M) / T := by
    change (∑ z ∈ S.attach, if e ∈ z.val ∧ z.val ∩ mask = N ∩ mask then weight activity z.val / T else 0) = _
    rw [sum_normalized_weight_filter S activity (fun M => e ∈ M ∧ M ∩ mask = N ∩ mask) T,hFilterE]
  have hF : F ∈ matchings conflict W := by
    refine mem_matchings.mpr ⟨?_, (mem_matchings.mp hN).2.mono inter_subset_left⟩
    intro f hf
    have hfN := (mem_inter.mp hf).1
    exact mem_sdiff.mpr ⟨(mem_matchings.mp hN).1 hfN,fun h => (mem_sdiff.mp h).2 hfN⟩
  have hWeight : 0 < weight activity F := prod_pos fun f _ => hAct f
  have heF : e ∉ F := fun h => he (mem_inter.mp h).2
  calc
    _ = (∑ z : ↥S, if e ∈ z.val ∧ z.val ∩ mask = N ∩ mask then p z else 0) / (Z/T) := by
      simp only [resampleKernel,hDen,div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro z _
      by_cases hz : e ∈ z.val <;> by_cases hObs : z.val ∩ mask = N ∩ mask <;> simp [hz,hObs]
    _ = _ := by
      rw [hNum,div_div_div_cancel_right₀ hT]
      exact conditional_marginal_eq_residual hSymm activity hF hWeight heF


/-- The exact mean of the posterior marginal on the residual support
for each fixed mask that does not expose the queried edge. -/
theorem expected_residual_marginal_of_reveal
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hAct : ∀ e, 0 < activity e)
    (U mask : Finset E) (e : E) (he : e ∉ mask) :
    let S := matchings conflict U
    let p := fun M : ↥S => weight activity M.val / partition conflict activity U
    (∑ N : ↥S, p N *
      marginal conflict activity (residual conflict (U \ (mask \ N.val)) (N.val ∩ mask)) e) =
      marginal conflict activity U e := by
  intro S p
  let observe := fun M : ↥S => M.val ∩ mask
  have hp (M : ↥S) : 0 ≤ p M := div_nonneg (prod_nonneg fun f _ => (hAct f).le)
    (partition_pos _ _ _ (fun f => (hAct f).le)).le
  have hCond (N : ↥S) :
      (∑ M : ↥S, if e ∈ M.val then resampleKernel p observe N M else 0) =
        marginal conflict activity (residual conflict (U \ (mask \ N.val)) (N.val ∩ mask)) e := by
    exact resampleKernel_hard_core_marginal conflict hSymm activity hAct U mask N.val N.property e he
  calc
    _ = ∑ N : ↥S, ∑ M : ↥S, if e ∈ M.val then p N * resampleKernel p observe N M else 0 := by
      simp_rw [← hCond,mul_sum,mul_ite,mul_zero]
    _ = ∑ M : ↥S, if e ∈ M.val then p M else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      by_cases h : e ∈ M.val
      · simp only [ite_eq_left h,resampleKernel_stationary p hp]
      · simp [h]
    _ = _ := by
      let Z := partition conflict activity U
      change (∑ M ∈ S.attach, if e ∈ M.val then weight activity M.val / Z else 0) = _
      rw [sum_normalized_weight_filter S activity (fun M => e ∈ M) Z]
      rfl


/-- The conditional resampling kernel sums to one on a positive
fiber. -/
theorem resampleKernel_sum_of_positive {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (observe : Ω → S) (x : Ω)
    (h : (∑ z, if observe z = observe x then p z else 0) ≠ 0) :
    ∑ y, resampleKernel p observe x y = 1 := by
  let Z := ∑ z, if observe z = observe x then p z else 0
  have hTerm (y : Ω) : resampleKernel p observe x y =
      (if observe y = observe x then p y else 0)/Z := by
    by_cases hy : observe y = observe x <;> simp [resampleKernel,hy,Z]
  simp_rw [hTerm,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ h

/-- The extended marginal after revealing the membership of all
marked edges. On the revealed event its value is either zero or
one, and on unmarked edges it is the residual hard-core marginal. -/
noncomputable def revealedPosterior (conflict : E → E → Prop) (activity : E → ℝ)
    (U mask N : Finset E) (e : E) : ℝ :=
  if e ∈ mask then (if e ∈ N then 1 else 0)
  else marginal conflict activity (residual conflict (U \ (mask \ N)) (N ∩ mask)) e

private theorem revealedPosterior_eq_resample
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hAct : ∀ f, 0 < activity f)
    (U mask : Finset E) (e : E) (N : ↥(matchings conflict U)) :
    let S := matchings conflict U
    let p := fun M : ↥S => weight activity M.val / partition conflict activity U
    revealedPosterior conflict activity U mask N.val e =
      ∑ M : ↥S, if e ∈ M.val then resampleKernel p (fun M : ↥S => M.val ∩ mask) N M else 0 := by
  intro S p
  by_cases he : e ∈ mask
  · have hAgree (M : ↥S) (h : M.val ∩ mask = N.val ∩ mask) : e ∈ M.val ↔ e ∈ N.val := by
      have h' := congrArg (fun T : Finset E => e ∈ T) h
      simpa only [mem_inter,he,and_true] using Iff.of_eq h'
    have hp (M : ↥S) : 0 < p M :=
      div_pos (prod_pos fun f _ => hAct f) (partition_pos _ _ _ (fun f => (hAct f).le))
    have hz : 0 < ∑ M : ↥S, if M.val ∩ mask = N.val ∩ mask then p M else 0 := by
      have h := single_le_sum (s := (univ : Finset ↥S))
        (f := fun M => if M.val ∩ mask = N.val ∩ mask then p M else 0)
        (fun M _ => by split <;> simp only [(hp M).le,le_refl]) (mem_univ N)
      exact (hp N).trans_le (by simpa only [ite_true] using h)
    let observe (M : ↥S) := M.val ∩ mask
    have hTotal := resampleKernel_sum_of_positive p observe N hz.ne'
    have hTerm (M : ↥S) :
        (if e ∈ M.val then resampleKernel p observe N M else 0) =
          if e ∈ N.val then resampleKernel p observe N M else 0 := by
      by_cases h : observe M = observe N
      · simp only [hAgree M h]
      · simp only [resampleKernel,ite_eq_right h,ite_self]
    simp only [revealedPosterior,ite_eq_left he]
    change (if e ∈ N.val then (1:ℝ) else 0) = ∑ M : ↥S,
      if e ∈ M.val then resampleKernel p observe N M else 0
    simp_rw [hTerm]
    by_cases hN : e ∈ N.val
    · rw [ite_eq_left hN]
      simp only [ite_eq_left hN]
      exact hTotal.symm
    · simp [hN]
  · rw [revealedPosterior,ite_eq_right he]
    exact (resampleKernel_hard_core_marginal conflict hSymm activity hAct U mask N.val N.property e he).symm

/-- Equation (77). With a fixed reveal mask, the extended posterior
has expectation equal to the original marginal. -/
theorem expected_revealedPosterior
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hAct : ∀ f, 0 < activity f)
    (U mask : Finset E) (e : E) :
    let S := matchings conflict U
    let p := fun M : ↥S => weight activity M.val / partition conflict activity U
    (∑ N : ↥S, p N*revealedPosterior conflict activity U mask N.val e) =
      marginal conflict activity U e := by
  intro S p
  let observe (M : ↥S) := M.val ∩ mask
  have hP (M : ↥S) : 0 ≤ p M :=
    div_nonneg (prod_nonneg fun f _ => (hAct f).le) (partition_pos _ _ _ (fun f => (hAct f).le)).le
  have hPost (N : ↥S) :
      revealedPosterior conflict activity U mask N.val e =
        ∑ M : ↥S, if e ∈ M.val then resampleKernel p observe N M else 0 :=
    revealedPosterior_eq_resample conflict hSymm activity hAct U mask e N
  simp_rw [hPost,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  trans ∑ M : ↥S, if e ∈ M.val then p M else 0
  · apply sum_congr rfl
    intro M _
    by_cases h : e ∈ M.val
    · simp only [ite_eq_left h,resampleKernel_stationary p hP]
    · simp [h]
  · let Z := partition conflict activity U
    change (∑ M ∈ S.attach, if e ∈ M.val then weight activity M.val / Z else 0) = _
    rw [sum_normalized_weight_filter S activity (fun M => e ∈ M) Z]
    rfl

end OverfullWork.Kahn
