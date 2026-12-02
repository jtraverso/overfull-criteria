module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {E : Type*} [DecidableEq E]

/-- Matchings on the available labelled edges. The conflict relation
can represent a common endpoint, including for parallel edge copies. -/
noncomputable def matchings (conflict : E → E → Prop) (U : Finset E) : Finset (Finset E) :=
  U.powerset.filter fun M => (M : Set E).Pairwise fun e f => ¬ conflict e f

omit [DecidableEq E] in
theorem mem_matchings {conflict : E → E → Prop} {U M : Finset E} :
    M ∈ matchings conflict U ↔ M ⊆ U ∧ (M : Set E).Pairwise (fun e f => ¬ conflict e f) := by
  rw [matchings,mem_filter,mem_powerset]

/-- Available edges after requiring a matching, excluding its incident
edges and the copies removed from the current palette. -/
noncomputable def residual (conflict : E → E → Prop) (U F : Finset E) : Finset E :=
  (U \ F).filter fun e => ∀ f ∈ F, ¬ conflict f e

private theorem mem_residual {conflict : E → E → Prop} {U F : Finset E} {e : E} :
    e ∈ residual conflict U F ↔ e ∈ U ∧ e ∉ F ∧ ∀ f ∈ F, ¬ conflict f e := by
  rw [residual,mem_filter,mem_sdiff,and_assoc]

private theorem union_mem_matchings {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) {U F R : Finset E} (hF : F ∈ matchings conflict U)
    (hR : R ∈ matchings conflict (residual conflict U F)) : F ∪ R ∈ matchings conflict U := by
  obtain ⟨hFU,hFM⟩ := mem_matchings.mp hF
  obtain ⟨hRU,hRM⟩ := mem_matchings.mp hR
  refine mem_matchings.mpr ⟨union_subset hFU (fun _ h => (mem_residual.mp (hRU h)).1),?_⟩
  intro e he f hf hne
  rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
  · exact hFM he hf hne
  · exact (mem_residual.mp (hRU hf)).2.2 e he
  · exact fun h => (mem_residual.mp (hRU he)).2.2 f hf (hSymm.symm _ _ h)
  · exact hRM he hf hne

private theorem sdiff_mem_residual_matchings {conflict : E → E → Prop} {U F M : Finset E}
    (hM : M ∈ matchings conflict U) (hFM : F ⊆ M) :
    M \ F ∈ matchings conflict (residual conflict U F) := by
  obtain ⟨hMU,hMM⟩ := mem_matchings.mp hM
  refine mem_matchings.mpr ⟨?_,hMM.mono (fun _ he => (mem_sdiff.mp he).1)⟩
  intro e he
  obtain ⟨heM,heF⟩ := mem_sdiff.mp he
  exact mem_residual.mpr ⟨hMU heM,heF,fun f hf => hMM (hFM hf) heM (fun h => heF (h ▸ hf))⟩

/-- The weight of a labelled matching in the hard-core model. -/
noncomputable def weight (activity : E → ℝ) (M : Finset E) : ℝ := ∏ e ∈ M, activity e

/-- The partition function on the available edges. -/
noncomputable def partition (conflict : E → E → Prop)
    (activity : E → ℝ) (U : Finset E) : ℝ :=
  ∑ M ∈ matchings conflict U, weight activity M

omit [DecidableEq E] in
theorem partition_pos (conflict : E → E → Prop) (activity : E → ℝ) (U : Finset E)
    (hAct : ∀ e, 0 ≤ activity e) : 0 < partition conflict activity U := by
  have hEmpty : (∅ : Finset E) ∈ matchings conflict U := by simp [matchings]
  have h := single_le_sum (s := matchings conflict U) (f := weight activity)
    (fun M _ => prod_nonneg (fun e _ => hAct e)) hEmpty
  exact (by norm_num [weight] : 0 < weight activity ∅).trans_le h

/-- The unnormalized expectation on matchings containing a fixed
matching. The equality also holds when the fixed matching has weight zero. -/
theorem matching_observable_requiring_matching {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (activity : E → ℝ) {U F : Finset E}
    (hF : F ∈ matchings conflict U) (X : Finset E → ℝ) :
    (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M), weight activity M * X M) =
      weight activity F *
        (∑ R ∈ matchings conflict (residual conflict U F), weight activity R * X (F ∪ R)) := by
  have hDel (R : Finset E) (hR : R ∈ matchings conflict (residual conflict U F)) :
      (F ∪ R) \ F = R := by
    ext e
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,(mem_residual.mp ((mem_matchings.mp hR).1 h)).2.1⟩⟩
  rw [mul_sum]
  refine (sum_bij (fun R _ => F ∪ R) ?_ ?_ ?_ ?_).symm
  · intro R hR
    exact mem_filter.mpr ⟨union_mem_matchings hSymm hF hR,subset_union_left⟩
  · intro R hR S hS hEq
    simpa only [hDel R hR,hDel S hS] using congrArg (fun M : Finset E => M \ F) hEq
  · intro M hM
    obtain ⟨hMU,hFM⟩ := mem_filter.mp hM
    exact ⟨M \ F,sdiff_mem_residual_matchings hMU hFM,union_sdiff_of_subset hFM⟩
  · intro R hR
    have hDis : Disjoint F R := Finset.disjoint_left.mpr fun _ hf hr =>
      (mem_residual.mp ((mem_matchings.mp hR).1 hr)).2.1 hf
    unfold weight
    rw [prod_union hDis,mul_assoc]

/-- Requiring the matching `F` factors its weight out of the
partition function. This is the conditioning identity in Kahn §2. -/
private theorem partition_requiring_matching_filter {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (activity : E → ℝ) {U F : Finset E} (hF : F ∈ matchings conflict U)
    (P : Finset E → Prop) [DecidablePred P] :
    (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M ∧ P (M \ F)), weight activity M) =
      weight activity F * ∑ R ∈ (matchings conflict (residual conflict U F)).filter P, weight activity R := by
  have hDel (T : Finset E) (hT : T ∈ matchings conflict (residual conflict U F)) :
        (F ∪ T) \ F = T := by
      ext e
      have hNo (he : e ∈ T) : e ∉ F := (mem_residual.mp (mem_matchings.mp hT |>.1 he)).2.1
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,hNo h⟩⟩
  rw [mul_sum]
  refine (sum_bij (fun R _ => F ∪ R) ?_ ?_ ?_ ?_).symm
  · intro R hR
    obtain ⟨hR,hP⟩ := mem_filter.mp hR
    exact mem_filter.mpr ⟨union_mem_matchings hSymm hF hR,subset_union_left,(hDel R hR).symm ▸ hP⟩
  · intro R hR S hS hEq
    simpa only [hDel R (mem_filter.mp hR).1,hDel S (mem_filter.mp hS).1] using
      congrArg (fun M : Finset E => M \ F) hEq
  · intro M hM
    obtain ⟨hMU,hFM,hP⟩ := mem_filter.mp hM
    exact ⟨M \ F,mem_filter.mpr ⟨sdiff_mem_residual_matchings hMU hFM,hP⟩,union_sdiff_of_subset hFM⟩
  · intro R hR
    have hDis : Disjoint F R := Finset.disjoint_left.mpr fun _ hF' hR' =>
      (mem_residual.mp ((mem_matchings.mp (mem_filter.mp hR).1).1 hR')).2.1 hF'
    exact (prod_union hDis).symm

/-- Requiring the matching `F` factors its weight out of the
partition function. -/
theorem partition_requiring_matching {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (activity : E → ℝ) {U F : Finset E} (hF : F ∈ matchings conflict U) :
    (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M), weight activity M) =
      weight activity F * partition conflict activity (residual conflict U F) := by
  simpa only [and_true,Finset.filter_true,partition] using
    partition_requiring_matching_filter hSymm activity hF (fun _ => True)

/-- Conditioning on an included matching preserves the hard-core
law on the remaining edges. The denominator is the total weight of
matchings in the conditioning event. -/
theorem conditional_weight_of_remaining_matching {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (activity : E → ℝ)
    {U F R : Finset E} (hF : F ∈ matchings conflict U) (hWeight : 0 < weight activity F)
    (hR : R ∈ matchings conflict (residual conflict U F)) :
    weight activity (F ∪ R) /
      (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M), weight activity M) =
      weight activity R / partition conflict activity (residual conflict U F) := by
  rw [partition_requiring_matching hSymm activity hF]
  have hDis : Disjoint F R := Finset.disjoint_left.mpr fun _ hf hr =>
    (mem_residual.mp ((mem_matchings.mp hR).1 hr)).2.1 hf
  unfold weight at ⊢ hWeight
  rw [prod_union hDis]
  exact mul_div_mul_left _ _ hWeight.ne'

omit [DecidableEq E] in
theorem partition_mono (conflict : E → E → Prop) (activity : E → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) {U V : Finset E} (hUV : U ⊆ V) :
    partition conflict activity U ≤ partition conflict activity V := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro M hM
    obtain ⟨hMU,hMatch⟩ := mem_matchings.mp hM
    exact mem_matchings.mpr ⟨hMU.trans hUV,hMatch⟩
  · intro M _ _
    exact prod_nonneg fun e _ => hAct e

/-- Fixing every sampled edge in a region leaves a hard-core law on
the residual support. This form preserves the expectation of any
statistic of the unfixed part of the matching. -/
theorem conditional_matching_observable_eq_residual {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (activity : E → ℝ)
    {U F B : Finset E} (hF : F ∈ matchings conflict (U \ B))
    (hWeight : 0 < weight activity F) (X : Finset E → ℝ) :
    (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint B M),
        weight activity M * X (M \ F)) /
      (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint B M),
        weight activity M) =
      (∑ R ∈ matchings conflict (residual conflict (U \ B) F), weight activity R * X R) /
        partition conflict activity (residual conflict (U \ B) F) := by
  have hSupport : (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint B M) =
      (matchings conflict (U \ B)).filter (fun M => F ⊆ M) := by
    ext M
    simp only [mem_filter,mem_matchings,Finset.disjoint_left,subset_iff,mem_sdiff]
    grind only
  rw [hSupport,partition_requiring_matching hSymm activity hF]
  apply Eq.trans _ (mul_div_mul_left _ _ hWeight.ne')
  congr 1
  have hDel (T : Finset E) (hT : T ∈ matchings conflict (residual conflict (U \ B) F)) :
      (F ∪ T) \ F = T := by
    ext e
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,(mem_residual.mp ((mem_matchings.mp hT).1 h)).2.1⟩⟩
  rw [mul_sum]
  refine (sum_bij (fun R _ => F ∪ R) ?_ ?_ ?_ ?_).symm
  · intro R hR
    exact mem_filter.mpr ⟨union_mem_matchings hSymm hF hR,subset_union_left⟩
  · intro R hR S hS hEq
    simpa only [hDel R hR,hDel S hS] using congrArg (fun M : Finset E => M \ F) hEq
  · intro M hM
    obtain ⟨hMU,hFM⟩ := mem_filter.mp hM
    exact ⟨M \ F,sdiff_mem_residual_matchings hMU hFM,union_sdiff_of_subset hFM⟩
  · intro R hR
    have hDis : Disjoint F R := Finset.disjoint_left.mpr fun _ hf hr =>
      (mem_residual.mp ((mem_matchings.mp hR).1 hr)).2.1 hf
    rw [hDel R hR]
    unfold weight
    rw [prod_union hDis,mul_assoc]

/-- The probability of including a given labelled edge. -/
noncomputable def marginal (conflict : E → E → Prop)
    (activity : E → ℝ) (U : Finset E) (e : E) : ℝ :=
  (∑ M ∈ (matchings conflict U).filter (fun M => e ∈ M), weight activity M) /
    partition conflict activity U

/-- Conditioning on the fixed matching changes an avoidance event
to the same event on the residual support, provided the fixed
matching itself avoids the queried set. -/
theorem conditional_avoidance_eq_residual {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (activity : E → ℝ) {U F T : Finset E} (hF : F ∈ matchings conflict U)
    (hWeight : 0 < weight activity F) (hDis : Disjoint T F) :
    (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint T M), weight activity M) /
      (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M), weight activity M) =
      partition conflict activity (residual conflict U F \ T) /
        partition conflict activity (residual conflict U F) := by
  have hFilter : (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint T M) =
      (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint T (M \ F)) := by
    ext M
    simp only [mem_filter]
    constructor
    · rintro ⟨hM,hFM,hTM⟩
      exact ⟨hM,hFM,hTM.mono_right sdiff_subset⟩
    · rintro ⟨hM,hFM,hTM⟩
      refine ⟨hM,hFM,Finset.disjoint_left.mpr ?_⟩
      intro e heT heM
      have heF : e ∉ F := fun he => Finset.disjoint_left.mp hDis heT he
      exact Finset.disjoint_left.mp hTM heT (mem_sdiff.mpr ⟨heM,heF⟩)
  have hSupport : (matchings conflict (residual conflict U F)).filter (Disjoint T) =
      matchings conflict (residual conflict U F \ T) := by
    ext M
    simp only [mem_filter,mem_matchings,Finset.disjoint_left,subset_iff,mem_sdiff]
    grind only
  rw [hFilter,partition_requiring_matching_filter hSymm activity hF (Disjoint T),
    hSupport,partition_requiring_matching hSymm activity hF,← partition]
  exact mul_div_mul_left _ _ hWeight.ne'

/-- The marginal conditioned on including `F` and excluding every
edge outside the allowed support is the marginal on the residual
support. The queried edge is assumed absent from the fixed matching. -/
theorem conditional_marginal_eq_residual {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (activity : E → ℝ) {U F : Finset E} {e : E} (hF : F ∈ matchings conflict U)
    (hWeight : 0 < weight activity F) (he : e ∉ F) :
    (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M ∧ e ∈ M), weight activity M) /
      (∑ M ∈ (matchings conflict U).filter (fun M => F ⊆ M), weight activity M) =
      marginal conflict activity (residual conflict U F) e := by
  have hFilter : (matchings conflict U).filter (fun M => F ⊆ M ∧ e ∈ M) =
      (matchings conflict U).filter (fun M => F ⊆ M ∧ e ∈ M \ F) := by
    ext M
    simp [he]
  rw [hFilter, partition_requiring_matching_filter hSymm activity hF (fun M => e ∈ M),
    partition_requiring_matching hSymm activity hF,marginal]
  exact mul_div_mul_left _ _ hWeight.ne'

theorem marginal_eq_activity_mul_partition_ratio {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (activity : E → ℝ) {U : Finset E} {e : E} (he : e ∈ U) :
    marginal conflict activity U e =
      activity e * (partition conflict activity (residual conflict U {e}) /
        partition conflict activity U) := by
  have hF : ({e} : Finset E) ∈ matchings conflict U := by
    refine mem_matchings.mpr ⟨singleton_subset_iff.mpr he,?_⟩
    intro x hx y hy hne
    have hxe : x = e := mem_singleton.mp hx
    have hye : y = e := mem_singleton.mp hy
    exact (hne (hxe.trans hye.symm)).elim
  have hFilter : (matchings conflict U).filter (fun M => e ∈ M) =
      (matchings conflict U).filter (fun M => ({e} : Finset E) ⊆ M) := by
    ext M
    simp
  rw [marginal,hFilter,partition_requiring_matching hSymm activity hF,weight,prod_singleton,mul_div_assoc]

/-- Kahn's inequality (26), used in the final greedy step. -/
theorem marginal_le_activity {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hAct : ∀ e, 0 ≤ activity e) (U : Finset E) (e : E) :
    marginal conflict activity U e ≤ activity e := by
  by_cases he : e ∈ U
  · rw [marginal_eq_activity_mul_partition_ratio hSymm activity he]
    have hSub : residual conflict U {e} ⊆ U := fun _ h => (mem_residual.mp h).1
    have hRatio : partition conflict activity (residual conflict U {e}) /
        partition conflict activity U ≤ 1 :=
      (div_le_one (partition_pos conflict activity U hAct)).mpr (partition_mono conflict activity hAct hSub)
    simpa using mul_le_mul_of_nonneg_left hRatio (hAct e)
  · have hEmpty : (matchings conflict U).filter (fun M => e ∈ M) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro M hM
      obtain ⟨hMU,heM⟩ := mem_filter.mp hM
      exact he ((mem_matchings.mp hMU).1 heM)
    simpa [marginal,hEmpty] using hAct e

/-- A lower bound on the joint avoidance probability converts a
uniform marginal into the activity cap used in Kahn §3. -/
theorem activity_le_of_avoidance {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (activity : E → ℝ) (hAct : ∀ e, 0 ≤ activity e)
    {U : Finset E} {e : E} (he : e ∈ U) (t q : ℝ) (hq : 0 < q)
    (hMarginal : marginal conflict activity U e = 1/t)
    (hAvoidance : q ≤ partition conflict activity (residual conflict U {e}) /
      partition conflict activity U) :
    activity e ≤ 1/(q*t) := by
  rw [marginal_eq_activity_mul_partition_ratio hSymm activity he] at hMarginal
  have h := mul_le_mul_of_nonneg_left hAvoidance (hAct e)
  rw [hMarginal] at h
  have hBound := (le_div_iff₀ hq).mpr h
  rwa [div_div,mul_comm t q] at hBound

end OverfullWork.Kahn
