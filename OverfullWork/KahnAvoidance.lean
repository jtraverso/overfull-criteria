module

public import OverfullWork.KahnHardCore
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {E : Type*} [DecidableEq E]

/-- A matching selects at most one edge from a pairwise-conflicting
set. Its avoidance probability and the individual inclusion
probabilities therefore sum to one. -/
theorem avoidance_add_marginal_mass (conflict : E → E → Prop)
    (activity : E → ℝ) (hActivity : ∀ e, 0 ≤ activity e) (U B : Finset E)
    (hB : (B : Set E).Pairwise conflict) :
    partition conflict activity (U \ B) / partition conflict activity U +
      ∑ e ∈ B, marginal conflict activity U e = 1 := by
  let S := (matchings conflict U).filter fun M => Disjoint B M
  have hS : S = matchings conflict (U \ B) := by
    ext M
    simp only [S,mem_filter,mem_matchings]
    constructor
    · rintro ⟨⟨hMU,hMatch⟩,hBM⟩
      exact ⟨fun _ he => mem_sdiff.mpr ⟨hMU he,fun h => Finset.disjoint_left.mp hBM h he⟩,hMatch⟩
    · rintro ⟨hMU,hMatch⟩
      exact ⟨⟨hMU.trans sdiff_subset,hMatch⟩,
        Finset.disjoint_left.mpr (fun _ hb hm => (mem_sdiff.mp (hMU hm)).2 hb)⟩
  have hCount (M : Finset E) (hM : M ∈ matchings conflict U) :
      (B.filter fun e => e ∈ M).card = if Disjoint B M then 0 else 1 := by
    have hLe : (B.filter fun e => e ∈ M).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxB,hxM⟩ := mem_filter.mp hx
      obtain ⟨hyB,hyM⟩ := mem_filter.mp hy
      by_contra hne
      exact (mem_matchings.mp hM).2 hxM hyM hne (hB hxB hyB hne)
    by_cases h : Disjoint B M
    · have hEmpty : (B.filter fun e => e ∈ M) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact Finset.disjoint_left.mp h (mem_filter.mp he).1 (mem_filter.mp he).2
      simp [h,hEmpty]
    · obtain ⟨e,heB,heM⟩ := Finset.not_disjoint_iff.mp h
      have hPos := card_pos.mpr (show (B.filter fun e => e ∈ M).Nonempty from
        ⟨e,mem_filter.mpr ⟨heB,heM⟩⟩)
      rw [ite_eq_right h]
      omega
  have hNumerator :
      (∑ e ∈ B, ∑ M ∈ (matchings conflict U).filter (fun M => e ∈ M), weight activity M) =
        ∑ M ∈ (matchings conflict U).filter (fun M => ¬Disjoint B M), weight activity M := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro M hM
    rw [← sum_filter,sum_const,nsmul_eq_mul,hCount M hM]
    by_cases h : Disjoint B M <;> simp [h]
  have hDecomp : partition conflict activity (U \ B) +
      (∑ M ∈ (matchings conflict U).filter (fun M => ¬Disjoint B M), weight activity M) =
      partition conflict activity U := by
    unfold partition
    rw [← hS]
    exact sum_filter_add_sum_filter_not _ _ _
  simp only [marginal,← sum_div,← add_div,hNumerator,hDecomp]
  exact div_self (partition_pos conflict activity U hActivity).ne'

/-- The one-vertex avoidance estimate in Kahn §4, written for any
pairwise-conflicting set of edge copies. -/
theorem avoidance_ge_inv_one_add_activity
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hActivity : ∀ e, 0 ≤ activity e)
    (U B : Finset E) (hBU : B ⊆ U) (hB : (B : Set E).Pairwise conflict) :
    1/(1+∑ e ∈ B, activity e) ≤
      partition conflict activity (U \ B) / partition conflict activity U := by
  let p := partition conflict activity (U \ B) / partition conflict activity U
  have hZ := partition_pos conflict activity U hActivity
  have hPer (e : E) (he : e ∈ B) : marginal conflict activity U e ≤ activity e*p := by
    rw [marginal_eq_activity_mul_partition_ratio hSymm activity (hBU he)]
    apply mul_le_mul_of_nonneg_left _ (hActivity e)
    apply div_le_div_of_nonneg_right _ hZ.le
    apply partition_mono conflict activity hActivity
    intro f hf
    obtain ⟨hfU,hn,hNo⟩ := (show f ∈ U ∧ f ∉ ({e} : Finset E) ∧ ∀ g ∈ ({e} : Finset E), ¬conflict g f by
      simpa only [residual,mem_filter,mem_sdiff,and_assoc] using hf)
    exact mem_sdiff.mpr ⟨hfU,fun hfB => hNo e (mem_singleton_self _) (hB he hfB
      (fun h => hn (mem_singleton.mpr h.symm)))⟩
  have hSum := sum_le_sum hPer
  rw [← sum_mul] at hSum
  have hEq := avoidance_add_marginal_mass conflict activity hActivity U B hB
  have hPos : 0 < 1+∑ e ∈ B, activity e :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun e _ => hActivity e)
  apply (div_le_iff₀ hPos).mpr
  change 1 ≤ p*(1+∑ e ∈ B, activity e)
  change p+_ = 1 at hEq
  nlinarith only [hEq,hSum]

/-- A cap on the total activity incident to each of two vertices
gives a joint avoidance bound, by conditioning on avoiding the
first vertex. -/
theorem avoidance_two_conflict_sets_ge
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (activity : E → ℝ) (hActivity : ∀ e, 0 ≤ activity e)
    (U B C : Finset E) (hBU : B ⊆ U)
    (hB : (B : Set E).Pairwise conflict) (hC : (C : Set E).Pairwise conflict)
    (a : ℝ) (ha : 0 ≤ a) (hBA : (∑ e ∈ B, activity e) ≤ a)
    (hCA : (∑ e ∈ C, activity e) ≤ a) :
    (1/(1+a))^2 ≤ partition conflict activity (U \ (B ∪ C)) / partition conflict activity U := by
  let V := U \ B
  let D := C ∩ V
  have hBD := avoidance_ge_inv_one_add_activity conflict hSymm activity hActivity U B hBU hB
  have hCD := avoidance_ge_inv_one_add_activity conflict hSymm activity hActivity V D
    inter_subset_right (hC.mono (fun _ h => (mem_inter.mp h).1))
  have hD : (∑ e ∈ D, activity e) ≤ a :=
    (sum_le_sum_of_subset_of_nonneg (inter_subset_left : D ⊆ C) (fun e _ _ => hActivity e)).trans hCA
  have hRecip (W : Finset E) (hW : (∑ e ∈ W, activity e) ≤ a) :
      1/(1+a) ≤ 1/(1+∑ e ∈ W, activity e) := by
    apply one_div_le_one_div_of_le
    · exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun e _ => hActivity e)
    · linarith only [hW]
  have h₁ := (hRecip B hBA).trans hBD
  have h₂ := (hRecip D hD).trans hCD
  have hV := partition_pos conflict activity V hActivity
  have hU := partition_pos conflict activity U hActivity
  have hCut : V \ D = U \ (B ∪ C) := by
    ext e
    simp only [V,D,mem_sdiff,mem_inter,mem_union]
    tauto
  have hProd := mul_le_mul h₂ h₁ (by positivity : 0 ≤ 1/(1+a))
    (div_nonneg (partition_pos conflict activity (V \ D) hActivity).le hV.le)
  rw [← pow_two] at hProd
  have he :
      (partition conflict activity (V \ D) / partition conflict activity V) *
        (partition conflict activity V / partition conflict activity U) =
        partition conflict activity (U \ (B ∪ C)) / partition conflict activity U := by
    rw [hCut]
    field_simp [hV.ne',hU.ne']
  exact hProd.trans_eq he

end OverfullWork.Kahn
