module

public import OverfullWork.KahnIteration

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

private theorem product_mass_of_avoiding
    {C : Type*} [Fintype C] [DecidableEq C] {Ω : C → Type*} [∀ c, Fintype (Ω c)]
    (p : ∀ c, Ω c → ℝ) (hNorm : ∀ c, ∑ m, p c m = 1) (A : ∀ c, Ω c → Prop) [∀ c m, Decidable (A c m)] :
    (∑ x : ∀ c, Ω c, if ∀ c, ¬ A c (x c) then ∏ c, p c (x c) else 0) =
      ∏ c, (1 - ∑ m, if A c m then p c m else 0) := by
  have hFactor (c : C) : (∑ m, if A c m then 0 else p c m) =
      1 - ∑ m, if A c m then p c m else 0 := by
    rw [← hNorm c,← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    by_cases h : A c m <;> simp [h]
  simp_rw [← hFactor]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ c, ¬ A c (x c)
  · simp [hx]
  · push Not at hx
    obtain ⟨c,hc⟩ := hx
    rw [ite_eq_right (fun h => h c hc)]
    symm
    exact prod_eq_zero (mem_univ c) (by simp [hc])

private theorem product_survival_le_exp {C : Type*} [Fintype C] (p : C → ℝ)
    (hLe : ∀ c, p c ≤ 1) : (∏ c, (1-p c)) ≤ Real.exp (-∑ c, p c) := by
  calc
    (∏ c, (1-p c)) ≤ ∏ c, Real.exp (-p c) :=
      prod_le_prod₀ (fun c _ => sub_nonneg.mpr (hLe c)) (fun c _ => Real.one_sub_le_exp_neg _)
    _ = _ := by rw [← Real.exp_sum, sum_neg_distrib]

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The outcomes are one matching per list color, chosen independently
with that color's hard-core distribution on the current palette. -/
abbrev RoundOutcome (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    :=
  ∀ c : C, ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e))

/-- The normalized hard-core weight of one matching for one color. -/
noncomputable def colorMatchingMass (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C) (activity : C → G.edgeSet → ℝ)
    (c : C) (M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e))) : ℝ :=
  weight (activity c) M.val / partition (edgeConflict G) (activity c) (U.filter fun e => c ∈ L e)

/-- Product probability of a specified tuple of matchings in Kahn's round. -/
noncomputable def roundOutcomeMass (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C) (activity : C → G.edgeSet → ℝ)
    (x : RoundOutcome G U L) : ℝ :=
  ∏ c, colorMatchingMass G U L activity c (x c)

omit [Fintype C] [DecidableEq V] in
private theorem sum_colorMatchingMass (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C) (activity : C → G.edgeSet → ℝ)
    (hActivity : ∀ c e, 0 ≤ activity c e) (c : C) :
    ∑ M, colorMatchingMass G U L activity c M = 1 := by
  let S := matchings (edgeConflict G) (U.filter fun e => c ∈ L e)
  let Z := partition (edgeConflict G) (activity c) (U.filter fun e => c ∈ L e)
  change (∑ M ∈ S.attach, weight (activity c) M.val / Z) = 1
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_attach]
  exact div_self (partition_pos _ _ _ (hActivity c)).ne'

omit [Fintype C] in
private theorem sum_colorMatchingMass_of_mem (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (c : C) (e : G.edgeSet) :
    (∑ M, if e ∈ M.val then colorMatchingMass G U L activity c M else 0) =
      marginal (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f) e := by
  let S := matchings (edgeConflict G) (U.filter fun f => c ∈ L f)
  let Z := partition (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f)
  change (∑ M ∈ S.attach, if e ∈ M.val then weight (activity c) M.val / Z else 0) =
    (∑ M ∈ S.filter (fun M => e ∈ M), weight (activity c) M) / Z
  rw [sum_filter]
  simp only [div_eq_mul_inv, sum_mul]
  rw [← sum_attach S (fun M => (if e ∈ M then weight (activity c) M else 0) * Z⁻¹)]
  congr 1
  ext M
  by_cases he : e ∈ M.val <;> simp [he]

omit [DecidableEq V] in
/-- The independent product of the normalized hard-core laws is a
probability distribution on the tuples of matchings. -/
theorem roundOutcomeMass_sum (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e) :
    ∑ x : RoundOutcome G U L, roundOutcomeMass G U L activity x = 1 := by
  unfold roundOutcomeMass
  rw [← Fintype.prod_sum]
  simp only [sum_colorMatchingMass G U L activity hActivity,prod_const_one]

/-- The product identity used after (45) in Kahn. An edge survives precisely
when it is absent from every sampled matching. Tie-breaking between
colors changes the chosen color and leaves this event unchanged. -/
theorem round_survival_probability (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e) (e : G.edgeSet) :
    (∑ x : RoundOutcome G U L, if ∀ c, e ∉ (x c).val then
      roundOutcomeMass G U L activity x else 0) =
    ∏ c, (1 - marginal (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f) e) := by
  simpa only [roundOutcomeMass,sum_colorMatchingMass_of_mem] using
    product_mass_of_avoiding (colorMatchingMass G U L activity)
      (sum_colorMatchingMass G U L activity hActivity) (fun c M => e ∈ M.val)

/-- Kahn's residual-degree expectation bound. The total marginal mass
controls the probability of retaining an edge, so summing over incident
edges controls the expected residual degree. -/
theorem expected_residualDegree_le (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e)
    (μ : ℝ) (hMass : ∀ e ∈ U, μ ≤ marginalMass G U L activity e) (v : V) :
    (∑ x : RoundOutcome G U L, roundOutcomeMass G U L activity x *
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v) ≤
      Real.exp (-μ) * residualDegree G U v := by
  let I := U.filter fun e => v ∈ e.val
  have hCount (x : RoundOutcome G U L) :
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v =
        ∑ e ∈ I, if ∀ c, e ∉ (x c).val then (1:ℝ) else 0 := by
    have hEq : (edgesAfterRound U (fun c => (x c).val)).filter (fun e => v ∈ e.val) =
        I.filter (fun e => ∀ c, e ∉ (x c).val) := by
      ext e
      simp only [edgesAfterRound,I,mem_filter,mem_sdiff,mem_biUnion,mem_univ,true_and,not_exists]
      tauto
    simp [residualDegree,hEq]
  have hFactor (x : RoundOutcome G U L) :
      roundOutcomeMass G U L activity x *
        residualDegree G (edgesAfterRound U (fun c => (x c).val)) v =
      ∑ e ∈ I, if ∀ c, e ∉ (x c).val then roundOutcomeMass G U L activity x else 0 := by
    rw [hCount,mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases he : ∀ c, e ∉ (x c).val <;> simp [he]
  simp_rw [hFactor]
  rw [sum_comm]
  simp_rw [round_survival_probability G U L activity hActivity]
  have hOne (e : G.edgeSet) (c : C) :
      marginal (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f) e ≤ 1 := by
    unfold marginal
    apply (div_le_one (partition_pos _ _ _ (hActivity c))).mpr
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun M _ _ =>
      prod_nonneg fun f _ => hActivity c f)
  have hSum (e : G.edgeSet) :
      ∑ c, marginal (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f) e =
        marginalMass G U L activity e := by
    unfold marginalMass
    symm
    refine sum_subset (f := fun c : C =>
      marginal (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f) e)
      (subset_univ (L e)) ?_
    intro c _ hc
    unfold marginal
    have hEmpty : (matchings (edgeConflict G) (U.filter fun f => c ∈ L f)).filter
        (fun M => e ∈ M) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro M hM
      obtain ⟨hMatch,hMem⟩ := mem_filter.mp hM
      exact hc (mem_filter.mp ((mem_matchings.mp hMatch).1 hMem)).2
    simp [hEmpty]
  calc
    _ ≤ ∑ _e ∈ I, Real.exp (-μ) := sum_le_sum fun e he => by
      refine (product_survival_le_exp _ (hOne e)).trans ?_
      rw [hSum]
      exact Real.exp_le_exp.mpr (neg_le_neg (hMass e (mem_filter.mp he).1))
    _ = _ := by simp [residualDegree,I,mul_comm]

private theorem residual_degree_le_add_one
    (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (x y : RoundOutcome G U L) (j : C)
    (hSame : ∀ c, c ≠ j → x c = y c) (v : V) :
    residualDegree G (edgesAfterRound U (fun c => (x c).val)) v ≤
      residualDegree G (edgesAfterRound U (fun c => (y c).val)) v + 1 := by
  let X := (edgesAfterRound U (fun c => (x c).val)).filter fun e => v ∈ e.val
  let Y := (edgesAfterRound U (fun c => (y c).val)).filter fun e => v ∈ e.val
  let M := (y j).val.filter fun e => v ∈ e.val
  have hM : M.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    by_contra hne
    obtain ⟨heM,hev⟩ := mem_filter.mp he
    obtain ⟨hfM,hfv⟩ := mem_filter.mp hf
    exact (mem_matchings.mp (y j).property).2 heM hfM hne ⟨v,hev,hfv⟩
  have hSub : X \ Y ⊆ M := by
    intro e he
    obtain ⟨heX,heY⟩ := mem_sdiff.mp he
    obtain ⟨heAfter,hev⟩ := mem_filter.mp heX
    obtain ⟨heU,heGone⟩ := mem_sdiff.mp heAfter
    have heHit : e ∈ univ.biUnion (fun c => (y c).val) := by
      by_contra hn
      exact heY (mem_filter.mpr ⟨mem_sdiff.mpr ⟨heU,hn⟩,hev⟩)
    obtain ⟨c,hc,hec⟩ := mem_biUnion.mp heHit
    have hcj : c = j := by
      by_contra hne
      rw [← hSame c hne] at hec
      exact heGone (mem_biUnion.mpr ⟨c,hc,hec⟩)
    exact mem_filter.mpr ⟨hcj ▸ hec,hev⟩
  have hLost : (X \ Y).card ≤ 1 := (card_le_card hSub).trans hM
  change (X.card:ℝ) ≤ (Y.card:ℝ)+1
  exact_mod_cast (show X.card ≤ Y.card+1 by
    have hCount : X.card ≤ (X \ Y).card+Y.card := card_le_card_sdiff_add_card
    omega)

/-- Kahn's bounded-difference estimate (47). Replacing a single
color's sampled matching changes the residual degree by at most one. -/
theorem residual_degree_bounded_difference
    (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (x y : RoundOutcome G U L) (j : C)
    (hSame : ∀ c, c ≠ j → x c = y c) (v : V) :
    |residualDegree G (edgesAfterRound U (fun c => (x c).val)) v -
      residualDegree G (edgesAfterRound U (fun c => (y c).val)) v| ≤ 1 := by
  rw [abs_le]
  constructor
  · have h := residual_degree_le_add_one G U L y x j (fun c hc => (hSame c hc).symm) v
    linarith only [h]
  · have h := residual_degree_le_add_one G U L x y j hSame v
    linarith only [h]

end OverfullWork.Kahn
