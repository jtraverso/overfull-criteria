module

public import OverfullWork.KahnIteration
public import OverfullWork.KahnProductConditioning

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
  rw [product_restriction_mass p (fun c m => ¬ A c m)]
  apply prod_congr rfl
  intro c _
  apply sum_congr rfl
  intro m _
  by_cases h : A c m <;> simp [h]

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
theorem expected_residualDegree_le_of_incident (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e)
    (μ : ℝ) (v : V) (hMass : ∀ e ∈ U, v ∈ e.val → μ ≤ marginalMass G U L activity e) :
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
      exact Real.exp_le_exp.mpr (neg_le_neg (hMass e (mem_filter.mp he).1 (mem_filter.mp he).2))
    _ = _ := by simp [residualDegree,I,mul_comm]

theorem expected_residualDegree_le (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e)
    (μ : ℝ) (hMass : ∀ e ∈ U, μ ≤ marginalMass G U L activity e) (v : V) :
    (∑ x : RoundOutcome G U L, roundOutcomeMass G U L activity x *
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v) ≤
      Real.exp (-μ) * residualDegree G U v :=
  expected_residualDegree_le_of_incident G U L activity hActivity μ v (fun e he _ => hMass e he)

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


private theorem incident_hit_indicator (G : SimpleGraph V)
    (U M : Finset G.edgeSet) (hM : M ∈ matchings (edgeConflict G) U) (v : V) :
    (if ∃ e ∈ M, v ∈ e.val then (1:ℝ) else 0) =
      ∑ e ∈ U.filter (fun e => v ∈ e.val), if e ∈ M then 1 else 0 := by
  have hIn := (mem_matchings.mp hM).1
  by_cases hHit : ∃ e ∈ M, v ∈ e.val
  · obtain ⟨e,he,hv⟩ := hHit
    have hE : e ∈ U.filter (fun e => v ∈ e.val) := mem_filter.mpr ⟨hIn he,hv⟩
    rw [ite_eq_left ⟨e,he,hv⟩,sum_eq_single_of_mem e hE]
    · simp [he]
    · intro f hf hne
      apply ite_eq_right
      intro hfM
      exact (mem_matchings.mp hM).2 hfM he hne ⟨v,(mem_filter.mp hf).2,hv⟩
  · rw [ite_eq_right hHit]
    symm
    apply sum_eq_zero
    intro e he
    exact ite_eq_right (fun hm => hHit ⟨e,hm,(mem_filter.mp he).2⟩)

/-- The total probability mass of colors hitting a vertex, in (48).
Each color contributes the sum of its marginals on the incident
edges, because it can use at most one such edge. -/
theorem round_hit_mass_eq (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (v : V) :
    (∑ c, ∑ M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e)),
      colorMatchingMass G U L activity c M * (if ∃ e ∈ M.val, v ∈ e.val then 1 else 0)) =
      ∑ e ∈ U.filter (fun e => v ∈ e.val), marginalMass G U L activity e := by
  have hColor (c : C) :
      (∑ M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e)),
        colorMatchingMass G U L activity c M * (if ∃ e ∈ M.val, v ∈ e.val then 1 else 0)) =
      ∑ e ∈ (U.filter fun e => c ∈ L e).filter (fun e => v ∈ e.val),
        marginal (edgeConflict G) (activity c) (U.filter fun e => c ∈ L e) e := by
    simp_rw [fun (M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e))) =>
      incident_hit_indicator G _ M.val M.property v, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← sum_colorMatchingMass_of_mem G U L activity c e]
    apply sum_congr rfl
    intro M _
    by_cases h : e ∈ M.val <;> simp [h]
  simp_rw [hColor]
  have hFilter (c : C) : (U.filter fun e => c ∈ L e).filter (fun e => v ∈ e.val) =
      (U.filter fun e => v ∈ e.val).filter (fun e => c ∈ L e) := by
    ext e
    simp only [mem_filter]
    tauto
  simp_rw [hFilter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold marginalMass
  by_cases hv : v ∈ e.val
  · simp only [hv,ite_true]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  · simp [hv]

private theorem residual_degree_eq_of_no_incident_change
    (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (x y : RoundOutcome G U L) (j : C) (v : V)
    (hSame : ∀ c, c ≠ j → x c = y c)
    (hx : ¬ ∃ e ∈ (x j).val, v ∈ e.val) (hy : ¬ ∃ e ∈ (y j).val, v ∈ e.val) :
    residualDegree G (edgesAfterRound U (fun c => (x c).val)) v =
      residualDegree G (edgesAfterRound U (fun c => (y c).val)) v := by
  unfold residualDegree
  apply congrArg (fun S : Finset G.edgeSet => (S.card:ℝ))
  ext e
  simp only [mem_filter,edgesAfterRound,mem_sdiff,mem_biUnion,mem_univ,true_and]
  by_cases hv : v ∈ e.val
  · have hEvent : (∃ c, e ∈ (x c).val) ↔ (∃ c, e ∈ (y c).val) := by
      constructor
      · rintro ⟨c,hc⟩
        have hne : c ≠ j := fun he => hx ⟨e,he ▸ hc,hv⟩
        exact ⟨c,hSame c hne ▸ hc⟩
      · rintro ⟨c,hc⟩
        have hne : c ≠ j := fun he => hy ⟨e,he ▸ hc,hv⟩
        exact ⟨c,(hSame c hne).symm ▸ hc⟩
    rw [hEvent]
  · simp [hv]

/-- Concentration of the residual degree in the independent round,
with an exponent controlled by the total incident marginal mass.
This estimate also applies to any residual supports with the same
hard-core product representation and a supplied mass bound. -/
theorem residual_degree_tail (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e) (v : V)
    (D l : ℝ) (hD : 0 < D) (hl : 0 ≤ l) (hRange : l ≤ 4*D)
    (hMass : (∑ e ∈ U.filter (fun e => v ∈ e.val), marginalMass G U L activity e) ≤ D) :
    let X := fun x : RoundOutcome G U L => residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
    let mean := ∑ x, roundOutcomeMass G U L activity x * X x
    (∑ x, if l ≤ |X x-mean| then roundOutcomeMass G U L activity x else 0) ≤
      2*Real.exp (-l^2/(8*D)) := by
  intro X mean
  let q := colorMatchingMass G U L activity
  have hq (c : C) (M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e))) :
      0 ≤ q c M :=
    div_nonneg (prod_nonneg fun e _ => hActivity c e)
      (partition_pos _ _ _ (hActivity c)).le
  let b (c : C) (M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e))) : ℝ :=
    if ∃ e ∈ M.val, v ∈ e.val then 1 else 0
  let empty (c : C) : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e)) :=
    ⟨∅,by simp [matchings]⟩
  have hb (c : C) (M : ↥(matchings (edgeConflict G) (U.filter fun e => c ∈ L e))) :
      0 ≤ b c M ∧ b c M ≤ 1 := by
    dsimp [b]
    split <;> norm_num
  have hProd (x : RoundOutcome G U L) : 0 ≤ roundOutcomeMass G U L activity x :=
    prod_nonneg fun i _ => hq i (x i)
  have hTail := two_sided_tail_of_exp_moment (roundOutcomeMass G U L activity)
    (fun x => X x-mean) hProd 1 (4*D) l (by positivity) hl (by simpa only [one_mul] using hRange)
  rw [show 2*(4*D) = 8*D by ring] at hTail
  apply hTail
  intro η hη
  have hChange (i : C) (x y : RoundOutcome G U L) (hx : x i = empty i)
      (hSame : ∀ j, j ≠ i → x j = y j) : |X y-X x| ≤ b i (y i) := by
    dsimp [b]
    split
    next =>
      exact residual_degree_bounded_difference G U L y x i (fun j hj => (hSame j hj).symm) v
    next hy =>
      have hx' : ¬ ∃ e ∈ (x i).val, v ∈ e.val := by simp [hx,empty]
      simp [X,residual_degree_eq_of_no_incident_change G U L x y i v hSame hx' hy]
  have hBound := product_centered_exp_moment_le q b empty (fun _ => 1) X η
    hq (sum_colorMatchingMass G U L activity hActivity) (fun _ => zero_le_one) hb
    (fun _ => by simpa only [mul_one] using hη) hChange
  simp only [one_mul] at hBound
  change (∑ x, roundOutcomeMass G U L activity x*Real.exp (η*(X x-mean))) ≤ _ at hBound
  have hBudget := round_hit_mass_eq G U L activity v
  change (∑ c, ∑ M, q c M*b c M) = _ at hBudget
  rw [hBudget] at hBound
  refine hBound.trans (Real.exp_le_exp.mpr ?_)
  have hPay := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 2*η^2 by positivity)
  linarith only [hPay]

/-- The residual-degree excess event with an explicit center. The
lower marginal bound gives the center, and the upper marginal bound
sets the exponential scale. -/
theorem residual_degree_excess_probability_of_incident (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e) (v : V)
    (μ M D l : ℝ) (hD : 0 < D) (hl : 0 ≤ l) (hRange : l ≤ 4*D)
    (hMass : ∀ e ∈ U, v ∈ e.val → μ ≤ marginalMass G U L activity e ∧ marginalMass G U L activity e ≤ M)
    (hBudget : M*residualDegree G U v ≤ D) :
    (∑ x : RoundOutcome G U L, if Real.exp (-μ)*residualDegree G U v+l ≤
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
      then roundOutcomeMass G U L activity x else 0) ≤ 2*Real.exp (-l^2/(8*D)) := by
  let X (x : RoundOutcome G U L) := residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
  let mean := ∑ x, roundOutcomeMass G U L activity x * X x
  have hMean : mean ≤ Real.exp (-μ)*residualDegree G U v :=
    expected_residualDegree_le_of_incident G U L activity hActivity μ v (fun e he hv => (hMass e he hv).1)
  have hPay : (∑ e ∈ U.filter (fun e => v ∈ e.val), marginalMass G U L activity e) ≤ D := by
    calc
      _ ≤ ∑ _e ∈ U.filter (fun e => v ∈ e.val), M :=
        sum_le_sum fun e he => (hMass e (mem_filter.mp he).1 (mem_filter.mp he).2).2
      _ = M*residualDegree G U v := by simp [residualDegree,mul_comm]
      _ ≤ D := hBudget
  refine (sum_le_sum (fun x _ => ?_)).trans
    (residual_degree_tail G U L activity hActivity v D l hD hl hRange hPay)
  by_cases hx : Real.exp (-μ)*residualDegree G U v+l ≤ X x
  · have hDeviation : l ≤ |X x-mean| := (by linarith only [hx,hMean] : l ≤ X x-mean).trans
      (le_abs_self _)
    rw [ite_eq_left hx,ite_eq_left hDeviation]
  · rw [ite_eq_right hx]
    split
    · exact prod_nonneg fun c _ => div_nonneg (prod_nonneg fun e _ => hActivity c e)
        (partition_pos _ _ _ (hActivity c)).le
    · exact le_rfl

theorem residual_degree_excess_probability (G : SimpleGraph V)
    (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hActivity : ∀ c e, 0 ≤ activity c e) (v : V)
    (μ M D l : ℝ) (hD : 0 < D) (hl : 0 ≤ l) (hRange : l ≤ 4*D)
    (hMass : ∀ e ∈ U, μ ≤ marginalMass G U L activity e ∧ marginalMass G U L activity e ≤ M)
    (hBudget : M*residualDegree G U v ≤ D) :
    (∑ x : RoundOutcome G U L, if Real.exp (-μ)*residualDegree G U v+l ≤
      residualDegree G (edgesAfterRound U (fun c => (x c).val)) v
      then roundOutcomeMass G U L activity x else 0) ≤ 2*Real.exp (-l^2/(8*D)) :=
  residual_degree_excess_probability_of_incident G U L activity hActivity v μ M D l hD hl hRange
    (fun e he _ => hMass e he) hBudget

end OverfullWork.Kahn
