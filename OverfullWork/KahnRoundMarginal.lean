module

public import OverfullWork.KahnTieHistory
public import OverfullWork.KahnPosteriorComparison

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The real extended marginal. A sampled edge kept by the
distinguished color is forced. All other sampled edges are banned. -/
noncomputable def realRevealedPosterior (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (S M R : Finset G.edgeSet) (e : G.edgeSet) : ℝ :=
  if e ∈ M ∩ R then 1 else
    marginal (edgeConflict G) activity (revealedSupport G S M R (M \ R)) e

private theorem marginal_zero_outside (G : SimpleGraph V) (conflict : G.edgeSet → G.edgeSet → Prop)
    (activity : G.edgeSet → ℝ) (S : Finset G.edgeSet) (e : G.edgeSet) (he : e ∉ S) :
    marginal conflict activity S e = 0 := by
  have hS : (matchings conflict S).filter (fun M => e ∈ M) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro M hM
    exact he ((mem_matchings.mp (mem_filter.mp hM).1).1 (mem_filter.mp hM).2)
  simp [marginal,hS]

/-- For a sampled queried edge, the real posterior is exactly its
winning bit. In the ideal experiment it is that bit plus the
residual contribution when the queried edge was unmarked. -/
theorem sampled_posteriors_eq (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (S M R I : Finset G.edgeSet) (e : G.edgeSet) (he : e ∈ M) :
    realRevealedPosterior G activity S M R e = (if e ∈ R then 1 else 0) ∧
    revealedPosterior (edgeConflict G) activity S I M e =
      (if e ∈ I then 1 else 0) +
      (if e ∈ I then 0 else marginal (edgeConflict G) activity (revealedSupport G S M I ∅) e) := by
  constructor
  · by_cases hR : e ∈ R
    · simp [realRevealedPosterior,he,hR]
    · have hAbsent : e ∉ revealedSupport G S M R (M \ R) := by
        simp [revealedSupport,residual,he,hR]
      simp [realRevealedPosterior,hR,marginal_zero_outside G (edgeConflict G) activity _ e hAbsent]
  · by_cases hI : e ∈ I
    · simp [revealedPosterior,hI,he]
    · simp [revealedPosterior,revealedSupport,hI]

/-- For an unsampled queried edge, both extended posteriors are
ordinary marginals of their residual supports. -/
theorem unsampled_posteriors_eq (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (S M R I : Finset G.edgeSet) (e : G.edgeSet) (he : e ∉ M) :
    realRevealedPosterior G activity S M R e =
      marginal (edgeConflict G) activity (revealedSupport G S M R (M \ R)) e ∧
    revealedPosterior (edgeConflict G) activity S I M e =
      marginal (edgeConflict G) activity (revealedSupport G S M I ∅) e := by
  constructor
  · simp [realRevealedPosterior,he]
  · by_cases hI : e ∈ I
    · have hAbsent : e ∉ revealedSupport G S M I ∅ := by
        simp [revealedSupport,residual,he,hI]
      simp [revealedPosterior,hI,he,marginal_zero_outside G (edgeConflict G) activity _ e hAbsent]
    · simp [revealedPosterior,revealedSupport,hI]

/-- The event that no sampled color used the queried edge is
exactly the complement of the two contributions to the real
extended posterior. -/
theorem real_posterior_split (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (S M R : Finset G.edgeSet) (e : G.edgeSet) :
    realRevealedPosterior G activity S M R e =
      (if e ∈ M ∩ R then 1 else 0) +
      (if e ∉ M ∧ e ∉ R then
        marginal (edgeConflict G) activity (revealedSupport G S M R (M \ R)) e else 0) := by
  by_cases hM : e ∈ M <;> by_cases hR : e ∈ R
  · simp [realRevealedPosterior,hM,hR]
  · simpa [hM,hR] using (sampled_posteriors_eq G activity S M R ∅ e hM).1
  · have hAbsent : e ∉ revealedSupport G S M R (M \ R) := by
      simp [revealedSupport,residual,hM,hR]
    simp [realRevealedPosterior,hM,hR,marginal_zero_outside G (edgeConflict G) activity _ e hAbsent]
  · simp [realRevealedPosterior,hM,hR]


section FixedSample

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}

/-- Outcomes of the competing samples and their tie bits. -/
abbrev CompetingOutcome (G : SimpleGraph V) (U : C → Finset G.edgeSet) (n : ℕ) :=
  (∀ c, ↥(matchings (edgeConflict G) (U c))) × (Fin n → Bool)

/-- The real law for a fixed distinguished sample and an ordering
of edges in its color support. -/
noncomputable def realRoundMass (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet)
    (x : CompetingOutcome G U n) : ℝ :=
  tieHistoryMass (fun x => ∏ c, historyMatchingMass (edgeConflict G) (activity c) (U c) (x c))
    (fun x j => revealPayoff (decide (edge j ∈ M)) (orderedCompeting (edgeConflict G) U edge x j)) x.1 x.2

/-- The single joint law comparing the real round to independent
ideal marks for a fixed distinguished sample. -/
noncomputable def roundRevealJoint (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet)
    (x : CompetingOutcome G U n) (y : Fin n → Bool) : ℝ :=
  sequentialRevealMass (realRoundMass G U activity edge M)
    (tiePrefix (orderedCompeting (edgeConflict G) U edge)) (fun i x => x.2 i)
    (1-Real.exp (-1)) x y

omit [Fintype C] in
private theorem revealPayoff_mem_interval (selected : Bool) (S : Finset C) :
    revealPayoff selected S ∈ Set.Icc (0:ℝ) 1 := by
  unfold revealPayoff
  cases selected
  · simp only [Bool.false_eq_true,ite_false]
    split <;> norm_num
  · simp only [ite_true,Set.mem_Icc]
    constructor
    · positivity
    · apply (div_le_one (show 0 < (S.card:ℝ)+1 by positivity)).mpr
      linarith only [show (0:ℝ) ≤ S.card by positivity]

private theorem round_ideal_coin_mem_interval : 1-Real.exp (-1) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)),sub_le_self _ (Real.exp_pos _).le⟩

theorem realRoundMass_nonneg (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet) (x : CompetingOutcome G U n) :
    0 ≤ realRoundMass G U activity edge M x := by
  apply mul_nonneg (prod_nonneg fun c _ => (historyMatchingMass_pos _ _ (hAct c) _ (x.1 c)).le)
  apply prod_nonneg
  intro i _
  have h := revealPayoff_mem_interval (decide (edge i ∈ M)) (orderedCompeting (edgeConflict G) U edge x.1 i)
  cases x.2 i
  · exact sub_nonneg.mpr h.2
  · exact h.1

theorem realRoundMass_sum (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet) :
    ∑ x, realRoundMass G U activity edge M x = 1 := by
  rw [Fintype.sum_prod_type]
  unfold realRoundMass
  simp_rw [tieHistoryMass_sample]
  rw [← Fintype.prod_sum (fun c => historyMatchingMass (edgeConflict G) (activity c) (U c))]
  simp_rw [historyMatchingMass_sum (edgeConflict G) _ (hAct _),prod_const_one]

theorem roundRevealJoint_nonneg (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet)
    (x : CompetingOutcome G U n) (y : Fin n → Bool) :
    0 ≤ roundRevealJoint G U activity edge M x y :=
  sequentialRevealMass_nonneg _ (realRoundMass_nonneg G U activity hAct edge M) _ _ _
    round_ideal_coin_mem_interval x y

theorem roundRevealJoint_real (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet)
    (x : CompetingOutcome G U n) :
    ∑ y, roundRevealJoint G U activity edge M x y = realRoundMass G U activity edge M x :=
  sequentialRevealMass_real _ _ _ _ x

theorem roundRevealJoint_ideal (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet) (y : Fin n → Bool) :
    ∑ x, roundRevealJoint G U activity edge M x y =
      ∏ i, bernoulliMass (1-Real.exp (-1)) (y i) :=
  sequentialRevealMass_ideal _ (realRoundMass_nonneg G U activity hAct edge M)
    (realRoundMass_sum G U activity hAct edge M) _ _ _ round_ideal_coin_mem_interval
    (tiePrefix_causal (orderedCompeting (edgeConflict G) U edge)) y


/-- Taking the two marginal laws of the coupling bounds the change
in the two posterior means by the mean of their absolute change. -/
theorem roundRevealJoint_compare_means (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet)
    (A : CompetingOutcome G U n → ℝ) (B : (Fin n → Bool) → ℝ) :
    |(∑ x, realRoundMass G U activity edge M x*A x)-
      (∑ y, (∏ i, bernoulliMass (1-Real.exp (-1)) (y i))*B y)| ≤
    ∑ x, ∑ y, roundRevealJoint G U activity edge M x y*|A x-B y| := by
  let μ := roundRevealJoint G U activity edge M
  have hA : (∑ x, realRoundMass G U activity edge M x*A x) = ∑ x, ∑ y, μ x y*A x := by
    apply sum_congr rfl
    intro x _
    rw [← sum_mul]
    exact congrArg (fun z : ℝ => z*A x) (roundRevealJoint_real G U activity edge M x).symm
  have hB : (∑ y, (∏ i, bernoulliMass (1-Real.exp (-1)) (y i))*B y) = ∑ x, ∑ y, μ x y*B y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul]
    exact congrArg (fun z : ℝ => z*B y) (roundRevealJoint_ideal G U activity hAct edge M y).symm
  rw [hA,hB,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_)
  exact sum_le_sum fun y _ => by
    rw [abs_mul,abs_of_nonneg (roundRevealJoint_nonneg G U activity hAct edge M x y)]

set_option maxHeartbeats 600000 in
/-- For an ordered support, the real and ideal posterior means
are compared using the same mask-mismatch bound in both branches.
The sampled branch contributes its forcing error plus the activity
of the queried edge. The unsampled branch uses the local bound. -/
theorem roundRevealPosterior_compare (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activities : C → G.edgeSet → ℝ) (hActivities : ∀ c f, 0 < activities c f)
    (activity : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e)
    (S M : Finset G.edgeSet) (hM : M ∈ matchings (edgeConflict G) S)
    (edge : Fin n → G.edgeSet)
    (K b ε : ℝ) (hK : 0 ≤ K) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hS : IncidentActivityBound G activity S K) (hCap : ∀ e ∈ M, activity e ≤ b)
    (r : ℕ) (hr : 0 < r) (e : G.edgeSet) (he : e ∈ S)
    (hErr : ∀ f ∈ S, (∃ v ∈ e.val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) →
      (∑ x, ∑ y, roundRevealJoint G U activities edge M x y *
        revealMismatch G (orderedRevealMask edge x.2) (orderedRevealMask edge y) f) ≤ ε) :
    let A := fun x : CompetingOutcome G U n =>
      realRevealedPosterior G activity S M (orderedRevealMask edge x.2) e
    let B := fun y : Fin n → Bool =>
      revealedPosterior (edgeConflict G) activity S (orderedRevealMask edge y) M e
    |(∑ x, realRoundMass G U activities edge M x*A x)-
      (∑ y, (∏ j, bernoulliMass (1-Real.exp (-1)) (y j))*B y)| ≤
      if e ∈ M then ε+activity e else
        activity e*(3*ε+4*(K*(K/(1+K))^r)+2*(3*ε*K+b)*(∑ i ∈ range r, K^i)) := by
  intro A B
  let μ := roundRevealJoint G U activities edge M
  let R (x : CompetingOutcome G U n × (Fin n → Bool)) := orderedRevealMask edge x.1.2
  let I (x : CompetingOutcome G U n × (Fin n → Bool)) := orderedRevealMask edge x.2
  have hμ (x : CompetingOutcome G U n × (Fin n → Bool)) : 0 ≤ μ x.1 x.2 :=
    roundRevealJoint_nonneg G U activities hActivities edge M x.1 x.2
  have hNorm : ∑ x : CompetingOutcome G U n × (Fin n → Bool), μ x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [μ]
    simp_rw [roundRevealJoint_real G U activities edge M]
    exact realRoundMass_sum G U activities hActivities edge M
  refine (roundRevealJoint_compare_means G U activities hActivities edge M A B).trans ?_
  rw [← Fintype.sum_prod_type']
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf a b => exact ⟨a,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  by_cases hMemb : e ∈ M
  · rw [ite_eq_left hMemb]
    have hClose : ∃ root ∈ e.val, ∃ z ∈ e.val, G.edist root z < ((r+1:ℕ):ℕ∞) := ⟨v,hv,v,hv,by simp⟩
    have hE := hErr e he hClose
    have hBound (x : CompetingOutcome G U n × (Fin n → Bool)) :
        |A x.1-B x.2| ≤ revealMismatch G (R x) (I x) e+activity e := by
      obtain ⟨hA,hB⟩ := sampled_posteriors_eq G activity S M (R x) (I x) e hMemb
      change |realRevealedPosterior G activity S M (R x) e-
        revealedPosterior (edgeConflict G) activity S (I x) M e| ≤ _
      rw [hA,hB]
      have hMCap := marginal_le_activity (conflict := edgeConflict G)
        ⟨fun _ _ h => h.imp fun _ t => t.symm⟩ activity hAct (revealedSupport G S M (I x) ∅) e
      have hMNonneg : 0 ≤ marginal (edgeConflict G) activity (revealedSupport G S M (I x) ∅) e := by
        unfold marginal
        exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => hAct f)
          (partition_pos _ _ _ hAct).le
      let a : ℝ := if e ∈ R x then 1 else 0
      let b : ℝ := if e ∈ I x then 1 else 0
      let d : ℝ := if e ∈ I x then 0 else
        marginal (edgeConflict G) activity (revealedSupport G S M (I x) ∅) e
      change |a-(b+d)| ≤ _
      have hBits : |a-b| = revealMismatch G (R x) (I x) e := by
        by_cases hR : e ∈ R x <;> by_cases hI : e ∈ I x <;> norm_num [a,b,revealMismatch,hR,hI]
      have hd : |d| ≤ activity e := by
        by_cases hI : e ∈ I x
        · simpa [d,hI] using hAct e
        · simpa [d,hI,abs_of_nonneg hMNonneg] using hMCap
      rw [show a-(b+d) = (a-b)-d by ring]
      exact (abs_sub (a-b) d).trans (add_le_add hBits.le hd)
    calc
      _ ≤ ∑ x, μ x.1 x.2*(revealMismatch G (R x) (I x) e+activity e) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hBound x) (hμ x)
      _ ≤ _ := by
        simp_rw [mul_add,sum_add_distrib]
        rw [← sum_mul,hNorm,one_mul]
        rw [← Fintype.sum_prod_type'] at hE
        exact add_le_add hE le_rfl
  · rw [ite_eq_right hMemb]
    have hH (f : G.edgeSet) (hf : f ∈ S)
        (hNear : ∃ v ∈ e.val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) :
        (∑ x, μ x.1 x.2*revealMismatch G (R x) (I x) f) ≤ ε := by
      rw [Fintype.sum_prod_type]
      exact hErr f hf hNear
    have hBound := expected_marginal_perturbation_of_reveals
      (Ω := CompetingOutcome G U n × (Fin n → Bool)) G S M hM activity hAct K b ε hK hb hε hS
      hCap r hr (fun x => μ x.1 x.2) hμ hNorm R I (fun x => M \ R x) (fun _ => sdiff_subset)
      e he hMemb v hv hH
    refine le_trans (sum_le_sum fun x _ => ?_) hBound
    obtain ⟨hA,hB⟩ := unsampled_posteriors_eq G activity S M (R x) (I x) e hMemb
    change μ x.1 x.2*|realRevealedPosterior G activity S M (R x) e-
      revealedPosterior (edgeConflict G) activity S (I x) M e| ≤ _
    rw [hA,hB]


/-- The ideal extended posterior has the original mean when the
distinguished sample is also averaged. The reveal mask is independent
of that sample. -/
theorem ideal_round_posterior_mean (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 < activity e) (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (e : G.edgeSet) :
    (∑ M : ↥(matchings (edgeConflict G) S), historyMatchingMass (edgeConflict G) activity S M *
      ∑ y : Fin n → Bool, (∏ j, bernoulliMass (1-Real.exp (-1)) (y j)) *
        revealedPosterior (edgeConflict G) activity S (orderedRevealMask edge y) M.val e) =
      marginal (edgeConflict G) activity S e := by
  let p := historyMatchingMass (edgeConflict G) activity S
  let w (y : Fin n → Bool) := ∏ j, bernoulliMass (1-Real.exp (-1)) (y j)
  let P (M : ↥(matchings (edgeConflict G) S)) (y : Fin n → Bool) :=
    revealedPosterior (edgeConflict G) activity S (orderedRevealMask edge y) M.val e
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hMean (y : Fin n → Bool) : (∑ M, p M*P M y) = marginal (edgeConflict G) activity S e :=
    expected_revealedPosterior (edgeConflict G) hSymm activity hAct S (orderedRevealMask edge y) e
  have hWeight : ∑ y, w y = 1 := by
    dsimp [w]
    rw [← Fintype.prod_sum (fun (_ : Fin n) => bernoulliMass (1-Real.exp (-1)))]
    have h : (∑ b, bernoulliMass (1-Real.exp (-1)) b) = 1 := by
      rw [Fintype.sum_bool]
      simp [bernoulliMass]
    simp only [h,prod_const_one]
  change (∑ M, p M*∑ y, w y*P M y) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y, w y*(∑ M, p M*P M y) := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      exact sum_congr rfl fun M _ => by ring
    _ = _ := by simp_rw [hMean]; rw [← sum_mul,hWeight,one_mul]

/-- Combining the two fixed-sample errors and the exact ideal
mean gives a relative bound for the real extended posterior. -/
theorem real_round_extended_error
    (G : SimpleGraph V) (U : C → Finset G.edgeSet) (activities : C → G.edgeSet → ℝ)
    (activity : G.edgeSet → ℝ) (hAct : ∀ e, 0 < activity e)
    (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (e : G.edgeSet) (he : e ∈ S)
    (K η ε : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η) (hS : IncidentActivityBound G activity S K) :
    let p := marginal (edgeConflict G) activity S e
    let realMean := fun M => ∑ x, realRoundMass G U activities edge M x *
      realRevealedPosterior G activity S M (orderedRevealMask edge x.2) e
    let idealMean := fun M => ∑ y, (∏ i, bernoulliMass (1-Real.exp (-1)) (y i)) *
      revealedPosterior (edgeConflict G) activity S (orderedRevealMask edge y) M e
    (∀ M ∈ matchings (edgeConflict G) S, |realMean M-idealMean M| ≤
      if e ∈ M then ε+activity e else η*activity e) →
    |(∑ M : ↥(matchings (edgeConflict G) S), historyMatchingMass (edgeConflict G) activity S M *
      realMean M.val)-p| ≤ (ε+activity e+η*(1+K)^2)*p := by
  intro p realMean idealMean hErr
  let T := matchings (edgeConflict G) S
  let w := historyMatchingMass (edgeConflict G) activity S
  have hW (M : ↥T) : 0 ≤ w M := (historyMatchingMass_pos _ _ hAct S M).le
  have hNorm : ∑ M, w M = 1 := historyMatchingMass_sum _ _ hAct S
  have hIdeal : (∑ M : ↥T, w M*idealMean M.val) = p :=
    ideal_round_posterior_mean G activity hAct S edge e
  have hSample : (∑ M : ↥T, if e ∈ M.val then w M else 0) = p := by
    let Z := partition (edgeConflict G) activity S
    change (∑ M ∈ T.attach, if e ∈ M.val then weight activity M.val / Z else 0) = _
    rw [sum_normalized_weight_filter T activity (fun M => e ∈ M) Z]
    rfl
  change |(∑ M : ↥T, w M*realMean M.val)-p| ≤ _
  rw [← hIdeal,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ M : ↥T, w M*((if e ∈ M.val then ε+activity e else 0)+η*activity e) := by
      apply sum_le_sum
      intro M _
      rw [abs_mul,abs_of_nonneg (hW M)]
      apply mul_le_mul_of_nonneg_left _ (hW M)
      have h := hErr M.val M.property
      by_cases hM : e ∈ M.val
      · rw [ite_eq_left hM] at h ⊢
        exact h.trans (le_add_of_nonneg_right (mul_nonneg hη (hAct e).le))
      · simpa only [ite_eq_right hM,zero_add] using h
    _ ≤ _ := by
      simp_rw [mul_add,sum_add_distrib]
      rw [← sum_mul,hNorm,one_mul]
      have hTerm (M : ↥T) : w M*(if e ∈ M.val then ε+activity e else 0) =
          (if e ∈ M.val then w M else 0)*(ε+activity e) := by
        by_cases hM : e ∈ M.val <;> simp [hM]
      simp_rw [hTerm,← sum_mul,hSample]
      have hActivity := activity_le_marginal_mul_incident_cap G activity (fun f => (hAct f).le) S K hK hS e he
      have hPay := mul_le_mul_of_nonneg_left hActivity hη
      change η*activity e ≤ η*((1+K)^2*p) at hPay
      rw [hIdeal]
      nlinarith only [hPay]


universe u v

omit [DecidableEq V] [Fintype C] [DecidableEq C] in
/-- The conditional comparison holds for every distinguished
sample at once. The ordering lists its whole color support. -/
theorem exists_roundRevealPosterior_comparison
    (K L τ : ℝ) (hK : 0 < K) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ r : ℕ, ∃ δ > (0:ℝ), ∃ b > (0:ℝ),
    ∀ (V : Type u) (C : Type v) [DecidableEq V] [Fintype C] [DecidableEq C] (n : ℕ)
      (G : SimpleGraph V) (U : C → Finset G.edgeSet) (activities : C → G.edgeSet → ℝ) (_hActivities : ∀ c f, 0 < activities c f)
      (activity : G.edgeSet → ℝ) (_hAct : ∀ f, 0 ≤ activity f)
      (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (_hInject : Function.Injective edge)
      (e : G.edgeSet) (_he : e ∈ S),
      (∀ f ∈ S, ∃ i, edge i = f) → IncidentActivityBound G activity S K →
      (∀ f ∈ S, activity f ≤ b) →
      (∀ f ∈ S, (∃ v ∈ e.val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) →
        (∑ c, activities c f) ≤ L ∧ (∀ c, activities c f ≤ b) ∧
        |(∑ c, marginal (edgeConflict G) (activities c) (U c) f)-1| ≤ δ) →
      ∀ M ∈ matchings (edgeConflict G) S,
      let A := fun x : CompetingOutcome G U n =>
        realRevealedPosterior G activity S M (orderedRevealMask edge x.2) e
      let B := fun y : Fin n → Bool =>
        revealedPosterior (edgeConflict G) activity S (orderedRevealMask edge y) M e
      |(∑ x, realRoundMass G U activities edge M x*A x)-
        (∑ y, (∏ j, bernoulliMass (1-Real.exp (-1)) (y j))*B y)| ≤
        if e ∈ M then τ+activity e else τ*activity e := by
  obtain ⟨r,hr,ε₀,hε₀,b₀,hb₀,hSmall⟩ := exists_reveal_perturbation_margins K τ hK hτ
  let ε := min ε₀ τ
  have hε : 0 < ε := lt_min hε₀ hτ
  obtain ⟨δ,hδ,b₁,hb₁,hMismatch⟩ :=
    exists_ordered_hard_core_coupling_disagreement_margins.{u,v} L ε hL hε
  let b := min b₀ b₁
  have hb : 0 < b := lt_min hb₀ hb₁
  refine ⟨r,δ,hδ,b,hb,?_⟩
  intro V C _ _ _ n G U activities hActivities activity hAct S edge hInject e he hCover hS hCap hLocal M hM A B
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hErr (f : G.edgeSet) (hf : f ∈ S)
      (hNear : ∃ v ∈ e.val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) :
      (∑ x, ∑ y, roundRevealJoint G U activities edge M x y *
        revealMismatch G (orderedRevealMask edge x.2) (orderedRevealMask edge y) f) ≤ ε := by
    obtain ⟨j,rfl⟩ := hCover f hf
    obtain ⟨hTotal,hEach,hMass⟩ := hLocal (edge j) hf hNear
    have h := hMismatch G.edgeSet C n (edgeConflict G) hSymm U activities hActivities edge hInject
      (fun j => decide (edge j ∈ M)) j hTotal (fun c => (hEach c).trans (min_le_right _ _)) hMass
    have hEq (x : CompetingOutcome G U n) (y : Fin n → Bool) :
        roundRevealJoint G U activities edge M x y *
          revealMismatch G (orderedRevealMask edge x.2) (orderedRevealMask edge y) (edge j) =
          if y j ≠ x.2 j then roundRevealJoint G U activities edge M x y else 0 := by
      unfold revealMismatch
      simp only [orderedRevealMask_membership_iff edge hInject]
      cases x.2 j <;> cases y j <;> simp
    simp_rw [hEq]
    exact h
  have h := roundRevealPosterior_compare G U activities hActivities activity hAct S M hM
    edge K b ε hK.le hb.le hε.le hS (fun f hf => hCap f ((mem_matchings.mp hM).1 hf)) r hr e he hErr
  refine h.trans ?_
  by_cases heM : e ∈ M
  · simp only [ite_eq_left heM]
    exact add_le_add (min_le_right _ _) le_rfl
  · simp only [ite_eq_right heM]
    simpa only [mul_comm (activity e) τ] using mul_le_mul_of_nonneg_left
      (hSmall ε b (min_le_left _ _) (min_le_left _ _)).le (hAct e)


/-- The marginal of the real reveal bit on a fixed sampled
distinguished matching, computed from the original competitors. -/
theorem real_round_bit_mass (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activities : C → G.edgeSet → ℝ) (hActivities : ∀ c f, 0 < activities c f)
    (edge : Fin n → G.edgeSet) (M : Finset G.edgeSet) (i : Fin n) (b : Bool) :
    let m := fun c => marginal (edgeConflict G) (activities c) (U c) (edge i)
    (∑ x : CompetingOutcome G U n, if x.2 i = b then realRoundMass G U activities edge M x else 0) =
      bernoulliMass (revealChance (decide (edge i ∈ M)) univ m) b := by
  intro m
  let ρ (c : C) := historyMatchingMass (edgeConflict G) (activities c) (U c)
  let w (y : ∀ c, ↥(matchings (edgeConflict G) (U c))) := ∏ c, ρ c (y c)
  let sel : Bool := decide (edge i ∈ M)
  let θ (y : ∀ c, ↥(matchings (edgeConflict G) (U c))) (j : Fin n) :=
    revealPayoff (decide (edge j ∈ M)) (orderedCompeting (edgeConflict G) U edge y j)
  have hWeight : ∑ x, w x = 1 := by
    unfold w
    rw [← Fintype.prod_sum ρ]
    have h (c : C) : ∑ x, ρ c x = 1 := historyMatchingMass_sum _ _ (hActivities c) _
    simp only [h,prod_const_one]
  have hOne (c : C) : (∑ x, if edge i ∈ x.val then ρ c x else 0) = m c := by
    let S := matchings (edgeConflict G) (U c)
    let Z := partition (edgeConflict G) (activities c) (U c)
    change (∑ x ∈ S.attach, if edge i ∈ x.val then weight (activities c) x.val / Z else 0) = _
    rw [sum_normalized_weight_filter S (activities c) (fun M => edge i ∈ M) Z]
    rfl
  have hChance : (∑ x, w x*θ x i) = revealChance sel univ m := by
    have hPos (c : C) : (0:ℝ) < ∑ x, if True then ρ c x else 0 := by
      rw [show (∑ x, if True then ρ c x else 0) = 1 by
        simpa only [ite_true] using historyMatchingMass_sum (edgeConflict G) (activities c) (hActivities c) (U c)]
      exact zero_lt_one
    have h := conditional_revealChance ρ (fun _ _ => True) (fun _ x => edge i ∈ x.val) hPos sel
    have hTrue : ∀ _ : C, True := fun _ => trivial
    simp only [ite_eq_left hTrue,ite_true,true_and] at h
    change ((∑ x, w x*θ x i)/(∑ x, w x)) =
      revealChance sel univ (fun c => (∑ x, if edge i ∈ x.val then ρ c x else 0)/(∑ x, ρ c x)) at h
    have hNorm (c : C) : ∑ x, ρ c x = 1 := historyMatchingMass_sum _ _ (hActivities c) _
    simp only [hWeight,hOne,hNorm,div_one] at h
    exact h
  rw [Fintype.sum_prod_type]
  trans ∑ x, w x*bernoulliMass (θ x i) b
  · apply sum_congr rfl
    intro x _
    change (∑ y : Fin n → Bool, if y i = b then
      w x*∏ j, bernoulliMass (θ x j) (y j) else 0) = _
    have hPt (y : Fin n → Bool) :
        (if y i = b then w x*∏ j, bernoulliMass (θ x j) (y j) else 0) =
        w x*(if y i = b then ∏ j, bernoulliMass (θ x j) (y j) else 0) := by
      by_cases hy : y i = b <;> simp [hy]
    simp_rw [hPt]
    rw [← mul_sum]
    have hMass := bernoulli_prefix_mass (θ x) ({i} : Finset (Fin n)) (fun _ => b)
    have hEq (y : Fin n → Bool) : (∀ j ∈ ({i} : Finset (Fin n)), y j = b) ↔ y i = b := by simp
    simpa only [hEq,prod_singleton] using congrArg (fun z : ℝ => w x*z) hMass
  · cases b
    · simp only [bernoulliMass,mul_sub,mul_one,sum_sub_distrib,hWeight,hChance]
      rfl
    · exact hChance


/-- Exact force and survival identities for the full real round.
Here the numerator is the posterior weighted by the survival event,
which is the event that no color initially sampled the edge. -/
theorem real_round_survival_decomposition
    (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activities : C → G.edgeSet → ℝ) (hActivities : ∀ c f, 0 < activities c f)
    (activity : G.edgeSet → ℝ) (hAct : ∀ e, 0 < activity e)
    (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (hInject : Function.Injective edge) (i : Fin n) :
    let e := edge i
    let p := marginal (edgeConflict G) activity S e
    let m := fun c => marginal (edgeConflict G) (activities c) (U c) e
    let w := historyMatchingMass (edgeConflict G) activity S
    let A := fun M => realRoundMass G U activities edge M
    let R := orderedRevealMask edge
    let post := fun M (x : CompetingOutcome G U n) =>
      marginal (edgeConflict G) activity (revealedSupport G S M (R x.2) (M \ R x.2)) e
    let numerator := ∑ M : ↥(matchings (edgeConflict G) S), w M*
      ∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x*post M.val x else 0
    let survival := ∑ M : ↥(matchings (edgeConflict G) S), w M*
      ∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x else 0
    let extended := ∑ M : ↥(matchings (edgeConflict G) S), w M*
      ∑ x, A M.val x*realRevealedPosterior G activity S M.val (R x.2) e
    extended = p*competitorWin univ m+numerator ∧
    survival = (1-p)*(1-competitorHit univ m) := by
  intro e p m w A R post numerator survival extended
  let T := matchings (edgeConflict G) S
  have hSample : (∑ M : ↥T, if e ∈ M.val then w M else 0) = p := by
    let Z := partition (edgeConflict G) activity S
    change (∑ M ∈ T.attach, if e ∈ M.val then weight activity M.val / Z else 0) = _
    rw [sum_normalized_weight_filter T activity (fun M => e ∈ M) Z]
    rfl
  have hNorm : ∑ M : ↥T, w M = 1 := historyMatchingMass_sum _ _ hAct S
  have hOther : (∑ M : ↥T, if e ∉ M.val then w M else 0) = 1-p := by
    have hTerm (M : ↥T) : (if e ∉ M.val then w M else 0) = w M-(if e ∈ M.val then w M else 0) := by
      by_cases h : e ∈ M.val <;> simp [h]
    simp_rw [hTerm,sum_sub_distrib,hNorm,hSample]
  have hBit (M : Finset G.edgeSet) (x : CompetingOutcome G U n) :
      e ∈ R x.2 ↔ x.2 i = true := orderedRevealMask_membership_iff edge hInject x.2 i
  have hReal (M : Finset G.edgeSet) (x : CompetingOutcome G U n) :
      A M x*realRevealedPosterior G activity S M (R x.2) e =
        (if e ∈ M ∧ x.2 i = true then A M x else 0)+
        (if e ∉ M ∧ x.2 i = false then A M x*post M x else 0) := by
    rw [real_posterior_split]
    have hFalse : e ∉ R x.2 ↔ x.2 i = false := by
      rw [hBit M x]
      cases x.2 i <;> simp
    simp only [hFalse]
    simp only [mem_inter,hBit M x,mul_add,mul_ite,mul_one,mul_zero,post]
  have hForced (M : ↥T) :
      (∑ x, if e ∈ M.val ∧ x.2 i = true then A M.val x else 0) =
        if e ∈ M.val then competitorWin univ m else 0 := by
    by_cases h : e ∈ M.val
    · simp only [h,true_and,ite_true]
      have hMass := real_round_bit_mass G U activities hActivities edge M.val i true
      have he' : edge i ∈ M.val := h
      simpa only [he',decide_true,revealChance,ite_true,bernoulliMass] using hMass
    · simp [h]
  have hSurv (M : ↥T) :
      (∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x else 0) =
        if e ∉ M.val then 1-competitorHit univ m else 0 := by
    by_cases h : e ∈ M.val
    · simp [h]
    · simp only [h,not_false_eq_true,true_and,ite_true]
      have hMass := real_round_bit_mass G U activities hActivities edge M.val i false
      have he' : edge i ∉ M.val := h
      simpa only [he',decide_false,revealChance,Bool.false_eq_true,ite_false,bernoulliMass] using hMass
  constructor
  · change (∑ M : ↥T, w M*∑ x, A M.val x*realRevealedPosterior G activity S M.val (R x.2) e) = _
    simp_rw [hReal,sum_add_distrib,hForced,mul_add,sum_add_distrib]
    change (∑ M : ↥T, w M*(if e ∈ M.val then competitorWin univ m else 0))+numerator = _
    have hScale (M : ↥T) : w M*(if e ∈ M.val then competitorWin univ m else 0) =
        (if e ∈ M.val then w M else 0)*competitorWin univ m := by
      by_cases h : e ∈ M.val <;> simp [h]
    simp_rw [hScale,← sum_mul,hSample]
  · change (∑ M : ↥T, w M*∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x else 0) = _
    simp_rw [hSurv]
    have hScale (M : ↥T) : w M*(if e ∉ M.val then 1-competitorHit univ m else 0) =
        (if e ∉ M.val then w M else 0)*(1-competitorHit univ m) := by
      by_cases h : e ∈ M.val <;> simp [h]
    simp_rw [hScale,← sum_mul,hOther]


private theorem round_marginal_mem_interval (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ f, 0 ≤ activity f) (S : Finset G.edgeSet) (e : G.edgeSet) :
    marginal (edgeConflict G) activity S e ∈ Set.Icc (0:ℝ) 1 := by
  unfold marginal
  have h := partition_pos (edgeConflict G) activity S hAct
  refine ⟨div_nonneg (sum_nonneg fun _ _ => prod_nonneg (fun f _ => hAct f)) h.le,?_⟩
  exact (div_le_one h).mpr (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg (fun f _ => hAct f)))

/-- The real marginal conditioned on the queried edge having
survived the round. -/
noncomputable def realConditionedMarginal (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activities : C → G.edgeSet → ℝ) (activity : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (i : Fin n) : ℝ :=
  let e := edge i
  let w := historyMatchingMass (edgeConflict G) activity S
  let A := fun M => realRoundMass G U activities edge M
  let post := fun M (x : CompetingOutcome G U n) =>
    marginal (edgeConflict G) activity (revealedSupport G S M (orderedRevealMask edge x.2)
      (M \ orderedRevealMask edge x.2)) e
  (∑ M : ↥(matchings (edgeConflict G) S), w M*
    ∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x*post M.val x else 0) /
  (∑ M : ↥(matchings (edgeConflict G) S), w M*
    ∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x else 0)

/-- The conditional posterior comparison of Lemma 6.2 with
explicit quantitative parameters. It applies once the
fixed-sample error is supplied by the reveal coupling. -/
theorem realConditionedMarginal_error
    (G : SimpleGraph V) (U : C → Finset G.edgeSet)
    (activities : C → G.edgeSet → ℝ) (hActivities : ∀ c f, 0 < activities c f)
    (activity : G.edgeSet → ℝ) (hAct : ∀ f, 0 < activity f)
    (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (hInject : Function.Injective edge)
    (i : Fin n) (he : edge i ∈ S) (K τ : ℝ) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hS : IncidentActivityBound G activity S K) :
    let e := edge i
    let p := marginal (edgeConflict G) activity S e
    let m := fun c => marginal (edgeConflict G) (activities c) (U c) e
    let b := |(∑ c, m c)-1|+∑ c, (m c)^2
    let a := τ+activity e+τ*(1+K)^2
    b+p < Real.exp (-1) →
    (∀ M ∈ matchings (edgeConflict G) S,
      |(∑ x, realRoundMass G U activities edge M x*
          realRevealedPosterior G activity S M (orderedRevealMask edge x.2) e)-
        (∑ y, (∏ j, bernoulliMass (1-Real.exp (-1)) (y j))*
          revealedPosterior (edgeConflict G) activity S (orderedRevealMask edge y) M e)| ≤
        if e ∈ M then τ+activity e else τ*activity e) →
    |realConditionedMarginal G U activities activity S edge i-p| ≤
      p*(a+2*b+p)/(Real.exp (-1)-b-p) := by
  intro e p m b a hSmall hCmp
  let P := (1-p)*(1-competitorHit univ m)
  let w := historyMatchingMass (edgeConflict G) activity S
  let A := fun M => realRoundMass G U activities edge M
  let post := fun M (x : CompetingOutcome G U n) =>
    marginal (edgeConflict G) activity (revealedSupport G S M (orderedRevealMask edge x.2)
      (M \ orderedRevealMask edge x.2)) e
  let numerator := ∑ M : ↥(matchings (edgeConflict G) S), w M*
    ∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x*post M.val x else 0
  let extended := ∑ M : ↥(matchings (edgeConflict G) S), w M*
    ∑ x, A M.val x*realRevealedPosterior G activity S M.val (orderedRevealMask edge x.2) e
  obtain ⟨hExt,hSurv⟩ := real_round_survival_decomposition G U activities hActivities activity hAct
    S edge hInject i
  change extended = p*competitorWin univ m+numerator at hExt
  have hp := round_marginal_mem_interval G activity (fun f => (hAct f).le) S e
  have hm (c : C) (_ : c ∈ (univ : Finset C)) :=
    round_marginal_mem_interval G (activities c) (fun f => (hActivities c f).le) (U c) e
  have hA : 0 ≤ a := add_nonneg (add_nonneg hτ (hAct e).le) (mul_nonneg hτ (sq_nonneg _))
  have hHit : |competitorHit univ m-(1-Real.exp (-1))| ≤ b :=
    competitor_hit_approx univ m hm
  have hHitLower := (abs_le.mp hHit).2
  have hP₁ : 0 < 1-p := by
    have hB : 0 ≤ b := (abs_nonneg _).trans hHit
    have hExp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith only [hSmall,hB,hExp]
  have hP₂ : 0 < 1-competitorHit univ m := by linarith only [hHitLower,hSmall,hp.1]
  have hP : 0 < P := mul_pos hP₁ hP₂
  have hExtended : |extended-p| ≤ a*p :=
    real_round_extended_error G U activities activity hAct S edge e he K τ τ hK hτ hS hCmp
  have hDecomp : extended = p*competitorWin univ m+P*(numerator/P) := by
    rw [hExt]
    field_simp [hP.ne']
  have hResult := conditional_posterior_error_of_competitors univ m hm p (numerator/P) extended a hp hA
    hSmall hDecomp hExtended
  let survival := ∑ M : ↥(matchings (edgeConflict G) S), w M*
    ∑ x, if e ∉ M.val ∧ x.2 i = false then A M.val x else 0
  change survival = P at hSurv
  change |numerator/survival-p| ≤ _
  rw [hSurv]
  exact hResult


omit [DecidableEq V] [Fintype C] [DecidableEq C] in
/-- A relative posterior estimate for a complete real round under
local competing-mass and activity bounds. This assembles the
coupling, perturbation and survival normalization. -/
theorem exists_realConditionedMarginal_relative
    (K L η : ℝ) (hK : 0 < K) (hL : 1 ≤ L) (hη : 0 < η) :
    ∃ r : ℕ, ∃ δ > (0:ℝ), ∃ b > (0:ℝ),
    ∀ (V : Type u) (C : Type v) [DecidableEq V] [Fintype C] [DecidableEq C] (n : ℕ)
      (G : SimpleGraph V) (U : C → Finset G.edgeSet) (activities : C → G.edgeSet → ℝ) (_hActivities : ∀ c f, 0 < activities c f)
      (activity : G.edgeSet → ℝ) (_hAct : ∀ f, 0 < activity f)
      (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (_hInject : Function.Injective edge)
      (i : Fin n) (_he : edge i ∈ S),
      (∀ f ∈ S, ∃ j, edge j = f) → IncidentActivityBound G activity S K →
      (∀ f ∈ S, activity f ≤ b) →
      (∀ f ∈ S, (∃ v ∈ (edge i).val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) →
        (∑ c, activities c f) ≤ L ∧ (∀ c, activities c f ≤ b) ∧
        |(∑ c, marginal (edgeConflict G) (activities c) (U c) f)-1| ≤ δ) →
      let p := marginal (edgeConflict G) activity S (edge i)
      |realConditionedMarginal G U activities activity S edge i-p| ≤ η*p := by
  let c := Real.exp (-1)
  have hc : 0 < c := Real.exp_pos _
  have hc₁ : c ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  let J := 1+(1+K)^2
  have hJ : 0 < J := by dsimp [J]; positivity
  let τ := η*c/(8*J)
  have hτ : 0 < τ := div_pos (mul_pos hη hc) (by positivity)
  obtain ⟨r,δ₀,hδ₀,b₀,hb₀,hComparison⟩ :=
    exists_roundRevealPosterior_comparison.{u,v} K L τ hK hL hτ
  let d := min (c/16) (η*c/64)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  let δ := min δ₀ d
  let b := min b₀ d
  refine ⟨r,δ,lt_min hδ₀ hd,b,lt_min hb₀ hd,?_⟩
  intro V C _ _ _ n G U activities hActivities activity hAct S edge hInject i he hCover hS hEach hLocal p
  let e := edge i
  let m := fun j => marginal (edgeConflict G) (activities j) (U j) e
  let E := |(∑ j, m j)-1|+∑ j, (m j)^2
  have hSx : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hp := round_marginal_mem_interval G activity (fun f => (hAct f).le) S e
  have hd₁ : d ≤ c/16 := min_le_left _ _
  have hd₂ : d ≤ η*c/64 := min_le_right _ _
  have hP : p ≤ d :=
    (marginal_le_activity hSx activity (fun f => (hAct f).le) S e).trans
      ((hEach e he).trans (min_le_right _ _))
  have hActSmall : activity e ≤ d := (hEach e he).trans (min_le_right _ _)
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf a b => exact ⟨a,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  obtain ⟨_,hEachC,hMass⟩ := hLocal e he ⟨v,hv,v,hv,by simp⟩
  have hMass' : |(∑ j, m j)-1| ≤ d := hMass.trans (min_le_right _ _)
  have hTotal : ∑ j, m j ≤ 2 := by
    linarith only [(abs_le.mp hMass').2,hd₁,hc₁]
  have hSquares : ∑ j, (m j)^2 ≤ 2*d := by
    calc
      _ ≤ ∑ j, d*m j := by
        apply sum_le_sum
        intro j _
        have hj := (round_marginal_mem_interval G (activities j) (fun f => (hActivities j f).le) (U j) e).1
        have hCap := (marginal_le_activity hSx (activities j) (fun f => (hActivities j f).le) (U j) e).trans
          ((hEachC j).trans (min_le_right _ _))
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hCap hj
      _ ≤ 2*d := by
        rw [← mul_sum,mul_comm 2 d]
        exact mul_le_mul_of_nonneg_left hTotal hd.le
  have hE : E ≤ 3*d := by dsimp [E]; linarith only [hMass',hSquares]
  have hSmall : E+p < c := by linarith only [hE,hP,hd₁,hc]
  have hBound := realConditionedMarginal_error G U activities hActivities activity hAct S edge hInject
    i he K τ hK.le hτ.le hS hSmall
    (hComparison V C n G U activities hActivities activity (fun f => (hAct f).le) S edge hInject e he hCover hS
      (fun f hf => (hEach f hf).trans (min_le_left _ _))
      (fun f hf hNear => by
        obtain ⟨hSum,hCap,hMu⟩ := hLocal f hf hNear
        exact ⟨hSum,fun j => (hCap j).trans (min_le_left _ _),hMu.trans (min_le_left _ _)⟩))
  refine hBound.trans ?_
  have hDen : 0 < c-E-p := by linarith only [hSmall]
  apply (div_le_iff₀ hDen).mpr
  have hτJ : τ*J = η*c/8 := by dsimp [τ]; field_simp
  have hNumerator : τ+activity e+τ*(1+K)^2+2*E+p ≤ η*(c-E-p) := by
    change τ*(1+(1+K)^2) = _ at hτJ
    have hScale := mul_le_mul_of_nonneg_left (by linarith only [hE,hP,hd₁] : E+p ≤ c/4) hη.le
    nlinarith only [hτJ,hActSmall,hE,hP,hd₂,hScale,hη,hc]
  nlinarith only [mul_le_mul_of_nonneg_left hNumerator hp.1]

end FixedSample

end OverfullWork.Kahn
