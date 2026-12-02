module

public import OverfullWork.KahnSpatialMixing

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The vacancy recurrence unfolded to depth `r`, with vacancy one
at the boundary of the truncated tree of vertex deletions. -/
noncomputable def truncatedVacancy (G : SimpleGraph V) (activity : G.edgeSet → ℝ) :
    ℕ → Finset G.edgeSet → V → ℝ
  | 0, _, _ => 1
  | r+1, U, v => 1/(1+∑ e ∈ incidentEdges G U v, activity e *
      truncatedVacancy G activity r (deleteVertexEdges G U v) (oppositeEndpoint G e v))

theorem truncatedVacancy_bounds (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (r : ℕ) (U : Finset G.edgeSet) (v : V) :
    0 < truncatedVacancy G activity r U v ∧ truncatedVacancy G activity r U v ≤ 1 := by
  induction r generalizing U v with
  | zero => simp [truncatedVacancy]
  | succ r ih =>
    rw [truncatedVacancy]
    let S := ∑ e ∈ incidentEdges G U v, activity e *
      truncatedVacancy G activity r (deleteVertexEdges G U v) (oppositeEndpoint G e v)
    have hS : 0 ≤ S := sum_nonneg fun e _ => mul_nonneg (hAct e) (ih _ _).1.le
    change 0 < 1/(1+S) ∧ 1/(1+S) ≤ 1
    have hD : 0 < 1+S := by positivity
    exact ⟨div_pos zero_lt_one hD,(div_le_one hD).mpr (by linarith only [hS])⟩

/-- A uniform estimate for truncating the deletion tree. The same
relative contraction as in Lemma 4.4 applies to the boundary error. -/
theorem truncatedVacancy_relative (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (K : ℝ) (hK : 0 ≤ K)
    (r : ℕ) (U : Finset G.edgeSet) (v : V) (hU : IncidentActivityBound G activity U K) :
    let F := 1+K*(K/(1+K))^r
    truncatedVacancy G activity r U v ≤ F*vacancy G activity U v ∧
      vacancy G activity U v ≤ F*truncatedVacancy G activity r U v := by
  induction r generalizing U v with
  | zero =>
    simp only [pow_zero,mul_one,truncatedVacancy]
    constructor
    · rw [vacancy_recurrence G activity hAct,mul_one_div]
      let S := ∑ e ∈ incidentEdges G U v, activity e *
        vacancy G activity (deleteVertexEdges G U v) (oppositeEndpoint G e v)
      have hS : 0 ≤ S := sum_nonneg fun e _ => mul_nonneg (hAct e) (vacancy_pos G activity hAct _ _).le
      have hu : S ≤ K := by
        refine (sum_le_sum (fun e _ => ?_)).trans (hU v)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (vacancy_le_one G activity hAct _ _) (hAct e)
      exact (le_div_iff₀ (show 0 < 1+S by positivity)).mpr (by linarith only [hu])
    · exact (vacancy_le_one G activity hAct U v).trans (by linarith only [hK])
  | succ r ih =>
    let A := incidentEdges G U v
    let X (e : G.edgeSet) := truncatedVacancy G activity r (deleteVertexEdges G U v) (oppositeEndpoint G e v)
    let Y (e : G.edgeSet) := vacancy G activity (deleteVertexEdges G U v) (oppositeEndpoint G e v)
    let a := ∑ e ∈ A, activity e*X e
    let b := ∑ e ∈ A, activity e*Y e
    let δ := K*(K/(1+K))^r
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have ha : 0 ≤ a := sum_nonneg fun _ _ => mul_nonneg (hAct _) (truncatedVacancy_bounds G activity hAct _ _ _).1.le
    have hb : 0 ≤ b := sum_nonneg fun _ _ => mul_nonneg (hAct _) (vacancy_pos G activity hAct _ _).le
    have haK : a ≤ K := by
      refine (sum_le_sum (fun e _ => ?_)).trans (hU v)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (truncatedVacancy_bounds G activity hAct _ _ _).2 (hAct e)
    have hbK : b ≤ K := by
      refine (sum_le_sum (fun e _ => ?_)).trans (hU v)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (vacancy_le_one G activity hAct _ _) (hAct e)
    have hEach (e : G.edgeSet) : X e ≤ (1+δ)*Y e ∧ Y e ≤ (1+δ)*X e :=
      ih _ _ (incidentActivityBound_delete G activity hAct U K hU v)
    have hab : b ≤ (1+δ)*a := by
      dsimp only [a,b]
      rw [mul_sum]
      exact sum_le_sum fun e _ => (mul_le_mul_of_nonneg_left (hEach e).2 (hAct e)).trans_eq (by ring)
    have hba : a ≤ (1+δ)*b := by
      dsimp only [a,b]
      rw [mul_sum]
      exact sum_le_sum fun e _ => (mul_le_mul_of_nonneg_left (hEach e).1 (hAct e)).trans_eq (by ring)
    rw [truncatedVacancy,vacancy_recurrence G activity hAct U v]
    have hPower : K*(K/(1+K))^(r+1) = δ*(K/(1+K)) := by rw [pow_succ]; ring
    simpa only [hPower] using
      And.intro (odds_contraction hK hδ ha haK hb hab) (odds_contraction hK hδ hb hbK ha hba)

/-- The absolute error of truncating the vacancy recurrence. -/
theorem truncatedVacancy_error (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (K : ℝ) (hK : 0 ≤ K)
    (r : ℕ) (U : Finset G.edgeSet) (v : V) (hU : IncidentActivityBound G activity U K) :
    |vacancy G activity U v-truncatedVacancy G activity r U v| ≤ K*(K/(1+K))^r := by
  obtain ⟨h₁,h₂⟩ := truncatedVacancy_relative G activity hAct K hK r U v hU
  let δ := K*(K/(1+K))^r
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hX := mul_le_mul_of_nonneg_left (truncatedVacancy_bounds G activity hAct r U v).2 hδ
  have hY := mul_le_mul_of_nonneg_left (vacancy_le_one G activity hAct U v) hδ
  change _ ≤ δ
  apply abs_le.mpr
  change _ ≤ (1+δ)*vacancy G activity U v at h₁
  change _ ≤ (1+δ)*truncatedVacancy G activity r U v at h₂
  constructor <;> nlinarith only [h₁,h₂,hX,hY]


/-- The cost of local support discrepancies propagated along walks.
Each step multiplies the downstream contribution by its edge activity. -/
noncomputable def walkInfluence (G : SimpleGraph V) (S : Finset G.edgeSet)
    (activity d : G.edgeSet → ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | r+1, v => ∑ e ∈ incidentEdges G S v, activity e *
      (d e+walkInfluence G S activity d r (oppositeEndpoint G e v))

theorem walkInfluence_nonneg (G : SimpleGraph V) (S : Finset G.edgeSet)
    (activity d : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e) (hd : ∀ e, 0 ≤ d e)
    (r : ℕ) (v : V) : 0 ≤ walkInfluence G S activity d r v := by
  induction r generalizing v with
  | zero => simp [walkInfluence]
  | succ r ih =>
    rw [walkInfluence]
    exact sum_nonneg fun e _ => mul_nonneg (hAct e) (add_nonneg (hd e) (ih _))

private theorem reciprocal_difference_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |1/(1+a)-1/(1+b)| ≤ |a-b| := by
  have hA : 0 < 1+a := by positivity
  have hB : 0 < 1+b := by positivity
  have hEq : 1/(1+a)-1/(1+b) = (b-a)/((1+a)*(1+b)) := by
    field_simp
    ring
  rw [hEq,abs_div,abs_sub_comm b a,abs_of_nonneg (mul_nonneg hA.le hB.le)]
  exact (div_le_iff₀ (mul_pos hA hB)).mpr (by
    have hOne : 1 ≤ (1+a)*(1+b) := by nlinarith only [ha,hb,mul_nonneg ha hb]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (abs_nonneg (a-b)))

private theorem sum_incident_extend (G : SimpleGraph V) {U S : Finset G.edgeSet}
    (hU : U ⊆ S) (v : V) (f : G.edgeSet → ℝ) :
    ∑ e ∈ incidentEdges G U v, f e = ∑ e ∈ incidentEdges G S v, if e ∈ U then f e else 0 := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [incidentEdges,mem_filter]
  tauto

/-- Weighted local discrepancies bound the change in the truncated
vacancy. The walk bound keeps all extensions in the common host, so
it also pays for every path of distinct vertices in either support. -/
theorem truncatedVacancy_perturbation (G : SimpleGraph V) (S : Finset G.edgeSet)
    (activity d : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e) (hd : ∀ e, 0 ≤ d e)
    (r : ℕ) (v : V) (U W : Finset G.edgeSet) (hUS : U ⊆ S) (hWS : W ⊆ S)
    (hDiff : ∀ e ∈ S, (e ∈ U ↔ e ∈ W) ∨ 1 ≤ d e) :
    |truncatedVacancy G activity r U v-truncatedVacancy G activity r W v| ≤
      walkInfluence G S activity d r v := by
  induction r generalizing v U W with
  | zero => simp [truncatedVacancy,walkInfluence]
  | succ r ih =>
    rw [truncatedVacancy,truncatedVacancy,walkInfluence]
    let X (e : G.edgeSet) := truncatedVacancy G activity r (deleteVertexEdges G U v) (oppositeEndpoint G e v)
    let Y (e : G.edgeSet) := truncatedVacancy G activity r (deleteVertexEdges G W v) (oppositeEndpoint G e v)
    have hX (e : G.edgeSet) : 0 ≤ X e ∧ X e ≤ 1 := by
      have h := truncatedVacancy_bounds G activity hAct r (deleteVertexEdges G U v) (oppositeEndpoint G e v)
      exact ⟨h.1.le,h.2⟩
    have hY (e : G.edgeSet) : 0 ≤ Y e ∧ Y e ≤ 1 := by
      have h := truncatedVacancy_bounds G activity hAct r (deleteVertexEdges G W v) (oppositeEndpoint G e v)
      exact ⟨h.1.le,h.2⟩
    refine (reciprocal_difference_le
      (sum_nonneg fun e _ => mul_nonneg (hAct e) (hX e).1)
      (sum_nonneg fun e _ => mul_nonneg (hAct e) (hY e).1)).trans ?_
    have hChild (e : G.edgeSet) : |X e-Y e| ≤ walkInfluence G S activity d r (oppositeEndpoint G e v) := by
      apply ih _ _ _ ((filter_subset _ _).trans hUS) ((filter_subset _ _).trans hWS)
      intro f hf
      rcases hDiff f hf with h | h
      · exact Or.inl (by simp only [mem_filter,h])
      · exact Or.inr h
    rw [sum_incident_extend G hUS v, sum_incident_extend G hWS v,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    have hCost : 0 ≤ walkInfluence G S activity d r (oppositeEndpoint G e v) :=
      walkInfluence_nonneg G S activity d hAct hd _ _
    have heS : e ∈ S := (mem_filter.mp he).1
    have hScalar :
        |(if e ∈ U then X e else 0)-(if e ∈ W then Y e else 0)| ≤
          d e+walkInfluence G S activity d r (oppositeEndpoint G e v) := by
      by_cases hu : e ∈ U <;> by_cases hw : e ∈ W
      · simp only [hu,hw,ite_true]
        exact (hChild e).trans (by linarith only [hd e])
      · have h := (hDiff e heS).resolve_left (fun h => hw (h.mp hu))
        simp only [hu,hw,ite_true,ite_false,sub_zero,abs_of_nonneg (hX e).1]
        linarith only [(hX e).2,h,hCost]
      · have h := (hDiff e heS).resolve_left (fun h => hu (h.mpr hw))
        simp only [hu,hw,ite_true,ite_false,zero_sub,abs_neg,abs_of_nonneg (hY e).1]
        linarith only [(hY e).2,h,hCost]
      · simp only [hu,hw,ite_false,sub_self,abs_zero]
        exact add_nonneg (hd e) hCost
    change |(if e ∈ U then activity e*X e else 0)-(if e ∈ W then activity e*Y e else 0)| ≤ _
    have hMul (P : Prop) [Decidable P] (z : ℝ) :
        (if P then activity e*z else 0) = activity e*(if P then z else 0) := by
      by_cases h : P <;> simp [h]
    rw [hMul (e ∈ U),hMul (e ∈ W),← mul_sub,abs_mul,abs_of_nonneg (hAct e)]
    exact mul_le_mul_of_nonneg_left hScalar (hAct e)


private theorem support_agreement_delete (G : SimpleGraph V)
    (S U W : Finset G.edgeSet) (d : G.edgeSet → ℝ) (v : V)
    (hDiff : ∀ e ∈ S, (e ∈ U ↔ e ∈ W) ∨ 1 ≤ d e) :
    ∀ e ∈ S, (e ∈ deleteVertexEdges G U v ↔ e ∈ deleteVertexEdges G W v) ∨ 1 ≤ d e := by
  intro e he
  rcases hDiff e he with h | h
  · exact Or.inl (by simp only [deleteVertexEdges,mem_filter,h])
  · exact Or.inr h

/-- A truncation error and a weighted local influence bound control
the actual vacancy difference. -/
theorem vacancy_perturbation (G : SimpleGraph V) (S : Finset G.edgeSet)
    (activity d : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e) (hd : ∀ e, 0 ≤ d e)
    (K : ℝ) (hK : 0 ≤ K) (hS : IncidentActivityBound G activity S K)
    (r : ℕ) (v : V) (U W : Finset G.edgeSet) (hUS : U ⊆ S) (hWS : W ⊆ S)
    (hDiff : ∀ e ∈ S, (e ∈ U ↔ e ∈ W) ∨ 1 ≤ d e) :
    |vacancy G activity U v-vacancy G activity W v| ≤
      2*(K*(K/(1+K))^r)+walkInfluence G S activity d r v := by
  have hU := truncatedVacancy_error G activity hAct K hK r U v
    (incidentActivityBound_mono G activity hAct S U K hS hUS)
  have hW := truncatedVacancy_error G activity hAct K hK r W v
    (incidentActivityBound_mono G activity hAct S W K hS hWS)
  have hMiddle := truncatedVacancy_perturbation G S activity d hAct hd r v U W hUS hWS hDiff
  have h₁ := abs_sub_le (vacancy G activity U v) (truncatedVacancy G activity r U v) (vacancy G activity W v)
  have h₂ := abs_sub_le (truncatedVacancy G activity r U v) (truncatedVacancy G activity r W v) (vacancy G activity W v)
  rw [abs_sub_comm (truncatedVacancy G activity r W v) (vacancy G activity W v)] at h₂
  linarith only [hU,hW,hMiddle,h₁,h₂]

private theorem abs_product_difference_le {x y z w : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    |x*y-z*w| ≤ |x-z|+|y-w| := by
  rw [show x*y-z*w = (x-z)*w+x*(y-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hw]
  exact add_le_add
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (abs_nonneg (x-z)))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hX (abs_nonneg (y-w)))

private theorem marginal_eq_zero_of_absent (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (e : G.edgeSet) (he : e ∉ U) :
    marginal (edgeConflict G) activity U e = 0 := by
  have h : (matchings (edgeConflict G) U).filter (fun M => e ∈ M) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro M hM
    obtain ⟨hMatch,heM⟩ := mem_filter.mp hM
    exact he ((mem_matchings.mp hMatch).1 heM)
  simp [marginal,h]

private theorem marginal_nonnegative (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet) (e : G.edgeSet) :
    0 ≤ marginal (edgeConflict G) activity U e := by
  unfold marginal
  exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => hAct f)
    (partition_pos _ _ _ hAct).le

/-- Perturbation bound for the marginal of an edge, including when
the edge is present in only one support. The first term charges a
change in its own availability; the other terms pay for the influence
of support changes propagated to its two endpoints. -/
theorem marginal_perturbation (G : SimpleGraph V) (S : Finset G.edgeSet)
    (activity d : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e) (hd : ∀ e, 0 ≤ d e)
    (K : ℝ) (hK : 0 ≤ K) (hS : IncidentActivityBound G activity S K)
    (r : ℕ) (U W : Finset G.edgeSet) (hUS : U ⊆ S) (hWS : W ⊆ S)
    (hDiff : ∀ e ∈ S, (e ∈ U ↔ e ∈ W) ∨ 1 ≤ d e)
    (e : G.edgeSet) (he : e ∈ S) (v : V) (hv : v ∈ e.val) :
    |marginal (edgeConflict G) activity U e-marginal (edgeConflict G) activity W e| ≤
      activity e*(d e+4*(K*(K/(1+K))^r)+walkInfluence G S activity d r v+
        walkInfluence G S activity d r (Sym2.Mem.other hv)) := by
  let w := Sym2.Mem.other hv
  let δ := K*(K/(1+K))^r
  let I := walkInfluence G S activity d r
  change _ ≤ activity e*(d e+4*δ+I v+I w)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hI (x : V) : 0 ≤ I x := walkInfluence_nonneg G S activity d hAct hd _ _
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hOne (T : Finset G.edgeSet) (h : 1 ≤ d e) :
      |marginal (edgeConflict G) activity T e| ≤ activity e*(d e+4*δ+I v+I w) := by
    rw [abs_of_nonneg (marginal_nonnegative G activity hAct T e)]
    refine (marginal_le_activity hSymm activity hAct T e).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (by linarith only [h,hδ,hI v,hI w] : 1 ≤ d e+4*δ+I v+I w) (hAct e)
  by_cases hu : e ∈ U <;> by_cases hw : e ∈ W
  · rw [marginal_eq_vacancy_product G activity hAct U e hu v hv,
      marginal_eq_vacancy_product G activity hAct W e hw v hv,← mul_sub,abs_mul,
      abs_of_nonneg (hAct e)]
    apply mul_le_mul_of_nonneg_left _ (hAct e)
    have hFirst : |vacancy G activity U v-vacancy G activity W v| ≤ 2*δ+I v :=
      vacancy_perturbation G S activity d hAct hd K hK hS r v U W hUS hWS hDiff
    have hSecond : |vacancy G activity (deleteVertexEdges G U v) w-
        vacancy G activity (deleteVertexEdges G W v) w| ≤ 2*δ+I w :=
      vacancy_perturbation G S activity d hAct hd K hK hS r w _ _
        ((filter_subset _ _).trans hUS) ((filter_subset _ _).trans hWS)
        (support_agreement_delete G S U W d v hDiff)
    refine (abs_product_difference_le (vacancy_pos G activity hAct U v).le
      (vacancy_le_one G activity hAct U v)
      (vacancy_pos G activity hAct (deleteVertexEdges G W v) w).le
      (vacancy_le_one G activity hAct (deleteVertexEdges G W v) w)).trans ?_
    linarith only [hFirst,hSecond,hd e]
  · rw [marginal_eq_zero_of_absent G activity W e hw,sub_zero]
    exact hOne U ((hDiff e he).resolve_left (fun h => hw (h.mp hu)))
  · rw [marginal_eq_zero_of_absent G activity U e hu,zero_sub,abs_neg]
    exact hOne W ((hDiff e he).resolve_left (fun h => hu (h.mpr hw)))
  · rw [marginal_eq_zero_of_absent G activity U e hu,marginal_eq_zero_of_absent G activity W e hw,sub_self,abs_zero]
    exact mul_nonneg (hAct e) (by linarith only [hd e,hδ,hI v,hI w])


/-- Summing the weighted changes over a finite law commutes with
propagating their influence along walks. -/
theorem expected_walkInfluence {Ω : Type*} [Fintype Ω]
    (G : SimpleGraph V) (S : Finset G.edgeSet) (activity : G.edgeSet → ℝ)
    (d : Ω → G.edgeSet → ℝ) (q : Ω → ℝ) (r : ℕ) (v : V) :
    (∑ x, q x*walkInfluence G S activity (d x) r v) =
      walkInfluence G S activity (fun e => ∑ x, q x*d x e) r v := by
  induction r generalizing v with
  | zero => simp [walkInfluence]
  | succ r ih =>
    simp only [walkInfluence]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have h (x : Ω) :
        q x*(activity e*(d x e+walkInfluence G S activity (d x) r (oppositeEndpoint G e v))) =
          activity e*(q x*d x e+q x*walkInfluence G S activity (d x) r (oppositeEndpoint G e v)) := by ring
    simp_rw [h,← mul_sum,sum_add_distrib,ih]

/-- A uniform budget on the weighted local changes gives a geometric
bound on the total weighted influence to depth `r`. -/
theorem walkInfluence_le_of_local_budget (G : SimpleGraph V) (S : Finset G.edgeSet)
    (activity d : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e)
    (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hS : IncidentActivityBound G activity S K)
    (r : ℕ) (v : V)
    (hLocal : ∀ u, G.edist v u < r → (∑ e ∈ incidentEdges G S u, activity e*d e) ≤ B) :
    walkInfluence G S activity d r v ≤ B*∑ i ∈ range r, K^i := by
  induction r generalizing v with
  | zero => simp [walkInfluence]
  | succ r ih =>
    rw [walkInfluence]
    simp_rw [mul_add]
    rw [sum_add_distrib]
    have hSum : 0 ≤ ∑ i ∈ range r, K^i := sum_nonneg fun i _ => pow_nonneg hK i
    have hNear (e : G.edgeSet) (he : e ∈ incidentEdges G S v) (u : V)
        (hu : G.edist (oppositeEndpoint G e v) u < r) : G.edist v u < ((r+1:ℕ):ℕ∞) := by
      apply G.edist_triangle.trans_lt
      rw [edist_eq_one_iff_adj.mpr (adj_oppositeEndpoint G e v (mem_filter.mp he).2),
        Nat.cast_add,Nat.cast_one,add_comm (r:ℕ∞)]
      exact ENat.add_lt_add_of_le_of_lt (by simp) le_rfl hu
    have hChild : (∑ e ∈ incidentEdges G S v,
        activity e*walkInfluence G S activity d r (oppositeEndpoint G e v)) ≤
        K*(B*∑ i ∈ range r, K^i) := by
      calc
        _ ≤ ∑ e ∈ incidentEdges G S v, activity e*(B*∑ i ∈ range r, K^i) :=
          sum_le_sum fun e he => mul_le_mul_of_nonneg_left
            (ih _ (fun u hu => hLocal u (hNear e he u hu))) (hAct e)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hS v) (mul_nonneg hB hSum)
    have hGeo : (∑ i ∈ range (r+1), K^i) = 1+K*∑ i ∈ range r, K^i := by
      rw [sum_range_succ',mul_sum,pow_zero]
      simp_rw [pow_succ',add_comm]
    rw [hGeo]
    have hAt := hLocal v (by simp)
    nlinarith only [hAt,hChild]

/-- Expected marginal change under coupled supports. The error has
one term for the queried edge, a truncation term, and a local
discrepancy budget propagated along walks from its endpoints. -/
theorem expected_marginal_perturbation {Ω : Type*} [Fintype Ω]
    (G : SimpleGraph V) (S : Finset G.edgeSet) (activity : G.edgeSet → ℝ)
    (hAct : ∀ f, 0 ≤ activity f) (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hS : IncidentActivityBound G activity S K) (r : ℕ)
    (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hNorm : ∑ x, q x = 1)
    (U W : Ω → Finset G.edgeSet) (d : Ω → G.edgeSet → ℝ)
    (hd : ∀ x f, 0 ≤ d x f) (hUS : ∀ x, U x ⊆ S) (hWS : ∀ x, W x ⊆ S)
    (hDiff : ∀ x f, f ∈ S → (f ∈ U x ↔ f ∈ W x) ∨ 1 ≤ d x f)
    (e : G.edgeSet) (he : e ∈ S) (v : V) (hv : v ∈ e.val)
    (hLocal : ∀ root ∈ e.val, ∀ u, G.edist root u < r →
      (∑ f ∈ incidentEdges G S u, activity f*(∑ x, q x*d x f)) ≤ B) :
    (∑ x, q x*|marginal (edgeConflict G) activity (U x) e-
      marginal (edgeConflict G) activity (W x) e|) ≤
      activity e*((∑ x, q x*d x e)+4*(K*(K/(1+K))^r)+2*B*(∑ i ∈ range r, K^i)) := by
  let δ := K*(K/(1+K))^r
  let w := Sym2.Mem.other hv
  let D (f : G.edgeSet) := ∑ x, q x*d x f
  let I (x : Ω) (u : V) := walkInfluence G S activity (d x) r u
  have hWeighted (x : Ω) :
      q x*(activity e*(d x e+4*δ+I x v+I x w)) =
        activity e*(q x*d x e+q x*(4*δ)+q x*I x v+q x*I x w) := by ring
  change _ ≤ activity e*(D e+4*δ+2*B*(∑ i ∈ range r, K^i))
  calc
    _ ≤ ∑ x, q x*(activity e*(d x e+4*δ+I x v+I x w)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (marginal_perturbation G S activity (d x) hAct (hd x) K hK hS r (U x) (W x)
          (hUS x) (hWS x) (hDiff x) e he v hv) (hq x)
    _ ≤ _ := by
      simp_rw [hWeighted,← mul_sum,sum_add_distrib]
      rw [← sum_mul,hNorm,one_mul]
      apply mul_le_mul_of_nonneg_left _ (hAct e)
      have hFirst := expected_walkInfluence G S activity d q r v
      have hSecond := expected_walkInfluence G S activity d q r w
      change (∑ x, q x*I x v) = walkInfluence G S activity D r v at hFirst
      change (∑ x, q x*I x w) = walkInfluence G S activity D r w at hSecond
      rw [hFirst,hSecond]
      have hV := walkInfluence_le_of_local_budget G S activity D hAct K B hK hB hS r v (hLocal v hv)
      have hW := walkInfluence_le_of_local_budget G S activity D hAct K B hK hB hS r w
        (hLocal w (Sym2.other_mem hv))
      linarith only [hV,hW]

end OverfullWork.Kahn
