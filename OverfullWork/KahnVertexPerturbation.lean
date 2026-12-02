module

public import OverfullWork.KahnPerturbation

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Support after deleting all edges at the blocked vertices and
excluding the separately forbidden edges. -/
noncomputable def filteredRoundSupport (G : SimpleGraph V) (S H : Finset G.edgeSet)
    (blocked : V → Prop) : Finset G.edgeSet :=
  S.filter fun e => e ∉ H ∧ ∀ v ∈ e.val, ¬ blocked v

/-- Truncated vacancy at a free vertex, extended by zero at every
deleted vertex. Keeping the zero value lets us charge a deleted vertex
once per occurrence in the recurrence, independent of its degree. -/
noncomputable def maskedTruncatedVacancy (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (r : ℕ) (S H : Finset G.edgeSet) (blocked : V → Prop) (v : V) : ℝ :=
  if blocked v then 0 else truncatedVacancy G activity r (filteredRoundSupport G S H blocked) v

private theorem filteredRoundSupport_delete (G : SimpleGraph V) (S H : Finset G.edgeSet)
    (blocked : V → Prop) (v : V) :
    deleteVertexEdges G (filteredRoundSupport G S H blocked) v =
      filteredRoundSupport G (deleteVertexEdges G S v) H blocked := by
  ext e
  simp only [deleteVertexEdges,filteredRoundSupport,mem_filter]
  tauto

private theorem unblocked_edge_iff (G : SimpleGraph V) (e : G.edgeSet)
    (v : V) (hv : v ∈ e.val) (blocked : V → Prop) (h : ¬ blocked v) :
    (∀ w ∈ e.val, ¬ blocked w) ↔ ¬ blocked (oppositeEndpoint G e v) := by
  have hOther : oppositeEndpoint G e v = Sym2.Mem.other hv := by simp [oppositeEndpoint,hv]
  rw [hOther]
  constructor
  · exact fun h' => h' _ (Sym2.other_mem hv)
  · intro hw w hwe
    nth_rw 1 [← Sym2.other_spec hv] at hwe
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact h
    · exact hw

private theorem maskedTruncatedVacancy_recurrence (G : SimpleGraph V)
    (a : G.edgeSet → ℝ) (r : ℕ) (S H : Finset G.edgeSet)
    (blocked : V → Prop) (v : V) (hv : ¬ blocked v) :
    maskedTruncatedVacancy G a (r+1) S H blocked v =
      1/(1+∑ e ∈ incidentEdges G S v, a e *
        (if e ∈ H then 0 else
          maskedTruncatedVacancy G a r (deleteVertexEdges G S v) H blocked
            (oppositeEndpoint G e v))) := by
  rw [maskedTruncatedVacancy,ite_eq_right hv,truncatedVacancy,filteredRoundSupport_delete]
  congr 2
  have hFilter : incidentEdges G (filteredRoundSupport G S H blocked) v =
      (incidentEdges G S v).filter (fun e => e ∉ H ∧ ¬ blocked (oppositeEndpoint G e v)) := by
    ext e
    simp only [incidentEdges,filteredRoundSupport,mem_filter]
    by_cases he : v ∈ e.val
    · rw [unblocked_edge_iff G e v he blocked hv]
      simp only [he,and_true]
    · simp [he]
  rw [hFilter,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ H <;> by_cases hb : blocked (oppositeEndpoint G e v) <;>
    simp [he,hb,maskedTruncatedVacancy]

/-- The influence bound charges a vertex status change at that vertex,
and multiplies the cost of an edge ban by the activity of that edge. -/
noncomputable def vertexEdgeInfluence (G : SimpleGraph V) (cap : G.edgeSet → ℝ)
    (dV : V → ℝ) (dE : G.edgeSet → ℝ) : ℕ → Finset G.edgeSet → V → ℝ
  | 0, _, v => dV v
  | r+1, S, v => dV v + ∑ e ∈ incidentEdges G S v, cap e *
      (dE e + vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v))

theorem vertexEdgeInfluence_nonneg (G : SimpleGraph V) (cap dE : G.edgeSet → ℝ)
    (dV : V → ℝ) (hc : ∀ e, 0 ≤ cap e) (hV : ∀ v, 0 ≤ dV v) (hE : ∀ e, 0 ≤ dE e)
    (r : ℕ) (S : Finset G.edgeSet) (v : V) :
    0 ≤ vertexEdgeInfluence G cap dV dE r S v := by
  induction r generalizing S v with
  | zero => exact hV v
  | succ r ih =>
    rw [vertexEdgeInfluence]
    exact add_nonneg (hV v) (sum_nonneg fun e _ => mul_nonneg (hc e) (add_nonneg (hE e) (ih _ _)))

/-- The same deletion recurrence bounds finer supports and smaller
local costs. This permits all colors to use the host recurrence. -/
theorem vertexEdgeInfluence_mono (G : SimpleGraph V) (cap : G.edgeSet → ℝ)
    (dE dE' : G.edgeSet → ℝ) (dV dV' : V → ℝ)
    (hc : ∀ e, 0 ≤ cap e) (hV : ∀ v, dV v ≤ dV' v) (hE : ∀ e, dE e ≤ dE' e)
    (hV' : ∀ v, 0 ≤ dV' v) (hE' : ∀ e, 0 ≤ dE' e)
    (r : ℕ) (S S' : Finset G.edgeSet) (hS : S ⊆ S') (v : V) :
    vertexEdgeInfluence G cap dV dE r S v ≤ vertexEdgeInfluence G cap dV' dE' r S' v := by
  induction r generalizing S S' v with
  | zero => exact hV v
  | succ r ih =>
    rw [vertexEdgeInfluence,vertexEdgeInfluence]
    refine add_le_add (hV v) (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ hS) (fun e _ _ => mul_nonneg (hc e)
        (add_nonneg (hE' e) (vertexEdgeInfluence_nonneg G cap dE' dV' hc hV' hE' _ _ _)))))
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (add_le_add (hE e) (ih _ _ (filter_subset_filter _ hS) _)) (hc e)

/-- Charging all colors through a common deletion recurrence commutes
with summing their vertex and edge costs. -/
theorem sum_vertexEdgeInfluence {I : Type*} (G : SimpleGraph V) (Q : Finset I)
    (cap : G.edgeSet → ℝ) (dV : I → V → ℝ) (dE : I → G.edgeSet → ℝ)
    (r : ℕ) (S : Finset G.edgeSet) (v : V) :
    (∑ i ∈ Q, vertexEdgeInfluence G cap (dV i) (dE i) r S v) =
      vertexEdgeInfluence G cap (fun u => ∑ i ∈ Q, dV i u) (fun e => ∑ i ∈ Q, dE i e) r S v := by
  induction r generalizing S v with
  | zero => rfl
  | succ r ih =>
    simp only [vertexEdgeInfluence,sum_add_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← mul_sum,sum_add_distrib,ih]

/-- A local bound on charged vertices and banned edges gives the
finite geometric budget of the deletion recurrence. -/
theorem vertexEdgeInfluence_le_of_local_budget (G : SimpleGraph V) (cap dE : G.edgeSet → ℝ)
    (dV : V → ℝ) (hc : ∀ e, 0 ≤ cap e) (hE : ∀ e, 0 ≤ dE e)
    (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (r : ℕ) (S : Finset G.edgeSet)
    (hCap : IncidentActivityBound G cap S K)
    (hLocal : ∀ u, dV u + (∑ e ∈ incidentEdges G S u, cap e*dE e) ≤ B) (v : V) :
    vertexEdgeInfluence G cap dV dE r S v ≤ B*∑ k ∈ range (r+1), K^k := by
  induction r generalizing S v with
  | zero =>
    have hPay := hLocal v
    have hs : 0 ≤ ∑ e ∈ incidentEdges G S v, cap e*dE e :=
      sum_nonneg fun e _ => mul_nonneg (hc e) (hE e)
    simpa only [vertexEdgeInfluence,Nat.zero_add,sum_range_one,pow_zero,mul_one] using
      (show dV v ≤ B by linarith only [hPay,hs])
  | succ r ih =>
    rw [vertexEdgeInfluence]
    simp_rw [mul_add]
    rw [sum_add_distrib]
    let P := B*∑ k ∈ range (r+1), K^k
    have hP : 0 ≤ P := mul_nonneg hB (sum_nonneg fun k _ => pow_nonneg hK k)
    have hPay : (∑ e ∈ incidentEdges G S v, cap e*
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) ≤ K*P := by
      calc
        _ ≤ ∑ e ∈ incidentEdges G S v, cap e*P := by
          refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih (deleteVertexEdges G S v)
            (incidentActivityBound_delete G cap hc S K hCap v) (fun u => ?_)
            (oppositeEndpoint G e v)) (hc e)
          exact (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (filter_subset _ _)) (fun f _ _ => mul_nonneg (hc f) (hE f)))).trans
              (hLocal u)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hCap v) hP
    have hGeo : (∑ k ∈ range (r+1+1), K^k) = 1+K*∑ k ∈ range (r+1), K^k := by
      rw [sum_range_succ',mul_sum,pow_zero]
      simp_rw [pow_succ',add_comm]
    rw [hGeo]
    dsimp only [P] at hPay
    nlinarith only [hPay,hLocal v]

private theorem maskedTruncatedVacancy_bounds (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (r : ℕ) (S H : Finset G.edgeSet) (blocked : V → Prop) (v : V) :
    0 ≤ maskedTruncatedVacancy G a r S H blocked v ∧ maskedTruncatedVacancy G a r S H blocked v ≤ 1 := by
  unfold maskedTruncatedVacancy
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨(truncatedVacancy_bounds G a ha _ _ _).1.le,(truncatedVacancy_bounds G a ha _ _ _).2⟩

/-- Perturbation of the truncated vacancy, separating changes of
vertex status from changes of explicit edge availability. -/
theorem maskedTruncatedVacancy_perturbation (G : SimpleGraph V)
    (a cap dE : G.edgeSet → ℝ) (dV : V → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hcap : ∀ e, a e ≤ cap e)
    (hV : ∀ v, 0 ≤ dV v) (hE : ∀ e, 0 ≤ dE e)
    (H J : Finset G.edgeSet) (B C : V → Prop)
    (hVert : ∀ v, (B v ↔ C v) ∨ 1 ≤ dV v)
    (hEdge : ∀ e, (e ∈ H ↔ e ∈ J) ∨ 1 ≤ dE e)
    (r : ℕ) (S : Finset G.edgeSet) (v : V) :
    |maskedTruncatedVacancy G a r S H B v - maskedTruncatedVacancy G a r S J C v| ≤
      vertexEdgeInfluence G cap dV dE r S v := by
  have hc (e : G.edgeSet) := (ha e).trans (hcap e)
  have hBase (r : ℕ) (S : Finset G.edgeSet) (v : V) :
      dV v ≤ vertexEdgeInfluence G cap dV dE r S v := by
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [vertexEdgeInfluence]
      exact le_add_of_nonneg_right (sum_nonneg fun e _ =>
        mul_nonneg (hc e) (add_nonneg (hE e) (vertexEdgeInfluence_nonneg G cap dE dV hc hV hE _ _ _)))
  have hSmall (r : ℕ) (S : Finset G.edgeSet) (v : V) :
      |maskedTruncatedVacancy G a r S H B v - maskedTruncatedVacancy G a r S J C v| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := maskedTruncatedVacancy_bounds G a ha r S H B v
    obtain ⟨h₃,h₄⟩ := maskedTruncatedVacancy_bounds G a ha r S J C v
    exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
  induction r generalizing S v with
  | zero =>
    rcases hVert v with h | h
    · simp only [maskedTruncatedVacancy,h,truncatedVacancy,sub_self,abs_zero,vertexEdgeInfluence,hV]
    · exact (hSmall 0 S v).trans h
  | succ r ih =>
    rcases hVert v with h | h
    · by_cases hv : B v
      · simp only [maskedTruncatedVacancy,hv,h.mp hv,ite_true,sub_self,abs_zero]
        exact vertexEdgeInfluence_nonneg G cap dE dV hc hV hE _ _ _
      · have hw : ¬ C v := fun h' => hv (h.mpr h')
        rw [maskedTruncatedVacancy_recurrence G a r S H B v hv,
          maskedTruncatedVacancy_recurrence G a r S J C v hw,vertexEdgeInfluence]
        let X (e : G.edgeSet) := maskedTruncatedVacancy G a r (deleteVertexEdges G S v) H B (oppositeEndpoint G e v)
        let Y (e : G.edgeSet) := maskedTruncatedVacancy G a r (deleteVertexEdges G S v) J C (oppositeEndpoint G e v)
        let I (e : G.edgeSet) := vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)
        have hX (e : G.edgeSet) : 0 ≤ X e ∧ X e ≤ 1 := maskedTruncatedVacancy_bounds G a ha _ _ _ _ _
        have hY (e : G.edgeSet) : 0 ≤ Y e ∧ Y e ≤ 1 := maskedTruncatedVacancy_bounds G a ha _ _ _ _ _
        have hXI (e : G.edgeSet) : |X e-Y e| ≤ I e := ih _ _
        have hI (e : G.edgeSet) : 0 ≤ I e := vertexEdgeInfluence_nonneg G cap dE dV hc hV hE _ _ _
        change |1/(1+∑ e ∈ incidentEdges G S v, a e*(if e ∈ H then 0 else X e)) -
          1/(1+∑ e ∈ incidentEdges G S v, a e*(if e ∈ J then 0 else Y e))| ≤ _
        refine (reciprocal_difference_le
          (sum_nonneg fun e _ => mul_nonneg (ha e) (by split <;> first | exact le_rfl | exact (hX e).1))
          (sum_nonneg fun e _ => mul_nonneg (ha e) (by split <;> first | exact le_rfl | exact (hY e).1))).trans ?_
        rw [← sum_sub_distrib]
        refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)).trans
          (le_add_of_nonneg_left (hV v))
        rw [← mul_sub,abs_mul,abs_of_nonneg (ha e)]
        refine (mul_le_mul_of_nonneg_left ?_ (ha e)).trans
          (mul_le_mul_of_nonneg_right (hcap e) (add_nonneg (hE e) (hI e)))
        by_cases hH : e ∈ H <;> by_cases hJ : e ∈ J
        · simpa only [hH,hJ,ite_true,sub_self,abs_zero] using add_nonneg (hE e) (hI e)
        · have hh := (hEdge e).resolve_left (fun h => hJ (h.mp hH))
          simp only [hH,hJ,ite_true,ite_false,zero_sub,abs_neg,abs_of_nonneg (hY e).1]
          linarith only [(hY e).2,hh,hI e]
        · have hh := (hEdge e).resolve_left (fun h => hH (h.mpr hJ))
          simp only [hH,hJ,ite_true,ite_false,sub_zero,abs_of_nonneg (hX e).1]
          linarith only [(hX e).2,hh,hI e]
        · simp only [hH,hJ,ite_false]
          exact (hXI e).trans (le_add_of_nonneg_left (hE e))
    · exact (hSmall (r+1) S v).trans (h.trans (hBase (r+1) S v))

/-- The edge marginal formed from its two truncated deletion
recurrences, including zero for edges absent from the support. -/
noncomputable def truncatedMarginal (G : SimpleGraph V) (a : G.edgeSet → ℝ) (r : ℕ)
    (S : Finset G.edgeSet) (e : G.edgeSet) (v : V) : ℝ :=
  if e ∈ S then a e * (truncatedVacancy G a r S v *
    truncatedVacancy G a r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) else 0

theorem truncatedMarginal_bounds (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (r : ℕ) (S : Finset G.edgeSet) (e : G.edgeSet) (v : V) :
    0 ≤ truncatedMarginal G a r S e v ∧ truncatedMarginal G a r S e v ≤ a e := by
  unfold truncatedMarginal
  split
  · have h₁ := truncatedVacancy_bounds G a ha r S v
    have h₂ := truncatedVacancy_bounds G a ha r (deleteVertexEdges G S v) (oppositeEndpoint G e v)
    have h := mul_le_mul h₁.2 h₂.2 h₂.1.le zero_le_one
    exact ⟨mul_nonneg (ha e) (mul_nonneg h₁.1.le h₂.1.le),
      mul_le_of_le_one_right (ha e) (by simpa only [one_mul] using h)⟩
  · exact ⟨le_rfl,ha e⟩

/-- A truncated vacancy is a local observable of the host support.
No activity bound is required for this exact equality. -/
theorem truncatedVacancy_eq_of_agreeNear (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (r : ℕ) (S T : Finset G.edgeSet) (v : V) (hNear : AgreeNear G v r S T) :
    truncatedVacancy G a r S v = truncatedVacancy G a r T v := by
  induction r generalizing S T v with
  | zero => rfl
  | succ r ih =>
    have hInc : incidentEdges G S v = incidentEdges G T v := by
      ext e
      simp only [incidentEdges,mem_filter]
      exact and_congr_left (fun h => hNear v (by simp) e h)
    rw [truncatedVacancy,truncatedVacancy,← hInc]
    congr 2
    apply sum_congr rfl
    intro e he
    have hv : v ∈ e.val := (mem_filter.mp he).2
    rw [ih (deleteVertexEdges G S v) (deleteVertexEdges G T v)
      (oppositeEndpoint G e v) (agreeNear_delete G v (oppositeEndpoint G e v) r S T hNear
        (adj_oppositeEndpoint G e v hv))]

/-- The truncated marginal only needs the query's membership and
agreement in the two endpoint neighborhoods. -/
theorem truncatedMarginal_eq_of_agreeNear (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (r : ℕ) (S T : Finset G.edgeSet) (e : G.edgeSet) (v : V)
    (he : e ∈ S ↔ e ∈ T) (hV : AgreeNear G v r S T)
    (hW : AgreeNear G (oppositeEndpoint G e v) r S T) :
    truncatedMarginal G a r S e v = truncatedMarginal G a r T e v := by
  have hDelete : AgreeNear G (oppositeEndpoint G e v) r
      (deleteVertexEdges G S v) (deleteVertexEdges G T v) := by
    intro u hu f hf
    simp only [deleteVertexEdges,mem_filter]
    exact and_congr_left' (hW u hu f hf)
  by_cases hS : e ∈ S
  · rw [truncatedMarginal,ite_eq_left hS,truncatedMarginal,ite_eq_left (he.mp hS),
      truncatedVacancy_eq_of_agreeNear G a r S T v hV,
      truncatedVacancy_eq_of_agreeNear G a r (deleteVertexEdges G S v) (deleteVertexEdges G T v)
        (oppositeEndpoint G e v) hDelete]
  · simp only [truncatedMarginal,hS,show e ∉ T from fun h => hS (he.mpr h),ite_false]

private theorem truncatedMarginal_eq_masked_product (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (r : ℕ) (S H : Finset G.edgeSet) (B : V → Prop)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (he : e ∈ S) (heH : e ∉ H) :
    truncatedMarginal G a r (filteredRoundSupport G S H B) e v =
      a e * (maskedTruncatedVacancy G a r S H B v *
        maskedTruncatedVacancy G a r (deleteVertexEdges G S v) H B (oppositeEndpoint G e v)) := by
  have hw : oppositeEndpoint G e v ∈ e.val := by
    simp only [oppositeEndpoint,hv,dite_eq_left]
    exact Sym2.other_mem hv
  by_cases hB : B v
  · have hNo : e ∉ filteredRoundSupport G S H B :=
      fun h => (mem_filter.mp h).2.2 v hv hB
    simp [truncatedMarginal,hNo,maskedTruncatedVacancy,hB]
  · have hMembership : e ∈ filteredRoundSupport G S H B ↔ ¬ B (oppositeEndpoint G e v) := by
      simp only [filteredRoundSupport,mem_filter,he,heH,not_false_eq_true,true_and]
      exact unblocked_edge_iff G e v hv B hB
    by_cases hOther : B (oppositeEndpoint G e v)
    · have hNo : e ∉ filteredRoundSupport G S H B :=
        fun h => (mem_filter.mp h).2.2 _ hw hOther
      simp [truncatedMarginal,hNo,maskedTruncatedVacancy,hOther]
    · have hYes := hMembership.mpr hOther
      simp [truncatedMarginal,hYes,maskedTruncatedVacancy,hB,hOther,filteredRoundSupport_delete]

/-- Relative approximation of the full marginal by the truncated
one in the two endpoint recurrences. -/
theorem truncatedMarginal_relative (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (K : ℝ) (hK : 0 ≤ K) (r : ℕ)
    (S : Finset G.edgeSet) (hS : IncidentActivityBound G a S K)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
    let F := (1+K*(K/(1+K))^r)^2
    truncatedMarginal G a r S e v ≤ F*marginal (edgeConflict G) a S e ∧
    marginal (edgeConflict G) a S e ≤ F*truncatedMarginal G a r S e v := by
  intro F
  by_cases he : e ∈ S
  · have hw : oppositeEndpoint G e v = Sym2.Mem.other hv := by simp [oppositeEndpoint,hv]
    rw [truncatedMarginal,ite_eq_left he,marginal_eq_vacancy_product G a ha S e he v hv,← hw]
    let k := 1+K*(K/(1+K))^r
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have h₁ := truncatedVacancy_relative G a ha K hK r S v hS
    have h₂ := truncatedVacancy_relative G a ha K hK r (deleteVertexEdges G S v) (oppositeEndpoint G e v)
      (incidentActivityBound_delete G a ha S K hS v)
    change (_ ≤ k*_ ∧ _ ≤ k*_) at h₁ h₂
    constructor
    · apply (mul_le_mul_of_nonneg_left
        (mul_le_mul h₁.1 h₂.1 (truncatedVacancy_bounds G a ha _ _ _).1.le
          (mul_nonneg hk (vacancy_pos G a ha _ _).le)) (ha e)).trans_eq
      dsimp only [F,k]
      ring
    · apply (mul_le_mul_of_nonneg_left
        (mul_le_mul h₁.2 h₂.2 (vacancy_pos G a ha _ _).le
          (mul_nonneg hk (truncatedVacancy_bounds G a ha _ _ _).1.le)) (ha e)).trans_eq
      dsimp only [F,k]
      ring
  · have hEmpty : (matchings (edgeConflict G) S).filter (fun M => e ∈ M) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro M h
      exact he ((mem_matchings.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [truncatedMarginal,he,marginal,hEmpty]

/-- The two endpoint influence bound for the truncated marginal
of a query that has been sampled by neither of the two histories. -/
theorem truncatedMarginal_perturbation_of_masks (G : SimpleGraph V)
    (a cap dE : G.edgeSet → ℝ) (dV : V → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hcap : ∀ e, a e ≤ cap e)
    (hV : ∀ v, 0 ≤ dV v) (hE : ∀ e, 0 ≤ dE e)
    (H J : Finset G.edgeSet) (B C : V → Prop)
    (hVert : ∀ v, (B v ↔ C v) ∨ 1 ≤ dV v)
    (hEdge : ∀ e, (e ∈ H ↔ e ∈ J) ∨ 1 ≤ dE e)
    (r : ℕ) (S : Finset G.edgeSet) (e : G.edgeSet) (v : V)
    (hv : v ∈ e.val) (he : e ∈ S) (hH : e ∉ H) (hJ : e ∉ J) :
    |truncatedMarginal G a r (filteredRoundSupport G S H B) e v -
      truncatedMarginal G a r (filteredRoundSupport G S J C) e v| ≤
      a e * (vertexEdgeInfluence G cap dV dE r S v +
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) := by
  rw [truncatedMarginal_eq_masked_product G a r S H B e v hv he hH,
    truncatedMarginal_eq_masked_product G a r S J C e v hv he hJ,← mul_sub,abs_mul,
    abs_of_nonneg (ha e)]
  apply mul_le_mul_of_nonneg_left _ (ha e)
  have h₁ := maskedTruncatedVacancy_bounds G a ha r S H B v
  have h₂ := maskedTruncatedVacancy_bounds G a ha r (deleteVertexEdges G S v) J C (oppositeEndpoint G e v)
  refine (abs_product_difference_le h₁.1 h₁.2 h₂.1 h₂.2).trans (add_le_add ?_ ?_)
  · exact maskedTruncatedVacancy_perturbation G a cap dE dV ha hcap hV hE H J B C hVert hEdge _ _ _
  · exact maskedTruncatedVacancy_perturbation G a cap dE dV ha hcap hV hE H J B C hVert hEdge _ _ _

end OverfullWork.Kahn
