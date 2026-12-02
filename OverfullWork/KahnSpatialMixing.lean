module

public import OverfullWork.KahnAvoidance
public import OverfullWork.KahnIteration
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- The edges of a support incident to a vertex. -/
noncomputable def incidentEdges (G : SimpleGraph V) (U : Finset G.edgeSet) (v : V) :
    Finset G.edgeSet := U.filter fun e => v ∈ e.val

/-- The support obtained by deleting a vertex. -/
noncomputable def deleteVertexEdges (G : SimpleGraph V) (U : Finset G.edgeSet) (v : V) :
    Finset G.edgeSet := U.filter fun e => v ∉ e.val

/-- The hard-core probability that a vertex is uncovered. -/
noncomputable def vacancy (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (v : V) : ℝ :=
  partition (edgeConflict G) activity (deleteVertexEdges G U v) /
    partition (edgeConflict G) activity U

private theorem sdiff_incidentEdges (G : SimpleGraph V) (U : Finset G.edgeSet) (v : V) :
    U \ incidentEdges G U v = deleteVertexEdges G U v := by
  ext e
  simp only [incidentEdges,deleteVertexEdges,mem_filter,mem_sdiff]
  tauto

theorem vacancy_pos (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet) (v : V) :
    0 < vacancy G activity U v :=
  div_pos (partition_pos _ _ _ hAct) (partition_pos _ _ _ hAct)

theorem vacancy_le_one (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet) (v : V) :
    vacancy G activity U v ≤ 1 := by
  apply (div_le_one (partition_pos _ _ _ hAct)).mpr
  exact partition_mono _ _ hAct (filter_subset _ _)

private theorem residual_eq_delete_endpoints (G : SimpleGraph V) (U : Finset G.edgeSet)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
    residual (edgeConflict G) U {e} =
      deleteVertexEdges G (deleteVertexEdges G U v) (Sym2.Mem.other hv) := by
  have hv' : Sym2.Mem.other hv ∈ e.val := Sym2.other_mem hv
  ext f
  simp only [residual,mem_filter,mem_sdiff,mem_singleton,forall_eq,deleteVertexEdges,edgeConflict]
  have hEnds : ∀ x ∈ e.val, x = v ∨ x = Sym2.Mem.other hv := by
    intro x hx
    nth_rw 1 [← Sym2.other_spec hv] at hx
    exact Sym2.mem_iff.mp hx
  constructor
  · rintro ⟨⟨hf,_⟩,h⟩
    exact ⟨⟨hf,fun hF => h ⟨v,hv,hF⟩⟩,fun hF => h ⟨_,hv',hF⟩⟩
  · rintro ⟨⟨hf,hvF⟩,hwF⟩
    refine ⟨⟨hf,fun he => hvF (he ▸ hv)⟩,?_⟩
    rintro ⟨x,hx,hxf⟩
    rcases hEnds x hx with rfl | rfl
    · exact hvF hxf
    · exact hwF hxf

theorem marginal_eq_vacancy_product (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet)
    (e : G.edgeSet) (he : e ∈ U) (v : V) (hv : v ∈ e.val) :
    marginal (edgeConflict G) activity U e =
      activity e * (vacancy G activity U v *
        vacancy G activity (deleteVertexEdges G U v) (Sym2.Mem.other hv)) := by
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  rw [marginal_eq_activity_mul_partition_ratio hSymm activity he,
    residual_eq_delete_endpoints G U e v hv]
  unfold vacancy
  have hPos : partition (edgeConflict G) activity (deleteVertexEdges G U v) ≠ 0 :=
    (partition_pos _ _ _ hAct).ne'
  field_simp

/-- The deletion recurrence for vacancy. This is the weighted matching
recurrence used in the path-tree argument of Kahn §4. -/
theorem vacancy_eq_inv_one_add (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet) (v : V) :
    vacancy G activity U v =
      1/(1+∑ e ∈ (incidentEdges G U v).attach, activity e.val *
        vacancy G activity (deleteVertexEdges G U v) (Sym2.Mem.other (mem_filter.mp e.property).2)) := by
  have hPairwise : (incidentEdges G U v : Set G.edgeSet).Pairwise (edgeConflict G) := by
    intro e he f hf _
    exact ⟨v,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩
  have h := avoidance_add_marginal_mass (edgeConflict G) activity hAct U _ hPairwise
  rw [sdiff_incidentEdges] at h
  change vacancy G activity U v + _ = 1 at h
  rw [← sum_attach] at h
  have hPer (e : ↥(incidentEdges G U v)) :
      marginal (edgeConflict G) activity U e.val =
        vacancy G activity U v * (activity e.val *
          vacancy G activity (deleteVertexEdges G U v) (Sym2.Mem.other (mem_filter.mp e.property).2)) := by
    rw [marginal_eq_vacancy_product G activity hAct U e.val (mem_filter.mp e.property).1 v
      (mem_filter.mp e.property).2]
    ring
  simp_rw [hPer,← mul_sum] at h
  have hDen : 0 < 1+∑ e ∈ (incidentEdges G U v).attach, activity e.val *
      vacancy G activity (deleteVertexEdges G U v) (Sym2.Mem.other (mem_filter.mp e.property).2) := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun e _ =>
      mul_nonneg (hAct _) (vacancy_pos G activity hAct _ _).le)
  exact (eq_div_iff hDen.ne').mpr (by nlinarith only [h])

/-- The opposite end of an incident edge, or the given vertex for a nonincident edge. -/
noncomputable def oppositeEndpoint (G : SimpleGraph V) (e : G.edgeSet) (v : V) : V :=
  if h : v ∈ e.val then Sym2.Mem.other h else v

private theorem oppositeEndpoint_eq (G : SimpleGraph V) (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
    oppositeEndpoint G e v = Sym2.Mem.other hv := by simp [oppositeEndpoint,hv]

theorem adj_oppositeEndpoint (G : SimpleGraph V) (e : G.edgeSet) (v : V)
    (hv : v ∈ e.val) : G.Adj v (oppositeEndpoint G e v) := by
  rw [oppositeEndpoint_eq G e v hv]
  apply (SimpleGraph.mem_edgeSet (G := G)).mp
  rw [Sym2.other_spec hv]
  exact e.property

theorem vacancy_recurrence (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet) (v : V) :
    vacancy G activity U v = 1/(1+∑ e ∈ incidentEdges G U v, activity e *
      vacancy G activity (deleteVertexEdges G U v) (oppositeEndpoint G e v)) := by
  rw [vacancy_eq_inv_one_add G activity hAct,← sum_attach (s := incidentEdges G U v)]
  congr 2
  apply sum_congr rfl
  intro e _
  rw [oppositeEndpoint_eq G e.val v (mem_filter.mp e.property).2]

/-- A uniform bound on the total activity at each vertex of a support. -/
def IncidentActivityBound (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (K : ℝ) : Prop :=
  ∀ v, (∑ e ∈ incidentEdges G U v, activity e) ≤ K

theorem incidentActivityBound_delete (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U : Finset G.edgeSet) (K : ℝ)
    (hK : IncidentActivityBound G activity U K) (v : V) :
    IncidentActivityBound G activity (deleteVertexEdges G U v) K := by
  intro w
  apply le_trans _ (hK w)
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hAct e)
  intro e he
  obtain ⟨heU,hw⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp heU).1,hw⟩

/-- Supports agree on every edge incident to a vertex at distance strictly
less than the radius in the common host graph. The host metric only
makes the assumption stronger when some host edges have been deleted. -/
def AgreeNear (G : SimpleGraph V) (v : V) (r : ℕ) (U W : Finset G.edgeSet) : Prop :=
  ∀ w, G.edist v w < r → ∀ e : G.edgeSet, w ∈ e.val → (e ∈ U ↔ e ∈ W)

private theorem agreeNear_delete (G : SimpleGraph V) (v w : V) (r : ℕ)
    (U W : Finset G.edgeSet)
    (hAgree : AgreeNear G v (r+1) U W) (hAdj : G.Adj v w) :
    AgreeNear G w r (deleteVertexEdges G U v) (deleteVertexEdges G W v) := by
  intro x hx e he
  have hDist : G.edist v x < ((r+1:ℕ):ℕ∞) := by
    apply G.edist_triangle.trans_lt
    rw [edist_eq_one_iff_adj.mpr hAdj,Nat.cast_add,Nat.cast_one,add_comm (r:ℕ∞)]
    exact ENat.add_lt_add_of_le_of_lt (by simp) le_rfl hx
  simp only [deleteVertexEdges,mem_filter]
  exact and_congr_left' (hAgree x hDist e he)

theorem odds_contraction {K δ a b : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (haK : a ≤ K) (hb : 0 ≤ b) (hAB : b ≤ (1+δ)*a) :
    1/(1+a) ≤ (1+δ*(K/(1+K)))*(1/(1+b)) := by
  have hA : 0 < 1+a := by linarith
  have hB : 0 < 1+b := by linarith
  have hK' : 0 < 1+K := by linarith
  have hRatio : a/(1+a) ≤ K/(1+K) := by
    apply (div_le_div_iff₀ hA hK').mpr
    nlinarith only [haK]
  have hBound : (1+b)/(1+a) ≤ 1+δ*(K/(1+K)) := by
    apply (div_le_iff₀ hA).mpr
    have hRatio' := (div_le_iff₀ hA).mp hRatio
    nlinarith only [hAB,mul_le_mul_of_nonneg_left hRatio' hδ]
  rw [mul_one_div]
  apply (div_le_div_iff₀ hA hB).mpr
  simpa only [one_mul] using (div_le_iff₀ hA).mp hBound

/-- Quantitative spatial mixing for the vacancy probability. The
relative error contracts by `K/(1+K)` per agreeing layer. -/
theorem vacancy_comparison_of_agreeNear (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (K : ℝ) (hK : 0 ≤ K)
    (r : ℕ) (v : V) (U W : Finset G.edgeSet)
    (hU : IncidentActivityBound G activity U K) (hW : IncidentActivityBound G activity W K)
    (hAgree : AgreeNear G v r U W) :
    let factor := 1+K*(K/(1+K))^r
    vacancy G activity U v ≤ factor*vacancy G activity W v ∧
      vacancy G activity W v ≤ factor*vacancy G activity U v := by
  induction r generalizing v U W with
  | zero =>
    have hLo (S : Finset G.edgeSet) (hS : IncidentActivityBound G activity S K) :
        1 ≤ (1+K)*vacancy G activity S v := by
      rw [vacancy_recurrence G activity hAct]
      have hUpper : (∑ e ∈ incidentEdges G S v, activity e *
          vacancy G activity (deleteVertexEdges G S v) (oppositeEndpoint G e v)) ≤ K := by
        refine le_trans (sum_le_sum (fun e _ => ?_)) (hS v)
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (vacancy_le_one G activity hAct _ _) (hAct e)
      rw [mul_one_div]
      have hDen : 0 < 1+∑ e ∈ incidentEdges G S v, activity e *
          vacancy G activity (deleteVertexEdges G S v) (oppositeEndpoint G e v) :=
        add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun e _ =>
          mul_nonneg (hAct e) (vacancy_pos G activity hAct _ _).le)
      apply (le_div_iff₀ hDen).mpr
      linarith only [hUpper]
    simpa only [pow_zero,mul_one] using
      And.intro ((vacancy_le_one G activity hAct U v).trans (hLo W hW))
        ((vacancy_le_one G activity hAct W v).trans (hLo U hU))
  | succ r ih =>
    have hStars : incidentEdges G U v = incidentEdges G W v := by
      ext e
      simp only [incidentEdges,mem_filter]
      by_cases he : v ∈ e.val
      · have hDist : G.edist v v < ((r+1:ℕ):ℕ∞) := by simp
        simp only [he,and_true]
        exact hAgree v hDist e he
      · simp [he]
    let A := incidentEdges G U v
    let X (e : G.edgeSet) := vacancy G activity (deleteVertexEdges G U v) (oppositeEndpoint G e v)
    let Y (e : G.edgeSet) := vacancy G activity (deleteVertexEdges G W v) (oppositeEndpoint G e v)
    let a := ∑ e ∈ A, activity e*X e
    let b := ∑ e ∈ A, activity e*Y e
    let δ := K*(K/(1+K))^r
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have ha : 0 ≤ a := sum_nonneg fun _ _ => mul_nonneg (hAct _) (vacancy_pos G activity hAct _ _).le
    have hb : 0 ≤ b := sum_nonneg fun _ _ => mul_nonneg (hAct _) (vacancy_pos G activity hAct _ _).le
    have haK : a ≤ K := by
      refine le_trans (sum_le_sum (fun e _ => ?_)) (hU v)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (vacancy_le_one G activity hAct _ _) (hAct e)
    have hbK : b ≤ K := by
      refine le_trans (sum_le_sum (fun e _ => ?_)) (hStars ▸ hW v)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (vacancy_le_one G activity hAct _ _) (hAct e)
    have hEach (e : G.edgeSet) (he : e ∈ A) : X e ≤ (1+δ)*Y e ∧ Y e ≤ (1+δ)*X e :=
      ih (oppositeEndpoint G e v) _ _
        (incidentActivityBound_delete G activity hAct U K hU v)
        (incidentActivityBound_delete G activity hAct W K hW v)
        (agreeNear_delete G v _ r U W hAgree (adj_oppositeEndpoint G e v (mem_filter.mp he).2))
    have hab : b ≤ (1+δ)*a := by
      dsimp only [a,b]
      rw [mul_sum]
      exact sum_le_sum fun e he => (mul_le_mul_of_nonneg_left (hEach e he).2 (hAct e)).trans_eq (by ring)
    have hba : a ≤ (1+δ)*b := by
      dsimp only [a,b]
      rw [mul_sum]
      exact sum_le_sum fun e he => (mul_le_mul_of_nonneg_left (hEach e he).1 (hAct e)).trans_eq (by ring)
    rw [vacancy_recurrence G activity hAct U v,vacancy_recurrence G activity hAct W v,← hStars]
    have hPower : K*(K/(1+K))^(r+1) = δ*(K/(1+K)) := by rw [pow_succ]; ring
    simpa only [hPower] using
      And.intro (odds_contraction hK hδ ha haK hb hab) (odds_contraction hK hδ hb hbK ha hba)


/-- Spatial mixing for an edge marginal follows by applying vacancy
comparison at its two ends, with the first endpoint deleted for the
second comparison. -/
theorem marginal_comparison_of_agreeNear (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (K : ℝ) (hK : 0 ≤ K)
    (r : ℕ) (U W : Finset G.edgeSet) (e : G.edgeSet) (heU : e ∈ U) (heW : e ∈ W)
    (hU : IncidentActivityBound G activity U K) (hW : IncidentActivityBound G activity W K)
    (hAgree : ∀ v ∈ e.val, AgreeNear G v r U W) :
    let factor := (1+K*(K/(1+K))^r)^2
    marginal (edgeConflict G) activity U e ≤ factor*marginal (edgeConflict G) activity W e ∧
      marginal (edgeConflict G) activity W e ≤ factor*marginal (edgeConflict G) activity U e := by
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf v w => exact ⟨v,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  let w := Sym2.Mem.other hv
  have hw : w ∈ e.val := Sym2.other_mem hv
  have hFirst := vacancy_comparison_of_agreeNear G activity hAct K hK r v U W hU hW (hAgree v hv)
  have hDeleted : AgreeNear G w r (deleteVertexEdges G U v) (deleteVertexEdges G W v) := by
    intro x hx f hf
    simp only [deleteVertexEdges,mem_filter]
    exact and_congr_left' (hAgree w hw x hx f hf)
  have hSecond := vacancy_comparison_of_agreeNear G activity hAct K hK r w
    (deleteVertexEdges G U v) (deleteVertexEdges G W v)
    (incidentActivityBound_delete G activity hAct U K hU v)
    (incidentActivityBound_delete G activity hAct W K hW v) hDeleted
  let F := 1+K*(K/(1+K))^r
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hMul (S T : Finset G.edgeSet)
      (h₁ : vacancy G activity S v ≤ F*vacancy G activity T v)
      (h₂ : vacancy G activity (deleteVertexEdges G S v) w ≤
        F*vacancy G activity (deleteVertexEdges G T v) w) :
      activity e * (vacancy G activity S v * vacancy G activity (deleteVertexEdges G S v) w) ≤
        F^2 * (activity e * (vacancy G activity T v * vacancy G activity (deleteVertexEdges G T v) w)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (vacancy_pos G activity hAct _ _).le
      (mul_nonneg hF (vacancy_pos G activity hAct _ _).le)) (hAct e)).trans_eq ?_
    ring
  rw [marginal_eq_vacancy_product G activity hAct U e heU v hv,
    marginal_eq_vacancy_product G activity hAct W e heW v hv]
  exact ⟨hMul U W hFirst.1 hSecond.1,hMul W U hFirst.2 hSecond.2⟩

/-- A common radius for relative accuracy of both vacancy probabilities
and edge marginals. The radius depends only on the incident-activity
cap and the requested error. -/
theorem exists_spatial_mixing_radius (K ξ : ℝ) (hK : 0 < K) (hξ : 0 < ξ) :
    ∃ r : ℕ, (1+K*(K/(1+K))^r)^2 ≤ Real.exp ξ := by
  have hGap : 0 < Real.exp (ξ/2)-1 := by
    have h := Real.exp_lt_exp.mpr (show (0:ℝ) < ξ/2 by positivity)
    rw [Real.exp_zero] at h
    exact sub_pos.mpr h
  have hRatio : K/(1+K) < 1 :=
    (div_lt_one (show 0 < 1+K by positivity)).mpr (by linarith only)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (div_pos hGap hK) hRatio
  refine ⟨r,?_⟩
  have hBound : 1+K*(K/(1+K))^r ≤ Real.exp (ξ/2) := by
    have h := (lt_div_iff₀ hK).mp hr
    linarith only [h]
  calc
    _ ≤ (Real.exp (ξ/2))^2 := pow_le_pow_left₀ (by positivity) hBound 2
    _ = _ := by rw [pow_two,← Real.exp_add]; congr 1; ring


/-- Every endpoint of every edge in the specified set is at least
the given distance from the center. -/
def RemoteFrom (G : SimpleGraph V) (v : V) (r : ℕ) (S : Finset G.edgeSet) : Prop :=
  ∀ e ∈ S, ∀ w ∈ e.val, (r:ℕ∞) ≤ G.edist v w

theorem endpoints_close (G : SimpleGraph V) (v w : V) (r : ℕ)
    (e : G.edgeSet) (hw : w ∈ e.val) (h : G.edist v w < (r:ℕ∞)) :
    ∀ x ∈ e.val, G.edist v x < ((r+1:ℕ):ℕ∞) := by
  intro x hx
  have hEdge : G.edist w x ≤ 1 := by
    rw [edist_le_one_iff_adj_or_eq]
    have hEnds : x = w ∨ x = Sym2.Mem.other hw := by
      nth_rw 1 [← Sym2.other_spec hw] at hx
      exact Sym2.mem_iff.mp hx
    rcases hEnds with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by simpa only [oppositeEndpoint_eq G e w hw] using adj_oppositeEndpoint G e w hw)
  apply G.edist_triangle.trans_lt
  rw [Nat.cast_add,Nat.cast_one]
  exact ENat.add_lt_add_of_lt_of_le (ne_of_lt (hEdge.trans_lt (by simp))) h hEdge

private theorem agreeNear_residual_of_remote (G : SimpleGraph V) (v : V) (r : ℕ)
    (U F B : Finset G.edgeSet) (hRemote : RemoteFrom G v (r+1) (F ∪ B)) :
    AgreeNear G v r U (residual (edgeConflict G) (U \ B) F) := by
  intro w hw e he
  have hClose := endpoints_close G v w r e he hw
  have hNo (S : Finset G.edgeSet) (hS : S ⊆ F ∪ B) : ∀ f ∈ S, ¬ edgeConflict G f e := by
    rintro f hf ⟨x,hxF,hxE⟩
    exact (not_le_of_gt (hClose x hxE)) (hRemote f (hS hf) x hxF)
  have hf : e ∉ F := fun hf => hNo F subset_union_left e hf ⟨w,he,he⟩
  have hb : e ∉ B := fun hb => hNo B subset_union_right e hb ⟨w,he,he⟩
  simp only [residual,mem_filter,mem_sdiff,hf,hb,not_false_eq_true,and_true]
  exact ⟨fun h => ⟨h,hNo F subset_union_left⟩,And.left⟩

theorem incidentActivityBound_mono (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (U W : Finset G.edgeSet) (K : ℝ)
    (hU : IncidentActivityBound G activity U K) (hWU : W ⊆ U) :
    IncidentActivityBound G activity W K := by
  intro v
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hAct e)).trans (hU v)
  intro e he
  obtain ⟨heW,hv⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hWU heW,hv⟩

/-- The vacancy form of spatial mixing under a remote specification.
The fixed matching and the banned edges may be arbitrary. -/
theorem vacancy_comparison_of_remote (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (v : V)
    (U F B : Finset G.edgeSet) (hU : IncidentActivityBound G activity U K)
    (hRemote : RemoteFrom G v (r+1) (F ∪ B)) :
    let W := residual (edgeConflict G) (U \ B) F
    let factor := 1+K*(K/(1+K))^r
    vacancy G activity U v ≤ factor*vacancy G activity W v ∧
      vacancy G activity W v ≤ factor*vacancy G activity U v := by
  intro W factor
  have hWU : W ⊆ U := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  exact vacancy_comparison_of_agreeNear G activity hAct K hK r v U W hU
    (incidentActivityBound_mono G activity hAct U W K hU hWU)
    (agreeNear_residual_of_remote G v r U F B hRemote)

/-- The edge form of Kahn's Lemma 4.4 for simple graphs.
A fixed pattern of present and absent remote edges changes the
conditional edge marginal by at most a uniform factor in either direction. -/
theorem marginal_comparison_of_remote (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (hAct : ∀ e, 0 ≤ activity e) (K : ℝ) (hK : 0 ≤ K) (r : ℕ)
    (U F B : Finset G.edgeSet) (hU : IncidentActivityBound G activity U K)
    (e : G.edgeSet) (he : e ∈ U)
    (hF : F ∈ matchings (edgeConflict G) (U \ B)) (hWeight : 0 < weight activity F)
    (hRemote : ∀ v ∈ e.val, RemoteFrom G v (r+1) (F ∪ B)) :
    let p := marginal (edgeConflict G) activity U e
    let pCond := (∑ M ∈ (matchings (edgeConflict G) (U \ B)).filter (fun M => F ⊆ M ∧ e ∈ M),
      weight activity M) / (∑ M ∈ (matchings (edgeConflict G) (U \ B)).filter (fun M => F ⊆ M),
      weight activity M)
    let factor := (1+K*(K/(1+K))^r)^2
    p ≤ factor*pCond ∧ pCond ≤ factor*p := by
  intro p pCond factor
  let W := residual (edgeConflict G) (U \ B) F
  have hWU : W ⊆ U := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have hSep (f : G.edgeSet) (hf : f ∈ F ∪ B) : ¬ edgeConflict G f e := by
    rintro ⟨v,hvF,hvE⟩
    have h := hRemote v hvE f hf v hvF
    rw [SimpleGraph.edist_self] at h
    simp at h
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf v w => exact ⟨v,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  have hF' : e ∉ F := fun h => hSep e (mem_union_left _ h) ⟨v,hv,hv⟩
  have hB' : e ∉ B := fun h => hSep e (mem_union_right _ h) ⟨v,hv,hv⟩
  have heW : e ∈ W := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hB'⟩,hF'⟩,fun f h => hSep f (mem_union_left _ h)⟩
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hCond : pCond = marginal (edgeConflict G) activity W e :=
    conditional_marginal_eq_residual hSymm activity hF hWeight hF'
  rw [hCond]
  exact marginal_comparison_of_agreeNear G activity hAct K hK r U W e he heW hU
    (incidentActivityBound_mono G activity hAct U W K hU hWU)
    (fun x hx => agreeNear_residual_of_remote G x r U F B (hRemote x hx))


/-- The vertex form of Kahn's Lemma 4.4 for simple graphs, with
the conditional vacancy written as a ratio of matching weights. -/
theorem conditional_vacancy_comparison_of_remote (G : SimpleGraph V)
    (activity : G.edgeSet → ℝ) (hAct : ∀ e, 0 ≤ activity e)
    (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (v : V)
    (U F B : Finset G.edgeSet) (hU : IncidentActivityBound G activity U K)
    (hF : F ∈ matchings (edgeConflict G) (U \ B)) (hWeight : 0 < weight activity F)
    (hRemote : RemoteFrom G v (r+1) (F ∪ B)) :
    let p := vacancy G activity U v
    let pCond :=
      (∑ M ∈ (matchings (edgeConflict G) (U \ B)).filter
        (fun M => F ⊆ M ∧ Disjoint (incidentEdges G U v) M),
        weight activity M) / (∑ M ∈ (matchings (edgeConflict G) (U \ B)).filter (fun M => F ⊆ M),
        weight activity M)
    let factor := 1+K*(K/(1+K))^r
    p ≤ factor*pCond ∧ pCond ≤ factor*p := by
  intro p pCond factor
  let W := residual (edgeConflict G) (U \ B) F
  have hDis : Disjoint (incidentEdges G U v) F := Finset.disjoint_left.mpr (by
    intro e he hF'
    have h := hRemote e (mem_union_left _ hF') v (mem_filter.mp he).2
    rw [SimpleGraph.edist_self] at h
    simp at h)
  have hWU : W ⊆ U := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have hEq : W \ incidentEdges G U v = deleteVertexEdges G W v := by
    ext e
    simp only [incidentEdges,deleteVertexEdges,mem_sdiff,mem_filter]
    exact ⟨fun h => ⟨h.1,fun hv => h.2 ⟨hWU h.1,hv⟩⟩,fun h => ⟨h.1,fun hv => h.2 hv.2⟩⟩
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hCond := conditional_avoidance_eq_residual hSymm activity hF hWeight hDis
  change pCond = partition (edgeConflict G) activity (W \ incidentEdges G U v) /
    partition (edgeConflict G) activity W at hCond
  rw [hCond,hEq]
  exact vacancy_comparison_of_remote G activity hAct K hK r v U F B hU hRemote


/-- The round's per-edge activity cap and degree cap give the uniform
incident-activity bound used in spatial mixing. -/
theorem incidentActivityBound_of_round_caps (G : SimpleGraph V) (activity : G.edgeSet → ℝ)
    (U : Finset G.edgeSet) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 < D)
    (hCap : ∀ e ∈ U, activity e ≤ K/D) (hDegree : ∀ v, residualDegree G U v ≤ D) :
    IncidentActivityBound G activity U K := by
  intro v
  calc
    _ ≤ ∑ _e ∈ incidentEdges G U v, K/D :=
      sum_le_sum fun e he => hCap e (mem_filter.mp he).1
    _ = residualDegree G U v*(K/D) := by simp [incidentEdges,residualDegree]
    _ ≤ D*(K/D) := mul_le_mul_of_nonneg_right (hDegree v) (div_nonneg hK hD.le)
    _ = K := by field_simp

/-- Summing the conditional marginal comparison over the colors
preserves the same relative error, independently of palette size. -/
theorem marginalMass_comparison_of_remote {C : Type*} [DecidableEq C]
    (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c e, 0 ≤ activity c e)
    (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (e : G.edgeSet) (he : e ∈ U)
    (F B : C → Finset G.edgeSet) :
    let support := fun c => U.filter fun f => c ∈ L f
    (∀ c ∈ L e, IncidentActivityBound G (activity c) (support c) K) →
    (∀ c ∈ L e, F c ∈ matchings (edgeConflict G) (support c \ B c)) →
    (∀ c ∈ L e, 0 < weight (activity c) (F c)) →
    (∀ c ∈ L e, ∀ v ∈ e.val, RemoteFrom G v (r+1) (F c ∪ B c)) →
    let pCond := fun c => (∑ M ∈ (matchings (edgeConflict G) (support c \ B c)).filter
      (fun M => F c ⊆ M ∧ e ∈ M), weight (activity c) M) /
      (∑ M ∈ (matchings (edgeConflict G) (support c \ B c)).filter
        (fun M => F c ⊆ M), weight (activity c) M)
    let factor := (1+K*(K/(1+K))^r)^2
    marginalMass G U L activity e ≤ factor*(∑ c ∈ L e, pCond c) ∧
      (∑ c ∈ L e, pCond c) ≤ factor*marginalMass G U L activity e := by
  intro support hCap hF hWeight hRemote pCond factor
  have hCompare (c : C) (hc : c ∈ L e) :
      marginal (edgeConflict G) (activity c) (support c) e ≤ factor*pCond c ∧
        pCond c ≤ factor*marginal (edgeConflict G) (activity c) (support c) e :=
    marginal_comparison_of_remote G (activity c) (hAct c) K hK r (support c) (F c) (B c)
      (hCap c hc) e (mem_filter.mpr ⟨he,hc⟩) (hF c hc) (hWeight c hc) (hRemote c hc)
  unfold marginalMass
  simp only [mul_sum]
  exact ⟨sum_le_sum fun c hc => (hCompare c hc).1, sum_le_sum fun c hc => (hCompare c hc).2⟩

end OverfullWork.Kahn
