module

public import OverfullWork.KahnCompetitorInfluence
public import OverfullWork.KahnEdgeConcentration
public import OverfullWork.KahnRevealPerturbation

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- Aggregate one-competitor variation, as in (61). The vertex cost
comes from the union of the tentative winners. The explicit edge
cost is charged once per other color in the sum. -/
theorem sum_truncatedMarginal_one_competitor (G : SimpleGraph V)
    (S : Finset G.edgeSet) (Q : Finset I) (j : I)
    (A H T : I → Finset G.edgeSet) (a : I → G.edgeSet → ℝ) (cap : G.edgeSet → ℝ)
    (hc : ∀ e, 0 ≤ cap e) (ha : ∀ i ∈ Q, ∀ e, 0 ≤ a i e)
    (hcap : ∀ i ∈ Q, ∀ e, a i e ≤ cap e)
    (hA : ∀ i ∈ Q, A i ⊆ S)
    (M N D : Finset G.edgeSet) (p q : I → G.edgeSet → Prop)
    (hSample : ∀ f ∉ D, f ∈ M ↔ f ∈ N)
    (hTie : ∀ i ∈ Q.erase j, ∀ f ∉ D, (f ∈ M → ¬ p i f) ↔ (f ∈ N → ¬ q i f))
    (hDis : ((Q.erase j : Finset I) : Set I).Pairwise fun i k => Disjoint (T i) (T k))
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (he : ∀ i ∈ Q, e ∈ A i)
    (hM : ∀ i ∈ Q.erase j, e ∉ H i ∪ M) (hN : ∀ i ∈ Q.erase j, e ∉ H i ∪ N)
    (U W : I → Finset G.edgeSet)
    (hU : ∀ i ∈ Q.erase j, U i = filteredRoundSupport G (A i) (H i ∪ M)
      (blockedBy G (wonAgainst G (T i) M (p i))))
    (hW : ∀ i ∈ Q.erase j, W i = filteredRoundSupport G (A i) (H i ∪ N)
      (blockedBy G (wonAgainst G (T i) N (q i)))) :
    let dV := fun u : V => ((incidentEdges G ((((Q.erase j).biUnion T) ∩ D)) u).card:ℝ)
    let dE := fun f : G.edgeSet => if f ∈ D then ((Q.erase j).card:ℝ) else 0
    let own := if j ∈ Q then cap e else 0
    |(∑ i ∈ Q, truncatedMarginal G (a i) r (U i) e v) -
      (∑ i ∈ Q, truncatedMarginal G (a i) r (W i) e v)| ≤
      own + cap e * (vertexEdgeInfluence G cap dV dE r S v +
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) := by
  intro dV dE own
  let J := Q.erase j
  let bV (i : I) (u : V) := if blockedBy G (T i ∩ D) u then (1:ℝ) else 0
  let bE (f : G.edgeSet) := if f ∈ D then (1:ℝ) else 0
  let X (i : I) := truncatedMarginal G (a i) r (U i) e v
  let Y (i : I) := truncatedMarginal G (a i) r (W i) e v
  let IF (i : I) (B : Finset G.edgeSet) (u : V) :=
    vertexEdgeInfluence G cap (bV i) bE r B u
  let w := oppositeEndpoint G e v
  have hBV (i : I) (u : V) : 0 ≤ bV i u := by dsimp [bV]; split <;> norm_num
  have hBE (f : G.edgeSet) : 0 ≤ bE f := by dsimp [bE]; split <;> norm_num
  have hMain (i : I) (hi : i ∈ J) : |X i-Y i| ≤ cap e*(IF i S v+IF i (deleteVertexEdges G S v) w) := by
    have hi' : i ∈ Q := mem_of_mem_erase hi
    have hLocal := truncatedMarginal_one_competitor_of_agreement G (a i) cap (ha i hi') (hcap i hi')
      r (A i) (H i) (T i) M N D (p i) (q i) hSample (hTie i hi) e v hv (he i hi') (hM i hi) (hN i hi)
    change |X i-Y i| ≤ _
    unfold X Y
    rw [hU i hi,hW i hi]
    refine hLocal.trans ?_
    have h₁ := vertexEdgeInfluence_mono G cap bE bE (bV i) (bV i) hc (fun _ => le_rfl)
      (fun _ => le_rfl) (hBV i) hBE r (A i) S (hA i hi') v
    have h₂ := vertexEdgeInfluence_mono G cap bE bE (bV i) (bV i) hc (fun _ => le_rfl)
      (fun _ => le_rfl) (hBV i) hBE r (deleteVertexEdges G (A i) v) (deleteVertexEdges G S v)
      (filter_subset_filter _ (hA i hi')) w
    exact mul_le_mul (hcap i hi' e) (add_le_add h₁ h₂)
      (add_nonneg (vertexEdgeInfluence_nonneg G cap bE (bV i) hc (hBV i) hBE r (A i) v)
        (vertexEdgeInfluence_nonneg G cap bE (bV i) hc (hBV i) hBE r (deleteVertexEdges G (A i) v) w)) (hc e)
  have hSum (B : Finset G.edgeSet) (u : V) :
      (∑ i ∈ J, IF i B u) ≤ vertexEdgeInfluence G cap dV dE r B u := by
    dsimp only [IF]
    rw [sum_vertexEdgeInfluence G J cap bV (fun _ => bE)]
    apply vertexEdgeInfluence_mono G cap _ _ _ _ hc _ _ _ _ r B B Subset.rfl u
    · intro z
      exact sum_tentative_vertex_indicators_le_union G J T D z hDis
    · intro f
      dsimp only [bE,dE,J]
      split <;> simp_all
    · intro z
      dsimp only [dV]
      positivity
    · intro f
      dsimp only [dE]
      split <;> positivity
  have hLate : (∑ i ∈ J, |X i-Y i|) ≤ cap e*(vertexEdgeInfluence G cap dV dE r S v +
      vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) w) := by
    refine (sum_le_sum fun i hi => hMain i hi).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hSum S v) (hSum _ w)) (hc e)
  change |(∑ i ∈ Q, X i)-(∑ i ∈ Q, Y i)| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  by_cases hj : j ∈ Q
  · rw [← sum_erase_add Q _ hj]
    have hX := truncatedMarginal_bounds G (a j) (ha j hj) r (U j) e v
    have hY := truncatedMarginal_bounds G (a j) (ha j hj) r (W j) e v
    have hJ : |X j-Y j| ≤ cap e := by
      change |truncatedMarginal G (a j) r (U j) e v-truncatedMarginal G (a j) r (W j) e v| ≤ _
      exact (abs_le.mpr ⟨by linarith only [hX.1,hY.2],by linarith only [hX.2,hY.1]⟩).trans
        (hcap j hj e)
    simp only [own,hj,ite_true]
    exact (add_le_add hLate hJ).trans_eq (add_comm _ _)
  · simpa only [J,erase_eq_of_notMem hj,own,hj,ite_false,zero_add] using hLate

/-- The early-color bound in (64). Every vertex sees at most two
changed edges when the competing samples are matchings. The same
bound applies to either endpoint recurrence. -/
theorem aggregate_early_influence_le (G : SimpleGraph V)
    (S T D : Finset G.edgeSet) (k K m : ℝ) (hk : 0 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCap : IncidentActivityBound G (fun _ => k) S K)
    (hD : ∀ v, (incidentEdges G D v).card ≤ 2) (r : ℕ) (v : V) :
    vertexEdgeInfluence G (fun _ => k)
      (fun u => ((incidentEdges G (T ∩ D) u).card:ℝ))
      (fun f => if f ∈ D then m else 0) r S v ≤
      (2*(1+k*m))*∑ t ∈ range (r+1), K^t := by
  apply vertexEdgeInfluence_le_of_local_budget G _ _ _ (fun _ => hk)
    (fun f => by split <;> first | exact hm | exact le_rfl) K _ hK (by positivity) r S hCap
  intro u
  have hA : ((incidentEdges G (T ∩ D) u).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hD u)
  have hB : (∑ e ∈ incidentEdges G S u, k*(if e ∈ D then m else 0)) ≤ 2*(k*m) := by
    simp_rw [mul_ite,mul_zero,← sum_filter]
    have hSub : (incidentEdges G S u).filter (fun f => f ∈ D) ⊆ incidentEdges G D u := by
      intro f hf
      exact mem_filter.mpr ⟨(mem_filter.mp hf).2,(mem_filter.mp (mem_filter.mp hf).1).2⟩
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hSub).trans (hD u))
      (mul_nonneg hk hm)
  nlinarith only [hA,hB]

/-- The vertex count is at most two for the union of two matchings,
including when their priorities change on common edges. -/
theorem incidentEdges_union_matchings_card_le_two (G : SimpleGraph V)
    (S M N : Finset G.edgeSet) (hM : M ∈ matchings (edgeConflict G) S)
    (hN : N ∈ matchings (edgeConflict G) S) (v : V) :
    (incidentEdges G (M ∪ N) v).card ≤ 2 := by
  have hEq : incidentEdges G (M ∪ N) v = incidentEdges G M v ∪ incidentEdges G N v := by
    ext e
    simp only [incidentEdges,mem_filter,mem_union]
    tauto
  rw [hEq]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (matching_one_incident G S M hM v) (matching_one_incident G S N hN v))

/-- Expected late-color vertex costs count tentative edges with their
total edge marginal. This is the vertex contribution to (68). -/
theorem mean_tentative_incident_count_le {n : ℕ} {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (G : SimpleGraph V) (J : Finset (Fin n)) (T : Finset G.edgeSet) (v : V)
    (sample : ∀ j, A j → Finset G.edgeSet) (q : ∀ j, A j → ℝ) (B : ℝ)
    (hBound : ∀ e ∈ incidentEdges G T v,
      (∑ j ∈ J, ∑ a, if e ∈ sample j a then q j a else 0) ≤ B) :
    (∑ j ∈ J, ∑ a, q j a*((incidentEdges G (T ∩ sample j a) v).card:ℝ)) ≤
      ((incidentEdges G T v).card:ℝ)*B := by
  have hCount (j : Fin n) (a : A j) :
      ((incidentEdges G (T ∩ sample j a) v).card:ℝ) =
        ∑ e ∈ incidentEdges G T v, if e ∈ sample j a then (1:ℝ) else 0 := by
    rw [← sum_filter]
    have hEq : (incidentEdges G T v).filter (fun e => e ∈ sample j a) =
      incidentEdges G (T ∩ sample j a) v := by
      ext e
      simp only [incidentEdges,mem_filter,mem_inter]
      tauto
    simp [hEq]
  simp_rw [hCount]
  have h := weighted_matching_expectation_sum q (fun j a e => e ∈ sample j a) J
    (incidentEdges G T v) id (fun _ => 1)
  simp only [id_eq,one_mul] at h
  exact h.trans_le ((sum_le_sum hBound).trans_eq (by simp))

/-- The weights of the late colors can be averaged directly through
the finite vertex-deletion recurrence. -/
theorem mean_vertexEdgeInfluence {n : ℕ} {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (G : SimpleGraph V) (J : Finset (Fin n)) (q : ∀ j, A j → ℝ)
    (cap : G.edgeSet → ℝ) (dV : ∀ j, A j → V → ℝ) (dE : ∀ j, A j → G.edgeSet → ℝ)
    (r : ℕ) (S : Finset G.edgeSet) (v : V) :
    (∑ j ∈ J, ∑ a, q j a*vertexEdgeInfluence G cap (dV j a) (dE j a) r S v) =
      vertexEdgeInfluence G cap (fun u => ∑ j ∈ J, ∑ a, q j a*dV j a u)
        (fun e => ∑ j ∈ J, ∑ a, q j a*dE j a e) r S v := by
  induction r generalizing S v with
  | zero => rfl
  | succ r ih =>
    let I (j : Fin n) (a : A j) (e : G.edgeSet) :=
      vertexEdgeInfluence G cap (dV j a) (dE j a) r (deleteVertexEdges G S v) (oppositeEndpoint G e v)
    have hTerm (j : Fin n) (a : A j) :
        q j a*vertexEdgeInfluence G cap (dV j a) (dE j a) (r+1) S v =
        q j a*dV j a v+∑ e ∈ incidentEdges G S v, cap e*(q j a*dE j a e+q j a*I j a e) := by
      rw [vertexEdgeInfluence,mul_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro e _
      dsimp only [I]
      ring
    simp_rw [hTerm,sum_add_distrib]
    rw [vertexEdgeInfluence]
    congr 1
    conv_lhs =>
      enter [2,j]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← ih (deleteVertexEdges G S v) (oppositeEndpoint G e v)]
    simp_rw [← mul_sum]
    congr 1
    simp only [sum_add_distrib,I]

/-- The sum of the expected late-coordinate costs has the correct
order of magnitude in (68)–(69), using only the total marginal per
edge and the degree bound on the host of the tentative winners. -/
theorem aggregate_late_mean_influence_le {n : ℕ} {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (G : SimpleGraph V) (J : Finset (Fin n)) (q : ∀ j, A j → ℝ) (hq : ∀ j a, 0 ≤ q j a)
    (sample : ∀ j, A j → Finset G.edgeSet) (S T : Finset G.edgeSet)
    (k K m D B : ℝ) (hk : 0 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hCap : IncidentActivityBound G (fun _ => k) S K)
    (hDegree : ∀ u, ((incidentEdges G T u).card:ℝ) ≤ D)
    (hMass : ∀ e, (∑ j ∈ J, ∑ a, if e ∈ sample j a then q j a else 0) ≤ B)
    (r : ℕ) (v : V) :
    (∑ j ∈ J, ∑ a, q j a * vertexEdgeInfluence G (fun _ => k)
      (fun u => ((incidentEdges G (T ∩ sample j a) u).card:ℝ))
      (fun f => if f ∈ sample j a then m else 0) r S v) ≤
      (B*(D+K*m))*∑ t ∈ range (r+1), K^t := by
  rw [mean_vertexEdgeInfluence]
  refine vertexEdgeInfluence_le_of_local_budget G _ _ _ (fun _ => hk) ?_ K _ hK
    (by positivity) r S hCap ?_ v
  · intro e
    exact sum_nonneg fun j _ => sum_nonneg fun a _ =>
      mul_nonneg (hq j a) (by split <;> first | exact hm | exact le_rfl)
  · intro u
    have hVert := (mean_tentative_incident_count_le G J T u sample q B (fun e _ => hMass e)).trans
      (mul_le_mul_of_nonneg_right (hDegree u) hB)
    have hEdge (e : G.edgeSet) :
        (∑ j ∈ J, ∑ a, q j a*(if e ∈ sample j a then m else 0)) ≤ B*m := by
      have hFactor (j : Fin n) (a : A j) :
          q j a*(if e ∈ sample j a then m else 0) = (if e ∈ sample j a then q j a else 0)*m := by
        by_cases h : e ∈ sample j a <;> simp [h]
      simp_rw [hFactor,← sum_mul]
      exact mul_le_mul_of_nonneg_right (hMass e) hm
    have hSum : (∑ e ∈ incidentEdges G S u, k*
        (∑ j ∈ J, ∑ a, q j a*(if e ∈ sample j a then m else 0))) ≤ K*(B*m) := by
      calc
        _ ≤ ∑ e ∈ incidentEdges G S u, k*(B*m) := sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (hEdge e) hk
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hCap u) (mul_nonneg hB hm)
    nlinarith only [hVert,hSum]

end OverfullWork.Kahn
