module

public import OverfullWork.KahnVertexPerturbation

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- A tentative assignment survives the new competitor unless the
competitor samples the edge and outranks the tentative winner there. -/
noncomputable def wonAgainst (G : SimpleGraph V) (tentative competitor : Finset G.edgeSet)
    (outranks : G.edgeSet → Prop) : Finset G.edgeSet :=
  tentative.filter fun e => e ∈ competitor → ¬ outranks e

/-- The vertices covered by the edges assigned to a color. -/
def blockedBy (G : SimpleGraph V) (assigned : Finset G.edgeSet) (v : V) : Prop :=
  ∃ e ∈ assigned, v ∈ e.val

/-- A vertex can change status only if a tentative winning edge
incident to it lies in the symmetric difference of the two samples.
This is the vertex mechanism of Kahn's (58). -/
theorem blockedBy_wonAgainst_agreement (G : SimpleGraph V)
    (T M N D : Finset G.edgeSet) (p q : G.edgeSet → Prop) (v : V)
    (hTie : ∀ e ∉ D, (e ∈ M → ¬ p e) ↔ (e ∈ N → ¬ q e))
    (hNo : ∀ e ∈ T ∩ D, v ∉ e.val) :
    blockedBy G (wonAgainst G T M p) v ↔ blockedBy G (wonAgainst G T N q) v := by
  have hSame (e : G.edgeSet) (he : e ∈ T) (hv : v ∈ e.val) :=
    hTie e (fun h => hNo e (mem_inter.mpr ⟨he,h⟩) hv)
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨heT,heM⟩ := mem_filter.mp he
    exact ⟨e,mem_filter.mpr ⟨heT,(hSame e heT hv).mp heM⟩,hv⟩
  · rintro ⟨e,he,hv⟩
    obtain ⟨heT,heN⟩ := mem_filter.mp he
    exact ⟨e,mem_filter.mpr ⟨heT,(hSame e heT hv).mpr heN⟩,hv⟩

/-- An explicit ban outside the symmetric difference is unchanged.
This is the edge mechanism of Kahn's (59). -/
theorem ban_agreement_of_not_sample_diff (G : SimpleGraph V)
    (H M N : Finset G.edgeSet) (e : G.edgeSet) (he : e ∉ (M \ N) ∪ (N \ M)) :
    e ∈ H ∪ M ↔ e ∈ H ∪ N := by
  have hSame : e ∈ M ↔ e ∈ N := by
    simp only [mem_union,mem_sdiff] at he
    tauto
  simp only [mem_union,hSame]

/-- Single-competitor influence in (57) for a surviving queried edge.
The two coordinates charged along the truncated deletion recurrence
are the vertices hit by changed tentative winners, and the explicitly
changed edge bans. The common activity bound can be chosen independently
of the distinguished color. -/
theorem truncatedMarginal_one_competitor_of_agreement (G : SimpleGraph V)
    (a cap : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e) (hcap : ∀ e, a e ≤ cap e)
    (r : ℕ) (S H T M N D : Finset G.edgeSet) (p q : G.edgeSet → Prop)
    (hSample : ∀ f ∉ D, f ∈ M ↔ f ∈ N)
    (hTie : ∀ f ∉ D, (f ∈ M → ¬ p f) ↔ (f ∈ N → ¬ q f))
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (he : e ∈ S)
    (hH : e ∉ H ∪ M) (hJ : e ∉ H ∪ N) :
    let dV := fun u : V => if blockedBy G (T ∩ D) u then (1:ℝ) else 0
    let dE := fun f : G.edgeSet => if f ∈ D then (1:ℝ) else 0
    let left := filteredRoundSupport G S (H ∪ M) (blockedBy G (wonAgainst G T M p))
    let right := filteredRoundSupport G S (H ∪ N) (blockedBy G (wonAgainst G T N q))
    |truncatedMarginal G a r left e v-truncatedMarginal G a r right e v| ≤
      a e * (vertexEdgeInfluence G cap dV dE r S v +
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) := by
  intro dV dE left right
  exact truncatedMarginal_perturbation_of_masks G a cap dE dV ha hcap
    (fun u => by dsimp only [dV]; split <;> norm_num)
    (fun f => by dsimp only [dE]; split <;> norm_num)
    (H ∪ M) (H ∪ N) (blockedBy G (wonAgainst G T M p)) (blockedBy G (wonAgainst G T N q))
    (fun u => by
      by_cases h : blockedBy G (T ∩ D) u
      · exact Or.inr (by simp [dV,h])
      · exact Or.inl (blockedBy_wonAgainst_agreement G T M N D p q u hTie
          (fun f hf hv' => h ⟨f,hf,hv'⟩)))
    (fun f => by
      by_cases h : f ∈ D
      · exact Or.inr (by simp [dE,h])
      · exact Or.inl (by simp only [mem_union,hSample f h]))
    r S e v hv he hH hJ

/-- When only the sampled matching changes, costs are charged to its
symmetric difference with the other history. This includes a late
color resampled from the empty matching. -/
theorem truncatedMarginal_one_competitor (G : SimpleGraph V)
    (a cap : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e) (hcap : ∀ e, a e ≤ cap e)
    (r : ℕ) (S H T M N : Finset G.edgeSet) (p : G.edgeSet → Prop)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (he : e ∈ S)
    (hH : e ∉ H ∪ M) (hJ : e ∉ H ∪ N) :
    let D := (M \ N) ∪ (N \ M)
    let dV := fun u : V => if blockedBy G (T ∩ D) u then (1:ℝ) else 0
    let dE := fun f : G.edgeSet => if f ∈ D then (1:ℝ) else 0
    let left := filteredRoundSupport G S (H ∪ M) (blockedBy G (wonAgainst G T M p))
    let right := filteredRoundSupport G S (H ∪ N) (blockedBy G (wonAgainst G T N p))
    |truncatedMarginal G a r left e v-truncatedMarginal G a r right e v| ≤
      a e * (vertexEdgeInfluence G cap dV dE r S v +
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) := by
  intro D dV dE left right
  have hSame (f : G.edgeSet) (hf : f ∉ D) : f ∈ M ↔ f ∈ N := by
    simpa only [empty_union] using ban_agreement_of_not_sample_diff G ∅ M N f hf
  exact truncatedMarginal_one_competitor_of_agreement G a cap ha hcap r S H T M N D p p hSame
    (fun f hf => by rw [hSame f hf]) e v hv he hH hJ

/-- Empty-baseline and general resampling can change the priority
rule as well. Charging the union covers changes at edges sampled in
both histories with different priorities. -/
theorem truncatedMarginal_one_competitor_with_priorities (G : SimpleGraph V)
    (a cap : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e) (hcap : ∀ e, a e ≤ cap e)
    (r : ℕ) (S H T M N : Finset G.edgeSet) (p q : G.edgeSet → Prop)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (he : e ∈ S)
    (hH : e ∉ H ∪ M) (hJ : e ∉ H ∪ N) :
    let D := M ∪ N
    let dV := fun u : V => if blockedBy G (T ∩ D) u then (1:ℝ) else 0
    let dE := fun f : G.edgeSet => if f ∈ D then (1:ℝ) else 0
    let left := filteredRoundSupport G S (H ∪ M) (blockedBy G (wonAgainst G T M p))
    let right := filteredRoundSupport G S (H ∪ N) (blockedBy G (wonAgainst G T N q))
    |truncatedMarginal G a r left e v-truncatedMarginal G a r right e v| ≤
      a e * (vertexEdgeInfluence G cap dV dE r S v +
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) := by
  intro D dV dE left right
  have hAbsent (f : G.edgeSet) (hf : f ∉ D) : f ∉ M ∧ f ∉ N := by
    simpa only [D,mem_union,not_or] using hf
  exact truncatedMarginal_one_competitor_of_agreement G a cap ha hcap r S H T M N D p q
    (fun f hf => by simp [(hAbsent f hf).1,(hAbsent f hf).2])
    (fun f hf => by simp [(hAbsent f hf).1,(hAbsent f hf).2]) e v hv he hH hJ

/-- A changed edge belongs to at most one tentative winner. Thus the
sum of the vertex indicators across colors costs at most the number
of changed incident edges, regardless of the palette size. -/
theorem sum_tentative_vertex_indicators_le {I : Type*} (G : SimpleGraph V)
    (Q : Finset I) (T : I → Finset G.edgeSet) (D : Finset G.edgeSet) (v : V)
    (hDis : (Q : Set I).Pairwise fun i j => Disjoint (T i) (T j)) :
    (∑ i ∈ Q, if blockedBy G (T i ∩ D) v then (1:ℝ) else 0) ≤
      ((incidentEdges G D v).card:ℝ) := by
  let E := incidentEdges G D v
  have hOne (i : I) :
      (if blockedBy G (T i ∩ D) v then (1:ℝ) else 0) ≤
        ∑ e ∈ E, if e ∈ T i then (1:ℝ) else 0 := by
    split
    next h =>
      obtain ⟨e,he,hv⟩ := h
      obtain ⟨heT,heD⟩ := mem_inter.mp he
      have hPay := single_le_sum (s := E) (f := fun e => if e ∈ T i then (1:ℝ) else 0)
        (fun f _ => by split <;> norm_num) (mem_filter.mpr ⟨heD,hv⟩)
      simpa only [heT,ite_true] using hPay
    next =>
      exact sum_nonneg fun e _ => by split <;> norm_num
  refine (sum_le_sum fun i _ => hOne i).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ E, (1:ℝ) := by
      refine sum_le_sum fun e _ => ?_
      by_cases h : ∃ i ∈ Q, e ∈ T i
      · obtain ⟨i,hi,he⟩ := h
        rw [sum_eq_single_of_mem i hi]
        · simp [he]
        · intro j hj hji
          have hNo : e ∉ T j := fun hjT => disjoint_left.mp (hDis hj hi hji) hjT he
          simp [hNo]
      · push Not at h
        simp only [sum_ite,filter_false_of_mem h,sum_empty,sum_const_zero,add_zero,zero_le_one]
    _ = _ := by simp [E]

theorem sum_tentative_vertex_indicators_le_union {I : Type*} (G : SimpleGraph V)
    (Q : Finset I) (T : I → Finset G.edgeSet) (D : Finset G.edgeSet) (v : V)
    (hDis : (Q : Set I).Pairwise fun i j => Disjoint (T i) (T j)) :
    (∑ i ∈ Q, if blockedBy G (T i ∩ D) v then (1:ℝ) else 0) ≤
      ((incidentEdges G ((Q.biUnion T) ∩ D) v).card:ℝ) := by
  refine le_trans (Eq.le ?_) (sum_tentative_vertex_indicators_le G Q T ((Q.biUnion T) ∩ D) v hDis)
  apply sum_congr rfl
  intro i hi
  have h : T i ∩ D = T i ∩ ((Q.biUnion T) ∩ D) := by
    ext e
    simp only [mem_inter]
    exact ⟨fun he => ⟨he.1,mem_biUnion.mpr ⟨i,hi,he.1⟩,he.2⟩,fun he => ⟨he.1,he.2.2⟩⟩
  rw [h]

end OverfullWork.Kahn
