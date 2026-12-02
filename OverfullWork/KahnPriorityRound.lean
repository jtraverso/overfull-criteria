module

public import OverfullWork.KahnAggregateInfluence

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V I P : Type*} [DecidableEq V] [DecidableEq I] [LinearOrder P]

/-- Edges sampled by color `i` and won against all other
colors in the specified palette. Priorities may depend on the edge. -/
noncomputable def priorityAssigned (G : SimpleGraph V) (Q : Finset I)
    (M : I → Finset G.edgeSet) (score : I → G.edgeSet → P) (i : I) : Finset G.edgeSet :=
  (M i).filter fun e => ∀ j ∈ Q, j ≠ i → e ∈ M j → score j e < score i e

theorem priorityAssigned_subset_sample (G : SimpleGraph V) (Q : Finset I)
    (M : I → Finset G.edgeSet) (score : I → G.edgeSet → P) (i : I) :
    priorityAssigned G Q M score i ⊆ M i :=
  filter_subset _ _

theorem priorityAssigned_disjoint (G : SimpleGraph V) (Q : Finset I)
    (M : I → Finset G.edgeSet) (score : I → G.edgeSet → P) :
    (Q : Set I).Pairwise fun i j => Disjoint (priorityAssigned G Q M score i) (priorityAssigned G Q M score j) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨hMi,hWin⟩ := mem_filter.mp he
  obtain ⟨hMj,hWin'⟩ := mem_filter.mp hf
  exact (not_lt_of_gt (hWin j hj hne.symm hMj)) (hWin' i hi hne hMi)

theorem priorityAssigned_antitone (G : SimpleGraph V) (Q R : Finset I)
    (hQR : Q ⊆ R) (M : I → Finset G.edgeSet) (score : I → G.edgeSet → P) (i : I) :
    priorityAssigned G R M score i ⊆ priorityAssigned G Q M score i := by
  intro e he
  obtain ⟨heM,h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨heM,fun j hj => h j (hQR hj)⟩

/-- Reintroducing a single competitor into the palette filters
the tentative winners by its matching and its edge priorities. -/
theorem priorityAssigned_eq_wonAgainst_erase (G : SimpleGraph V) (Q : Finset I)
    (M : I → Finset G.edgeSet) (score : I → G.edgeSet → P) (i j : I)
    (hj : j ∈ Q) (hji : j ≠ i) :
    priorityAssigned G Q M score i =
      wonAgainst G (priorityAssigned G (Q.erase j) M score i) (M j)
        (fun e => ¬ score j e < score i e) := by
  ext e
  simp only [priorityAssigned,wonAgainst,mem_filter,not_not]
  constructor
  · rintro ⟨heM,h⟩
    exact ⟨⟨heM,fun k hk => h k (mem_of_mem_erase hk)⟩,h j hj hji⟩
  · rintro ⟨⟨heM,h⟩,hOne⟩
    refine ⟨heM,fun k hk hki => ?_⟩
    by_cases hkj : k = j
    · simpa only [hkj] using hOne
    · exact h k (mem_erase.mpr ⟨hkj,hk⟩) hki

/-- After a late color is erased, its competitors' tentative winners
at the query are contained in the winners computed from the early
block alone. The latter depends only on the initial block. -/
theorem priorityAssigned_biUnion_early (G : SimpleGraph V) (Q C : Finset I)
    (M : I → Finset G.edgeSet) (score : I → G.edgeSet → P) (hQC : Q ⊆ C) (j : I) (hj : j ∉ Q) :
    Q.biUnion (priorityAssigned G (C.erase j) M score) ⊆
      Q.biUnion (priorityAssigned G Q M score) := by
  intro e he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨i,hi,priorityAssigned_antitone G Q (C.erase j) ?_ M score i he⟩
  intro k hk
  exact mem_erase.mpr ⟨fun h => hj (h ▸ hk),hQC hk⟩

/-- The truncated statistic at the query in the priority round. -/
noncomputable def roundTruncatedMarginalMass (G : SimpleGraph V) (Q C : Finset I)
    (A M : I → Finset G.edgeSet) (a : I → G.edgeSet → ℝ)
    (score : I → G.edgeSet → P) (r : ℕ) (e : G.edgeSet) (v : V) : ℝ :=
  ∑ i ∈ Q, truncatedMarginal G (a i) r
    (filteredRoundSupport G (A i) (C.biUnion M) (blockedBy G (priorityAssigned G C M score i))) e v

/-- Realizing the aggregate variation for a resampled priority
coordinate. The union of the samples pays for changes in both the
sample and its priorities. -/
theorem roundTruncatedMarginalMass_resample_le (G : SimpleGraph V)
    (Q C : Finset I) (hQC : Q ⊆ C) (j : I) (hj : j ∈ C)
    (S : Finset G.edgeSet) (A M N : I → Finset G.edgeSet) (a : I → G.edgeSet → ℝ)
    (cap : G.edgeSet → ℝ) (hc : ∀ e, 0 ≤ cap e) (ha : ∀ i ∈ Q, ∀ e, 0 ≤ a i e)
    (hcap : ∀ i ∈ Q, ∀ e, a i e ≤ cap e) (hA : ∀ i ∈ Q, A i ⊆ S)
    (p q : I → G.edgeSet → P)
    (hSample : ∀ i, i ≠ j → M i = N i) (hScore : ∀ i, i ≠ j → p i = q i)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (he : ∀ i ∈ Q, e ∈ A i)
    (hM : e ∉ C.biUnion M) (hN : e ∉ C.biUnion N) :
    let D := M j ∪ N j
    let T := priorityAssigned G (C.erase j) M p
    let dV := fun u : V => ((incidentEdges G (((Q.erase j).biUnion T) ∩ D) u).card:ℝ)
    let dE := fun f : G.edgeSet => if f ∈ D then ((Q.erase j).card:ℝ) else 0
    let own := if j ∈ Q then cap e else 0
    |roundTruncatedMarginalMass G Q C A M a p r e v-
      roundTruncatedMarginalMass G Q C A N a q r e v| ≤
      own+cap e*(vertexEdgeInfluence G cap dV dE r S v+
        vertexEdgeInfluence G cap dV dE r (deleteVertexEdges G S v) (oppositeEndpoint G e v)) := by
  intro D T dV dE own
  let H := (C.erase j).biUnion M
  have hOcc (B : I → Finset G.edgeSet) :
      C.biUnion B = ((C.erase j).biUnion B) ∪ B j := by
    ext f
    simp only [mem_biUnion,mem_union,mem_erase]
    constructor
    · rintro ⟨k,hk,hfk⟩
      by_cases hkj : k = j
      · exact Or.inr (hkj ▸ hfk)
      · exact Or.inl ⟨k,⟨hkj,hk⟩,hfk⟩
    · rintro (⟨k,⟨_,hk⟩,hfk⟩ | hfj)
      · exact ⟨k,hk,hfk⟩
      · exact ⟨j,hj,hfj⟩
  have hH : (C.erase j).biUnion N = H := by
    exact biUnion_congr rfl (fun i hi => (hSample i (mem_erase.mp hi).1).symm)
  have hT (i : I) (hi : i ∈ Q.erase j) : priorityAssigned G (C.erase j) N q i = T i := by
    have hij := (mem_erase.mp hi).1
    ext f
    simp only [T,priorityAssigned,mem_filter]
    rw [← hSample i hij]
    have h1 : (∀ k ∈ C.erase j, k ≠ i → f ∈ N k → q k f < q i f) ↔
        (∀ k ∈ C.erase j, k ≠ i → f ∈ M k → p k f < p i f) := by
      constructor <;> intro h k hk hk' hfk
      · simpa only [← hSample k (mem_erase.mp hk).1,← hScore k (mem_erase.mp hk).1,← hScore i hij] using
          h k hk hk' (hSample k (mem_erase.mp hk).1 ▸ hfk)
      · simpa only [hScore k (mem_erase.mp hk).1,hScore i hij] using
          h k hk hk' ((hSample k (mem_erase.mp hk).1).symm ▸ hfk)
    exact and_congr_right' h1
  have hDis : ((Q.erase j : Finset I) : Set I).Pairwise fun i k => Disjoint (T i) (T k) :=
    (priorityAssigned_disjoint G (C.erase j) M p).mono (fun i hi =>
      mem_erase.mpr ⟨(mem_erase.mp hi).1,hQC (mem_of_mem_erase hi)⟩)
  have hAbsent (f : G.edgeSet) (hf : f ∉ D) : f ∉ M j ∧ f ∉ N j := by
    simpa only [D,mem_union,not_or] using hf
  unfold roundTruncatedMarginalMass
  refine sum_truncatedMarginal_one_competitor G S Q j A (fun _ => H) T a cap hc ha hcap hA
    (M j) (N j) D (fun i f => ¬ p j f < p i f) (fun i f => ¬ q j f < q i f)
    (fun f hf => by simp [(hAbsent f hf).1,(hAbsent f hf).2])
    (fun _ _ f hf => by simp [(hAbsent f hf).1,(hAbsent f hf).2])
    hDis r e v hv he (fun _ _ => by simpa only [hOcc M] using hM)
    (fun _ _ => by simpa only [hOcc N,hH] using hN) _ _ ?_ ?_
  · intro i hi
    rw [hOcc M,priorityAssigned_eq_wonAgainst_erase G C M p i j hj (mem_erase.mp hi).1.symm]
  · intro i hi
    rw [hOcc N,hH,priorityAssigned_eq_wonAgainst_erase G C N q i j hj (mem_erase.mp hi).1.symm,hT i hi]

end OverfullWork.Kahn
