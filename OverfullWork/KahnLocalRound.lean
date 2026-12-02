module

public import OverfullWork.KahnConditionedEdgeStatistic
public import OverfullWork.KahnLocalGeometry
public import OverfullWork.KahnLocalLemma

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {n : ℕ}

/-- At a host edge, record the colors that sampled it and the color assigned to it. -/
noncomputable def roundEdgeObservation (G : SimpleGraph V) (S : Finset G.edgeSet)
    (M : Fin n → Finset G.edgeSet) (t : ↥S → Option (Fin n)) (d : ↥S) :
    Finset (Fin n) × Option (Fin n) :=
  (univ.filter fun j => d.val ∈ M j,t d)

omit [Fintype V] in
private theorem sampled_membership_of_observation_eq (G : SimpleGraph V)
    (S : Finset G.edgeSet) {M N : Fin n → Finset G.edgeSet}
    {t u : ↥S → Option (Fin n)} {d : ↥S}
    (h : roundEdgeObservation G S M t d = roundEdgeObservation G S N u d) (c : Fin n) :
    d.val ∈ M c ↔ d.val ∈ N c := by
  have hSet := congrArg (fun a : Finset (Fin n) × Option (Fin n) => c ∈ a.1) h
  simpa [roundEdgeObservation] using Iff.of_eq hSet

theorem siteRemoteEdges_far (G : SimpleGraph V) (S : Finset G.edgeSet)
    (s : ℕ) (i : V ⊕ ↥S) (v : V) (hv : v ∈ siteVertices G S i) :
    RemoteFrom G v s (remoteEdges G S (siteRemoteEdges G S s i)) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_map.mp he
  exact (mem_siteRemoteEdges G S s i d).mp hd v hv

omit [Fintype V] [DecidableEq V] in
private theorem mem_remoteEdges_subtype (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (d : ↥S) : d.val ∈ remoteEdges G S R ↔ d ∈ R := by
  constructor
  · intro h
    obtain ⟨f,hf,hfd⟩ := mem_map.mp h
    exact (Subtype.ext hfd : f = d) ▸ hf
  · exact fun h => mem_map.mpr ⟨d,h,rfl⟩

/-- Equality of the observations near an edge preserves both its survival
and its truncated sum. No probabilistic assumption is needed here. -/
theorem edge_read_local (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U M N : Fin n → Finset G.edgeSet) (hM : ∀ c, M c ⊆ S) (hN : ∀ c, N c ⊆ S)
    (a : Fin n → G.edgeSet → ℝ) (Q : Finset (Fin n)) (r : ℕ)
    (d : ↥S) (v : V) (hv : v ∈ d.val.val) (t u : ↥S → Option (Fin n))
    (hEq : ∀ f ∉ siteRemoteEdges G S (r+2) (.inr d),
      roundEdgeObservation G S M t f = roundEdgeObservation G S N u f) :
    (d.val ∈ edgesAfterRound S M ↔ d.val ∈ edgesAfterRound S N) ∧
      uniformTruncatedMarginalMass G S Q U M a r d.val v t =
        uniformTruncatedMarginalMass G S Q U N a r d.val v u := by
  let R := siteRemoteEdges G S (r+2) (.inr d)
  have hNear : d ∉ R := by
    intro hd
    have h := (mem_siteRemoteEdges G S (r+2) (.inr d) d).mp hd v
      (Sym2.mem_toFinset.mpr hv) v hv
    simp at h
  constructor
  · unfold edgesAfterRound
    simp only [mem_sdiff,mem_biUnion,mem_univ,true_and,d.property]
    exact not_congr (exists_congr fun c => sampled_membership_of_observation_eq G S (hEq d hNear) c)
  · have hFar (z : V) (hz : z ∈ d.val.val) : RemoteFrom G z (r+2) (remoteEdges G S R) :=
      siteRemoteEdges_far G S (r+2) (.inr d) z (Sym2.mem_toFinset.mpr hz)
    rw [uniformTruncatedMarginalMass_eq_erase_remote G S R Q U M a r _ v hv hFar t,
      uniformTruncatedMarginalMass_eq_erase_remote G S R Q U N a r _ v hv hFar u]
    have hSamples (c : Fin n) : M c \ remoteEdges G S R = N c \ remoteEdges G S R := by
      ext f
      by_cases hf : f ∈ S
      · let f' : ↥S := ⟨f,hf⟩
        change (f' : G.edgeSet) ∈ _ ↔ (f' : G.edgeSet) ∈ _
        simp only [mem_sdiff,mem_remoteEdges_subtype]
        exact and_congr_left fun hn => sampled_membership_of_observation_eq G S (hEq f' hn) c
      · have hmf : f ∉ M c := fun h => hf (hM c h)
        have hnf : f ∉ N c := fun h => hf (hN c h)
        simp only [mem_sdiff,hmf,hnf,false_and]
    have hAssign : omitRemoteAssignments R t = omitRemoteAssignments R u := by
      funext f
      by_cases hf : f ∈ R
      · simp [omitRemoteAssignments,hf]
      · simpa only [omitRemoteAssignments,ite_eq_right hf,roundEdgeObservation] using
          congrArg Prod.snd (hEq f hf)
    rw [funext hSamples,hAssign]

/-- The residual degree depends just on observations at incident edges. -/
theorem vertex_read_local (G : SimpleGraph V) (S : Finset G.edgeSet)
    (M N : Fin n → Finset G.edgeSet) (v : V) (t u : ↥S → Option (Fin n))
    (hEq : ∀ f ∉ siteRemoteEdges G S 1 (.inl v),
      roundEdgeObservation G S M t f = roundEdgeObservation G S N u f) :
    residualDegree G (edgesAfterRound S M) v = residualDegree G (edgesAfterRound S N) v := by
  unfold residualDegree
  congr 2
  ext f
  simp only [edgesAfterRound,mem_filter,mem_sdiff,mem_biUnion,mem_univ,true_and]
  by_cases hf : f ∈ S
  · let d : ↥S := ⟨f,hf⟩
    by_cases hv : v ∈ f.val
    · have hNear : d ∉ siteRemoteEdges G S 1 (.inl v) := by
        intro hd
        have h := (mem_siteRemoteEdges G S 1 (.inl v) d).mp hd v (mem_singleton_self v) v hv
        simp at h
      simp only [hf,hv,true_and,and_true]
      exact not_congr (exists_congr fun c => sampled_membership_of_observation_eq G S (hEq d hNear) c)
    · simp [hv]
  · simp [hf]

/-- Edges recorded as present for a color by a remote observation. -/
noncomputable def patternSampledEdges (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n)) (c : Fin n) : Finset G.edgeSet :=
  (R.attach.filter fun d => c ∈ (z d).1).map
    ((Function.Embedding.subtype (· ∈ R)).trans (Function.Embedding.subtype (· ∈ S)))

/-- Extend the remote assignment by empty entries outside the recorded set. -/
noncomputable def patternAssignment (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n)) (d : ↥S) : Option (Fin n) :=
  if hd : d ∈ R then (z ⟨d,hd⟩).2 else none

omit [Fintype V] [DecidableEq V] in
theorem patternSampledEdges_subset (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n)) (c : Fin n) :
    patternSampledEdges G S R z c ⊆ remoteEdges G S R := by
  intro f hf
  obtain ⟨d,_,rfl⟩ := mem_map.mp hf
  exact mem_map.mpr ⟨d.val,d.property,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem mem_patternSampledEdges (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n)) (c : Fin n) (d : ↥R) :
    d.val.val ∈ patternSampledEdges G S R z c ↔ c ∈ (z d).1 := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := mem_map.mp h
    have hfd : f = d := Subtype.ext (Subtype.ext he)
    exact hfd ▸ (mem_filter.mp hf).2
  · intro h
    exact mem_map.mpr ⟨d,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩

omit [Fintype V] in
/-- A fiber of the observations is precisely a present/absent matching
specification together with the prescribed assignments. -/
theorem roundEdgeObservation_fiber_iff (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n))
    (M : Fin n → Finset G.edgeSet) (t : ↥S → Option (Fin n)) :
    (fun d : ↥R => roundEdgeObservation G S M t d.val) = z ↔
      (∀ j, patternSampledEdges G S R z j ⊆ M j ∧
        Disjoint (remoteEdges G S R \ patternSampledEdges G S R z j) (M j)) ∧
      (∀ d ∈ R, t d = patternAssignment G S R z d) := by
  let F := patternSampledEdges G S R z
  constructor
  · intro h
    have hAt (d : ↥R) (j : Fin n) : d.val.val ∈ M j ↔ d.val.val ∈ F j := by
      rw [mem_patternSampledEdges]
      rw [← congrFun h d]
      simp [roundEdgeObservation]
    refine ⟨fun j => ⟨?_,?_⟩,?_⟩
    · intro f hf
      obtain ⟨d,hd,rfl⟩ := mem_map.mp (patternSampledEdges_subset G S R z j hf)
      exact (hAt ⟨d,hd⟩ j).mpr hf
    · apply Finset.disjoint_left.mpr
      intro f hf hm
      obtain ⟨d,hd,rfl⟩ := mem_map.mp (mem_sdiff.mp hf).1
      exact (mem_sdiff.mp hf).2 ((hAt ⟨d,hd⟩ j).mp hm)
    · intro d hd
      have hAt := congrArg Prod.snd (congrFun h ⟨d,hd⟩)
      simpa [roundEdgeObservation,patternAssignment,hd] using hAt
  · rintro ⟨hSample,hAssign⟩
    funext d
    refine Prod.ext ?_ ?_
    · ext j
      change j ∈ (univ.filter fun c => d.val.val ∈ M c) ↔ j ∈ (z d).1
      simp only [mem_filter,mem_univ,true_and,← mem_patternSampledEdges G S R z j d]
      constructor
      · intro hm
        by_contra hn
        have hRemote : d.val.val ∈ remoteEdges G S R := mem_map.mpr ⟨d.val,d.property,rfl⟩
        exact (Finset.disjoint_left.mp (hSample j).2 (mem_sdiff.mpr ⟨hRemote,hn⟩)) hm
      · exact fun hf => (hSample j).1 hf
    · simpa [roundEdgeObservation,patternAssignment,d.property] using hAssign d.val d.property

/-- The bad events of the mixed degree and truncated-marginal round. -/
noncomputable def mixedRoundBad (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U M : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (r : ℕ) (t : ↥S → Option (Fin n)) (degBound : V → ℝ) (ε : ℝ) :
    V ⊕ ↥S → Prop
  | .inl v => degBound v ≤ residualDegree G (edgesAfterRound S M) v
  | .inr d => d.val ∈ edgesAfterRound S M ∧
      ε ≤ |uniformTruncatedMarginalMass G S (univ.filter fun c => d.val ∈ U c)
        U M a r d.val d.val.val.out.1 t - 1|

/-- The simultaneous selection step for the concrete bad events of
Kahn's round, given the conditional bounds on their remote fibers. -/
theorem mixed_round_avoids_bad_events {Ω : Type*} [Fintype Ω]
    (G : SimpleGraph V) (S : Finset G.edgeSet) (U : Fin n → Finset G.edgeSet)
    (a : Fin n → G.edgeSet → ℝ) (r R B : ℕ) (degBound : V → ℝ) (ε : ℝ)
    (M : Ω → Fin n → Finset G.edgeSet) (t : Ω → ↥S → Option (Fin n))
    (hM : ∀ x c, M x c ⊆ S) (hDeg : ∀ v, G.degree v ≤ B)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hw₁ : 0 < ∑ x, w x) (p : ℝ) (hp : 0 ≤ p)
    (hThreshold : Real.exp 1*p*((2*(B+1)^(R+(r+2)+2) : ℕ)+1 : ℝ) ≤ 1)
    (hBound : ∀ (i : V ⊕ ↥S)
      (z : ↥(siteRemoteEdges G S R i) → Finset (Fin n) × Option (Fin n)),
      eventMass w (fun x =>
        (fun d : ↥(siteRemoteEdges G S R i) => roundEdgeObservation G S (M x) (t x) d.val) = z ∧
        mixedRoundBad G S U (M x) a r (t x) degBound ε i) ≤
      p*eventMass w (fun x =>
        (fun d : ↥(siteRemoteEdges G S R i) => roundEdgeObservation G S (M x) (t x) d.val) = z)) :
    ∃ x, 0 < w x ∧ ∀ i, ¬ mixedRoundBad G S U (M x) a r (t x) degBound ε i := by
  let bad i x := mixedRoundBad G S U (M x) a r (t x) degBound ε i
  let near := siteNeighborhood G S (R+(r+2)+1)
  let Pat (i : V ⊕ ↥S) := ↥(siteRemoteEdges G S R i) → Finset (Fin n) × Option (Fin n)
  let pattern (i : V ⊕ ↥S) (x : Ω) : Pat i :=
    fun d => roundEdgeObservation G S (M x) (t x) d.val
  let (i : V ⊕ ↥S) : Fintype (Pat i) := inferInstanceAs
    (Fintype (↥(siteRemoteEdges G S R i) → Finset (Fin n) × Option (Fin n)))
  apply kahn_local_lemma_of_remote_fibers w hw hw₁ bad near
    (2*(B+1)^(R+(r+2)+2)) p hp (card_siteNeighborhood_le G S B _ hDeg) hThreshold Pat pattern _ hBound
  intro i j _ hj x y hxy
  have hEq (s : ℕ) (hs : s ≤ r+2) (f : ↥S) (hf : f ∉ siteRemoteEdges G S s j) :
      roundEdgeObservation G S (M x) (t x) f = roundEdgeObservation G S (M y) (t y) f := by
    have hfr : f ∉ siteRemoteEdges G S (r+2) j := by
      intro h
      apply hf
      apply (mem_siteRemoteEdges G S s j f).mpr
      intro v hv z hz
      exact (show (s : ℕ∞) ≤ ((r+2 : ℕ) : ℕ∞) by exact_mod_cast hs).trans
        ((mem_siteRemoteEdges G S (r+2) j f).mp h v hv z hz)
    have hFar := local_coordinates_subset_remote G S R (r+2) i j hj
      (mem_sdiff.mpr ⟨mem_attach _ f,hfr⟩)
    exact congrFun hxy ⟨f,hFar⟩
  cases j with
  | inl v =>
      have heq := vertex_read_local G S (M x) (M y) v (t x) (t y)
        (hEq 1 (by omega))
      simp only [bad,mixedRoundBad,heq]
  | inr d =>
      obtain ⟨hSurvive,hMass⟩ := edge_read_local G S U (M x) (M y) (hM x) (hM y) a
        (univ.filter fun c => d.val ∈ U c) r d _ (Sym2.out_fst_mem _) (t x) (t y)
        (hEq (r+2) le_rfl)
      simp only [bad,mixedRoundBad,hSurvive,hMass]

end OverfullWork.Kahn
