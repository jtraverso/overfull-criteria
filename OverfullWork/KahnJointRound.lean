module

public import OverfullWork.KahnLocalRound
public import OverfullWork.KahnEdgeCase
public import OverfullWork.KahnRemoteDegree

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- A tuple of hard-core matchings and the full vector of edge assignments. -/
abbrev JointRoundPoint (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) :=
  (∀ j, ↥(matchings (edgeConflict G) (U j))) × (↥S → Option (Fin n))

/-- Unnormalized weight of a point in the joint round. The normalizing factor
for the hard-core samples is constant over the joint space. -/
noncomputable def jointRoundWeight (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ) (x : JointRoundPoint G S U) : ℝ :=
  (∏ j, weight (a j) (x.1 j).val) *
    ∏ d, uniformAssignmentMass (univ.filter fun j => d.val ∈ (x.1 j).val) (x.2 d)

theorem jointRoundWeight_nonneg (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (ha : ∀ j f, 0 ≤ a j f) (x : JointRoundPoint G S U) :
    0 ≤ jointRoundWeight G S U a x := by
  apply mul_nonneg (prod_nonneg fun j _ => prod_nonneg fun f _ => ha j f)
  apply prod_nonneg
  intro d _
  cases x.2 d <;> simp only [uniformAssignmentMass] <;> split <;> positivity

theorem jointRoundWeight_total_pos (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ) (ha : ∀ j f, 0 ≤ a j f) :
    0 < ∑ x, jointRoundWeight G S U a x := by
  let x : JointRoundPoint G S U :=
    (fun j => ⟨∅,mem_matchings.mpr ⟨empty_subset _,by simp⟩⟩,fun _ => none)
  have hx : jointRoundWeight G S U a x = 1 := by
    simp [jointRoundWeight, x, weight, uniformAssignmentMass]
  exact (show 0 < jointRoundWeight G S U a x by rw [hx]; norm_num).trans_le
    (single_le_sum (fun y _ => jointRoundWeight_nonneg G S U a ha y) (mem_univ x))

/-- The finite remote specification produced by a joint round point. -/
noncomputable def jointRemotePattern (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (R : Finset ↥S) (x : JointRoundPoint G S U) :
    ↥R → Finset (Fin n) × Option (Fin n) :=
  fun d => roundEdgeObservation G S (fun j => (x.1 j).val) x.2 d.val

/-- A positive-weight witness certifies that the fixed remote matchings
and assignment specification are feasible. -/
theorem feasible_jointRemotePattern (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (ha : ∀ j f, f ∈ U j → 0 < a j f)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n))
    (x : JointRoundPoint G S U)
    (hx : 0 < jointRoundWeight G S U a x) (hz : jointRemotePattern G S U R x = z) :
    let F := patternSampledEdges G S R z
    let B := fun j => remoteEdges G S R \ F j
    let t := patternAssignment G S R z
    (∀ j, F j ∈ matchings (edgeConflict G) (U j \ B j)) ∧
      (∀ j, 0 < weight (a j) (F j)) ∧
      (∏ d ∈ R, uniformAssignmentMass (univ.filter fun j => d.val ∈ F j) (t d)) ≠ 0 := by
  intro F B t
  obtain ⟨hSample,hAssign⟩ := (roundEdgeObservation_fiber_iff G S R z
    (fun j => (x.1 j).val) x.2).mp hz
  have hSub (j : Fin n) : F j ⊆ U j :=
    (hSample j).1.trans (mem_matchings.mp (x.1 j).property).1
  refine ⟨?_,fun j => prod_pos fun f hf => ha j f (hSub j hf),?_⟩
  · intro j
    exact mem_matchings.mpr ⟨fun f hf => mem_sdiff.mpr ⟨hSub j hf,fun hb =>
      (mem_sdiff.mp hb).2 hf⟩,(mem_matchings.mp (x.1 j).property).2.mono (hSample j).1⟩
  · have hCoord (d : ↥S) (hd : d ∈ R) :
        (univ.filter fun j => d.val ∈ F j) = (univ.filter fun j => d.val ∈ (x.1 j).val) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · exact fun hf => (hSample j).1 hf
      · intro hf
        by_contra hn
        exact (Finset.disjoint_left.mp (hSample j).2
          (mem_sdiff.mpr ⟨mem_map.mpr ⟨d,hd,rfl⟩,hn⟩)) hf
    apply prod_ne_zero_iff.mpr
    intro d hd hzero
    have hzero' : uniformAssignmentMass (univ.filter fun j => d.val ∈ (x.1 j).val) (x.2 d) = 0 := by
      rwa [← hCoord d hd,hAssign d hd]
    have hProd : (∏ f, uniformAssignmentMass (univ.filter fun j => f.val ∈ (x.1 j).val) (x.2 f)) = 0 :=
      prod_eq_zero (mem_univ d) hzero'
    exact hx.ne' (by unfold jointRoundWeight; rw [hProd,mul_zero])

private theorem eventMass_jointRound_eq_sum (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (P : JointRoundPoint G S U → Prop) :
    eventMass (jointRoundWeight G S U a) P =
      ∑ x : (∀ j, ↥(matchings (edgeConflict G) (U j))), ∑ y : ↥S → Option (Fin n),
        if P (x,y) then
          (∏ j, weight (a j) (x j).val) *
            ∏ d, uniformAssignmentMass (univ.filter fun j => d.val ∈ (x j).val) (y d)
        else 0 := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  rfl

/-- The conditional statistic previously proved in the edge analysis
is the bad-event ratio on the joint remote fiber and query survival. -/
theorem jointRemote_edge_ratio_eq (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n))
    (Q : Finset (Fin n)) (r : ℕ) (e : G.edgeSet) (v : V) (ε : ℝ) :
    let w := jointRoundWeight G S U a
    let P := fun x => jointRemotePattern G S U R x = z
    let survives := fun x : JointRoundPoint G S U => ∀ c, e ∉ (x.1 c).val
    let bad := fun x : JointRoundPoint G S U =>
      ε ≤ |uniformTruncatedMarginalMass G S Q U (fun j => (x.1 j).val) a r e v x.2 - 1|
    eventMass w (fun x => P x ∧ survives x ∧ bad x) /
      eventMass w (fun x => P x ∧ survives x) =
    remoteSurvivingStatisticMean G S R Q U (patternSampledEdges G S R z) a r e v
      (patternAssignment G S R z) (fun x => if ε ≤ |x-1| then 1 else 0) := by
  classical
  intro w P survives bad
  have hPattern (x : JointRoundPoint G S U) :
      P x ↔ (∀ j, patternSampledEdges G S R z j ⊆ (x.1 j).val ∧
        Disjoint (remoteEdges G S R \ patternSampledEdges G S R z j) (x.1 j).val) ∧
        ∀ d ∈ R, x.2 d = patternAssignment G S R z d :=
    roundEdgeObservation_fiber_iff G S R z (fun j => (x.1 j).val) x.2
  have hEvt (x : JointRoundPoint G S U) :
      P x ∧ survives x ↔ (∀ j, patternSampledEdges G S R z j ⊆ (x.1 j).val ∧
        Disjoint (remoteEdges G S R \ patternSampledEdges G S R z j) (x.1 j).val ∧
        e ∉ (x.1 j).val) ∧ ∀ d ∈ R, x.2 d = patternAssignment G S R z d := by
    rw [hPattern x]
    constructor
    · rintro ⟨⟨hm,ht⟩,hs⟩
      exact ⟨fun j => ⟨(hm j).1,(hm j).2,hs j⟩,ht⟩
    · rintro ⟨hm,ht⟩
      exact ⟨⟨fun j => ⟨(hm j).1,(hm j).2.1⟩,ht⟩,fun j => (hm j).2.2⟩
  rw [eventMass_jointRound_eq_sum G S U a,eventMass_jointRound_eq_sum G S U a]
  unfold remoteSurvivingStatisticMean
  dsimp only
  congr 1
  · apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    let T := (∀ j, patternSampledEdges G S R z j ⊆ (x j).val ∧
      Disjoint (remoteEdges G S R \ patternSampledEdges G S R z j) (x j).val ∧ e ∉ (x j).val) ∧
        ∀ d ∈ R, y d = patternAssignment G S R z d
    let mass := jointRoundWeight G S U a (x,y)
    change @ite ℝ (P (x,y) ∧ survives (x,y) ∧ bad (x,y)) (Classical.propDecidable _) mass 0 = _
    have h : P (x,y) ∧ survives (x,y) ∧ bad (x,y) ↔ T ∧ bad (x,y) :=
      and_assoc.symm.trans (and_congr_left' (hEvt (x,y)))
    simp only [h]
    have hCond : T ↔ (∀ j, patternSampledEdges G S R z j ⊆ (x j).val ∧
        Disjoint (remoteEdges G S R \ patternSampledEdges G S R z j) (x j).val ∧
        e ∉ (x j).val) ∧ ∀ d ∈ R, y d = patternAssignment G S R z d := Iff.rfl
    by_cases ht : T
    · rw [ite_eq_left (hCond.mp ht)]
      by_cases hb : bad (x,y)
      · simp only [ht,hb,show ε ≤ |uniformTruncatedMarginalMass G S Q U
          (fun j => (x j).val) a r e v y - 1| from hb,and_self,ite_true,mul_one,mass,jointRoundWeight]
      · simp only [ht,hb,show ¬ ε ≤ |uniformTruncatedMarginalMass G S Q U
          (fun j => (x j).val) a r e v y - 1| from hb,and_false,ite_false,mul_zero]
    · simp only [ht,mt hCond.mpr ht,false_and,ite_false]
  · simp_rw [hEvt]

/-- Conditioning the joint law on a remote observation gives the same
degree ratio as conditioning the matching law on its sampled sets. -/
theorem jointRemote_vertex_ratio_eq (G : SimpleGraph V) (S : Finset G.edgeSet)
    (L : G.edgeSet → Finset (Fin n)) (a : Fin n → G.edgeSet → ℝ)
    (ha : ∀ j f, 0 ≤ a j f)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n)) (v : V) (b : ℝ)
    (hTie : (∏ d ∈ R, uniformAssignmentMass
      (univ.filter fun j => d.val ∈ patternSampledEdges G S R z j)
      (patternAssignment G S R z d)) ≠ 0) :
    let U := fun j => S.filter fun f => j ∈ L f
    let w := jointRoundWeight G S U a
    let P := fun x => jointRemotePattern G S U R x = z
    let degree := fun x : RoundOutcome G S L => residualDegree G (edgesAfterRound S (fun j => (x j).val)) v
    let F := patternSampledEdges G S R z
    let B := fun j => remoteEdges G S R \ F j
    let restriction := fun x : RoundOutcome G S L => ∀ j, F j ⊆ (x j).val ∧ Disjoint (B j) (x j).val
    eventMass w (fun x => P x ∧ b ≤ degree x.1) / eventMass w P =
      (∑ x, if restriction x then roundOutcomeMass G S L a x *
        (if b ≤ degree x then 1 else 0) else 0) /
      (∑ x, if restriction x then roundOutcomeMass G S L a x else 0) := by
  classical
  intro U w P degree F B restriction
  let tie := patternAssignment G S R z
  let sample (x : RoundOutcome G S L) (d : ↥S) := univ.filter fun j => d.val ∈ (x j).val
  let sample₀ (d : ↥S) := univ.filter fun j => d.val ∈ F j
  let q (x : RoundOutcome G S L) := ∏ j, weight (a j) (x j).val
  let test (x : RoundOutcome G S L) := if b ≤ degree x then (1:ℝ) else 0
  have hS (x : RoundOutcome G S L) (h : restriction x) (d : ↥S) (hd : d ∈ R) :
      sample x d = sample₀ d := by
    ext j
    simp only [sample,sample₀,mem_filter,mem_univ,true_and]
    constructor
    · intro hf
      by_contra hn
      exact (Finset.disjoint_left.mp (h j).2
        (mem_sdiff.mpr ⟨mem_map.mpr ⟨d,hd,rfl⟩,hn⟩)) hf
    · exact fun hf => (h j).1 hf
  let T (x : RoundOutcome G S L) (y : ↥S → Option (Fin n)) :=
    restriction x ∧ ∀ d ∈ R, y d = tie d
  have hT (x : RoundOutcome G S L) (y : ↥S → Option (Fin n)) : P (x,y) ↔ T x y :=
    roundEdgeObservation_fiber_iff G S R z (fun j => (x j).val) y
  have hCancel := remote_assignment_cancels q test sample restriction R ∅ (disjoint_empty_right _)
    sample₀ tie hS hTie
  simp only [notMem_empty,false_implies,implies_true,and_true,prod_empty,mul_one] at hCancel
  let mass (x : RoundOutcome G S L) (y : ↥S → Option (Fin n)) :=
    q x * ∏ d, uniformAssignmentMass (sample x d) (y d)
  have hNum :
      eventMass w (fun x => P x ∧ b ≤ degree x.1) =
        ∑ x, ∑ y, if T x y then mass x y * test x else 0 := by
    rw [eventMass_jointRound_eq_sum G S U a]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    change @ite ℝ (P (x,y) ∧ b ≤ degree x) (Classical.propDecidable _) (mass x y) 0 = _
    simp only [hT]
    by_cases ht : T x y <;> by_cases hb : b ≤ degree x <;> simp [test,ht,hb]
  have hDen : eventMass w P = ∑ x, ∑ y, if T x y then mass x y else 0 := by
    rw [eventMass_jointRound_eq_sum G S U a]
    simp_rw [hT]
    rfl
  rw [hNum,hDen]
  change (∑ x, ∑ y, if T x y then mass x y * test x else 0) /
    (∑ x, ∑ y, if T x y then mass x y else 0) = _
  rw [show _ = (∑ x, if restriction x then q x*test x else 0) /
    (∑ x, if restriction x then q x else 0) from hCancel]
  let Z := ∏ j, partition (edgeConflict G) (a j) (U j)
  have hZ : 0 < Z := prod_pos fun j _ => partition_pos _ _ _ (ha j)
  have hq (x : RoundOutcome G S L) : q x = Z*roundOutcomeMass G S L a x := by
    unfold roundOutcomeMass colorMatchingMass
    rw [prod_div_distrib]
    change q x = Z*(q x/Z)
    field_simp
  simp_rw [hq]
  have factor (f : RoundOutcome G S L → ℝ) :
      (∑ x, if restriction x then Z*f x else 0) = Z*(∑ x, if restriction x then f x else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp
  simp_rw [mul_assoc,factor]
  exact mul_div_mul_left _ _ hZ.ne'

private theorem eventMass_fiber_le_of_witness {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (P bad : Ω → Prop) (p : ℝ)
    (h : ∀ x, P x → 0 < w x → eventMass w (fun y => P y ∧ bad y) ≤ p*eventMass w P) :
    eventMass w (fun y => P y ∧ bad y) ≤ p*eventMass w P := by
  by_cases hEx : ∃ x, P x ∧ 0 < w x
  · obtain ⟨x,hP,hx⟩ := hEx
    exact h x hP hx
  · have hzero (x : Ω) (hx : P x) : w x = 0 :=
      (hw x).antisymm' (not_lt.mp fun hpos => hEx ⟨x,hx,hpos⟩)
    have hM (E : Ω → Prop) : eventMass w (fun y => P y ∧ E y) = 0 := by
      apply sum_eq_zero
      intro x _
      by_cases hx : P x
      · simp [hzero x hx]
      · simp [hx]
    have hp : eventMass w P = 0 := by simpa only [and_true] using hM (fun _ => True)
    rw [hM,hp,mul_zero]

/-- Translate a surviving-edge tail to a bound on the joint event in
every fiber, including specifications that have zero weight. -/
theorem jointRemote_edge_bad_le (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (ha : ∀ j f, 0 ≤ a j f) (haPos : ∀ j f, f ∈ U j → 0 < a j f)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n))
    (Q : Finset (Fin n)) (r : ℕ) (e : G.edgeSet) (v : V) (ε p : ℝ) (hp : 0 ≤ p)
    (hTail : ∀ (F : Fin n → Finset G.edgeSet) (t : ↥S → Option (Fin n)),
      (∀ j, F j ⊆ remoteEdges G S R) →
      (∀ j, F j ∈ matchings (edgeConflict G) (U j \ (remoteEdges G S R \ F j))) →
      (∀ j, 0 < weight (a j) (F j)) →
      (∏ d ∈ R, uniformAssignmentMass (univ.filter fun j => d.val ∈ F j) (t d)) ≠ 0 →
      remoteSurvivingStatisticMean G S R Q U F a r e v t
        (fun x => if ε ≤ |x-1| then 1 else 0) ≤ p) :
    let w := jointRoundWeight G S U a
    let P := fun x => jointRemotePattern G S U R x = z
    let bad := fun x : JointRoundPoint G S U =>
      (∀ c, e ∉ (x.1 c).val) ∧
      ε ≤ |uniformTruncatedMarginalMass G S Q U (fun j => (x.1 j).val) a r e v x.2 - 1|
    eventMass w (fun x => P x ∧ bad x) ≤ p * eventMass w P := by
  intro w P bad
  apply eventMass_fiber_le_of_witness w (jointRoundWeight_nonneg G S U a ha) P bad p
  intro x hz hx
  obtain ⟨hF,hWeight,hTie⟩ := feasible_jointRemotePattern G S U a haPos R z x hx hz
  apply eventMass_joint_le_of_conditional w (jointRoundWeight_nonneg G S U a ha) P
    (fun y => ∀ c, e ∉ (y.1 c).val)
    (fun y => ε ≤ |uniformTruncatedMarginalMass G S Q U (fun j => (y.1 j).val) a r e v y.2 - 1|)
    p hp
  rw [jointRemote_edge_ratio_eq G S U a R z Q r e v ε]
  exact hTail _ _ (patternSampledEdges_subset G S R z) hF hWeight hTie

/-- Translate the conditional degree bound to a bound on every joint fiber. -/
theorem jointRemote_vertex_bad_le (G : SimpleGraph V) (S : Finset G.edgeSet)
    (L : G.edgeSet → Finset (Fin n)) (a : Fin n → G.edgeSet → ℝ)
    (ha : ∀ j f, 0 ≤ a j f) (haPos : ∀ j f, f ∈ S → j ∈ L f → 0 < a j f)
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n))
    (v : V) (b p : ℝ) (hp : 0 ≤ p)
    (hTail : ∀ (F : Fin n → Finset G.edgeSet),
      (∀ j, F j ⊆ remoteEdges G S R) →
      (∀ j, F j ∈ matchings (edgeConflict G) ((S.filter fun f => j ∈ L f) \
        (remoteEdges G S R \ F j))) →
      (∀ j, 0 < weight (a j) (F j)) →
      let restriction := fun x : RoundOutcome G S L => ∀ j,
        F j ⊆ (x j).val ∧ Disjoint (remoteEdges G S R \ F j) (x j).val
      let degree := fun x : RoundOutcome G S L =>
        residualDegree G (edgesAfterRound S (fun j => (x j).val)) v
      (∑ x, if restriction x then roundOutcomeMass G S L a x *
        (if b ≤ degree x then 1 else 0) else 0) /
      (∑ x, if restriction x then roundOutcomeMass G S L a x else 0) ≤ p) :
    let U := fun j => S.filter fun f => j ∈ L f
    let w := jointRoundWeight G S U a
    let P := fun x => jointRemotePattern G S U R x = z
    let bad := fun x : JointRoundPoint G S U =>
      b ≤ residualDegree G (edgesAfterRound S (fun j => (x.1 j).val)) v
    eventMass w (fun x => P x ∧ bad x) ≤ p * eventMass w P := by
  intro U w P bad
  have hw := jointRoundWeight_nonneg G S U a ha
  apply eventMass_fiber_le_of_witness w hw P bad p
  intro x hz hx
  obtain ⟨hF,hWeight,hTie⟩ := feasible_jointRemotePattern G S U a
    (fun j f hf => haPos j f (mem_filter.mp hf).1 (mem_filter.mp hf).2) R z x hx hz
  have hRatio : eventMass w (fun y => P y ∧ bad y) / eventMass w P ≤ p :=
    (jointRemote_vertex_ratio_eq G S L a ha R z v b hTie).trans_le
      (hTail _ (patternSampledEdges_subset G S R z) hF hWeight)
  have h := eventMass_joint_le_of_conditional w hw P (fun _ => True) bad p hp
    (by simpa only [true_and,and_true] using hRatio)
  simpa only [true_and] using h

universe u

/-- The vertex bad event has the conditional exponential bound on every
fiber of the actual joint law. The remote radius is uniform over the host. -/
theorem jointRound_vertex_fiber_tail (K ξ : ℝ) (hK : 0 < K) (hξ : 0 < ξ) :
    ∃ R₀ : ℕ, ∀ (V : Type u) [DecidableEq V] [Fintype V] (n : ℕ)
      (G : SimpleGraph V) (S : Finset G.edgeSet) (L : G.edgeSet → Finset (Fin n))
      (a : Fin n → G.edgeSet → ℝ) (v : V) (D l : ℝ) (R : ℕ),
      R₀ ≤ R → (∀ j f, 0 ≤ a j f) → 0 < D → 0 ≤ l → l ≤ 4*(Real.exp (2*ξ)*D) →
      (∀ j f, f ∈ S → j ∈ L f → 0 < a j f ∧ a j f ≤ K/D) →
      (∀ x, residualDegree G S x ≤ D) →
      (∀ e ∈ S, v ∈ e.val →
        Real.exp (-ξ) ≤ marginalMass G S L a e ∧ marginalMass G S L a e ≤ Real.exp ξ) →
      let F := siteRemoteEdges G S R (.inl v)
      ∀ z : ↥F → Finset (Fin n) × Option (Fin n),
      let U := fun j => S.filter fun f => j ∈ L f
      let w := jointRoundWeight G S U a
      let P := fun x => jointRemotePattern G S U F x = z
      let b := Real.exp (-Real.exp (-2*ξ))*residualDegree G S v + l
      let bad := fun x : JointRoundPoint G S U =>
        b ≤ residualDegree G (edgesAfterRound S (fun j => (x.1 j).val)) v
      eventMass w (fun x => P x ∧ bad x) ≤
        (2*Real.exp (-l^2/(8*(Real.exp (2*ξ)*D)))) * eventMass w P := by
  obtain ⟨r,hRound⟩ := residual_degree_excess_conditioned_on_remote.{u,0} K ξ hK hξ
  refine ⟨r+3,?_⟩
  intro V _ _ n G S L a v D l R hR ha hD hl hlD haCap hDegree hMass F z U w P b bad
  apply jointRemote_vertex_bad_le G S L a ha (fun j f hf hj => (haCap j f hf hj).1) F z
    v b _ (by positivity)
  intro H hSub hF hWeight
  have hRemote : ∀ e ∈ S, v ∈ e.val → ∀ u ∈ e.val, ∀ j,
      RemoteFrom G u (r+1) (H j ∪ (remoteEdges G S F \ H j)) := by
    intro e _ hve u hue j f hf z hz
    have hFar := siteRemoteEdges_far G S R (.inl v) v (mem_singleton_self v) f
      (union_subset (hSub j) sdiff_subset hf) z hz
    have hvu := endpoints_close G v v 1 e hve (by simp) u hue
    by_contra! huz
    have hl' : G.edist v z < ((r+3 : ℕ) : ℕ∞) := by
      apply G.edist_triangle.trans_lt
      rw [show r+3 = 2+(r+1) by omega,Nat.cast_add]
      exact ENat.add_lt_add_of_lt_of_le (ne_of_lt (huz.trans (by simp))) hvu huz.le
    exact (not_lt_of_ge ((show ((r+3 : ℕ) : ℕ∞) ≤ (R : ℕ∞) by exact_mod_cast hR).trans hFar)) hl'
  have h := hRound V (Fin n) G S L a v H (fun j => remoteEdges G S F \ H j) D l
    ha hD hl hlD (fun j f hf hj => (haCap j f hf hj).2) hDegree hF hWeight hRemote hMass
  dsimp only at h ⊢
  convert h using 1
  congr 1 <;> apply sum_congr rfl <;> intro x _ <;>
    by_cases hx : ∀ j, H j ⊆ (x j).val ∧ Disjoint (remoteEdges G S F \ H j) (x j).val <;>
    simp [hx,b]

/-- The truncated edge tail for the actual joint law when the query's
available colors are the first block of the palette. -/
theorem jointRound_ordered_edge_fiber_tail (K L β : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (hβ : 0 < β) (hβ₂ : β ≤ 2) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r R₀ : ℕ, r+2 ≤ R₀ ∧
    (1+K*(K/(1+K))^r)^2 ≤ 1+β ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (n m : ℕ)
      (G : SimpleGraph V) (S : Finset G.edgeSet) (U : Fin n → Finset G.edgeSet)
      (a : Fin n → G.edgeSet → ℝ) (e : ↥S) (v : V) (_hv : v ∈ e.val.val) (D : ℝ) (R : ℕ),
      R₀ ≤ R → D₀ < D → (∀ z, residualDegree G S z ≤ D) → (m : ℝ) ≤ L*D →
      (∀ j, U j ⊆ S) → (∀ j f, 0 ≤ a j f ∧ a j f ≤ K/D) →
      (∀ j f, f ∈ U j → 0 < a j f) →
      (∀ f ∈ S, let p := ∑ j, marginal (edgeConflict G) (a j) (U j) f
        Real.exp (-ξ) ≤ p ∧ p ≤ Real.exp ξ) →
      (∀ j : Fin n, j.val < m ↔ e.val ∈ U j) →
      let F := siteRemoteEdges G S R (.inr e)
      ∀ z : ↥F → Finset (Fin n) × Option (Fin n),
      let w := jointRoundWeight G S U a
      let P := fun x => jointRemotePattern G S U F x = z
      let Q := univ.filter fun j : Fin n => j.val < m
      let C := priorityRoundMomentConstant K L ((1+K)^2*Real.exp ξ) r
      let bad := fun x : JointRoundPoint G S U =>
        (∀ j, e.val ∉ (x.1 j).val) ∧
        2*β ≤ |uniformTruncatedMarginalMass G S Q U (fun j => (x.1 j).val) a r e.val v x.2 - 1|
      eventMass w (fun x => P x ∧ bad x) ≤
        (2*Real.exp (-β^2*D/(4*C))) * eventMass w P := by
  obtain ⟨ξ,hξ,D₀,hD₀,r,R₀,hR,hFactor,hRound⟩ :=
    remoteSurvivingStatistic_bad_event.{u} K L β hK hL hβ hβ₂
  refine ⟨ξ,hξ,D₀,hD₀,r,R₀,hR,hFactor,?_⟩
  intro V _ _ n m G S U a e v hv D R hR₀ hD hDeg hm hU ha haPos hMass he F z w P Q C bad
  apply jointRemote_edge_bad_le G S U a (fun j f => (ha j f).1) haPos F z Q r e.val v _ _ (by positivity)
  intro H t hSub hF hWeight hTie
  apply hRound V G S F n m U H a e.val v hv t D hD hDeg hm hU ha haPos hMass e.property he _ hSub hF hWeight hTie
  intro y hy f hf x hx
  exact (show (R₀ : ℕ∞) ≤ (R : ℕ∞) by exact_mod_cast hR₀).trans
    (siteRemoteEdges_far G S R (.inr e) y (Sym2.mem_toFinset.mpr hy) f hf x hx)

/-- Any finite query palette can be put first by permuting the color indices. -/
theorem exists_ordered_query_palette (Q : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, j.val < Q.card ↔ σ j ∈ Q := by
  have hm : Q.card ≤ n := by simpa using (card_le_card (subset_univ Q))
  let I := (univ : Finset (Fin Q.card)).map (Fin.castLEEmb hm)
  have hI (j : Fin n) : j ∈ I ↔ j.val < Q.card := by
    simp only [I,mem_map,mem_univ,true_and,Fin.coe_castLEEmb]
    change j ∈ Set.range (Fin.castLE hm) ↔ j.val < Q.card
    rw [Fin.range_castLE]
    rfl
  have hCard : I.card = Q.card := by simp [I]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq I Q hCard
  refine ⟨σ,fun j => (hI j).symm.trans ?_⟩
  rw [← hσ]
  simp

/-- Relabel the independent color samples and all assignment targets. -/
noncomputable def jointRoundReindex (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (σ : Equiv.Perm (Fin n)) :
    JointRoundPoint G S (U ∘ σ) ≃ JointRoundPoint G S U :=
  (Equiv.piCongrLeft (fun j => ↥(matchings (edgeConflict G) (U j))) σ).prodCongr
    (Equiv.piCongrRight fun _ : ↥S => Equiv.optionCongr σ)

omit [DecidableEq V] in
theorem jointRoundReindex_matching (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (σ : Equiv.Perm (Fin n))
    (x : JointRoundPoint G S (U ∘ σ)) (j : Fin n) :
    ((jointRoundReindex G S U σ x).1 (σ j)).val = (x.1 j).val := by
  unfold jointRoundReindex
  exact congrArg Subtype.val (Equiv.piCongrLeft_apply_apply
    (fun j => ↥(matchings (edgeConflict G) (U j))) σ x.1 j)

omit [DecidableEq V] in
theorem jointRoundReindex_assignment (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (σ : Equiv.Perm (Fin n))
    (x : JointRoundPoint G S (U ∘ σ)) (d : ↥S) :
    (jointRoundReindex G S U σ x).2 d = (x.2 d).map σ := rfl

theorem jointRoundReindex_samples (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (σ : Equiv.Perm (Fin n))
    (x : JointRoundPoint G S (U ∘ σ)) (d : ↥S) :
    (univ.filter fun j => d.val ∈ ((jointRoundReindex G S U σ x).1 j).val) =
      (univ.filter fun j => d.val ∈ (x.1 j).val).map σ.toEmbedding := by
  ext j
  obtain ⟨k,rfl⟩ := σ.surjective j
  simp [jointRoundReindex_matching]

theorem jointRoundReindex_weight (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : JointRoundPoint G S (U ∘ σ)) :
    jointRoundWeight G S (U ∘ σ) (a ∘ σ) x =
      jointRoundWeight G S U a (jointRoundReindex G S U σ x) := by
  unfold jointRoundWeight
  congr 1
  · exact Fintype.prod_equiv σ _ _ (fun j => by rw [jointRoundReindex_matching]; rfl)
  · apply prod_congr rfl
    intro d _
    rw [jointRoundReindex_samples,jointRoundReindex_assignment,uniformAssignmentMass_map_equiv]

private theorem jointRoundReindex_remotePattern_iff (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (σ : Equiv.Perm (Fin n))
    (R : Finset ↥S) (z : ↥R → Finset (Fin n) × Option (Fin n))
    (x : JointRoundPoint G S (U ∘ σ)) :
    jointRemotePattern G S U R (jointRoundReindex G S U σ x) = z ↔
      jointRemotePattern G S (U ∘ σ) R x =
        (fun d => ((z d).1.map σ.symm.toEmbedding,(z d).2.map σ.symm)) := by
  have hSet (s : Finset (Fin n)) : (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
    ext j
    simp
  have hSet' (s : Finset (Fin n)) : (s.map σ.symm.toEmbedding).map σ.toEmbedding = s := by
    ext j
    simp
  have hOpt (t : Option (Fin n)) : (t.map σ).map σ.symm = t := by cases t <;> simp
  have hOpt' (t : Option (Fin n)) : (t.map σ.symm).map σ = t := by cases t <;> simp
  have hEq (d : ↥R) :
      (jointRemotePattern G S U R (jointRoundReindex G S U σ x)) d =
      (((jointRemotePattern G S (U ∘ σ) R x d).1).map σ.toEmbedding,
        ((jointRemotePattern G S (U ∘ σ) R x d).2).map σ) := by
    apply Prod.ext
    · exact jointRoundReindex_samples G S U σ x d.val
    · exact jointRoundReindex_assignment G S U σ x d.val
  constructor <;> intro h <;> funext d
  · have hp := (hEq d).symm.trans (congrFun h d)
    exact Prod.ext (by simpa only [hSet] using congrArg (fun t => (Prod.fst t).map σ.symm.toEmbedding) hp)
      (by simpa only [hOpt] using congrArg (fun t => (Prod.snd t).map σ.symm) hp)
  · rw [hEq,congrFun h d]
    exact Prod.ext (hSet' _) (hOpt' _)

private theorem jointRoundReindex_truncatedMass (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : JointRoundPoint G S (U ∘ σ))
    (Q : Finset (Fin n)) (r : ℕ) (e : G.edgeSet) (v : V) :
    let y := jointRoundReindex G S U σ x
    uniformTruncatedMarginalMass G S Q (U ∘ σ) (fun j => (x.1 j).val) (a ∘ σ) r e v x.2 =
      uniformTruncatedMarginalMass G S (Q.map σ.toEmbedding) U (fun j => (y.1 j).val) a r e v y.2 := by
  intro y
  have hOcc : (univ.biUnion fun j => (y.1 j).val) = (univ.biUnion fun j => (x.1 j).val) := by
    ext d
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact ⟨i,by simpa only [y,jointRoundReindex_matching] using hj⟩
    · exact fun ⟨i,hi⟩ => ⟨σ i,by simpa only [y,jointRoundReindex_matching] using hi⟩
  have hAssigned (j : Fin n) : assignedEdges G S y.2 (σ j) = assignedEdges G S x.2 j := by
    ext d
    simp only [mem_assignedEdges,y,jointRoundReindex_assignment]
    apply exists_congr
    intro hd
    cases h : x.2 ⟨d,hd⟩ <;> simp
  unfold uniformTruncatedMarginalMass
  rw [sum_map]
  apply sum_congr rfl
  intro j _
  simp only [Equiv.toEmbedding_apply,Function.comp_apply,hOcc,hAssigned]

private theorem jointRoundReindex_eventMass (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (σ : Equiv.Perm (Fin n)) (P : JointRoundPoint G S U → Prop) :
    eventMass (jointRoundWeight G S (U ∘ σ) (a ∘ σ))
      (fun x => P (jointRoundReindex G S U σ x)) = eventMass (jointRoundWeight G S U a) P := by
  unfold eventMass
  exact Fintype.sum_equiv (jointRoundReindex G S U σ) _ _ (fun x => by
    dsimp only
    rw [jointRoundReindex_weight])

/-- The conditional truncated edge tail for arbitrary query palettes. -/
theorem jointRound_edge_fiber_tail (K L β : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (hβ : 0 < β) (hβ₂ : β ≤ 2) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r R₀ : ℕ, r+2 ≤ R₀ ∧
    (1+K*(K/(1+K))^r)^2 ≤ 1+β ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (n : ℕ)
      (G : SimpleGraph V) (S : Finset G.edgeSet) (U : Fin n → Finset G.edgeSet)
      (a : Fin n → G.edgeSet → ℝ) (e : ↥S) (v : V) (_hv : v ∈ e.val.val) (D : ℝ) (R : ℕ) (Q : Finset (Fin n)),
      R₀ ≤ R → D₀ < D → (∀ z, residualDegree G S z ≤ D) → (Q.card : ℝ) ≤ L*D →
      (∀ j, U j ⊆ S) → (∀ j f, 0 ≤ a j f ∧ a j f ≤ K/D) →
      (∀ j f, f ∈ U j → 0 < a j f) →
      (∀ f ∈ S, let p := ∑ j, marginal (edgeConflict G) (a j) (U j) f
        Real.exp (-ξ) ≤ p ∧ p ≤ Real.exp ξ) →
      (∀ j : Fin n, j ∈ Q ↔ e.val ∈ U j) →
      let F := siteRemoteEdges G S R (.inr e)
      ∀ z : ↥F → Finset (Fin n) × Option (Fin n),
      let w := jointRoundWeight G S U a
      let P := fun x => jointRemotePattern G S U F x = z
      let C := priorityRoundMomentConstant K L ((1+K)^2*Real.exp ξ) r
      let bad := fun x : JointRoundPoint G S U =>
        (∀ j, e.val ∉ (x.1 j).val) ∧
        2*β ≤ |uniformTruncatedMarginalMass G S Q U (fun j => (x.1 j).val) a r e.val v x.2 - 1|
      eventMass w (fun x => P x ∧ bad x) ≤
        (2*Real.exp (-β^2*D/(4*C))) * eventMass w P := by
  obtain ⟨ξ,hξ,D₀,hD₀,r,R₀,hR,hFactor,hOrdered⟩ :=
    jointRound_ordered_edge_fiber_tail.{u} K L β hK hL hβ hβ₂
  refine ⟨ξ,hξ,D₀,hD₀,r,R₀,hR,hFactor,?_⟩
  intro V _ _ n G S U a e v hv D R Q hR₀ hD hDeg hm hU ha haPos hMass he F z w P C bad
  obtain ⟨σ,hσ⟩ := exists_ordered_query_palette Q
  let U' := U ∘ σ
  let a' := a ∘ σ
  let Q' := univ.filter fun j : Fin n => j.val < Q.card
  let y := jointRoundReindex G S U σ
  let z' (d : ↥F) := ((z d).1.map σ.symm.toEmbedding,(z d).2.map σ.symm)
  have hMass' (f : G.edgeSet) (hf : f ∈ S) :
      let p := ∑ j, marginal (edgeConflict G) (a' j) (U' j) f
      Real.exp (-ξ) ≤ p ∧ p ≤ Real.exp ξ := by
    have h := Fintype.sum_equiv σ (fun j => marginal (edgeConflict G) (a' j) (U' j) f)
      (fun j => marginal (edgeConflict G) (a j) (U j) f) (fun j => rfl)
    dsimp only
    rw [h]
    exact hMass f hf
  have hQ : Q'.map σ.toEmbedding = Q := by
    ext j
    obtain ⟨k,rfl⟩ := σ.surjective j
    simpa [Q'] using hσ k
  have hMatch (x : JointRoundPoint G S U') :
      (∀ j, e.val ∉ ((y x).1 j).val) ↔ ∀ j, e.val ∉ (x.1 j).val := by
    constructor
    · intro h j
      simpa only [y,jointRoundReindex_matching] using h (σ j)
    · intro h j
      obtain ⟨k,rfl⟩ := σ.surjective j
      simpa only [y,jointRoundReindex_matching] using h k
  have hTest (x : JointRoundPoint G S U') :
      bad (y x) ↔ (∀ j, e.val ∉ (x.1 j).val) ∧
        2*β ≤ |uniformTruncatedMarginalMass G S Q' U' (fun j => (x.1 j).val) a' r e.val v x.2 - 1| := by
    have h := jointRoundReindex_truncatedMass G S U a σ x Q' r e.val v
    dsimp only at h
    rw [hQ] at h
    unfold bad
    rw [hMatch, h]
  have hPat (x : JointRoundPoint G S U') :
      P (y x) ↔ jointRemotePattern G S U' F x = z' :=
    jointRoundReindex_remotePattern_iff G S U σ F z x
  have hTail := hOrdered V n Q.card G S U' a' e v hv D R hR₀ hD hDeg hm
    (fun j => hU (σ j)) (fun j => ha (σ j)) (fun j => haPos (σ j)) hMass'
    (fun j => (hσ j).trans (he (σ j))) z'
  rw [← jointRoundReindex_eventMass G S U a σ (fun x => P x ∧ bad x),
    ← jointRoundReindex_eventMass G S U a σ P]
  change eventMass (jointRoundWeight G S U' a') (fun x => P (y x) ∧ bad (y x)) ≤
    2 * Real.exp (-β^2*D/(4*C)) * eventMass (jointRoundWeight G S U' a') (fun x => P (y x))
  simp only [hPat,hTest]
  exact hTail

/-- A positive-weight realization of Kahn's joint round avoids all
vertex and truncated-edge bad events simultaneously. -/
theorem jointRound_exists_good_outcome (K L A η β ℓ : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (_hA : 0 ≤ A) (hη : 0 < η)
    (hβ : 0 < β) (hβ₂ : β ≤ 2) (hℓ : 0 < ℓ) (hℓ₂ : ℓ ≤ 4*Real.exp (2*η)) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r : ℕ, (1+K*(K/(1+K))^r)^2 ≤ 1+β ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (n : ℕ)
      (G : SimpleGraph V) (S : Finset G.edgeSet) (list : G.edgeSet → Finset (Fin n))
      (a : Fin n → G.edgeSet → ℝ) (D : ℝ) (B : ℕ),
      D₀ < D → (B : ℝ) ≤ A*D → (∀ v, G.degree v ≤ B) →
      (∀ v, residualDegree G S v ≤ D) →
      (∀ f ∈ S, ((list f).card : ℝ) ≤ L*D) →
      (∀ j f, 0 ≤ a j f ∧ a j f ≤ K/D) →
      (∀ j f, f ∈ S → j ∈ list f → 0 < a j f) →
      (∀ f ∈ S, Real.exp (-ξ) ≤ marginalMass G S list a f ∧
        marginalMass G S list a f ≤ Real.exp ξ) →
      let U := fun j => S.filter fun f => j ∈ list f
      ∃ x : JointRoundPoint G S U, 0 < jointRoundWeight G S U a x ∧
        ∀ i, ¬ mixedRoundBad G S U (fun j => (x.1 j).val) a r x.2
          (fun v => Real.exp (-Real.exp (-2*η))*residualDegree G S v + ℓ*D) (2*β) i := by
  obtain ⟨Rv,hVertex⟩ := jointRound_vertex_fiber_tail.{u} K η hK hη
  obtain ⟨ξe,hξe,De,hDe,r,Re,_,hFactor,hEdge⟩ :=
    jointRound_edge_fiber_tail.{u} K L β hK hL hβ hβ₂
  let ξ := min η ξe
  let R := max Rv Re
  let C := priorityRoundMomentConstant K L ((1+K)^2*Real.exp ξe) r
  have hC : 0 < C := priorityRoundMomentConstant_pos K L _ r hK hL
  let rateV := ℓ^2/(8*Real.exp (2*η))
  let rateE := β^2/(4*C)
  let rate := min rateV rateE
  have hRate : 0 < rate := lt_min (by dsimp [rateV]; positivity) (by dsimp [rateE]; positivity)
  let s := R+(r+2)+2
  obtain ⟨Dt,hDt,hLocal⟩ := local_lemma_threshold_of_exponential_tail 2 (3*(A+1)^s) rate hRate s
  refine ⟨ξ,lt_min hη hξe,max 1 (max De Dt),by positivity,r,hFactor,?_⟩
  intro V _ _ n G S list a D B hD hB hG hDeg hList ha haPos hMass U
  have hD₁ : 1 < D := (le_max_left ..).trans_lt hD
  have hDpos : 0 < D := zero_lt_one.trans hD₁
  have hDv : De < D := ((le_max_left De Dt).trans (le_max_right ..)).trans_lt hD
  have hDl : Dt < D := ((le_max_right De Dt).trans (le_max_right ..)).trans_lt hD
  let w := jointRoundWeight G S U a
  let M (x : JointRoundPoint G S U) (j : Fin n) := (x.1 j).val
  let t (x : JointRoundPoint G S U) := x.2
  let b (v : V) := Real.exp (-Real.exp (-2*η))*residualDegree G S v + ℓ*D
  let p := 2*Real.exp (-rate*D)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hCount : ((2*(B+1)^s : ℕ) : ℝ)+1 ≤ 3*(A+1)^s*D^s := by
    have hb : (B : ℝ)+1 ≤ (A+1)*D := by linarith
    have h₁ : 1 ≤ ((A+1)*D)^s := one_le_pow₀ (by nlinarith [mul_nonneg _hA hDpos.le])
    push_cast
    calc
      2*((B : ℝ)+1)^s+1 ≤ 2*((A+1)*D)^s+1 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (B : ℝ)+1) hb s)
          (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ ≤ 3*((A+1)*D)^s := by linarith
      _ = _ := by rw [mul_pow,mul_assoc]
  have hMass' (ε : ℝ) (hε : ξ ≤ ε) (f : G.edgeSet) (hf : f ∈ S) :
      Real.exp (-ε) ≤ marginalMass G S list a f ∧ marginalMass G S list a f ≤ Real.exp ε :=
    ⟨(Real.exp_le_exp.mpr (neg_le_neg hε)).trans (hMass f hf).1,
      (hMass f hf).2.trans (Real.exp_le_exp.mpr hε)⟩
  have hP (ν : ℝ) (hν : rate ≤ ν) : 2*Real.exp (-ν*D) ≤ p :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hν) hDpos.le)) (by norm_num)
  apply mixed_round_avoids_bad_events G S U a r R B b (2*β) M t
    (fun x j => (mem_matchings.mp (x.1 j).property).1.trans (filter_subset _ _))
    hG w (jointRoundWeight_nonneg G S U a (fun j f => (ha j f).1))
    (jointRoundWeight_total_pos G S U a (fun j f => (ha j f).1)) p hp
    (hLocal D hDl (2*(B+1)^s) hCount (by norm_num))
  intro i z
  let F := siteRemoteEdges G S R i
  let P := fun x => jointRemotePattern G S U F x = z
  have hE : 0 ≤ eventMass w P := by
    unfold eventMass
    refine sum_nonneg fun x _ => ?_
    split
    · exact jointRoundWeight_nonneg G S U a (fun j f => (ha j f).1) x
    · exact le_rfl
  cases i with
  | inl v =>
      have hTail := hVertex V n G S list a v D (ℓ*D) R (le_max_left ..)
        (fun j f => (ha j f).1) hDpos (mul_nonneg hℓ.le hDpos.le)
        (by nlinarith only [mul_le_mul_of_nonneg_right hℓ₂ hDpos.le])
        (fun j f hf hj => ⟨haPos j f hf hj,(ha j f).2⟩) hDeg
        (fun f hf _ => hMass' η (min_le_left ..) f hf) z
      have hExp : -(ℓ*D)^2/(8*(Real.exp (2*η)*D)) = -rateV*D := by
        dsimp [rateV]
        field_simp
      simp only [hExp] at hTail
      exact hTail.trans (mul_le_mul_of_nonneg_right (hP rateV (min_le_left ..)) hE)
  | inr e =>
      let Q := univ.filter fun j => e.val ∈ U j
      have hQ : Q = list e.val := by ext j; simp [Q,U,e.property]
      have hAll (f : G.edgeSet) :
          (∑ j, marginal (edgeConflict G) (a j) (U j) f) = marginalMass G S list a f := by
        symm
        apply sum_subset (subset_univ (list f))
        intro j _ hj
        exact marginal_zero_absent _ _ _ (fun h => hj (mem_filter.mp h).2)
      have hTail := hEdge V n G S U a e _ (Sym2.out_fst_mem _) D R Q
        (le_max_right ..) hDv hDeg (hQ.symm ▸ hList e.val e.property)
        (fun j => filter_subset _ _) ha
        (fun j f hf => haPos j f (mem_filter.mp hf).1 (mem_filter.mp hf).2)
        (fun f hf => by dsimp only; rw [hAll f]; exact hMass' ξe (min_le_right ..) f hf)
        (fun j => by simp [Q]) z
      have hExp : -β^2*D/(4*C) = -rateE*D := by dsimp [rateE]; ring
      have hSurv (x : JointRoundPoint G S U) :
          e.val ∈ edgesAfterRound S (M x) ↔ ∀ j, e.val ∉ (x.1 j).val := by
        simp [edgesAfterRound,mem_biUnion,e.property,not_exists,M]
      change eventMass w (fun x => P x ∧ mixedRoundBad G S U (M x) a r (t x) b (2*β) (.inr e)) ≤
        p * eventMass w P
      simp only [mixedRoundBad,hSurv]
      exact hTail.trans (mul_le_mul_of_nonneg_right
        (by rw [hExp]; exact hP rateE (min_le_right ..)) hE)

end OverfullWork.Kahn
