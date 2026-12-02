module

public import OverfullWork.KahnSurvivingRound
public import OverfullWork.KahnRemoteTruncation

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

section Assignment

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- The assignment vector with the distant coordinates suppressed. -/
noncomputable def omitRemoteAssignments (R : Finset I) (t : I → Option C) : I → Option C :=
  fun i => if i ∈ R then none else t i

/-- Given the distant assignments, a test of the local assignments
has its usual uniform-tie mean, multiplied by the likelihood of the
fixed distant assignments. -/
theorem remote_assignment_local_observable
    (s u : I → Finset C) (R : Finset I) (t : I → Option C) (X : (I → Option C) → ℝ)
    (hLocal : ∀ i ∉ R, s i = u i) (hRemote : ∀ i ∈ R, u i = ∅) :
    (∑ y : I → Option C, if ∀ i ∈ R, y i = t i then
        (∏ i, uniformAssignmentMass (s i) (y i))*X (omitRemoteAssignments R y) else 0) =
      (∏ i ∈ R, uniformAssignmentMass (s i) (t i)) *
        productMean (fun i => uniformAssignmentMass (u i)) X := by
  let f (i : I) (y : Option C) := if i ∈ R then none else y
  let p (i : I) (y : Option C) :=
    if i ∈ R → y = t i then uniformAssignmentMass (s i) y else 0
  have hTerm (y : I → Option C) :
      (if ∀ i ∈ R, y i = t i then
        (∏ i, uniformAssignmentMass (s i) (y i))*X (omitRemoteAssignments R y) else 0) =
      (∏ i, p i (y i))*X (fun i => f i (y i)) := by
    by_cases hy : ∀ i ∈ R, y i = t i
    · rw [ite_eq_left hy]
      simp only [p,ite_eq_left (hy _)]
      rfl
    · rw [ite_eq_right hy]
      push Not at hy
      obtain ⟨i,hi,hit⟩ := hy
      rw [prod_eq_zero (mem_univ i) (show p i (y i) = 0 by simp [p,hi,hit]),zero_mul]
  simp_rw [hTerm]
  change productMean p (fun y => X (fun i => f i (y i))) = _
  rw [productMean_map]
  have hMap (i : I) (b : Option C) :
      (∑ y, if f i y = b then p i y else 0) =
        (if i ∈ R then uniformAssignmentMass (s i) (t i) else 1)*uniformAssignmentMass (u i) b := by
    by_cases hi : i ∈ R
    · cases b with
      | none =>
        simp only [f,hi,ite_true,p,true_implies,hRemote i hi,uniformAssignmentMass,mul_one]
        rw [sum_eq_single (t i)]
        · simp
        · intro y _ hy
          simp [hy]
        · simp
      | some c =>
        simp [f,hi,hRemote i hi,uniformAssignmentMass]
    · simp only [f,hi,ite_false,p,false_implies,ite_true,one_mul,hLocal i hi]
      rw [sum_eq_single b]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
  simp_rw [hMap,productMean,prod_mul_distrib]
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one]
  ring

variable {Ω : Type*} [Fintype Ω]

/-- A remote sample and assignment specification cancels from the
conditional law of an arbitrary local observable. The observable may
also depend on the entire sample. -/
theorem remote_assignment_local_observable_conditioned
    (w : Ω → ℝ) (s u : Ω → I → Finset C) (P : Ω → Prop) [DecidablePred P]
    (R : Finset I) (s₀ : I → Finset C) (t : I → Option C)
    (X Y : Ω → (I → Option C) → ℝ)
    (hS : ∀ x, P x → ∀ i ∈ R, s x i = s₀ i)
    (hU : ∀ x, P x → (∀ i ∉ R, s x i = u x i) ∧ (∀ i ∈ R, u x i = ∅))
    (hX : ∀ x, P x → ∀ y, (∀ i ∈ R, y i = t i) → X x y = Y x (omitRemoteAssignments R y))
    (hTie : (∏ i ∈ R, uniformAssignmentMass (s₀ i) (t i)) ≠ 0) :
    let mass := fun (x : Ω) (y : I → Option C) => w x*∏ i, uniformAssignmentMass (s x i) (y i)
    let Q := fun (x : Ω) (y : I → Option C) => P x ∧ ∀ i ∈ R, y i = t i
    (∑ x, ∑ y, if Q x y then mass x y*X x y else 0) /
      (∑ x, ∑ y, if Q x y then mass x y else 0) =
      (∑ x, if P x then w x*productMean (fun i => uniformAssignmentMass (u x i)) (Y x) else 0) /
        (∑ x, if P x then w x else 0) := by
  intro mass Q
  let a := ∏ i ∈ R, uniformAssignmentMass (s₀ i) (t i)
  have hFrozen (x : Ω) (hx : P x) :
      (∏ i ∈ R, uniformAssignmentMass (s x i) (t i)) = a := by
    exact prod_congr rfl fun i hi => by rw [hS x hx i hi]
  have hNum (x : Ω) :
      (∑ y, if Q x y then mass x y*X x y else 0) =
      a*(if P x then w x*productMean (fun i => uniformAssignmentMass (u x i)) (Y x) else 0) := by
    by_cases hx : P x
    · have hTerm (y : I → Option C) :
          (if Q x y then mass x y*X x y else 0) =
          w x*(if ∀ i ∈ R, y i = t i then
            (∏ i, uniformAssignmentMass (s x i) (y i))*Y x (omitRemoteAssignments R y) else 0) := by
        by_cases hy : ∀ i ∈ R, y i = t i
        · have hQ : Q x y := ⟨hx,hy⟩
          rw [ite_eq_left hQ,ite_eq_left hy,hX x hx y hy]
          exact mul_assoc _ _ _
        · simp [Q,hy]
      simp_rw [hTerm]
      rw [← mul_sum,remote_assignment_local_observable (s x) (u x) R t (Y x)
        (hU x hx).1 (hU x hx).2,hFrozen x hx,ite_eq_left hx]
      ring
    · simp [Q,hx]
  have hDen (x : Ω) :
      (∑ y, if Q x y then mass x y else 0) = a*(if P x then w x else 0) := by
    by_cases hx : P x
    · have hTerm (y : I → Option C) :
          (if Q x y then mass x y else 0) =
          w x*(if ∀ i ∈ R, y i = t i then ∏ i, uniformAssignmentMass (s x i) (y i) else 0) := by
        by_cases hy : ∀ i ∈ R, y i = t i <;> simp [Q,mass,hx,hy]
      simp_rw [hTerm]
      rw [← mul_sum,uniformAssignment_restriction_mass,hFrozen x hx,ite_eq_left hx,mul_comm]
    · simp [Q,hx]
  simp_rw [hNum,hDen,← mul_sum]
  exact mul_div_mul_left _ _ hTie

/-- The bit exposed in Lemma 6.2. For a sampled distinguished
color it records winning the edge. Otherwise it records whether
any competitor sampled the edge. -/
noncomputable def uniformRevealBit (s : Finset C) (j : C) (t : Option C) : Bool :=
  if j ∈ s then decide (t = some j) else decide (s ≠ ∅)

/-- Projecting the uniform assignment law to the distinguished
reveal bit gives the Bernoulli factor of Lemma 6.2 exactly. -/
theorem uniformRevealBit_mass (s : Finset C) (j : C) (b : Bool) :
    (∑ t : Option C, if uniformRevealBit s j t = b then uniformAssignmentMass s t else 0) =
      bernoulliMass (revealPayoff (decide (j ∈ s)) (s.erase j)) b := by
  let p := revealPayoff (decide (j ∈ s)) (s.erase j)
  have hTrue :
      (∑ t : Option C, if uniformRevealBit s j t = true then uniformAssignmentMass s t else 0) = p := by
    by_cases hj : j ∈ s
    · have hCard : (s.erase j).card+1 = s.card := card_erase_add_one hj
      have hP : p = 1/(s.card:ℝ) := by
        dsimp only [p,revealPayoff]
        simp only [hj,decide_true,ite_true,show ((s.erase j).card:ℝ)+1 = s.card by exact_mod_cast hCard]
      rw [hP]
      simp only [uniformRevealBit,hj,ite_true,decide_eq_true_eq]
      rw [sum_eq_single (some j)]
      · simp [uniformAssignmentMass,hj]
      · intro t _ ht
        simp [ht]
      · simp
    · have hBit : ∀ t : Option C, uniformRevealBit s j t = decide (s ≠ ∅) := by
        simp [uniformRevealBit,hj]
      have hP : p = if s = ∅ then 0 else 1 := by
        simp [p,revealPayoff,hj]
      rw [hP]
      by_cases h : s = ∅
      · simp [h,uniformRevealBit]
      · simpa only [hBit,decide_eq_true_eq,ite_eq_right h,ite_eq_left h] using uniformAssignmentMass_sum s
  cases b with
  | true => exact hTrue
  | false =>
    have hSplit (t : Option C) :
        (if uniformRevealBit s j t = false then uniformAssignmentMass s t else 0) =
          uniformAssignmentMass s t -
            (if uniformRevealBit s j t = true then uniformAssignmentMass s t else 0) := by
      cases uniformRevealBit s j t <;> simp
    simp_rw [hSplit,sum_sub_distrib,uniformAssignmentMass_sum,hTrue,bernoulliMass]
    rfl

end Assignment

section Graph

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- Finite graph edges represented by the distant coordinates. -/
noncomputable def remoteEdges (G : SimpleGraph V) (S : Finset G.edgeSet) (R : Finset ↥S) :
    Finset G.edgeSet := R.map (Function.Embedding.subtype _)

omit [DecidableEq V] in
private theorem mem_remoteEdges (G : SimpleGraph V) (S : Finset G.edgeSet) (R : Finset ↥S) (e : G.edgeSet) :
    e ∈ remoteEdges G S R ↔ ∃ h : e ∈ S, (⟨e,h⟩ : ↥S) ∈ R := by
  simp only [remoteEdges,mem_map,Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨f,hf⟩,h,rfl⟩
    exact ⟨hf,h⟩
  · rintro ⟨h,hr⟩
    exact ⟨⟨e,h⟩,hr,rfl⟩

private theorem assignedEdges_split_remote (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) (t y : ↥S → Option (Fin n)) (j : Fin n)
    (hy : ∀ f ∈ R, y f = t f) :
    assignedEdges G S y j = assignedEdges G S (omitRemoteAssignments R y) j ∪
      (assignedEdges G S t j ∩ remoteEdges G S R) := by
  ext e
  simp only [mem_union,mem_inter,mem_assignedEdges,mem_remoteEdges]
  by_cases he : e ∈ S
  · let f : ↥S := ⟨e,he⟩
    have ht (b : ↥S → Option (Fin n)) :
        (∃ h : e ∈ S, b ⟨e,h⟩ = some j) ↔ b f = some j := by
      constructor
      · rintro ⟨h,hb⟩
        exact hb
      · exact fun hb => ⟨he,hb⟩
    have hR : (∃ h : e ∈ S, (⟨e,h⟩ : ↥S) ∈ R) ↔ f ∈ R := by
      constructor
      · rintro ⟨h,hR⟩
        exact hR
      · exact fun hR => ⟨he,hR⟩
    simp only [ht,hR]
    by_cases hf : f ∈ R
    · simp [omitRemoteAssignments,hf,hy f hf]
    · simp [omitRemoteAssignments,hf]
  · simp [he]

/-- The full sum of truncated marginals agrees pointwise with the
residual-round sum whenever the distant assignments are fixed. -/
theorem uniformTruncatedMarginalMass_eq_remote (G : SimpleGraph V)
    (S : Finset G.edgeSet) (R : Finset ↥S) (Q : Finset (Fin n))
    (U F B M : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (hRemote : ∀ u ∈ e.val, RemoteFrom G u (r+2) (remoteEdges G S R))
    (hF : ∀ j, F j ⊆ remoteEdges G S R) (hB : ∀ j, B j ⊆ remoteEdges G S R)
    (hFM : ∀ j, F j ⊆ M j) (t y : ↥S → Option (Fin n)) (hy : ∀ d ∈ R, y d = t d) :
    let W := fun j => residual (edgeConflict G) (U j \ B j) (F j)
    uniformTruncatedMarginalMass G S Q U M a r e v y =
      uniformTruncatedMarginalMass G S Q W (fun j => M j \ F j) a r e v (omitRemoteAssignments R y) := by
  intro W
  let R' := remoteEdges G S R
  let H := univ.biUnion (fun j => M j \ F j)
  let F' := univ.biUnion F
  have hoc : univ.biUnion M = H ∪ F' := by
    ext d
    simp only [H,F',mem_biUnion,mem_univ,true_and,mem_sdiff,mem_union]
    constructor
    · rintro ⟨j,h⟩
      by_cases hf : d ∈ F j
      · exact Or.inr ⟨j,hf⟩
      · exact Or.inl ⟨j,h,hf⟩
    · rintro (⟨j,h,_⟩ | ⟨j,h⟩)
      · exact ⟨j,h⟩
      · exact ⟨j,hFM j h⟩
  have hSub : F' ⊆ R' := fun d hd => by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
    exact hF j hj
  unfold uniformTruncatedMarginalMass
  apply sum_congr rfl
  intro j _
  rw [hoc,assignedEdges_split_remote G S R t y j hy]
  have hBlock :
      blockedBy G (assignedEdges G S (omitRemoteAssignments R y) j ∪
        (assignedEdges G S t j ∩ R')) =
      fun z => blockedBy G (assignedEdges G S (omitRemoteAssignments R y) j) z ∨
        blockedBy G (assignedEdges G S t j ∩ R') z := by
    funext z
    apply propext
    unfold blockedBy
    simp only [mem_union,or_and_right,exists_or]
  rw [hBlock]
  exact truncatedMarginal_eq_of_remote_round G (a j) r (U j) H R' (F j) (B j)
    (assignedEdges G S t j ∩ R') F'
    (blockedBy G (assignedEdges G S (omitRemoteAssignments R y) j)) e v hv hRemote
    (hF j) (hB j) inter_subset_right hSub

/-- Reading a truncated marginal requires only the samples and assignments
outside a sufficiently distant coordinate set. This equality leaves the
static color supports fixed. -/
theorem uniformTruncatedMarginalMass_eq_erase_remote (G : SimpleGraph V)
    (S : Finset G.edgeSet) (R : Finset ↥S) (Q : Finset (Fin n))
    (U M : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (hRemote : ∀ u ∈ e.val, RemoteFrom G u (r+2) (remoteEdges G S R))
    (y : ↥S → Option (Fin n)) :
    uniformTruncatedMarginalMass G S Q U M a r e v y =
      uniformTruncatedMarginalMass G S Q U (fun j => M j \ remoteEdges G S R) a r e v
        (omitRemoteAssignments R y) := by
  let R' := remoteEdges G S R
  let H := univ.biUnion (fun j => M j \ R')
  let B := (univ.biUnion M) ∩ R'
  have hUnion : univ.biUnion M = H ∪ B := by
    ext d
    simp only [H,B,mem_biUnion,mem_univ,true_and,mem_sdiff,mem_union,mem_inter]
    by_cases hd : d ∈ R' <;> simp [hd]
  unfold uniformTruncatedMarginalMass
  apply sum_congr rfl
  intro j _
  rw [hUnion,assignedEdges_split_remote G S R y y j (fun _ _ => rfl)]
  have hBlock :
      blockedBy G (assignedEdges G S (omitRemoteAssignments R y) j ∪
        (assignedEdges G S y j ∩ R')) =
      fun z => blockedBy G (assignedEdges G S (omitRemoteAssignments R y) j) z ∨
        blockedBy G (assignedEdges G S y j ∩ R') z := by
    funext z
    apply propext
    simp only [blockedBy,mem_union,or_and_right,exists_or]
  rw [hBlock]
  simpa [residual] using
    truncatedMarginal_eq_of_remote_round G (a j) r (U j) H R' ∅ ∅
      (assignedEdges G S y j ∩ R') B
      (blockedBy G (assignedEdges G S (omitRemoteAssignments R y) j)) e v hv hRemote
      (empty_subset _) (empty_subset _) inter_subset_right inter_subset_right

/-- Exact conditional law of the statistic in Kahn's edge case.
This includes the full frozen assignment vector and conditions on
survival of the queried edge. Any test of the truncated marginal
sum can therefore be computed in the surviving residual round. -/
theorem conditioned_edge_statistic_eq_residual_round (G : SimpleGraph V)
    (S : Finset G.edgeSet) (R : Finset ↥S) (Q : Finset (Fin n))
    (U F : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ) (ha : ∀ j f, 0 ≤ a j f)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (hRemote : ∀ u ∈ e.val, RemoteFrom G u (r+2) (remoteEdges G S R))
    (hSubset : ∀ j, F j ⊆ remoteEdges G S R)
    (hF : ∀ j, F j ∈ matchings (edgeConflict G) (U j \ (remoteEdges G S R \ F j)))
    (hWeight : ∀ j, 0 < weight (a j) (F j))
    (t : ↥S → Option (Fin n))
    (hTie : (∏ d ∈ R, uniformAssignmentMass (univ.filter fun j => d.val ∈ F j) (t d)) ≠ 0)
    (test : ℝ → ℝ) :
    let B := fun j => remoteEdges G S R \ F j
    let W := fun j => residual (edgeConflict G) (U j \ B j) (F j)
    let A := fun j => ↥(matchings (edgeConflict G) (U j))
    let A' := fun j => ↥(matchings (edgeConflict G) (W j \ {e}))
    let P := fun (x : ∀ j, A j) => ∀ j, F j ⊆ (x j).val ∧ Disjoint (B j) (x j).val ∧ e ∉ (x j).val
    let w := fun (x : ∀ j, A j) => ∏ j, weight (a j) (x j).val
    let s := fun (x : ∀ j, A j) (d : ↥S) => univ.filter fun j => d.val ∈ (x j).val
    let X := fun (x : ∀ j, A j) y =>
      uniformTruncatedMarginalMass G S Q U (fun j => (x j).val) a r e v y
    let mass := fun (x : ∀ j, A j) (y : ↥S → Option (Fin n)) =>
      w x * ∏ d, uniformAssignmentMass (s x d) (y d)
    let Evt := fun (x : ∀ j, A j) (y : ↥S → Option (Fin n)) => P x ∧ ∀ d ∈ R, y d = t d
    let w' := fun (x : ∀ j, A' j) => ∏ j, historyMatchingMass (edgeConflict G) (a j) (W j \ {e}) (x j)
    let s' := fun (x : ∀ j, A' j) (d : ↥S) => univ.filter fun j => d.val ∈ (x j).val
    let X' := fun (x : ∀ j, A' j) y =>
      uniformTruncatedMarginalMass G S Q W (fun j => (x j).val) a r e v y
    (∑ x, ∑ y, if Evt x y then mass x y*test (X x y) else 0) /
      (∑ x, ∑ y, if Evt x y then mass x y else 0) =
      uniformRoundMean w' s' (fun x y => test (X' x y)) := by
  intro B W A A' P w s X mass Evt w' s' X'
  let s₀ (d : ↥S) := univ.filter fun j => d.val ∈ F j
  let u (x : ∀ j, A j) (d : ↥S) := univ.filter fun j => d.val ∈ (x j).val \ F j
  let Y (x : ∀ j, A j) (y : ↥S → Option (Fin n)) :=
    test (uniformTruncatedMarginalMass G S Q W (fun j => (x j).val \ F j) a r e v y)
  have hIn (d : ↥S) (hd : d ∈ R) : d.val ∈ remoteEdges G S R :=
    (mem_remoteEdges G S R d.val).mpr ⟨d.prop,hd⟩
  have hHit (x : ∀ j, A j) (hx : P x) (j : Fin n) (d : ↥S) (hd : d ∈ R) :
      d.val ∈ (x j).val ↔ d.val ∈ F j := by
    refine ⟨fun h => ?_,fun hh => (hx j).1 hh⟩
    by_contra hf
    exact Finset.disjoint_left.mp (hx j).2.1 (mem_sdiff.mpr ⟨hIn d hd,hf⟩) h
  have hS (x : ∀ j, A j) (hx : P x) (d : ↥S) (hd : d ∈ R) : s x d = s₀ d := by
    ext j
    simp only [s,s₀,mem_filter,mem_univ,true_and,hHit x hx j d hd]
  have hOutside (x : ∀ j, A j) (d : ↥S) (hd : d ∉ R) : s x d = u x d := by
    have hNo (j : Fin n) : d.val ∉ F j := by
      intro hf
      obtain ⟨h,hr⟩ := (mem_remoteEdges G S R d.val).mp (hSubset j hf)
      exact hd hr
    ext j
    simp only [s,u,mem_filter,mem_univ,true_and,mem_sdiff,hNo,not_false_eq_true,and_true]
  have hInside (x : ∀ j, A j) (hx : P x) (d : ↥S) (hd : d ∈ R) : u x d = ∅ := by
    ext j
    simp only [u,mem_filter,mem_univ,true_and,mem_sdiff,notMem_empty,hHit x hx j d hd,and_not_self]
  have hStat (x : ∀ j, A j) (hx : P x) (y : ↥S → Option (Fin n)) (hy : ∀ d ∈ R, y d = t d) :
      test (X x y) = Y x (omitRemoteAssignments R y) := by
    exact congrArg test (uniformTruncatedMarginalMass_eq_remote G S R Q U F B
      (fun j => (x j).val) a r e v hv hRemote hSubset (fun _ => sdiff_subset)
      (fun j => (hx j).1) t y hy)
  have hCancel := remote_assignment_local_observable_conditioned w s u P R s₀ t
    (fun x y => test (X x y)) Y hS (fun x hx => ⟨hOutside x,hInside x hx⟩) hStat hTie
  change _ / _ = _
  rw [hCancel]
  let ψ (M : Fin n → Finset G.edgeSet) :=
    productMean (fun d : ↥S => uniformAssignmentMass (univ.filter fun j => d.val ∈ M j))
      (fun y => test (uniformTruncatedMarginalMass G S Q W M a r e v y))
  have he (j : Fin n) : e ∉ F j := by
    intro h
    have hFar := hRemote v hv e (hSubset j h) v hv
    simp at hFar
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ ht => ht.symm⟩
  simpa only [uniformRoundMean,productMean,w',s',X',P,w,u,Y,ψ] using
    conditioned_matching_product_after_survival hSymm U F B a ha e hF he hWeight ψ


/-- The residual support used in Lemma 6.2 is the supported graph
of the uniform round, with the bans and assigned vertices written
using that lemma's reveal mask. -/
theorem revealedSupport_eq_filteredRoundSupport (G : SimpleGraph V) (S M R : Finset G.edgeSet) :
    revealedSupport G S M R (M \ R) =
      filteredRoundSupport G S (M ∪ R) (blockedBy G (M ∩ R)) := by
  ext e
  have hAvoid : (∀ f ∈ M ∩ R, ¬edgeConflict G f e) ↔
      ∀ v ∈ e.val, ¬ blockedBy G (M ∩ R) v := by
    constructor
    · rintro h v hv ⟨f,hf,hv'⟩
      exact h f hf ⟨v,hv',hv⟩
    · rintro h f hf ⟨v,hv',hv⟩
      exact h v hv ⟨f,hf,hv'⟩
  simp only [mem_inter] at hAvoid
  simp only [revealedSupport,residual,filteredRoundSupport,mem_filter,mem_sdiff,mem_union,mem_inter]
  rw [hAvoid]
  tauto

/-- The actual revealed support agrees with the uniform-round
support once the retained sampled edges and the occupied edges
have been identified on the color's palette. -/
theorem revealedSupport_eq_of_assignment_data (G : SimpleGraph V) (S M R H F : Finset G.edgeSet)
    (hF : M ∩ R = F) (hH : ∀ e ∈ S, e ∈ M ∪ R ↔ e ∈ H) :
    revealedSupport G S M R (M \ R) = filteredRoundSupport G S H (blockedBy G F) := by
  rw [revealedSupport_eq_filteredRoundSupport,hF]
  ext e
  simp only [filteredRoundSupport,mem_filter]
  by_cases he : e ∈ S
  · simp only [he,true_and,hH e he]
  · simp [he]

/-- Conditional expectation for the full round, with the distant
sample and assignment specification and survival imposed. -/
noncomputable def remoteSurvivingStatisticMean (G : SimpleGraph V)
    (S : Finset G.edgeSet) (R : Finset ↥S) (Q : Finset (Fin n))
    (U F : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (r : ℕ) (e : G.edgeSet) (v : V) (t : ↥S → Option (Fin n)) (test : ℝ → ℝ) : ℝ :=
  let A := fun j => ↥(matchings (edgeConflict G) (U j))
  let Evt (x : ∀ j, A j) (y : ↥S → Option (Fin n)) :=
    (∀ j, F j ⊆ (x j).val ∧ Disjoint (remoteEdges G S R \ F j) (x j).val ∧ e ∉ (x j).val) ∧
      (∀ d ∈ R, y d = t d)
  let mass (x : ∀ j, A j) (y : ↥S → Option (Fin n)) :=
    (∏ j, weight (a j) (x j).val) *
      ∏ d, uniformAssignmentMass (univ.filter fun j => d.val ∈ (x j).val) (y d)
  (∑ x, ∑ y, if Evt x y then mass x y *
    test (uniformTruncatedMarginalMass G S Q U (fun j => (x j).val) a r e v y) else 0) /
    (∑ x, ∑ y, if Evt x y then mass x y else 0)

/-- The centered bound (53) for the full conditional statistic,
with the actual distant sample and assignment specifications. -/
theorem remoteSurvivingStatistic_tail
    (G : SimpleGraph V) (S : Finset G.edgeSet) (R : Finset ↥S)
    (U F : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (r m : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (K L P D : ℝ) (hK : 0 < K) (hL : 0 ≤ L) (hP : 0 ≤ P) (hD : 0 < D)
    (hDegree : ∀ u, residualDegree G S u ≤ D) (hm : (m:ℝ) ≤ L*D)
    (hU : ∀ j, U j ⊆ S) (ha : ∀ j f, 0 ≤ a j f ∧ a j f ≤ K/D)
    (hOrig : ∀ f, (∑ j, marginal (edgeConflict G) (a j) (U j) f) ≤ P)
    (he : ∀ j : Fin n, j.val < m → e ∈ U j)
    (hRemote : ∀ u ∈ e.val, RemoteFrom G u (r+2) (remoteEdges G S R))
    (hSubset : ∀ j, F j ⊆ remoteEdges G S R)
    (hF : ∀ j, F j ∈ matchings (edgeConflict G) (U j \ (remoteEdges G S R \ F j)))
    (hWeight : ∀ j, 0 < weight (a j) (F j))
    (t : ↥S → Option (Fin n))
    (hTie : (∏ d ∈ R, uniformAssignmentMass (univ.filter fun j => d.val ∈ F j) (t d)) ≠ 0)
    (β : ℝ) (hβ : 0 ≤ β) (hβ₂ : β ≤ 2) :
    let Q := univ.filter (fun j : Fin n => j.val < m)
    let C := priorityRoundMomentConstant K L ((1+K)^2*P) r
    let μ := remoteSurvivingStatisticMean G S R Q U F a r e v t id
    remoteSurvivingStatisticMean G S R Q U F a r e v t
      (fun x => if β ≤ |x-μ| then 1 else 0) ≤ 2*Real.exp (-β^2*D/(4*C)) := by
  intro Q C μ
  let B := fun j => remoteEdges G S R \ F j
  let W := fun j => residual (edgeConflict G) (U j \ B j) (F j)
  let A := fun j => ↥(matchings (edgeConflict G) (W j \ {e}))
  let X (x : ∀ j, A j) y := uniformTruncatedMarginalMass G S Q W (fun j => (x j).val) a r e v y
  let s (x : ∀ j, A j) (d : ↥S) := univ.filter fun j => d.val ∈ (x j).val
  let w (x : ∀ j, A j) := ∏ j, historyMatchingMass (edgeConflict G) (a j) (W j \ {e}) (x j)
  have hAvailable (j : Fin n) (hj : j.val < m) : e ∈ W j := by
    apply (mem_residual_iff_of_remote G (U j) (F j) (B j) e v hv _).mpr (he j hj)
    intro d hd u hu
    exact le_trans (by exact_mod_cast (show 2 ≤ r+2 by omega))
      (hRemote v hv d (union_subset (hSubset j) sdiff_subset hd) u hu)
  have hMap (test : ℝ → ℝ) :
      remoteSurvivingStatisticMean G S R Q U F a r e v t test =
        uniformRoundMean w s (fun x y => test (X x y)) :=
    conditioned_edge_statistic_eq_residual_round G S R Q U F a (fun j f => (ha j f).1)
      r e v hv hRemote hSubset hF hWeight t hTie test
  have hμ : μ = uniformRoundMean w s X := hMap id
  rw [hμ,hMap (fun x => if β ≤ |x-uniformRoundMean w s X| then 1 else 0)]
  exact (hard_core_residual_round_concentration G S U F B a r m e v hv K L P D
    hK hL hP hD hDegree hm hU ha hOrig hAvailable).2 β hβ hβ₂

end Graph

end OverfullWork.Kahn
