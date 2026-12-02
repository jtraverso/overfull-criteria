module

public import OverfullWork.KahnConditionedEdgeStatistic

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

section SplitAssignment

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The sampled colors, with `none` labeling the distinguished color.
The outer option in an assignment still records a vacant edge. -/
noncomputable def splitSampledPalette (selected : Bool) (others : Finset C) : Finset (Option C) :=
  if selected then insert none (others.map Function.Embedding.some) else others.map Function.Embedding.some

omit [Fintype C] in
theorem none_mem_splitSampledPalette (selected : Bool) (others : Finset C) :
    none ∈ splitSampledPalette selected others ↔ selected = true := by
  cases selected <;> simp [splitSampledPalette,Function.Embedding.some]

omit [Fintype C] in
theorem some_mem_splitSampledPalette (selected : Bool) (others : Finset C) (c : C) :
    some c ∈ splitSampledPalette selected others ↔ c ∈ others := by
  cases selected <;> simp [splitSampledPalette,Function.Embedding.some]

omit [Fintype C] in
private theorem splitSampledPalette_erase_none (selected : Bool) (others : Finset C) :
    (splitSampledPalette selected others).erase none = others.map Function.Embedding.some := by
  ext x
  cases x <;> simp [none_mem_splitSampledPalette,some_mem_splitSampledPalette,Function.Embedding.some]


omit [Fintype C] in
theorem split_uniformRevealBit_not_selected (others : Finset C) (t : Option (Option C)) :
    uniformRevealBit (splitSampledPalette false others) none t = false ↔ others = ∅ := by
  have hNo : none ∉ splitSampledPalette false others := by simp [none_mem_splitSampledPalette]
  simp only [uniformRevealBit,ite_eq_right hNo,decide_eq_false_iff_not]
  change ¬ ¬ (splitSampledPalette false others = ∅) ↔ others = ∅
  simp [splitSampledPalette]

/-- The uniform reveal bit for the split palette is the coin of
the fixed-distinguished-color model. -/
theorem split_uniformRevealBit_mass (selected : Bool) (others : Finset C) (b : Bool) :
    (∑ t, if uniformRevealBit (splitSampledPalette selected others) none t = b
      then uniformAssignmentMass (splitSampledPalette selected others) t else 0) =
      bernoulliMass (revealPayoff selected others) b := by
  rw [uniformRevealBit_mass,splitSampledPalette_erase_none]
  have hEmpty : others.map (Function.Embedding.some (α := C)) = ∅ ↔ others = ∅ := by simp
  cases selected <;> simp [none_mem_splitSampledPalette,revealPayoff,hEmpty]

variable {k : ℕ}

/-- Independent edge assignments project jointly to the independent
reveal bits of Lemma 6.2 for fixed sampled matchings. -/
theorem split_uniform_product_reveal_mean
    (selected : Fin k → Bool) (others : Fin k → Finset C) (X : (Fin k → Bool) → ℝ) :
    productMean (fun i => uniformAssignmentMass (splitSampledPalette (selected i) (others i)))
      (fun t => X (fun i => uniformRevealBit (splitSampledPalette (selected i) (others i)) none (t i))) =
      productMean (fun i => bernoulliMass (revealPayoff (selected i) (others i))) X := by
  rw [productMean_map]
  simp_rw [split_uniformRevealBit_mass]

end SplitAssignment

/-- Relabeling a palette also relabels the uniform assignment law. -/
theorem uniformAssignmentMass_map_equiv {C C' : Type*} [DecidableEq C] [DecidableEq C']
    (f : C ≃ C') (S : Finset C) (t : Option C) :
    uniformAssignmentMass (S.map f.toEmbedding) (t.map f) = uniformAssignmentMass S t := by
  cases t with
  | none => simp [uniformAssignmentMass]
  | some t => simp [uniformAssignmentMass]

section ProductIndex

variable {C I : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  {A : C → Type*} [∀ c, Fintype (A c)]

/-- Changing the finite coordinate indexing preserves the full
product expectation. -/
theorem productMean_reindex (f : I ≃ C) (q : ∀ c, A c → ℝ) (X : (∀ c, A c) → ℝ) :
    productMean (fun i => q (f i)) (fun x => X (Equiv.piCongrLeft A f x)) = productMean q X := by
  unfold productMean
  apply Fintype.sum_equiv (Equiv.piCongrLeft A f)
  intro x
  congr 1
  exact Fintype.prod_equiv f _ _ (fun i => by rw [Equiv.piCongrLeft_apply_apply])

/-- Insert the distinguished coordinate into the tuple of all
other color values. -/
noncomputable def insertDistinguished (A : C → Type*) (γ : C) (a : A γ)
    (x : ∀ c : {c : C // c ≠ γ}, A c.val) : ∀ c, A c :=
  Equiv.piCongrLeft A (Equiv.optionSubtypeNe γ)
    ((Equiv.piOptionEquivProd (β := fun c => A (Equiv.optionSubtypeNe γ c))).symm (a,x))

omit [Fintype C] in
theorem insertDistinguished_self (A : C → Type*) (γ : C) (a : A γ)
    (x : ∀ c : {c : C // c ≠ γ}, A c.val) :
    insertDistinguished A γ a x γ = a := by
  have h := Equiv.piCongrLeft_apply_apply A (Equiv.optionSubtypeNe γ)
    ((Equiv.piOptionEquivProd (β := fun c => A (Equiv.optionSubtypeNe γ c))).symm (a,x)) none
  exact h

omit [Fintype C] in
theorem insertDistinguished_other (A : C → Type*) (γ : C) (a : A γ)
    (x : ∀ c : {c : C // c ≠ γ}, A c.val) (c : {c : C // c ≠ γ}) :
    insertDistinguished A γ a x c.val = x c := by
  have h := Equiv.piCongrLeft_apply_apply A (Equiv.optionSubtypeNe γ)
    ((Equiv.piOptionEquivProd (β := fun c => A (Equiv.optionSubtypeNe γ c))).symm (a,x)) (some c)
  exact h

/-- Split a product expectation into the distinguished sample and
the independent competing samples. -/
theorem productMean_split_at (q : ∀ c, A c → ℝ) (X : (∀ c, A c) → ℝ) (γ : C) :
    productMean q X = ∑ a, q γ a *
      productMean (fun c : {c : C // c ≠ γ} => q c.val) (fun x => X (insertDistinguished A γ a x)) := by
  rw [← productMean_reindex (Equiv.optionSubtypeNe γ) q X]
  unfold productMean
  let f := Equiv.piOptionEquivProd (β := fun c => A (Equiv.optionSubtypeNe γ c))
  have h := Fintype.sum_equiv f.symm
    (fun z => (∏ c, q (Equiv.optionSubtypeNe γ c) ((f.symm z) c)) *
      X (Equiv.piCongrLeft A (Equiv.optionSubtypeNe γ) (f.symm z)))
    (fun x => (∏ c, q (Equiv.optionSubtypeNe γ c) (x c)) *
      X (Equiv.piCongrLeft A (Equiv.optionSubtypeNe γ) x)) (fun _ => rfl)
  rw [← h,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_option]
  exact mul_assoc _ _ _

end ProductIndex

section Graph

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] {k : ℕ}

/-- The posterior of a color written directly from assigned sampled
edges and occupied edges. -/
noncomputable def assignedRoundMarginal (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S occupied assigned : Finset G.edgeSet) (e : G.edgeSet) : ℝ :=
  marginal (edgeConflict G) a (filteredRoundSupport G S occupied (blockedBy G assigned)) e

omit [Fintype C] in
/-- Pointwise identity between the reveal support and the round
support in the split palette. The order lists every edge of the
distinguished support. -/
theorem split_reveal_support_eq (G : SimpleGraph V) (S M H : Finset G.edgeSet)
    (hM : M ⊆ S) (edge : Fin k → G.edgeSet) (hInject : Function.Injective edge)
    (hCover : ∀ e ∈ S, ∃ i, edge i = e)
    (others : Fin k → Finset C) (hHit : ∀ i, others i = ∅ ↔ edge i ∉ H)
    (t : Fin k → Option (Option C)) :
    let s := fun i => splitSampledPalette (decide (edge i ∈ M)) (others i)
    let bits := fun i => uniformRevealBit (s i) none (t i)
    let R := orderedRevealMask edge bits
    let F := M.filter fun e => ∃ i, edge i = e ∧ t i = some none
    revealedSupport G S M R (M \ R) = filteredRoundSupport G S (M ∪ H) (blockedBy G F) := by
  intro s bits R F
  have hBit (i : Fin k) :
      bits i = true ↔ if edge i ∈ M then t i = some none else edge i ∈ H := by
    have hSel : none ∈ s i ↔ edge i ∈ M := by simp [s,none_mem_splitSampledPalette]
    by_cases hi : edge i ∈ M
    · simp [bits,uniformRevealBit,hSel.mpr hi,hi]
    · have hNo : none ∉ s i := fun h => hi (hSel.mp h)
      have hEmpty : s i = ∅ ↔ others i = ∅ := by simp [s,hi,splitSampledPalette]
      simp only [bits,uniformRevealBit,ite_eq_right hNo,ite_eq_right hi,decide_eq_true_eq]
      change ¬ (s i = ∅) ↔ _
      rw [hEmpty,hHit i,not_not]
  have hF : M ∩ R = F := by
    ext e
    simp only [mem_inter,F,mem_filter]
    constructor
    · rintro ⟨he,hR⟩
      obtain ⟨i,rfl⟩ := hCover e (hM he)
      have hi := (hBit i).mp ((orderedRevealMask_membership_iff edge hInject bits i).mp hR)
      exact ⟨he,i,rfl,by simpa only [he,ite_true] using hi⟩
    · rintro ⟨he,i,rfl,ht⟩
      exact ⟨he,(orderedRevealMask_membership_iff edge hInject bits i).mpr
        ((hBit i).mpr (by simpa only [he,ite_true] using ht))⟩
  apply revealedSupport_eq_of_assignment_data G S M R (M ∪ H) F hF
  intro e he
  obtain ⟨i,rfl⟩ := hCover e he
  simp only [mem_union,R,orderedRevealMask_membership_iff edge hInject,hBit]
  by_cases hi : edge i ∈ M <;> simp [hi]

/-- The expectation over uniform assignments for a fixed distinguished
sample and fixed competing samples, written as the observable in
the indicator-bit formulation of Lemma 6.2. -/
theorem split_posterior_mean_for_samples (G : SimpleGraph V)
    (a : G.edgeSet → ℝ) (S M H : Finset G.edgeSet) (hM : M ⊆ S)
    (edge : Fin k → G.edgeSet) (hInject : Function.Injective edge)
    (hCover : ∀ e ∈ S, ∃ j, edge j = e)
    (others : Fin k → Finset C) (hHit : ∀ j, others j = ∅ ↔ edge j ∉ H)
    (i : Fin k) (test : ℝ → ℝ) :
    let e := edge i
    let s := fun j => splitSampledPalette (decide (edge j ∈ M)) (others j)
    let coin := fun j => bernoulliMass (revealPayoff (decide (edge j ∈ M)) (others j))
    let post := fun b : Fin k → Bool =>
      marginal (edgeConflict G) a
        (revealedSupport G S M (orderedRevealMask edge b) (M \ orderedRevealMask edge b)) e
    productMean coin (fun b => if e ∉ M ∧ b i = false then test (post b) else 0) =
      if e ∉ M ∧ e ∉ H then productMean (fun j => uniformAssignmentMass (s j))
        (fun t => test (assignedRoundMarginal G a S (M ∪ H)
          (M.filter fun f => ∃ j, edge j = f ∧ t j = some none) e)) else 0 := by
  intro e s coin post
  let bits (t : Fin k → Option (Option C)) (j : Fin k) := uniformRevealBit (s j) none (t j)
  have hMap := split_uniform_product_reveal_mean (fun j => decide (edge j ∈ M)) others
    (fun b => if e ∉ M ∧ b i = false then test (post b) else 0)
  change productMean (fun j => uniformAssignmentMass (s j))
      (fun t => if e ∉ M ∧ bits t i = false then test (post (bits t)) else 0) =
    productMean coin (fun b => if e ∉ M ∧ b i = false then test (post b) else 0) at hMap
  rw [← hMap]
  have hS (t : Fin k → Option (Option C)) :
      (e ∉ M ∧ bits t i = false) ↔ (e ∉ M ∧ e ∉ H) := by
    by_cases he : e ∈ M
    · simp [he]
    · have hNot : bits t i = false ↔ e ∉ H := by
        change uniformRevealBit (splitSampledPalette (decide (e ∈ M)) (others i)) none (t i) = false ↔ _
        rw [decide_eq_false he,split_uniformRevealBit_not_selected,hHit i]
      exact and_congr_right' hNot
  have hP (t : Fin k → Option (Option C)) : post (bits t) =
      assignedRoundMarginal G a S (M ∪ H)
        (M.filter fun f => ∃ j, edge j = f ∧ t j = some none) e := by
    unfold post assignedRoundMarginal
    rw [split_reveal_support_eq G S M H hM edge hInject hCover others hHit t]
  unfold productMean
  by_cases hs : e ∉ M ∧ e ∉ H
  · rw [ite_eq_left hs]
    simp_rw [hS,ite_eq_left hs,hP]
  · rw [ite_eq_right hs]
    simp_rw [hS,ite_eq_right hs,mul_zero,sum_const_zero]

/-- The joint uniform-tie version of the real round expectation.
The event of survival is read directly from the sampled matchings. -/
theorem split_realRound_surviving_mean_eq_uniform (G : SimpleGraph V)
    (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ) (a₀ : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (M : ↥(matchings (edgeConflict G) S))
    (edge : Fin k → G.edgeSet) (hInject : Function.Injective edge)
    (hCover : ∀ e ∈ S, ∃ j, edge j = e) (i : Fin k) (test : ℝ → ℝ) :
    let e := edge i
    let q := fun (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) =>
      ∏ c, historyMatchingMass (edgeConflict G) (a c) (U c) (x c)
    let H := fun (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) => univ.biUnion (fun c => (x c).val)
    let s := fun x j => splitSampledPalette (decide (edge j ∈ M.val))
      (orderedCompeting (edgeConflict G) U edge x j)
    let posterior := fun (x : CompetingOutcome G U k) =>
      marginal (edgeConflict G) a₀
        (revealedSupport G S M.val (orderedRevealMask edge x.2) (M.val \ orderedRevealMask edge x.2)) e
    (∑ x : CompetingOutcome G U k,
      if e ∉ M.val ∧ x.2 i = false then realRoundMass G U a edge M.val x * test (posterior x) else 0) =
    ∑ x, if e ∉ M.val ∧ e ∉ H x then q x *
      productMean (fun j => uniformAssignmentMass (s x j))
        (fun t => test (assignedRoundMarginal G a₀ S (M.val ∪ H x)
          (M.val.filter fun f => ∃ j, edge j = f ∧ t j = some none) e)) else 0 := by
  intro e q H s posterior
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  let o := orderedCompeting (edgeConflict G) U edge x
  let coin := fun j => bernoulliMass (revealPayoff (decide (edge j ∈ M.val)) (o j))
  have hHit (j : Fin k) : o j = ∅ ↔ edge j ∉ H x := by
    simp only [o,orderedCompeting,H,mem_biUnion,mem_univ,true_and,not_exists,eq_empty_iff_forall_notMem,mem_filter]
  have hSum := split_posterior_mean_for_samples G a₀ S M.val (H x) (mem_matchings.mp M.prop).1
    edge hInject hCover o hHit i test
  change (∑ b : Fin k → Bool, if e ∉ M.val ∧ b i = false then
    (q x * (∏ j, coin j (b j))) * test (posterior (x,b)) else 0) = _
  have hFactor (b : Fin k → Bool) :
      (if e ∉ M.val ∧ b i = false then (q x * ∏ j, coin j (b j))*test (posterior (x,b)) else 0) =
      q x*((∏ j, coin j (b j))*(if e ∉ M.val ∧ b i = false then test (posterior (x,b)) else 0)) := by
    split <;> simp [mul_assoc]
  simp_rw [hFactor]
  rw [← mul_sum]
  change q x * productMean coin (fun b => if e ∉ M.val ∧ b i = false then test (posterior (x,b)) else 0) = _
  rw [hSum]
  simp only [mul_ite,mul_zero,e,s,o]

/-- The posterior mean in the split palette under uniform assignments,
conditioned on the query being absent from every sample. -/
noncomputable def uniformSplitConditionedMarginal (G : SimpleGraph V)
    (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ) (a₀ : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (edge : Fin k → G.edgeSet) (i : Fin k) : ℝ :=
    let e := edge i
    let q := fun (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) =>
      ∏ c, historyMatchingMass (edgeConflict G) (a c) (U c) (x c)
    let H := fun (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) => univ.biUnion (fun c => (x c).val)
    let w := historyMatchingMass (edgeConflict G) a₀ S
    let s := fun (M : ↥(matchings (edgeConflict G) S)) x j => splitSampledPalette (decide (edge j ∈ M.val))
      (orderedCompeting (edgeConflict G) U edge x j)
    (∑ M, w M * ∑ x, if e ∉ M.val ∧ e ∉ H x then q x *
        productMean (fun j => uniformAssignmentMass (s M x j))
          (fun t => assignedRoundMarginal G a₀ S (M.val ∪ H x)
            (M.val.filter fun f => ∃ j, edge j = f ∧ t j = some none) e) else 0) /
      (∑ M, w M * ∑ x, if e ∉ M.val ∧ e ∉ H x then q x else 0)

/-- The mean in Lemma 6.2, expressed using uniform assignments
and the condition that none of the samples contains the query. -/
theorem realConditionedMarginal_eq_uniformSplit (G : SimpleGraph V)
    (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ) (a₀ : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (edge : Fin k → G.edgeSet) (hInject : Function.Injective edge)
    (hCover : ∀ e ∈ S, ∃ j, edge j = e) (i : Fin k) :
    realConditionedMarginal G U a a₀ S edge i =
      uniformSplitConditionedMarginal G U a a₀ S edge i := by
  unfold uniformSplitConditionedMarginal
  let e := edge i
  let q := fun (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) =>
    ∏ c, historyMatchingMass (edgeConflict G) (a c) (U c) (x c)
  let H := fun (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) => univ.biUnion (fun c => (x c).val)
  let s := fun (M : ↥(matchings (edgeConflict G) S)) x j => splitSampledPalette (decide (edge j ∈ M.val))
    (orderedCompeting (edgeConflict G) U edge x j)
  have hNorm (M : ↥(matchings (edgeConflict G) S)) (x : ∀ c, ↥(matchings (edgeConflict G) (U c))) :
      productMean (fun j => uniformAssignmentMass (s M x j)) (fun _ => 1) = 1 := by
    unfold productMean
    simp only [mul_one]
    rw [← Fintype.prod_sum]
    simp only [uniformAssignmentMass_sum,prod_const_one]
  have hNum (M : ↥(matchings (edgeConflict G) S)) :
      (∑ x : CompetingOutcome G U k, if e ∉ M.val ∧ x.2 i = false then
        realRoundMass G U a edge M.val x *
          marginal (edgeConflict G) a₀
            (revealedSupport G S M.val (orderedRevealMask edge x.2)
              (M.val \ orderedRevealMask edge x.2)) e else 0) =
      ∑ x, if e ∉ M.val ∧ e ∉ H x then q x *
        productMean (fun j => uniformAssignmentMass (s M x j))
          (fun t => assignedRoundMarginal G a₀ S (M.val ∪ H x)
            (M.val.filter fun f => ∃ j, edge j = f ∧ t j = some none) e) else 0 :=
    split_realRound_surviving_mean_eq_uniform G U a a₀ S M edge hInject hCover i id
  have hDen (M : ↥(matchings (edgeConflict G) S)) :=
    split_realRound_surviving_mean_eq_uniform G U a a₀ S M edge hInject hCover i (fun _ => 1)
  have hDen' (M : ↥(matchings (edgeConflict G) S)) :
      (∑ x : CompetingOutcome G U k, if e ∉ M.val ∧ x.2 i = false then
        realRoundMass G U a edge M.val x else 0) =
        ∑ x, if e ∉ M.val ∧ e ∉ H x then q x else 0 := by
    simpa only [s,hNorm,mul_one] using hDen M
  unfold realConditionedMarginal
  dsimp only
  dsimp only [e] at hNum hDen'
  simp_rw [hNum,hDen']
  rfl

universe u v

/-- Lemma 6.2 for the split uniform-assignment round, with its
parameters uniform over the graph, palette and edge order. -/
theorem simple_uniformSplit_expected_marginal (K ζ : ℝ) (hK : 0 < K) (hζ : 0 < ζ) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r : ℕ,
    ∀ (V : Type u) (C : Type v) [DecidableEq V] [Fintype C] [DecidableEq C] (n : ℕ)
      (G : SimpleGraph V) (A S : Finset G.edgeSet) (U : C → Finset G.edgeSet)
      (a : C → G.edgeSet → ℝ) (a₀ : G.edgeSet → ℝ)
      (edge : Fin n → G.edgeSet), Function.Injective edge → ∀ (i : Fin n) (D : ℝ),
      D₀ < D → S ⊆ A → (∀ c, U c ⊆ A) →
      (∀ f ∈ S, 0 < a₀ f ∧ a₀ f ≤ K/D) →
      (∀ c f, f ∈ U c → 0 < a c f ∧ a c f ≤ K/D) →
      (∀ v, residualDegree G A v ≤ D) →
      edge i ∈ S → (∀ f ∈ S, ∃ j, edge j = f) →
      (∀ f ∈ S, (∃ v ∈ (edge i).val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) →
        let total := marginal (edgeConflict G) a₀ S f+∑ c, marginal (edgeConflict G) (a c) (U c) f
        Real.exp (-ξ) < total ∧ total < Real.exp ξ) →
      let p := marginal (edgeConflict G) a₀ S (edge i)
      let value := uniformSplitConditionedMarginal G U a a₀ S edge i
      Real.exp (-ζ)*p < value ∧ value < Real.exp ζ*p := by
  obtain ⟨ξ,hξ,D₀,hD₀,r,hRound⟩ := simple_round_expected_marginal.{u,v} K ζ hK hζ
  refine ⟨ξ,hξ,D₀,hD₀,r,?_⟩
  intro V C _ _ _ n G A S U a a₀ edge hInject i D hD hSA hUA hAct₀ hAct hDegree he hCover hLocal p value
  have h := hRound V C n G A S U a a₀ edge hInject i D hD hSA hUA hAct₀ hAct hDegree he hCover hLocal
  dsimp only at h
  rw [realConditionedMarginal_eq_uniformSplit G U a a₀ S edge hInject hCover i] at h
  exact h

end Graph

end OverfullWork.Kahn
