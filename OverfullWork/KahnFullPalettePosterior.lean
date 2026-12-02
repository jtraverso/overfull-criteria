module

public import OverfullWork.KahnUniformPosterior

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] {k : ℕ}

private theorem splitSampledPalette_eq_full (γ : C) (T : Finset C) :
    (splitSampledPalette (decide (γ ∈ T)) (univ.filter fun c : {c : C // c ≠ γ} => c.val ∈ T)).map
      (Equiv.optionSubtypeNe γ).toEmbedding = T := by
  ext c
  obtain ⟨d,rfl⟩ := (Equiv.optionSubtypeNe γ).surjective c
  change (Equiv.optionSubtypeNe γ).toEmbedding d ∈ _ ↔ _
  rw [mem_map']
  cases d with
  | none => simp [none_mem_splitSampledPalette]
  | some d => simp [some_mem_splitSampledPalette]

/-- The full posterior uses both the occupied edges and the portion
of the distinguished sample that won its ties. -/
noncomputable def fullAssignedRoundMarginal (G : SimpleGraph V)
    (S : Finset G.edgeSet) (U M : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ)
    (γ : C) (e : G.edgeSet) (y : ↥S → Option C) : ℝ :=
  assignedRoundMarginal G (a γ) (U γ) (univ.biUnion M)
    (M γ ∩ assignedEdges G S y γ) e

/-- After splitting out one color's sample, the assignment vector in
the full palette has exactly the law of the relabeled split palette. -/
theorem split_assignment_posterior_mean_eq_full (G : SimpleGraph V)
    (S : Finset G.edgeSet) (U M : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ)
    (γ : C) (e : G.edgeSet) (edge : Fin k ≃ ↥S) :
    let H := univ.biUnion (fun c : {c : C // c ≠ γ} => M c.val)
    let s := fun i : Fin k =>
      splitSampledPalette (decide ((edge i).val ∈ M γ))
        (univ.filter fun c : {c : C // c ≠ γ} => (edge i).val ∈ M c.val)
    let t := fun d : ↥S => univ.filter fun c => d.val ∈ M c
    productMean (fun i => uniformAssignmentMass (s i))
      (fun y => assignedRoundMarginal G (a γ) (U γ) (M γ ∪ H)
        ((M γ).filter fun f => ∃ i, (edge i).val = f ∧ y i = some none) e) =
    productMean (fun d => uniformAssignmentMass (t d))
      (fullAssignedRoundMarginal G S U M a γ e) := by
  intro H s t
  let E := Equiv.optionSubtypeNe γ
  let φ := Equiv.arrowCongr edge (Equiv.optionCongr E)
  have hφ (y : Fin k → Option (Option {c : C // c ≠ γ})) (i : Fin k) :
      φ y (edge i) = (y i).map E := by simp [φ]
  have hPalette (i : Fin k) : (s i).map E.toEmbedding = t (edge i) := by
    let T := univ.filter fun c => (edge i).val ∈ M c
    have h := splitSampledPalette_eq_full γ T
    simpa only [s,t,E,T,mem_filter,mem_univ,true_and] using h
  have hOccupied : M γ ∪ H = univ.biUnion M := by
    ext d
    simp only [H,mem_union,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro (h | ⟨⟨j,_⟩,h⟩)
      · exact ⟨γ,h⟩
      · exact ⟨j,h⟩
    · rintro ⟨j,h⟩
      by_cases hj : j = γ
      · exact Or.inl (hj ▸ h)
      · exact Or.inr ⟨⟨j,hj⟩,h⟩
  have hAssigned (y : Fin k → Option (Option {c : C // c ≠ γ})) :
      ((M γ).filter fun f => ∃ i, (edge i).val = f ∧ y i = some none) =
        M γ ∩ assignedEdges G S (φ y) γ := by
    ext f
    simp only [mem_filter,mem_inter,mem_assignedEdges]
    apply and_congr_right'
    constructor
    · rintro ⟨i,hi,hy⟩
      refine ⟨hi ▸ (edge i).prop,?_⟩
      have hf : (⟨f,hi ▸ (edge i).prop⟩ : ↥S) = edge i := Subtype.ext hi.symm
      rw [hf,hφ,hy]
      rfl
    · rintro ⟨hf,hy⟩
      obtain ⟨i,hi⟩ := edge.surjective ⟨f,hf⟩
      refine ⟨i,congrArg Subtype.val hi,?_⟩
      rw [← hi,hφ] at hy
      exact (Equiv.optionCongr E).injective hy
  unfold productMean
  apply Fintype.sum_equiv φ
  intro y
  dsimp only [fullAssignedRoundMarginal]
  rw [hAssigned y,hOccupied]
  congr 1
  apply Fintype.prod_equiv edge
  intro i
  rw [← hPalette i,hφ]
  exact (uniformAssignmentMass_map_equiv E (s i) (y i)).symm

/-- The split conditional expectation of Lemma 6.2, expressed in the
original palette and on the original finite host. -/
noncomputable def fullUniformConditionedMarginal (G : SimpleGraph V)
    (S : Finset G.edgeSet) (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ)
    (γ : C) (e : G.edgeSet) : ℝ :=
  let A := fun c => ↥(matchings (edgeConflict G) (U c))
  let q := fun c (x : A c) => historyMatchingMass (edgeConflict G) (a c) (U c) x
  let s := fun (x : ∀ c, A c) (f : ↥S) => univ.filter fun c => f.val ∈ (x c).val
  productMean q (fun x => if ∀ c, e ∉ (x c).val then
    productMean (fun d => uniformAssignmentMass (s x d))
      (fullAssignedRoundMarginal G S U (fun c => (x c).val) a γ e) else 0) /
    productMean q (fun x => if ∀ c, e ∉ (x c).val then 1 else 0)

/-- The full-palette mean is exactly the split-palette conditional
mean, with the same surviving event in numerator and denominator. -/
theorem fullUniformConditionedMarginal_eq_split (G : SimpleGraph V)
    (S : Finset G.edgeSet) (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ)
    (γ : C) (edge : Fin k ≃ ↥S) (i : Fin k) :
    fullUniformConditionedMarginal G S U a γ (edge i).val =
      uniformSplitConditionedMarginal G (fun c : {c : C // c ≠ γ} => U c.val)
        (fun c => a c.val) (a γ) (U γ) (fun j => (edge j).val) i := by
  let e := (edge i).val
  let A := fun c => ↥(matchings (edgeConflict G) (U c))
  let q := fun c (x : A c) => historyMatchingMass (edgeConflict G) (a c) (U c) x
  dsimp only [fullUniformConditionedMarginal,uniformSplitConditionedMarginal]
  rw [productMean_split_at _ _ γ,productMean_split_at _ _ γ]
  congr 1
  · apply sum_congr rfl
    intro m _
    unfold productMean
    congr 1
    apply sum_congr rfl
    intro y _
    let x := insertDistinguished A γ m y
    let M := fun c => (x c).val
    have hSelf : M γ = m.val := congrArg Subtype.val (insertDistinguished_self A γ m y)
    have hOther (c : {c : C // c ≠ γ}) : M c.val = (y c).val :=
      congrArg Subtype.val (insertDistinguished_other A γ m y c)
    have hEvent : (∀ c, e ∉ M c) ↔
        e ∉ m.val ∧ e ∉ univ.biUnion (fun c : {c : C // c ≠ γ} => (y c).val) := by
      simp only [mem_biUnion,mem_univ,true_and,not_exists]
      constructor
      · intro h
        exact ⟨hSelf ▸ h γ,fun c => (hOther c) ▸ h c.val⟩
      · rintro ⟨hm,ho⟩ c
        by_cases h : c = γ
        · simpa only [h,hSelf] using hm
        · exact (hOther ⟨c,h⟩).symm ▸ ho ⟨c,h⟩
    have hPost := split_assignment_posterior_mean_eq_full G S U M a γ e edge
    have hPost' : _ = productMean (fun d : ↥S => uniformAssignmentMass (univ.filter fun c => d.val ∈ M c))
      (fullAssignedRoundMarginal G S U M a γ e) := hPost
    change (∏ c : {c : C // c ≠ γ}, q c.val (y c)) *
      (if ∀ c, e ∉ M c then
        productMean (fun d : ↥S => uniformAssignmentMass (univ.filter fun c => d.val ∈ M c))
          (fullAssignedRoundMarginal G S U M a γ e) else 0) = _
    by_cases hE : e ∉ m.val ∧ e ∉ univ.biUnion (fun c : {c : C // c ≠ γ} => (y c).val)
    · rw [ite_eq_left (hEvent.mpr hE),ite_eq_left hE,← hPost']
      simp only [hSelf,hOther,orderedCompeting,productMean,q,e]
    · rw [ite_eq_right (fun h => hE (hEvent.mp h)),ite_eq_right hE,mul_zero]
  · apply sum_congr rfl
    intro m _
    unfold productMean
    congr 1
    apply sum_congr rfl
    intro y _
    let x := insertDistinguished A γ m y
    have hEvent : (∀ c, e ∉ (x c).val) ↔
      e ∉ m.val ∧ e ∉ univ.biUnion (fun c : {c : C // c ≠ γ} => (y c).val) := by
      simp only [mem_biUnion,mem_univ,true_and,not_exists]
      constructor
      · intro h
        exact ⟨by simpa only [x,insertDistinguished_self] using h γ,
          fun c => by simpa only [x,insertDistinguished_other] using h c.val⟩
      · rintro ⟨hm,ho⟩ c
        by_cases h : c = γ
        · subst c
          change e ∉ (insertDistinguished A γ m y γ).val
          rw [insertDistinguished_self]
          exact hm
        · have hEq : x c = y ⟨c,h⟩ := insertDistinguished_other A γ m y ⟨c,h⟩
          rw [hEq]
          exact ho ⟨c,h⟩
    change (∏ c : {c : C // c ≠ γ}, q c.val (y c)) * (if ∀ c, e ∉ (x c).val then (1:ℝ) else 0) = _
    by_cases hE : e ∉ m.val ∧ e ∉ univ.biUnion (fun c : {c : C // c ≠ γ} => (y c).val)
    · rw [ite_eq_left (hEvent.mpr hE),ite_eq_left hE,mul_one]
    · rw [ite_eq_right (fun h => hE (hEvent.mp h)),ite_eq_right hE,mul_zero]

/-- The full conditional mean can be calculated directly in the
independent hard-core product with the queried edge removed from
each sampling support. -/
theorem fullUniformConditionedMarginal_eq_surviving (G : SimpleGraph V)
    (S : Finset G.edgeSet) (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ)
    (ha : ∀ c f, 0 ≤ a c f) (γ : C) (e : G.edgeSet) :
    let W := fun c => U c \ {e}
    let A := fun c => ↥(matchings (edgeConflict G) (W c))
    let w := fun (x : ∀ c, A c) =>
      ∏ c, historyMatchingMass (edgeConflict G) (a c) (W c) (x c)
    let s := fun (x : ∀ c, A c) (f : ↥S) => univ.filter fun c => f.val ∈ (x c).val
    fullUniformConditionedMarginal G S U a γ e =
      uniformRoundMean w s (fun x => fullAssignedRoundMarginal G S U (fun c => (x c).val) a γ e) := by
  intro W A w s
  let A₀ := fun c => ↥(matchings (edgeConflict G) (U c))
  let ψ (M : C → Finset G.edgeSet) :=
    productMean (fun f : ↥S => uniformAssignmentMass (univ.filter fun c => f.val ∈ M c))
      (fullAssignedRoundMarginal G S U M a γ e)
  let Z := ∏ c, partition (edgeConflict G) (a c) (U c)
  have hZ : 0 < Z := prod_pos fun c _ => partition_pos _ _ _ (ha c)
  have hWeight (x : ∀ c, A₀ c) :
      (∏ c, historyMatchingMass (edgeConflict G) (a c) (U c) (x c)) =
      (∏ c, weight (a c) (x c).val)/Z :=
    prod_div_distrib (fun c => weight (a c) (x c).val) (fun c => partition (edgeConflict G) (a c) (U c))
  have hFactor (Y : (∀ c, A₀ c) → ℝ) :
      productMean (fun c => historyMatchingMass (edgeConflict G) (a c) (U c)) Y =
        (∑ x : ∀ c, A₀ c, (∏ c, weight (a c) (x c).val)*Y x)/Z := by
    unfold productMean
    rw [div_eq_mul_inv,sum_mul]
    simp_rw [hWeight,div_eq_mul_inv]
    exact sum_congr rfl (fun _ _ => by ring)
  dsimp only [fullUniformConditionedMarginal]
  rw [hFactor,hFactor,div_div_div_cancel_right₀ hZ.ne']
  have hTerm (Y : (∀ c, A₀ c) → ℝ) :
      (∑ x : ∀ c, A₀ c, (∏ c, weight (a c) (x c).val)*(if ∀ c, e ∉ (x c).val then Y x else 0)) =
      ∑ x : ∀ c, A₀ c, if ∀ c, e ∉ (x c).val then (∏ c, weight (a c) (x c).val)*Y x else 0 := by
    apply sum_congr rfl
    intro x _
    split <;> simp_all
  rw [hTerm,hTerm]
  simp only [mul_one]
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have h := conditioned_matching_product_after_survival hSymm U (fun _ => ∅) (fun _ => ∅)
    a ha e (fun _ => by simp [matchings]) (fun _ => notMem_empty _) (fun _ => by simp [weight]) ψ
  let W₀ (c : C) := residual (edgeConflict G) (U c \ ∅) ∅ \ {e}
  have hW : W₀ = W := by
    funext c
    simp [W₀,W,residual]
  change _ = productMean (fun c (x : ↥(matchings (edgeConflict G) (W₀ c))) =>
    historyMatchingMass (edgeConflict G) (a c) (W₀ c) x) (fun x => ψ (fun c => (x c).val)) at h
  rw [hW] at h
  simpa only [empty_subset,disjoint_empty_left,true_and,sdiff_empty,uniformRoundMean,productMean,w,s,ψ] using h

universe u v

/-- Lemma 6.2 on the full palette. The enumeration is inferred from
the finite host and the comparison uses the total marginal mass
over all colors. -/
theorem simple_fullUniform_expected_marginal (K ζ : ℝ) (hK : 0 < K) (hζ : 0 < ζ) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r : ℕ,
    ∀ (V : Type u) (C : Type v) [DecidableEq V] [Fintype C] [DecidableEq C]
      (G : SimpleGraph V) (S : Finset G.edgeSet) (U : C → Finset G.edgeSet)
      (a : C → G.edgeSet → ℝ) (γ : C) (e : G.edgeSet) (D : ℝ),
      D₀ < D → (∀ c, U c ⊆ S) → (∀ c f, f ∈ U c → 0 < a c f ∧ a c f ≤ K/D) →
      (∀ v, residualDegree G S v ≤ D) → e ∈ U γ →
      (∀ f ∈ U γ, (∃ v ∈ e.val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) →
        let total := ∑ c, marginal (edgeConflict G) (a c) (U c) f
        Real.exp (-ξ) < total ∧ total < Real.exp ξ) →
      let p := marginal (edgeConflict G) (a γ) (U γ) e
      let value := fullUniformConditionedMarginal G S U a γ e
      Real.exp (-ζ)*p < value ∧ value < Real.exp ζ*p := by
  obtain ⟨ξ,hξ,D₀,hD₀,r,hRound⟩ := simple_uniformSplit_expected_marginal.{u,v} K ζ hK hζ
  refine ⟨ξ,hξ,D₀,hD₀,r,?_⟩
  intro V C _ _ _ G S U a γ e D hD hU ha hDegree he hLocal p value
  let σ := (Fintype.equivFin ↥S).symm
  let edge := fun i => (σ i).val
  let i := σ.symm ⟨e,hU γ he⟩
  have hi : edge i = e := by simp [edge,i]
  have hInject : Function.Injective edge := fun _ _ h => σ.injective (Subtype.ext h)
  have hCover (f : G.edgeSet) (hf : f ∈ U γ) : ∃ j, edge j = f :=
    ⟨σ.symm ⟨f,hU γ hf⟩, by simp [edge]⟩
  have hBudget (f : G.edgeSet) (hf : f ∈ U γ)
      (hNear : ∃ v ∈ (edge i).val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) :
      let total := marginal (edgeConflict G) (a γ) (U γ) f +
        ∑ c : {c : C // c ≠ γ}, marginal (edgeConflict G) (a c.val) (U c.val) f
      Real.exp (-ξ) < total ∧ total < Real.exp ξ := by
    have h := hLocal f hf (by simpa only [hi] using hNear)
    dsimp only at h
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => marginal (edgeConflict G) (a c) (U c) f) γ] at h
    exact h
  have h := hRound V {c : C // c ≠ γ} _ G S (U γ) (fun c => U c.val)
    (fun c => a c.val) (a γ) edge hInject i D hD (hU γ) (fun c => hU c.val) (ha γ)
    (fun c => ha c.val) hDegree (hi.symm ▸ he) hCover hBudget
  have hEq := fullUniformConditionedMarginal_eq_split G S U a γ σ i
  change fullUniformConditionedMarginal G S U a γ (edge i) = _ at hEq
  dsimp only at h
  rw [← hEq,hi] at h
  exact h

/-- For a feasible assignment, the truncated and exact sums differ
by at most the common spatial mixing factor in either direction. -/
theorem uniformTruncatedMarginalMass_comparison (G : SimpleGraph V)
    (S : Finset G.edgeSet) (Q : Finset (Fin k)) (U M : Fin k → Finset G.edgeSet)
    (a : Fin k → G.edgeSet → ℝ) (ha : ∀ c d, 0 ≤ a c d) (K : ℝ) (hK : 0 ≤ K)
    (hCap : ∀ c ∈ Q, IncidentActivityBound G (a c) (U c) K)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (t : ↥S → Option (Fin k))
    (hAssigned : ∀ c, assignedEdges G S t c ⊆ M c) :
    let x := uniformTruncatedMarginalMass G S Q U M a r e v t
    let y := ∑ c ∈ Q, fullAssignedRoundMarginal G S U M a c e t
    let factor := (1+K*(K/(1+K))^r)^2
    x ≤ factor*y ∧ y ≤ factor*x := by
  have hRel (c : Fin k) (hc : c ∈ Q) :=
    truncatedMarginal_relative G (a c) (ha c) K hK r
      (filteredRoundSupport G (U c) (univ.biUnion M) (blockedBy G (assignedEdges G S t c)))
      (incidentActivityBound_mono G (a c) (ha c) _ _ K (hCap c hc) (filter_subset _ _)) e v hv
  dsimp only
  unfold uniformTruncatedMarginalMass fullAssignedRoundMarginal assignedRoundMarginal
  simp_rw [inter_eq_right.mpr (hAssigned _),mul_sum]
  exact ⟨sum_le_sum fun c hc => (hRel c hc).1,
    sum_le_sum fun c hc => (hRel c hc).2⟩

/-- Relative comparison of the sum of truncated marginals with the
sum of exact conditional marginals under the surviving sample law. -/
theorem uniformTruncatedMean_comparison (G : SimpleGraph V)
    (S : Finset G.edgeSet) (Q : Finset (Fin k)) (U : Fin k → Finset G.edgeSet)
    (a : Fin k → G.edgeSet → ℝ) (ha : ∀ c d, 0 ≤ a c d) (K : ℝ) (hK : 0 ≤ K)
    (hCap : ∀ c ∈ Q, IncidentActivityBound G (a c) (U c) K)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
    let W := fun c => U c \ {e}
    let A := fun c => ↥(matchings (edgeConflict G) (W c))
    let w := fun (x : ∀ c, A c) => ∏ c, historyMatchingMass (edgeConflict G) (a c) (W c) (x c)
    let s := fun (x : ∀ c, A c) (f : ↥S) => univ.filter fun c => f.val ∈ (x c).val
    let μ := uniformRoundMean w s
      (fun x => uniformTruncatedMarginalMass G S Q U (fun c => (x c).val) a r e v)
    let p := ∑ c ∈ Q, fullUniformConditionedMarginal G S U a c e
    let factor := (1+K*(K/(1+K))^r)^2
    μ ≤ factor*p ∧ p ≤ factor*μ := by
  intro W A w s μ p factor
  let M (x : ∀ c, A c) (c : Fin k) := (x c).val
  let x₀ (x : ∀ c, A c) := uniformTruncatedMarginalMass G S Q U (M x) a r e v
  let y₀ (x : ∀ c, A c) (t : ↥S → Option (Fin k)) :=
    ∑ c ∈ Q, fullAssignedRoundMarginal G S U (M x) a c e t
  have hp : p = uniformRoundMean w s y₀ := by
    dsimp only [p]
    simp_rw [fullUniformConditionedMarginal_eq_surviving G S U a ha]
    unfold uniformRoundMean productMean
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [y₀,mul_sum,M,w,s,W]
  let ρ (x : ∀ c, A c) (t : ↥S → Option (Fin k)) :=
    w x * ∏ f, uniformAssignmentMass (s x f) (t f)
  have hρ (x : ∀ c, A c) (t : ↥S → Option (Fin k)) : 0 ≤ ρ x t := by
    apply mul_nonneg (prod_nonneg fun c _ => historyMatchingMass_nonnegative _ _ (ha c) _ (x c))
    apply prod_nonneg
    intro f _
    cases t f <;> simp only [uniformAssignmentMass] <;> split <;> positivity
  have hPoint (x : ∀ c, A c) (t : ↥S → Option (Fin k)) :
      ρ x t*x₀ x t ≤ ρ x t*(factor*y₀ x t) ∧ ρ x t*y₀ x t ≤ ρ x t*(factor*x₀ x t) := by
    by_cases hZero : ρ x t = 0
    · simp [hZero]
    have hAssigned (c : Fin k) : assignedEdges G S t c ⊆ M x c := by
      intro d hd
      obtain ⟨hS,ht⟩ := (mem_assignedEdges G S t c d).mp hd
      by_contra h
      have hNo : c ∉ s x ⟨d,hS⟩ := by simpa only [s,M,mem_filter,mem_univ,true_and] using h
      have hMass : uniformAssignmentMass (s x ⟨d,hS⟩) (t ⟨d,hS⟩) = 0 := by
        rw [ht,uniformAssignmentMass,ite_eq_right hNo]
      exact hZero (by unfold ρ; rw [prod_eq_zero (mem_univ ⟨d,hS⟩) hMass,mul_zero])
    obtain ⟨h₁,h₂⟩ := uniformTruncatedMarginalMass_comparison G S Q U (M x) a ha K hK
      hCap r e v hv t hAssigned
    exact ⟨mul_le_mul_of_nonneg_left h₁ (hρ x t),mul_le_mul_of_nonneg_left h₂ (hρ x t)⟩
  have hSum (X : (∀ c, A c) → (↥S → Option (Fin k)) → ℝ) :
      uniformRoundMean w s X = ∑ x, ∑ t, ρ x t*X x t := by
    unfold uniformRoundMean productMean
    simp_rw [mul_sum,ρ,mul_assoc]
  rw [hp]
  change uniformRoundMean w s x₀ ≤ factor*uniformRoundMean w s y₀ ∧
    uniformRoundMean w s y₀ ≤ factor*uniformRoundMean w s x₀
  simp_rw [hSum,mul_sum]
  constructor <;> apply sum_le_sum <;> intro x _ <;> apply sum_le_sum <;> intro t _
  · simpa only [mul_left_comm (ρ x t) factor] using (hPoint x t).1
  · simpa only [mul_left_comm (ρ x t) factor] using (hPoint x t).2

/-- The full expected truncated sum stays within the product of the
per-color mean factor and the truncation factor. All colors that
can carry the query are included in the statistic. -/
theorem uniformTruncatedMean_from_full_means (G : SimpleGraph V)
    (S : Finset G.edgeSet) (U : Fin k → Finset G.edgeSet) (a : Fin k → G.edgeSet → ℝ)
    (Q : Finset (Fin k)) (K ζ δ : ℝ) (hK : 0 ≤ K) (ha : ∀ c f, 0 ≤ a c f)
    (hCap : ∀ c ∈ Q, IncidentActivityBound G (a c) (U c) K)
    (r : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (hQ : ∀ c, c ∈ Q ↔ e ∈ U c)
    (hTrunc : (1+K*(K/(1+K))^r)^2 ≤ Real.exp δ)
    (hMean : ∀ c ∈ Q,
      Real.exp (-ζ)*marginal (edgeConflict G) (a c) (U c) e ≤
        fullUniformConditionedMarginal G S U a c e ∧
      fullUniformConditionedMarginal G S U a c e ≤
        Real.exp ζ*marginal (edgeConflict G) (a c) (U c) e) :
    let W := fun c => U c \ {e}
    let A := fun c => ↥(matchings (edgeConflict G) (W c))
    let w := fun (x : ∀ c, A c) => ∏ c, historyMatchingMass (edgeConflict G) (a c) (W c) (x c)
    let s := fun (x : ∀ c, A c) (f : ↥S) => univ.filter fun c => f.val ∈ (x c).val
    let μ := uniformRoundMean w s
      (fun x => uniformTruncatedMarginalMass G S Q U (fun c => (x c).val) a r e v)
    let p := ∑ c, marginal (edgeConflict G) (a c) (U c) e
    Real.exp (-(ζ+δ))*p ≤ μ ∧ μ ≤ Real.exp (ζ+δ)*p := by
  intro W A w s μ p
  let v₀ := ∑ c ∈ Q, fullUniformConditionedMarginal G S U a c e
  let factor := (1+K*(K/(1+K))^r)^2
  have hSum : (∑ c ∈ Q, marginal (edgeConflict G) (a c) (U c) e) = p := by
    apply sum_subset (subset_univ Q)
    intro c _ hc
    exact marginal_zero_absent _ _ _ (fun h => hc ((hQ c).mpr h))
  have hLower : Real.exp (-ζ)*p ≤ v₀ := by
    rw [← hSum,mul_sum]
    exact sum_le_sum fun c hc => (hMean c hc).1
  have hUpper : v₀ ≤ Real.exp ζ*p := by
    rw [← hSum,mul_sum]
    exact sum_le_sum fun c hc => (hMean c hc).2
  have hPos : 0 ≤ p := sum_nonneg fun c _ =>
    div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => ha c f) (partition_pos _ _ _ (ha c)).le
  have hv₀ : 0 ≤ v₀ := (mul_nonneg (Real.exp_pos _).le hPos).trans hLower
  obtain ⟨hT₁,hT₂⟩ : μ ≤ factor*v₀ ∧ v₀ ≤ factor*μ :=
    uniformTruncatedMean_comparison G S Q U a ha K hK hCap r e v hv
  have hFactor : 0 < factor := by dsimp [factor]; positivity
  have hμ : 0 ≤ μ := by
    by_contra! h
    exact (not_lt_of_ge hv₀) (hT₂.trans_lt (mul_neg_of_pos_of_neg hFactor h))
  constructor
  · have h := hLower.trans (hT₂.trans (mul_le_mul_of_nonneg_right hTrunc hμ))
    have h' : (Real.exp (-ζ)/Real.exp δ)*p ≤ μ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (Real.exp_pos δ)).mpr (by simpa only [mul_comm (Real.exp (-ζ)) p,mul_comm (Real.exp δ) μ] using h)
    rwa [← Real.exp_sub,show -ζ-δ = -(ζ+δ) by ring] at h'
  · calc
      _ ≤ Real.exp δ * v₀ := hT₁.trans (mul_le_mul_of_nonneg_right hTrunc hv₀)
      _ ≤ Real.exp δ * (Real.exp ζ * p) := mul_le_mul_of_nonneg_left hUpper (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add,add_comm δ ζ]

end OverfullWork.Kahn
