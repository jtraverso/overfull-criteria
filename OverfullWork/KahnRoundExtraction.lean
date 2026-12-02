module

public import OverfullWork.KahnJointRound

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- A positive-weight assignment uses precisely the sampled edges,
and chooses a sampling color for each of them. -/
theorem jointRound_retained_matchings (G : SimpleGraph V) (S : Finset G.edgeSet)
    (U : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (hU : ∀ j, U j ⊆ S) (x : JointRoundPoint G S U) (hx : 0 < jointRoundWeight G S U a x) :
    let M := fun j => (x.1 j).val
    let F := assignedEdges G S x.2
    (∀ j, F j ⊆ M j) ∧
      (∀ j, F j ∈ matchings (edgeConflict G) (U j)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ univ.biUnion F = univ.biUnion M := by
  intro M F
  let sample (d : ↥S) := univ.filter fun j => d.val ∈ M j
  have hTie (d : ↥S) : uniformAssignmentMass (sample d) (x.2 d) ≠ 0 := by
    intro h
    have hz : (∏ f, uniformAssignmentMass (sample f) (x.2 f)) = 0 :=
      prod_eq_zero (mem_univ d) h
    apply hx.ne'
    unfold jointRoundWeight
    change _ * (∏ f, uniformAssignmentMass (sample f) (x.2 f)) = 0
    rw [hz, mul_zero]
  have hAssigned (j : Fin n) : F j ⊆ M j := by
    intro f hf
    obtain ⟨hS,ht⟩ := (mem_assignedEdges G S x.2 j f).mp hf
    let d : ↥S := ⟨f,hS⟩
    have heq : x.2 d = some j := ht
    by_contra hn
    have hMiss : j ∉ sample d := by simpa [sample,d] using hn
    apply hTie d
    rw [heq,uniformAssignmentMass,ite_eq_right hMiss]
  refine ⟨hAssigned,?_,?_,?_⟩
  · intro j
    have h := mem_matchings.mp (x.1 j).property
    exact mem_matchings.mpr ⟨(hAssigned j).trans h.1,h.2.mono (hAssigned j)⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro f hi hj
    obtain ⟨hfi,hti⟩ := (mem_assignedEdges G S x.2 i f).mp hi
    obtain ⟨hfj,htj⟩ := (mem_assignedEdges G S x.2 j f).mp hj
    exact hij (Option.some.inj (hti.symm.trans htj))
  · ext f
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,hAssigned j hj⟩
    · rintro ⟨j,hj⟩
      have hS : f ∈ S := hU j ((mem_matchings.mp (x.1 j).property).1 hj)
      let d : ↥S := ⟨f,hS⟩
      have hNonempty : sample d ≠ ∅ := ne_empty_of_mem (mem_filter.mpr ⟨mem_univ j,hj⟩)
      cases h : x.2 d with
      | none => exact False.elim (hTie d (by rw [h,uniformAssignmentMass,ite_eq_right hNonempty]))
      | some k => exact ⟨k,(mem_assignedEdges G S x.2 k f).mpr ⟨hS,h⟩⟩

/-- The support used in the marginal statistic is exactly the support
specified by the residual host and the residual lists. -/
theorem assigned_support_eq_residual_lists (G : SimpleGraph V) (S : Finset G.edgeSet)
    (list : G.edgeSet → Finset (Fin n)) (F : Fin n → Finset G.edgeSet) (j : Fin n) :
    filteredRoundSupport G (S.filter fun f => j ∈ list f) (univ.biUnion F) (blockedBy G (F j)) =
    (edgesAfterRound S F).filter (fun f => j ∈ listsAfterRound (edgeConflict G) list F f) := by
  ext f
  simp only [filteredRoundSupport,edgesAfterRound,listsAfterRound,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨⟨hS,hL⟩,hOcc,hBlock⟩
    exact ⟨⟨hS,hOcc⟩,hL,fun d hd ⟨v,hv,hvf⟩ => hBlock v hvf ⟨d,hd,hv⟩⟩
  · rintro ⟨⟨hS,hOcc⟩,hL,hConflict⟩
    exact ⟨⟨hS,hL⟩,hOcc,fun v hv ⟨d,hd,hvd⟩ => hConflict d hd ⟨v,hvd,hv⟩⟩

/-- Avoiding the mixed bad events gives compatible retained matchings
with the degree and exact residual-list marginal bounds. -/
theorem jointRound_extract_good_matchings [Fintype V]
    (G : SimpleGraph V) (S : Finset G.edgeSet) (list : G.edgeSet → Finset (Fin n))
    (a : Fin n → G.edgeSet → ℝ) (K β : ℝ) (hK : 0 ≤ K) (hβ : 0 < β) (hβ₂ : β ≤ 1/2)
    (ha : ∀ j f, 0 ≤ a j f) (r : ℕ) (b : V → ℝ)
    (hFactor : (1+K*(K/(1+K))^r)^2 ≤ 1+β)
    (hCap : ∀ j, IncidentActivityBound G (a j) (S.filter fun f => j ∈ list f) K)
    (x : JointRoundPoint G S (fun j => S.filter fun f => j ∈ list f))
    (hx : 0 < jointRoundWeight G S _ a x)
    (hGood : ∀ i, ¬mixedRoundBad G S (fun j => S.filter fun f => j ∈ list f)
      (fun j => (x.1 j).val) a r x.2 b (2*β) i) :
    ∃ F : Fin n → Finset G.edgeSet,
      (∀ j, F j ∈ matchings (edgeConflict G) (S.filter fun f => j ∈ list f)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      let S' := edgesAfterRound S F
      let L' := listsAfterRound (edgeConflict G) list F
      (∀ v, residualDegree G S' v < b v) ∧
      ∀ f ∈ S', |marginalMass G S' L' a f-1| < 4*β := by
  let U := fun j => S.filter fun f => j ∈ list f
  let M := fun j => (x.1 j).val
  let F := assignedEdges G S x.2
  obtain ⟨hFM,hF,hDisj,hUnion⟩ :=
    jointRound_retained_matchings G S U a (fun j => filter_subset _ _) x hx
  have hAfter : edgesAfterRound S F = edgesAfterRound S M := by
    unfold edgesAfterRound
    rw [hUnion]
  refine ⟨F,hF,hDisj,?_⟩
  intro S' L'
  constructor
  · intro v
    rw [show S' = edgesAfterRound S M from hAfter]
    exact lt_of_not_ge (hGood (.inl v))
  · intro e he
    have heS : e ∈ S := (mem_sdiff.mp he).1
    let d : ↥S := ⟨e,heS⟩
    let Q := univ.filter fun j => e ∈ U j
    have hQ : Q = list e := by ext j; simp [Q,U,heS]
    let v := d.val.val.out.1
    have hv : v ∈ e.val := Sym2.out_fst_mem _
    have hSurv : e ∈ edgesAfterRound S M := hAfter ▸ he
    have hSmall : ¬ 2*β ≤ |uniformTruncatedMarginalMass G S Q U M a r e v x.2 - 1| :=
      fun h => hGood (.inr d) ⟨hSurv,h⟩
    have hExact :
        (∑ j ∈ Q, fullAssignedRoundMarginal G S U M a j e x.2) = marginalMass G S' L' a e := by
      have hColor (j : Fin n) : fullAssignedRoundMarginal G S U M a j e x.2 =
          marginal (edgeConflict G) (a j) (S'.filter fun f => j ∈ L' f) e := by
        unfold fullAssignedRoundMarginal assignedRoundMarginal
        rw [show assignedEdges G S x.2 j = F j from rfl,inter_eq_right.mpr (hFM j),← hUnion]
        exact congrArg (fun H => marginal (edgeConflict G) (a j) H e)
          (assigned_support_eq_residual_lists G S list F j)
      simp_rw [hColor]
      rw [hQ]
      symm
      have hSub : L' e ⊆ list e := by
        intro j hj
        unfold L' listsAfterRound at hj
        simp only [mem_filter] at hj
        exact hj.1
      apply sum_subset hSub
      intro j _ hj
      exact marginal_zero_absent _ _ _ (fun h => hj (mem_filter.mp h).2)
    obtain ⟨h₁,h₂⟩ := uniformTruncatedMarginalMass_comparison G S Q U M a ha K hK
      (fun j _ => hCap j) r e v hv x.2 hFM
    rw [hExact] at h₁ h₂
    exact lt_of_not_ge fun h => hSmall
      (exact_edge_deviation_imp_truncated hβ hβ₂ (by positivity) hFactor h₁ h₂ h)

universe u

/-- One legal round with the exact marginal estimate, under the linear
ambient-degree and list-size bounds used by the concentration argument. -/
theorem legal_matching_round (K L A η β ℓ : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (hA : 0 ≤ A) (hη : 0 < η)
    (hβ : 0 < β) (hβ₂ : β ≤ 1/2) (hℓ : 0 < ℓ) (hℓ₂ : ℓ ≤ 4*Real.exp (2*η)) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ),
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
      ∃ F : Fin n → Finset G.edgeSet,
        (∀ j, F j ∈ matchings (edgeConflict G) (S.filter fun f => j ∈ list f)) ∧
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
        let S' := edgesAfterRound S F
        let L' := listsAfterRound (edgeConflict G) list F
        (∀ v, residualDegree G S' v < Real.exp (-Real.exp (-2*η))*residualDegree G S v + ℓ*D) ∧
        ∀ f ∈ S', |marginalMass G S' L' a f - 1| < 4*β := by
  obtain ⟨ξ,hξ,D₀,hD₀,r,hFactor,hRound⟩ :=
    jointRound_exists_good_outcome.{u} K L A η β ℓ hK hL hA hη hβ (by linarith) hℓ hℓ₂
  refine ⟨ξ,hξ,D₀,hD₀,?_⟩
  intro V _ _ n G S list a D B hD hB hG hDeg hList ha haPos hMass
  obtain ⟨x,hx,hGood⟩ := hRound V n G S list a D B hD hB hG hDeg hList ha haPos hMass
  have hCap (j : Fin n) : IncidentActivityBound G (a j) (S.filter fun f => j ∈ list f) K := by
    apply incidentActivityBound_of_round_caps G (a j) _ K D hK.le (hD₀.trans hD)
      (fun f _ => (ha j f).2)
    exact fun v => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans
      (hDeg v)
  exact jointRound_extract_good_matchings G S list a K β hK.le hβ hβ₂ (fun j f => (ha j f).1) r _
    hFactor hCap x hx hGood

end OverfullWork.Kahn
