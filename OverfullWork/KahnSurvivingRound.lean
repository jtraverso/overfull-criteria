module

public import OverfullWork.KahnUniformConcentration
public import OverfullWork.KahnRoundParameters
public import OverfullWork.KahnRemoteDegree

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

section HardCore

variable {E : Type*} [DecidableEq E]

/-- Adding the survival requirement just removes the queried edge
from the residual support. The static palette remains available
for computing the posterior statistic. -/
theorem residual_after_survival (conflict : E → E → Prop)
    (U F B : Finset E) (e : E) :
    residual conflict (U \ (B ∪ {e})) F = residual conflict (U \ B) F \ {e} := by
  ext f
  simp only [residual,mem_filter,mem_union,mem_sdiff]
  tauto

private theorem matching_avoids_added_ban {conflict : E → E → Prop}
    (U F B : Finset E) (e : E) (hF : F ∈ matchings conflict (U \ B)) (he : e ∉ F) :
    F ∈ matchings conflict (U \ (B ∪ {e})) := by
  obtain ⟨hSub,hMatch⟩ := mem_matchings.mp hF
  refine mem_matchings.mpr ⟨?_,hMatch⟩
  intro f hf
  have h := mem_sdiff.mp (hSub hf)
  refine mem_sdiff.mpr ⟨h.1,?_⟩
  simp only [mem_union,mem_singleton,not_or]
  exact ⟨h.2,fun h' => he (h' ▸ hf)⟩

/-- The one-color law after fixing remote present and absent edges
and requiring the query to survive. -/
theorem conditional_matching_observable_after_survival {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) (a : E → ℝ)
    (U F B : Finset E) (e : E)
    (hF : F ∈ matchings conflict (U \ B)) (he : e ∉ F)
    (hWeight : 0 < weight a F) (X : Finset E → ℝ) :
    let S := residual conflict (U \ B) F \ {e}
    let P := fun M : Finset E => F ⊆ M ∧ Disjoint B M ∧ e ∉ M
    (∑ M ∈ (matchings conflict U).filter P, weight a M*X (M \ F)) /
        (∑ M ∈ (matchings conflict U).filter P, weight a M) =
      (∑ N ∈ matchings conflict S, weight a N*X N) / partition conflict a S := by
  intro S P
  have hF' := matching_avoids_added_ban U F B e hF he
  have hP : (matchings conflict U).filter P =
      (matchings conflict U).filter (fun M => F ⊆ M ∧ Disjoint (B ∪ {e}) M) := by
    ext f
    simp only [P,mem_filter,disjoint_union_left,disjoint_singleton_left]
  rw [hP,conditional_matching_observable_eq_residual hSymm a hF' hWeight X,residual_after_survival]

/-- The actual joint sampling law after remote conditioning and
survival, with the frozen present edges deleted from each matching. -/
theorem conditioned_matching_product_after_survival {C : Type*} [Fintype C] [DecidableEq C]
    {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (U F B : C → Finset E) (a : C → E → ℝ) (ha : ∀ c f, 0 ≤ a c f) (e : E)
    (hF : ∀ c, F c ∈ matchings conflict (U c \ B c)) (he : ∀ c, e ∉ F c)
    (hWeight : ∀ c, 0 < weight (a c) (F c)) (X : (C → Finset E) → ℝ) :
    let A := fun c => ↥(matchings conflict (U c))
    let W := fun c => residual conflict (U c \ B c) (F c) \ {e}
    let P := fun (c : C) (x : A c) => F c ⊆ x.val ∧ Disjoint (B c) x.val ∧ e ∉ x.val
    let q := fun (c : C) (x : A c) => weight (a c) x.val
    (∑ x : ∀ c, A c, if ∀ c, P c (x c)
        then (∏ c, q c (x c))*X (fun c => (x c).val \ F c) else 0) /
      (∑ x : ∀ c, A c, if ∀ c, P c (x c) then ∏ c, q c (x c) else 0) =
      productMean (fun (c : C) (x : ↥(matchings conflict (W c))) =>
        historyMatchingMass conflict (a c) (W c) x)
        (fun x => X (fun c => (x c).val)) := by
  have h := conditioned_matching_product_eq_residual hSymm U F (fun c => B c ∪ {e}) a ha
    (fun c => matching_avoids_added_ban (U c) (F c) (B c) e (hF c) (he c)) hWeight X
  let S₁ (c : C) := residual conflict (U c \ (B c ∪ {e})) (F c)
  let S₂ (c : C) := residual conflict (U c \ B c) (F c) \ {e}
  have hEq : S₁ = S₂ := funext fun c => residual_after_survival conflict (U c) (F c) (B c) e
  change _ = productMean (fun (c : C) (x : ↥(matchings conflict (S₁ c))) =>
    historyMatchingMass conflict (a c) (S₁ c) x) (fun x => X (fun c => (x c).val)) at h
  rw [hEq] at h
  dsimp only
  simpa only [disjoint_union_left,disjoint_singleton_left,S₂] using h

end HardCore

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The total marginal under any smaller color supports is uniformly
bounded by the original total marginal times the activity factor
in Kahn's Corollary 4.2. This gives the budget used in (68) after
remote conditioning and survival, even for edges far from the query. -/
theorem residual_round_marginalMass_le (G : SimpleGraph V)
    (U W : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (J : Finset (Fin n)) (K P : ℝ) (hK : 0 ≤ K)
    (ha : ∀ j f, 0 ≤ a j f) (hCap : ∀ j, IncidentActivityBound G (a j) (U j) K)
    (hWU : ∀ j, W j ⊆ U j) (e : G.edgeSet)
    (hMass : (∑ j, marginal (edgeConflict G) (a j) (U j) e) ≤ P) :
    (∑ j ∈ J, marginal (edgeConflict G) (a j) (W j) e) ≤ (1+K)^2*P := by
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hNonneg (j : Fin n) : 0 ≤ marginal (edgeConflict G) (a j) (U j) e :=
    div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => ha j f)
      (partition_pos _ _ _ (ha j)).le
  calc
    _ ≤ ∑ j ∈ J, (1+K)^2*marginal (edgeConflict G) (a j) (U j) e := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : e ∈ W j
      · exact (marginal_le_activity hSymm (a j) (ha j) (W j) e).trans
          (activity_le_marginal_mul_incident_cap G (a j) (ha j) (U j) K hK (hCap j) e (hWU j hj))
      · rw [marginal_zero_absent _ _ _ hj]
        exact mul_nonneg (sq_nonneg _) (hNonneg j)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun j _ _ => hNonneg j)).trans hMass

/-- Specialization of uniform concentration to the hard-core round
after the remote present/absent restrictions and the survival
restriction. The marginal whose concentration is measured still
uses the surviving query in the static residual palette. -/
theorem hard_core_residual_round_concentration
    (G : SimpleGraph V) (S : Finset G.edgeSet) (U F B : Fin n → Finset G.edgeSet)
    (a : Fin n → G.edgeSet → ℝ)
    (r m : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (K L P D : ℝ) (hK : 0 < K) (hL : 0 ≤ L) (hP : 0 ≤ P) (hD : 0 < D)
    (hDegree : ∀ u, residualDegree G S u ≤ D) (hm : (m:ℝ) ≤ L*D)
    (hU : ∀ j, U j ⊆ S) (ha : ∀ j f, 0 ≤ a j f ∧ a j f ≤ K/D)
    (hOrig : ∀ f, (∑ j, marginal (edgeConflict G) (a j) (U j) f) ≤ P)
    (he : ∀ j : Fin n, j.val < m → e ∈ residual (edgeConflict G) (U j \ B j) (F j)) :
    let W := fun j => residual (edgeConflict G) (U j \ B j) (F j)
    let A := fun j => ↥(matchings (edgeConflict G) (W j \ {e}))
    let Q := univ.filter (fun j : Fin n => j.val < m)
    let q := fun (j : Fin n) (x : A j) => historyMatchingMass (edgeConflict G) (a j) (W j \ {e}) x
    let s := fun (x : ∀ j, A j) (f : ↥S) => univ.filter fun j => f.val ∈ (x j).val
    let X := fun (x : ∀ j, A j) => uniformTruncatedMarginalMass G S Q W (fun j => (x j).val) a r e v
    let w := fun (x : ∀ j, A j) => ∏ j, q j (x j)
    let C := priorityRoundMomentConstant K L ((1+K)^2*P) r
    let μ := uniformRoundMean w s X
    (∀ η, |η| ≤ D/C →
      uniformRoundMean w s (fun x t => Real.exp (η*(X x t-μ))) ≤ Real.exp (C*η^2/D)) ∧
    ∀ β, 0 ≤ β → β ≤ 2 →
      uniformRoundMean w s (fun x t => if β ≤ |X x t-μ| then 1 else 0) ≤
        2*Real.exp (-β^2*D/(4*C)) := by
  intro W A Q q s X w C μ
  have hW (j : Fin n) : W j ⊆ U j := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  let sample (j : Fin n) (x : A j) := x.val
  let z (j : Fin n) : A j := ⟨∅,by simp [matchings]⟩
  have hCap (j : Fin n) : IncidentActivityBound G (a j) (U j) K := by
    apply incidentActivityBound_of_round_caps G (a j) (U j) K D hK.le hD (fun f _ => (ha j f).2)
    intro u
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hU j)))).trans (hDegree u)
  have hMass (f : G.edgeSet) :
      (∑ j ∈ univ.filter (fun j : Fin n => m ≤ j.val),
        ∑ x, if f ∈ sample j x then q j x else 0) ≤ (1+K)^2*P := by
    have hOne (j : Fin n) :
        (∑ x, if f ∈ sample j x then q j x else 0) =
          marginal (edgeConflict G) (a j) (W j \ {e}) f :=
      sum_historyMatchingMass_of_mem _ _ _ _
    simp_rw [hOne]
    exact residual_round_marginalMass_le G U (fun j => W j \ {e}) a _ K P hK.le
      (fun j f => (ha j f).1) hCap (fun j => sdiff_subset.trans (hW j)) f (hOrig f)
  refine uniform_round_edge_concentration G S W a sample q z r m e v hv K L ((1+K)^2*P) D
    hK hL (mul_nonneg (sq_nonneg _) hP) hD hDegree hm (fun j => (hW j).trans (hU j)) ha he
    (fun j x => ?_) (fun j x hf => ?_) (fun _ _ => rfl)
    (fun j x => historyMatchingMass_nonnegative _ _ (fun f => (ha j f).1) _ x)
    (fun j => historyMatchingMass_sum_of_nonnegative _ _ (fun f => (ha j f).1) _) hMass
  · obtain ⟨hSub,hPair⟩ := mem_matchings.mp x.prop
    exact mem_matchings.mpr ⟨hSub.trans sdiff_subset,hPair⟩
  · exact (mem_sdiff.mp ((mem_matchings.mp x.prop).1 hf)).2 (mem_singleton_self e)

/-- A remote fixed matching and its complementary bans preserve
availability of the queried edge. -/
theorem mem_residual_iff_of_remote (G : SimpleGraph V) (U F B : Finset G.edgeSet)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (hRemote : RemoteFrom G v 2 (F ∪ B)) :
    e ∈ residual (edgeConflict G) (U \ B) F ↔ e ∈ U :=
  ((agreeNear_residual_of_remote G v 1 U F B hRemote) v (by simp) e hv).symm

universe u

/-- Equation (49) for the total of the original color marginals
after fixing remote samples. The radius is independent of the graph
and the palette. This comparison is before the additional
survival conditioning, as required by Lemma 6.2. -/
theorem remote_static_round_marginalMass_comparison (K ξ : ℝ) (hK : 0 < K) (hξ : 0 < ξ) :
    ∃ r : ℕ, ∀ (V : Type u) [DecidableEq V] (n : ℕ)
      (G : SimpleGraph V) (U F B : Fin n → Finset G.edgeSet)
      (a : Fin n → G.edgeSet → ℝ) (e : G.edgeSet),
      (∀ j f, 0 ≤ a j f) → (∀ j, IncidentActivityBound G (a j) (U j) K) →
      (∀ j v, v ∈ e.val → RemoteFrom G v (r+2) (F j ∪ B j)) →
      let p := ∑ j, marginal (edgeConflict G) (a j) (U j) e
      let q := ∑ j, marginal (edgeConflict G) (a j) (residual (edgeConflict G) (U j \ B j) (F j)) e
      p ≤ Real.exp ξ*q ∧ q ≤ Real.exp ξ*p := by
  obtain ⟨r,hr⟩ := exists_spatial_mixing_radius K ξ hK hξ
  refine ⟨r,?_⟩
  intro V _ n G U F B a e ha hCap hRemote p q
  let W := fun j => residual (edgeConflict G) (U j \ B j) (F j)
  let factor := (1+K*(K/(1+K))^r)^2
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf x y => exact ⟨x,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  have hMem (j : Fin n) : e ∈ W j ↔ e ∈ U j := by
    apply mem_residual_iff_of_remote G (U j) (F j) (B j) e v hv
    exact fun f hf z hz => le_trans (by exact_mod_cast (show 2 ≤ r+2 by omega))
      (hRemote j v hv f hf z hz)
  have hNear (j : Fin n) (x : V) (hx : x ∈ e.val) : AgreeNear G x r (U j) (W j) := by
    apply agreeNear_residual_of_remote
    exact fun f hf z hz => le_trans (by exact_mod_cast Nat.le_succ (r+1))
      (hRemote j x hx f hf z hz)
  have hEach (j : Fin n) :
      marginal (edgeConflict G) (a j) (U j) e ≤ factor*marginal (edgeConflict G) (a j) (W j) e ∧
      marginal (edgeConflict G) (a j) (W j) e ≤ factor*marginal (edgeConflict G) (a j) (U j) e := by
    by_cases he : e ∈ U j
    · exact marginal_comparison_of_agreeNear G (a j) (ha j) K hK.le r (U j) (W j) e he
        ((hMem j).mpr he) (hCap j) (incidentActivityBound_mono G (a j) (ha j) (U j) (W j) K
          (hCap j) ((filter_subset _ _).trans (sdiff_subset.trans sdiff_subset))) (hNear j)
    · have hw : e ∉ W j := fun hh => he ((hMem j).mp hh)
      rw [marginal_zero_absent _ _ _ he,marginal_zero_absent _ _ _ hw,mul_zero]
      exact ⟨le_rfl,le_rfl⟩
  have hNN (T : Fin n → Finset G.edgeSet) :
      0 ≤ ∑ j, marginal (edgeConflict G) (a j) (T j) e :=
    sum_nonneg fun j _ => div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun f _ => ha j f)
      (partition_pos _ _ _ (ha j)).le
  have h₁ : p ≤ factor*q := by
    change (∑ j, marginal (edgeConflict G) (a j) (U j) e) ≤
      factor * ∑ j, marginal (edgeConflict G) (a j) (W j) e
    rw [mul_sum]
    exact sum_le_sum fun j _ => (hEach j).1
  have h₂ : q ≤ factor*p := by
    change (∑ j, marginal (edgeConflict G) (a j) (W j) e) ≤
      factor * ∑ j, marginal (edgeConflict G) (a j) (U j) e
    rw [mul_sum]
    exact sum_le_sum fun j _ => (hEach j).2
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hr (hNN W)),
    h₂.trans (mul_le_mul_of_nonneg_right hr (hNN U))⟩

end OverfullWork.Kahn
