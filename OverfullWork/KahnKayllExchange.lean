module

public import OverfullWork.KahnKayllDeletion
public import OverfullWork.KahnLocalLemma
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

section Cut

variable {E : Type*} [DecidableEq E]

/-- Exchange the edges on one side of a cut between two matching samples. -/
noncomputable def exchangeCut (A B : Finset E) (P : E → Prop) : Finset E :=
  (A.filter fun e => ¬ P e) ∪ B.filter P

theorem mem_exchangeCut {A B : Finset E} {P : E → Prop} {e : E} :
    e ∈ exchangeCut A B P ↔ (e ∈ A ∧ ¬ P e) ∨ (e ∈ B ∧ P e) := by
  simp only [exchangeCut,mem_union,mem_filter]

theorem exchangeCut_union (A B : Finset E) (P : E → Prop) :
    exchangeCut A B P ∪ exchangeCut B A P = A ∪ B := by
  ext e
  simp only [mem_union,mem_exchangeCut]
  tauto

theorem exchangeCut_involutive (A B : Finset E) (P : E → Prop) :
    exchangeCut (exchangeCut A B P) (exchangeCut B A P) P = A := by
  ext e
  simp only [mem_exchangeCut]
  tauto

/-- Conflict-closed selections preserve matching feasibility under exchange. -/
theorem exchangeCut_mem_matchings {conflict : E → E → Prop}
    (hSymm : Std.Symm conflict) {S A B : Finset E} (P : E → Prop)
    (hA : A ∈ matchings conflict S) (hB : B ∈ matchings conflict S)
    (hClose : ∀ e ∈ A ∪ B, ∀ f ∈ A ∪ B, conflict e f → (P e ↔ P f)) :
    exchangeCut A B P ∈ matchings conflict S := by
  obtain ⟨hAS,hAP⟩ := mem_matchings.mp hA
  obtain ⟨hBS,hBP⟩ := mem_matchings.mp hB
  refine mem_matchings.mpr ⟨?_,?_⟩
  · intro e he
    rcases mem_exchangeCut.mp he with he | he
    · exact hAS he.1
    · exact hBS he.1
  · intro e he f hf hne hConf
    rcases mem_exchangeCut.mp he with he | he <;> rcases mem_exchangeCut.mp hf with hf | hf
    · exact hAP he.1 hf.1 hne hConf
    · exact he.2 ((hClose e (mem_union_left _ he.1) f (mem_union_right _ hf.1) hConf).mpr hf.2)
    · exact hf.2 ((hClose f (mem_union_left _ hf.1) e (mem_union_right _ he.1)
        (hSymm.symm _ _ hConf)).mpr he.2)
    · exact hBP he.1 hf.1 hne hConf

/-- The product weight is invariant even if some activities vanish. -/
theorem exchangeCut_weight (a : E → ℝ) (A B : Finset E) (P : E → Prop) :
    weight a (exchangeCut A B P) * weight a (exchangeCut B A P) = weight a A * weight a B := by
  unfold exchangeCut weight
  rw [prod_union (disjoint_filter_filter_not B A P).symm,
    prod_union (disjoint_filter_filter_not A B P).symm]
  rw [← prod_filter_mul_prod_filter_not A P a,← prod_filter_mul_prod_filter_not B P a]
  ring

/-- When the cut depends on the union, the exchange is an involution on
pairs of feasible matchings. -/
noncomputable def matchingPairExchange {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (S : Finset E) (P : Finset E → E → Prop)
    (hClose : ∀ T, ∀ e ∈ T, ∀ f ∈ T, conflict e f → (P T e ↔ P T f)) :
    Equiv.Perm (↥(matchings conflict S) × ↥(matchings conflict S)) := by
  let exchange (x : ↥(matchings conflict S) × ↥(matchings conflict S)) :
      ↥(matchings conflict S) × ↥(matchings conflict S) :=
    (⟨exchangeCut x.1.val x.2.val (P (x.1.val ∪ x.2.val)),
        exchangeCut_mem_matchings hSymm _ x.1.property x.2.property (hClose _)⟩,
      ⟨exchangeCut x.2.val x.1.val (P (x.1.val ∪ x.2.val)),
        exchangeCut_mem_matchings hSymm _ x.2.property x.1.property
          (by simpa only [union_comm x.2.val x.1.val] using hClose (x.1.val ∪ x.2.val))⟩)
  have hInv : Function.Involutive exchange := by
    intro x
    apply Prod.ext <;> apply Subtype.ext
    · change exchangeCut (exchangeCut x.1.val x.2.val _) (exchangeCut x.2.val x.1.val _)
        (P (exchangeCut x.1.val x.2.val _ ∪ exchangeCut x.2.val x.1.val _)) = _
      rw [exchangeCut_union,exchangeCut_involutive]
    · change exchangeCut (exchangeCut x.2.val x.1.val _) (exchangeCut x.1.val x.2.val _)
        (P (exchangeCut x.1.val x.2.val _ ∪ exchangeCut x.2.val x.1.val _)) = _
      rw [exchangeCut_union,exchangeCut_involutive]
  exact hInv.toPerm exchange

theorem matchingPairExchange_weight {conflict : E → E → Prop} (hSymm : Std.Symm conflict)
    (S : Finset E) (P : Finset E → E → Prop)
    (hClose : ∀ T, ∀ e ∈ T, ∀ f ∈ T, conflict e f → (P T e ↔ P T f))
    (a : E → ℝ) (x : ↥(matchings conflict S) × ↥(matchings conflict S)) :
    let y := matchingPairExchange hSymm S P hClose x
    weight a y.1.val * weight a y.2.val = weight a x.1.val * weight a x.2.val :=
  exchangeCut_weight a _ _ _

end Cut

/-- A weighted permutation transports the mass of an event into any
event containing its image. -/
theorem eventMass_le_of_weight_preserving_perm {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (σ : Equiv.Perm Ω)
    (hσ : ∀ x, w (σ x) = w x) (P Q : Ω → Prop)
    (h : ∀ x, P x → Q (σ x)) : eventMass w P ≤ eventMass w Q := by
  unfold eventMass
  calc
    _ ≤ ∑ x, if Q (σ x) then w (σ x) else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : P x
      · simp only [hx,h x hx,hσ,ite_true,le_refl]
      · simp only [hx,ite_false]
        split
        · exact hw _
        · exact le_rfl
    _ = _ := Fintype.sum_equiv σ _ _ (fun _ => rfl)

section Graph

variable {V : Type*} [DecidableEq V]

/-- The graph consisting of the edges sampled by at least one matching. -/
def matchingUnionGraph (G : SimpleGraph V) (T : Finset G.edgeSet) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (T : Set G.edgeSet))

/-- An edge is selected when it touches the component of the root. -/
def componentCut (G : SimpleGraph V) (T : Finset G.edgeSet) (root : V) (e : G.edgeSet) : Prop :=
  ∃ v ∈ e.val, (matchingUnionGraph G T).Reachable root v

private theorem matchingUnionGraph_reachable_of_edge (G : SimpleGraph V) (T : Finset G.edgeSet)
    (e : G.edgeSet) (he : e ∈ T) {v w : V} (hv : v ∈ e.val) (hw : w ∈ e.val) :
    (matchingUnionGraph G T).Reachable v w := by
  by_cases h : v = w
  · subst w
    exact Reachable.rfl
  · have hw' : w = Sym2.Mem.other hv := by
      have hh := hw
      nth_rw 1 [← Sym2.other_spec hv] at hh
      exact (Sym2.mem_iff.mp hh).resolve_left (fun hh => h hh.symm)
    have heq : s(v,w) = e.val := by rw [hw',Sym2.other_spec]
    apply Adj.reachable
    rw [matchingUnionGraph,fromEdgeSet_adj]
    exact ⟨⟨e,he,heq.symm⟩,h⟩

theorem componentCut_iff_reachable (G : SimpleGraph V) (T : Finset G.edgeSet) (root : V)
    (e : G.edgeSet) (he : e ∈ T) (v : V) (hv : v ∈ e.val) :
    componentCut G T root e ↔ (matchingUnionGraph G T).Reachable root v := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact h.trans (matchingUnionGraph_reachable_of_edge G T e he hw hv)
  · exact fun h => ⟨v,hv,h⟩

theorem componentCut_conflict_closed (G : SimpleGraph V) (root : V)
    (T : Finset G.edgeSet) (e : G.edgeSet) (he : e ∈ T)
    (f : G.edgeSet) (hf : f ∈ T) (h : edgeConflict G e f) :
    componentCut G T root e ↔ componentCut G T root f := by
  obtain ⟨v,hve,hvf⟩ := h
  exact (componentCut_iff_reachable G T root e he v hve).trans
    (componentCut_iff_reachable G T root f hf v hvf).symm

/-- Swapping the component of a root exchanges incidence at every vertex
of that component and preserves incidence everywhere else. -/
theorem exchange_component_incidence (G : SimpleGraph V) (root : V)
    (A B : Finset G.edgeSet) (v : V) :
    let P := componentCut G (A∪B) root
    (∃ e ∈ exchangeCut A B P, v ∈ e.val) ↔
      if (matchingUnionGraph G (A∪B)).Reachable root v then ∃ e ∈ B, v ∈ e.val
        else ∃ e ∈ A, v ∈ e.val := by
  intro P
  by_cases h : (matchingUnionGraph G (A∪B)).Reachable root v
  · rw [ite_eq_left h]
    constructor
    · rintro ⟨e,he,hv⟩
      rcases mem_exchangeCut.mp he with he | he
      · exact (he.2 ((componentCut_iff_reachable G (A∪B) root e (mem_union_left _ he.1) v hv).mpr h)).elim
      · exact ⟨e,he.1,hv⟩
    · rintro ⟨e,he,hv⟩
      exact ⟨e,mem_exchangeCut.mpr (Or.inr ⟨he,
        (componentCut_iff_reachable G (A∪B) root e (mem_union_right _ he) v hv).mpr h⟩),hv⟩
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨e,he,hv⟩
      rcases mem_exchangeCut.mp he with he | he
      · exact ⟨e,he.1,hv⟩
      · exact (h ((componentCut_iff_reachable G (A∪B) root e (mem_union_right _ he.1) v hv).mp he.2)).elim
    · rintro ⟨e,he,hv⟩
      exact ⟨e,mem_exchangeCut.mpr (Or.inl ⟨he,fun hc => h
        ((componentCut_iff_reachable G (A∪B) root e (mem_union_left _ he) v hv).mp hc)⟩),hv⟩

/-- The component exchange used in the mating argument. -/
noncomputable def componentExchange (G : SimpleGraph V) (S : Finset G.edgeSet) (root : V) :
    Equiv.Perm (↥(matchings (edgeConflict G) S) × ↥(matchings (edgeConflict G) S)) :=
  matchingPairExchange (⟨fun _ _ h => h.imp fun _ h => h.symm⟩) S
    (fun T e => componentCut G T root e) (componentCut_conflict_closed G root)

/-- A vertex is free in a matching if it belongs to no selected edge. -/
def freeIn (G : SimpleGraph V) (M : Finset G.edgeSet) (v : V) : Prop :=
  ∀ e ∈ M, v ∉ e.val

theorem freeIn_exchange_component (G : SimpleGraph V) (root : V)
    (A B : Finset G.edgeSet) (v : V) :
    let P := componentCut G (A∪B) root
    freeIn G (exchangeCut A B P) v ↔
      if (matchingUnionGraph G (A∪B)).Reachable root v then freeIn G B v else freeIn G A v := by
  intro P
  have h := exchange_component_incidence G root A B v
  dsimp only at h
  unfold freeIn
  by_cases hr : (matchingUnionGraph G (A∪B)).Reachable root v
  · rw [ite_eq_left hr] at h ⊢
    have hn := not_congr h
    push Not at hn
    exact hn
  · rw [ite_eq_right hr] at h ⊢
    have hn := not_congr h
    push Not at hn
    exact hn

omit [DecidableEq V] in
private theorem exists_union_edge_of_adj (G : SimpleGraph V) (T : Finset G.edgeSet)
    {u v : V} (h : (matchingUnionGraph G T).Adj u v) :
    ∃ f ∈ T, u ∈ f.val ∧ v ∈ f.val := by
  rw [matchingUnionGraph,fromEdgeSet_adj] at h
  obtain ⟨f,hf,he⟩ := h.1
  refine ⟨f,hf,?_,?_⟩ <;> rw [he] <;> simp

/-- If one sample contains an edge and the other leaves both ends free,
that edge is an isolated component of the union. -/
theorem isolated_sample_edge_component (G : SimpleGraph V) {S A B : Finset G.edgeSet}
    (hA : A ∈ matchings (edgeConflict G) S) (e : G.edgeSet) (he : e ∈ A)
    (hB : ∀ v ∈ e.val, freeIn G B v) {u v : V}
    (hu : u ∈ e.val) (h : (matchingUnionGraph G (A∪B)).Reachable u v) : v ∈ e.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | @cons x y z hxy p ih =>
    apply ih
    obtain ⟨f,hf,hxf,hyf⟩ := exists_union_edge_of_adj G (A∪B) hxy
    cases mem_union.mp hf with
    | inl hfA =>
      have hef : e = f := by
        by_contra hn
        exact (mem_matchings.mp hA).2 he hfA hn ⟨x,hu,hxf⟩
      exact hef ▸ hyf
    | inr hfB => exact ((hB x hu f hfB) hxf).elim

/-- Swapping an isolated edge into the other sample preserves freedom
at any vertex outside its two endpoints. -/
theorem componentExchange_frees_isolated_edge (G : SimpleGraph V) (S : Finset G.edgeSet)
    (x : ↥(matchings (edgeConflict G) S) × ↥(matchings (edgeConflict G) S))
    (e : G.edgeSet) (he : e ∈ x.1.val) (z y : V) (hz : z ∈ e.val) (hy : y ∉ e.val)
    (hyFree : freeIn G x.1.val y) (hFree : ∀ v ∈ e.val, freeIn G x.2.val v) :
    let x' := componentExchange G S z x
    freeIn G x'.1.val y ∧ freeIn G x'.1.val z := by
  intro x'
  let P := componentCut G (x.1.val ∪ x.2.val) z
  have hyFar : ¬ (matchingUnionGraph G (x.1.val ∪ x.2.val)).Reachable z y :=
    fun h => hy (isolated_sample_edge_component G x.1.property e he hFree hz h)
  have hzNear : (matchingUnionGraph G (x.1.val ∪ x.2.val)).Reachable z z := Reachable.rfl
  change freeIn G (exchangeCut x.1.val x.2.val P) y ∧
    freeIn G (exchangeCut x.1.val x.2.val P) z
  have r₁ := freeIn_exchange_component G z x.1.val x.2.val y
  have r₂ := freeIn_exchange_component G z x.1.val x.2.val z
  dsimp only at r₁ r₂
  rw [ite_eq_right hyFar] at r₁
  rw [ite_eq_left hzNear] at r₂
  exact ⟨r₁.mpr hyFree,r₂.mpr (hFree z hz)⟩

/-- Probability mass of one matching under the normalized hard-core law. -/
noncomputable def matchingPointMass (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (x : ↥(matchings (edgeConflict G) S)) : ℝ :=
  weight a x.val / partition (edgeConflict G) a S

omit [DecidableEq V] in
theorem matchingPointMass_nonneg (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (S : Finset G.edgeSet) (x : ↥(matchings (edgeConflict G) S)) :
    0 ≤ matchingPointMass G a S x :=
  div_nonneg (prod_nonneg fun e _ => ha e) (partition_pos _ _ _ ha).le

omit [DecidableEq V] in
theorem eventMass_matchingPointMass (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (P : Finset G.edgeSet → Prop) [DecidablePred P] :
    eventMass (matchingPointMass G a S) (fun x => P x.val) =
      (∑ M ∈ (matchings (edgeConflict G) S).filter P, weight a M) /
        partition (edgeConflict G) a S := by
  unfold eventMass matchingPointMass
  let T := matchings (edgeConflict G) S
  change (∑ x ∈ T.attach, @ite ℝ (P x.val) (Classical.propDecidable _) (weight a x.val / _) 0) = _
  have h (M : Finset G.edgeSet) :
      @ite ℝ (P M) (Classical.propDecidable _) (weight a M / partition (edgeConflict G) a S) 0 =
      (if P M then weight a M else 0) / partition (edgeConflict G) a S := by
    by_cases hM : P M <;> simp [hM]
  simp_rw [h,div_eq_mul_inv,← sum_mul]
  rw [sum_attach T (fun M => if P M then weight a M else 0),← sum_filter]

theorem eventMass_both_free (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (u v : V) :
    eventMass (matchingPointMass G a S) (fun x => freeIn G x.val u ∧ freeIn G x.val v) =
      jointVacancy G a S u v := by
  rw [eventMass_matchingPointMass G a S (fun M => freeIn G M u ∧ freeIn G M v)]
  have h : (matchings (edgeConflict G) S).filter (fun M => freeIn G M u ∧ freeIn G M v) =
      matchings (edgeConflict G) (deleteVertexEdges G (deleteVertexEdges G S u) v) := by
    ext M
    rw [mem_filter]
    simp only [mem_matchings,freeIn,deleteVertexEdges,subset_iff,mem_filter]
    constructor
    · rintro ⟨⟨hS,hPair⟩,hu,hv⟩
      exact ⟨fun d hd => ⟨⟨hS hd,hu d hd⟩,hv d hd⟩,hPair⟩
    · rintro ⟨hS,hPair⟩
      exact ⟨⟨fun d hd => (hS hd).1.1,hPair⟩,fun d hd => (hS hd).1.2,fun d hd => (hS hd).2⟩
  rw [h]
  rfl

theorem eventMass_matching_edge (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (e : G.edgeSet) :
    eventMass (matchingPointMass G a S) (fun x => e ∈ x.val) =
      marginal (edgeConflict G) a S e := by
  unfold marginal
  exact eventMass_matchingPointMass G a S (fun M => e ∈ M)

private theorem eventMass_pair {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (P Q : Ω → Prop) :
    eventMass (fun x : Ω × Ω => w x.1*w x.2) (fun x => P x.1 ∧ Q x.2) =
      eventMass w P * eventMass w Q := by
  unfold eventMass
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hx : P x <;> by_cases hy : Q y <;> simp [hx,hy]

omit [DecidableEq V] in
theorem matchingPointMass_total (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (S : Finset G.edgeSet) :
    eventMass (matchingPointMass G a S) (fun _ => True) = 1 := by
  rw [eventMass_matchingPointMass G a S (fun _ => True),filter_true]
  exact div_self (partition_pos _ _ _ ha).ne'

private theorem componentExchange_mass (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (root : V)
    (x : ↥(matchings (edgeConflict G) S) × ↥(matchings (edgeConflict G) S)) :
    let y := componentExchange G S root x
    matchingPointMass G a S y.1 * matchingPointMass G a S y.2 =
      matchingPointMass G a S x.1 * matchingPointMass G a S x.2 := by
  intro y
  have h : weight a y.1.val * weight a y.2.val = weight a x.1.val * weight a x.2.val :=
    matchingPairExchange_weight _ _ _ _ a x
  unfold matchingPointMass
  rw [← mul_div_mul_comm,← mul_div_mul_comm,h]

private theorem eventMass_disjoint_union {Ω E : Type*} [Fintype Ω] [DecidableEq E]
    (w : Ω → ℝ) (C : Finset E) (P : E → Ω → Prop)
    (hUnique : ∀ x, ∀ e ∈ C, ∀ f ∈ C, P e x → P f x → e = f) :
    eventMass w (fun x => ∃ e ∈ C, P e x) = ∑ e ∈ C, eventMass w (P e) := by
  unfold eventMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∃ e ∈ C, P e x
  · obtain ⟨e,he,hpx⟩ := hx
    rw [ite_eq_left ⟨e,he,hpx⟩,sum_eq_single_of_mem e he]
    · exact (ite_eq_left hpx).symm
    · intro f hf hne
      exact ite_eq_right (fun hfx => hne (hUnique x f hf e he hfx hpx))
  · rw [ite_eq_right hx]
    exact (sum_eq_zero fun e he => ite_eq_right (fun hpx => hx ⟨e,he,hpx⟩)).symm

/-- For each candidate edge at `z`, exchange its isolated component
when the other sample leaves its ends free. This bounds the probability
of an outgoing edge with a different vertex `y` free, as in (29). -/
theorem jointVacancy_ge_outgoing_mass (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (S C : Finset G.edgeSet) (y z : V) (b : ℝ)
    (hC : ∀ e ∈ C, z ∈ e.val ∧ y ∉ e.val)
    (hFloor : ∀ e ∈ C, b ≤ jointVacancy G a S z (oppositeEndpoint G e z)) :
    b*eventMass (matchingPointMass G a S)
      (fun x => freeIn G x.val y ∧ ∃ e ∈ C, e ∈ x.val) ≤ jointVacancy G a S y z := by
  let Ω := ↥(matchings (edgeConflict G) S)
  let w := matchingPointMass G a S
  let wp (x : Ω × Ω) := w x.1*w x.2
  let O (e : G.edgeSet) (x : Ω) := freeIn G x.val y ∧ e ∈ x.val
  let F (e : G.edgeSet) (x : Ω) := freeIn G x.val z ∧ freeIn G x.val (oppositeEndpoint G e z)
  let Bad (e : G.edgeSet) (x : Ω × Ω) := O e x.1 ∧ F e x.2
  let Good (x : Ω) := freeIn G x.val y ∧ freeIn G x.val z
  have hw (x : Ω) : 0 ≤ w x := matchingPointMass_nonneg G a ha S x
  have hu (x : Ω) (e : G.edgeSet) (he : e ∈ C) (f : G.edgeSet) (hf : f ∈ C)
      (hem : e ∈ x.val) (hfm : f ∈ x.val) : e = f := by
    by_contra hne
    exact (mem_matchings.mp x.property).2 hem hfm hne ⟨z,(hC e he).1,(hC f hf).1⟩
  have hSplit : eventMass w (fun x => freeIn G x.val y ∧ ∃ e ∈ C, e ∈ x.val) =
      ∑ e ∈ C, eventMass w (O e) := by
    have h := eventMass_disjoint_union w C O (fun x e he f hf hem hfm => hu x e he f hf hem.2 hfm.2)
    convert h using 2
    funext x
    apply propext
    constructor
    · rintro ⟨hf,⟨e,he,hem⟩⟩
      exact ⟨e,he,hf,hem⟩
    · rintro ⟨e,he,hf,hem⟩
      exact ⟨hf,e,he,hem⟩
  have hBad : eventMass wp (fun x => ∃ e ∈ C, Bad e x) = ∑ e ∈ C, eventMass wp (Bad e) :=
    eventMass_disjoint_union wp C Bad (fun x e he f hf hem hfm => hu x.1 e he f hf hem.1.2 hfm.1.2)
  have hBadPoint (e : G.edgeSet) (he : e ∈ C) : b*eventMass w (O e) ≤ eventMass wp (Bad e) := by
    have hN : 0 ≤ eventMass w (O e) := sum_nonneg fun x _ => by
      split
      · exact hw x
      · exact le_rfl
    change _ ≤ eventMass (fun x : Ω × Ω => w x.1*w x.2) (fun x => O e x.1 ∧ F e x.2)
    rw [eventMass_pair,show eventMass w (F e) = jointVacancy G a S z (oppositeEndpoint G e z) from
      eventMass_both_free G a S _ _]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (hFloor e he) hN)
  calc
    _ = ∑ e ∈ C, b*eventMass w (O e) := by rw [hSplit,mul_sum]
    _ ≤ ∑ e ∈ C, eventMass wp (Bad e) := sum_le_sum fun e he => hBadPoint e he
    _ = eventMass wp (fun x => ∃ e ∈ C, Bad e x) := hBad.symm
    _ ≤ eventMass wp (fun x => Good x.1 ∧ True) := by
      apply eventMass_le_of_weight_preserving_perm wp (fun x => mul_nonneg (hw x.1) (hw x.2))
        (componentExchange G S z) (componentExchange_mass G a S z)
      rintro x ⟨e,he,⟨hy,hem⟩,hz,hop⟩
      refine ⟨componentExchange_frees_isolated_edge G S x e hem z y (hC e he).1 (hC e he).2 hy ?_,trivial⟩
      intro v hv
      have hZ := (hC e he).1
      have hEnds : v = z ∨ v = Sym2.Mem.other hZ := by
        nth_rw 1 [← Sym2.other_spec hZ] at hv
        exact Sym2.mem_iff.mp hv
      rcases hEnds with rfl | rfl
      · exact hz
      · simpa only [oppositeEndpoint,dite_eq_left hZ] using hop
    _ = _ := by
      change eventMass (fun x : Ω × Ω => w x.1*w x.2) (fun x => Good x.1 ∧ True) = _
      rw [eventMass_pair w Good (fun _ => True),show eventMass w (fun _ => True) = 1 from matchingPointMass_total G a ha S,
        mul_one]
      exact eventMass_both_free G a S y z

private theorem matching_neighbors_subsingleton (G : SimpleGraph V)
    {S M : Finset G.edgeSet} (hM : M ∈ matchings (edgeConflict G) S) (v : V) :
    {w | (matchingUnionGraph G M).Adj v w}.Subsingleton := by
  intro x hx y hy
  change (matchingUnionGraph G M).Adj v x at hx
  change (matchingUnionGraph G M).Adj v y at hy
  obtain ⟨e,he,hve,hxe⟩ := exists_union_edge_of_adj G M hx
  obtain ⟨f,hf,hvf,hyf⟩ := exists_union_edge_of_adj G M hy
  have hEF : e = f := by
    by_contra h
    exact (mem_matchings.mp hM).2 he hf h ⟨v,hve,hvf⟩
  subst f
  have hX : x = Sym2.Mem.other hve := by
    nth_rw 1 [← Sym2.other_spec hve] at hxe
    exact (Sym2.mem_iff.mp hxe).resolve_left (fun h => hx.ne h.symm)
  have hY : y = Sym2.Mem.other hve := by
    nth_rw 1 [← Sym2.other_spec hve] at hyf
    exact (Sym2.mem_iff.mp hyf).resolve_left (fun h => hy.ne h.symm)
  exact hX.trans hY.symm

variable [Fintype V]

private theorem union_neighbors_le (G : SimpleGraph V)
    {S A B : Finset G.edgeSet} (hA : A ∈ matchings (edgeConflict G) S)
    (hB : B ∈ matchings (edgeConflict G) S) (v : V) :
    let H := matchingUnionGraph G (A∪B)
    (H.neighborSet v).ncard ≤ 2 ∧
      (freeIn G A v ∨ freeIn G B v → (H.neighborSet v).ncard ≤ 1) := by
  intro H
  let C := (matchingUnionGraph G A).neighborSet v
  let D := (matchingUnionGraph G B).neighborSet v
  have hC : C.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (matching_neighbors_subsingleton G hA v)
  have hD : D.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (matching_neighbors_subsingleton G hB v)
  have hSub : H.neighborSet v ⊆ C ∪ D := by
    intro w hw
    change (matchingUnionGraph G (A∪B)).Adj v w at hw
    have hn := hw.ne
    rw [matchingUnionGraph,fromEdgeSet_adj] at hw
    obtain ⟨f,hf,he⟩ := hw.1
    rcases mem_union.mp hf with hf | hf
    · left
      change (matchingUnionGraph G A).Adj v w
      rw [matchingUnionGraph,fromEdgeSet_adj]
      exact ⟨⟨f,hf,he⟩,hn⟩
    · right
      change (matchingUnionGraph G B).Adj v w
      rw [matchingUnionGraph,fromEdgeSet_adj]
      exact ⟨⟨f,hf,he⟩,hn⟩
  constructor
  · exact (Set.ncard_le_ncard hSub).trans ((Set.ncard_union_le C D).trans (by omega))
  · rintro (h | h)
    · have hNil : C = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨e,he,hve,_⟩ := exists_union_edge_of_adj G A hw
        exact h e he hve
      exact (Set.ncard_le_ncard (by simpa [hNil] using hSub)).trans hD
    · have hNil : D = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨e,he,hve,_⟩ := exists_union_edge_of_adj G B hw
        exact h e he hve
      exact (Set.ncard_le_ncard (by simpa [hNil] using hSub)).trans hC

/-- A component of maximum degree two cannot contain three distinct
vertices of degree at most one. -/
theorem third_endpoint_not_reachable (H : SimpleGraph V) (u v w : V)
    (hUV : u ≠ v) (hUW : u ≠ w) (hVW : v ≠ w)
    (hDegree : ∀ x, (H.neighborSet x).ncard ≤ 2)
    (hu : (H.neighborSet u).ncard ≤ 1) (hv : (H.neighborSet v).ncard ≤ 1)
    (hw : (H.neighborSet w).ncard ≤ 1) (huv : H.Reachable u v) :
    ¬ H.Reachable u w := by
  obtain ⟨p,hp⟩ := huv.exists_isPath
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hUV
  have hSub (x : V) : p.toSubgraph.neighborSet x ⊆ H.neighborSet x :=
    fun _ h => p.toSubgraph.adj_sub h
  have hSameEnds (x : V) (hx : (H.neighborSet x).ncard ≤ 1)
      (hs : (p.toSubgraph.neighborSet x).ncard = 1) :
      p.toSubgraph.neighborSet x = H.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (hSub x) (hs ▸ hx)
  have hSame (x : V) (hx : x ∈ p.toSubgraph.verts) :
      p.toSubgraph.neighborSet x = H.neighborSet x := by
    by_cases hxu : x = u
    · subst x
      apply hSameEnds _ hu
      rw [hp.neighborSet_toSubgraph_startpoint hn,Set.ncard_singleton]
    by_cases hxv : x = v
    · subst x
      apply hSameEnds _ hv
      rw [hp.neighborSet_toSubgraph_endpoint hn,Set.ncard_singleton]
    obtain ⟨i,hi,hiL⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp hx)
    have hi₀ : i ≠ 0 := fun h => hxu (by rw [h,Walk.getVert_zero] at hi; exact hi.symm)
    have hiLt : i < p.length := by
      by_contra! h
      have he : i = p.length := le_antisymm hiL h
      exact hxv (by rw [he,Walk.getVert_length] at hi; exact hi.symm)
    rw [← hi]
    exact Set.eq_of_subset_of_ncard_le (hSub _)
      ((hDegree _).trans_eq (hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hiLt).symm)
  have hClosed {x y : V} (hx : x ∈ p.toSubgraph.verts) (hxy : H.Adj x y) :
      y ∈ p.toSubgraph.verts := by
    have h : y ∈ p.toSubgraph.neighborSet x := (hSame x hx).symm ▸ hxy
    exact p.toSubgraph.neighborSet_subset_verts _ h
  have hWalk {x y : V} (q : H.Walk x y) (hx : x ∈ p.toSubgraph.verts) :
      y ∈ p.toSubgraph.verts := by
    induction q with
    | nil => exact hx
    | cons hab _ ih => exact ih (hClosed hx hab)
  rintro ⟨q⟩
  have hW := hWalk q p.start_mem_verts_toSubgraph
  obtain ⟨i,hi,hiL⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp hW)
  have hi₀ : i ≠ 0 := fun h => hUW (by rw [h,Walk.getVert_zero] at hi; exact hi)
  have hiLt : i < p.length := by
    by_contra! h
    have he : i = p.length := le_antisymm hiL h
    exact hVW (by rw [he,Walk.getVert_length] at hi; exact hi)
  have hh := (Set.ncard_le_ncard (hSub (p.getVert i))).trans (hi.symm ▸ hw)
  rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hiLt] at hh
  omega

omit [Fintype V] in
theorem eventMass_free (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (u : V) :
    eventMass (matchingPointMass G a S) (fun x => freeIn G x.val u) = vacancy G a S u := by
  have h := eventMass_both_free G a S u u
  simp only [and_self] at h
  rw [h]
  unfold jointVacancy vacancy
  have heq : deleteVertexEdges G (deleteVertexEdges G S u) u = deleteVertexEdges G S u := by
    ext e
    simp only [deleteVertexEdges,mem_filter]
    tauto
  rw [heq]

/-- The exchange inequality behind Claim 1 of Kahn–Kayll Lemma 8.1.
Choose the component outside that of `u` as a function of the union. -/
theorem jointVacancy_triangle_exchange (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (S : Finset G.edgeSet) (u v w : V)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    vacancy G a S u * jointVacancy G a S v w ≤
      jointVacancy G a S u v + jointVacancy G a S u w := by
  let Ω := ↥(matchings (edgeConflict G) S)
  let f := matchingPointMass G a S
  let wt (x : Ω × Ω) := f x.1*f x.2
  let Free (z : V) (x : Ω) := freeIn G x.val z
  let target (x : Ω) := Free u x ∧ (Free v x ∨ Free w x)
  let root (T : Finset G.edgeSet) := if (matchingUnionGraph G T).Reachable u v then w else v
  let cut (T : Finset G.edgeSet) := componentCut G T (root T)
  have hClosed (T : Finset G.edgeSet) := componentCut_conflict_closed G (root T) T
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ ht => ht.symm⟩
  let exch := matchingPairExchange hSymm S cut hClosed
  have hf (x : Ω) := matchingPointMass_nonneg G a ha S x
  have hxMass (x : Ω × Ω) : wt (exch x) = wt x := by
    unfold wt f matchingPointMass
    have h := matchingPairExchange_weight hSymm S cut hClosed a x
    dsimp only at h
    rw [← mul_div_mul_comm,← mul_div_mul_comm,h]
  have hMap (x : Ω × Ω) (h : Free u x.1 ∧ Free v x.2 ∧ Free w x.2) :
      target (exch x).1 ∧ True := by
    let A := x.1.val
    let B := x.2.val
    let H := matchingUnionGraph G (A∪B)
    let r := root (A∪B)
    have hAway : ¬ H.Reachable u r := by
      change ¬ H.Reachable u (if H.Reachable u v then w else v)
      by_cases hNear : H.Reachable u v
      · have hFar := third_endpoint_not_reachable H u v w huv huw hvw
          (fun z => (union_neighbors_le G x.1.property x.2.property z).1)
          ((union_neighbors_le G x.1.property x.2.property u).2 (Or.inl h.1))
          ((union_neighbors_le G x.1.property x.2.property v).2 (Or.inr h.2.1))
          ((union_neighbors_le G x.1.property x.2.property w).2 (Or.inr h.2.2)) hNear
        simpa only [ite_eq_left hNear] using hFar
      · simpa only [ite_eq_right hNear] using hNear
    have hRoot : Free r x.2 := by
      unfold r root
      split
      · exact h.2.2
      · exact h.2.1
    have hChoice : r = v ∨ r = w := by
      unfold r root
      split <;> simp
    have hAway' : ¬ H.Reachable r u := fun ht => hAway ht.symm
    have hNear : H.Reachable r r := Reachable.rfl
    have hU := freeIn_exchange_component G r A B u
    have hR := freeIn_exchange_component G r A B r
    dsimp only at hU hR
    rw [ite_eq_right hAway'] at hU
    rw [ite_eq_left hNear] at hR
    refine ⟨⟨hU.mpr h.1,?_⟩,trivial⟩
    have ht : Free r (exch x).1 := hR.mpr hRoot
    rcases hChoice with he | he
    · exact Or.inl (he ▸ ht)
    · exact Or.inr (he ▸ ht)
  have hTrans := eventMass_le_of_weight_preserving_perm wt
    (fun x => mul_nonneg (hf x.1) (hf x.2)) exch hxMass
    (fun x => Free u x.1 ∧ Free v x.2 ∧ Free w x.2) (fun x => target x.1 ∧ True) hMap
  have hStart : eventMass wt (fun x => Free u x.1 ∧ Free v x.2 ∧ Free w x.2) =
      vacancy G a S u * jointVacancy G a S v w :=
    (eventMass_pair f (Free u) (fun x => Free v x ∧ Free w x)).trans (by
      rw [show eventMass f (Free u) = _ from eventMass_free G a S u,
        show eventMass f (fun x => Free v x ∧ Free w x) = _ from eventMass_both_free G a S v w])
  have hEnd : eventMass wt (fun x => target x.1 ∧ True) = eventMass f target :=
    (eventMass_pair f target (fun _ => True)).trans (by rw [show eventMass f (fun _ => True) = 1 from
      matchingPointMass_total G a ha S,mul_one])
  rw [hStart,hEnd] at hTrans
  apply hTrans.trans
  rw [← eventMass_both_free G a S u v,← eventMass_both_free G a S u w]
  unfold eventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h₀ : Free u x <;> by_cases h₁ : Free v x <;> by_cases h₂ : Free w x <;>
    simp only [target,Free] at h₀ h₁ h₂ ⊢ <;> (simp [f,h₀,h₁,h₂] <;> exact hf x)

private theorem eventMass_or_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (P Q : Ω → Prop) :
    eventMass w (fun x => P x ∨ Q x) ≤ eventMass w P + eventMass w Q := by
  unfold eventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,hw x]

omit [Fintype V] in
/-- Split the event that one vertex is free according to whether the
other is free, matched within a prescribed set, or matched outside. -/
theorem vacancy_le_joint_add_inside_add_outside (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (ha : ∀ e, 0 ≤ a e) (S : Finset G.edgeSet) (W : Finset V) (x y : V) :
    let I := (incidentEdges G S y).filter fun e => oppositeEndpoint G e y ∈ W
    let O := (incidentEdges G S y).filter fun e => oppositeEndpoint G e y ∉ W
    vacancy G a S x ≤ jointVacancy G a S x y +
      (∑ e ∈ I, marginal (edgeConflict G) a S e) +
      eventMass (matchingPointMass G a S) (fun M => freeIn G M.val x ∧ ∃ e ∈ O, e ∈ M.val) := by
  intro I O
  let wt := matchingPointMass G a S
  have hw (M : ↥(matchings (edgeConflict G) S)) := matchingPointMass_nonneg G a ha S M
  let P (M : ↥(matchings (edgeConflict G) S)) := freeIn G M.val x
  let A (M : ↥(matchings (edgeConflict G) S)) := freeIn G M.val x ∧ freeIn G M.val y
  let B (M : ↥(matchings (edgeConflict G) S)) := ∃ e ∈ I, e ∈ M.val
  let C (M : ↥(matchings (edgeConflict G) S)) := freeIn G M.val x ∧ ∃ e ∈ O, e ∈ M.val
  have hStep : eventMass wt P ≤ eventMass wt (fun M => (A M ∨ B M) ∨ C M) := by
    apply eventMass_le_of_weight_preserving_perm wt hw (Equiv.refl _) (fun _ => rfl)
    intro M hFree
    by_cases hy : freeIn G M.val y
    · exact Or.inl (Or.inl ⟨hFree,hy⟩)
    · unfold freeIn at hy
      push Not at hy
      obtain ⟨e,he,hye⟩ := hy
      have heS := (mem_matchings.mp M.property).1 he
      have hInc : e ∈ incidentEdges G S y := mem_filter.mpr ⟨heS,hye⟩
      by_cases heW : oppositeEndpoint G e y ∈ W
      · exact Or.inl (Or.inr ⟨e,mem_filter.mpr ⟨hInc,heW⟩,he⟩)
      · exact Or.inr ⟨hFree,e,mem_filter.mpr ⟨hInc,heW⟩,he⟩
  have hIn : eventMass wt B = ∑ e ∈ I, marginal (edgeConflict G) a S e := by
    rw [show eventMass wt B = ∑ e ∈ I, eventMass wt (fun M => e ∈ M.val) from
      eventMass_disjoint_union wt I (fun e M => e ∈ M.val) (by
        intro M e he f hf hme hmf
        by_contra hn
        exact (mem_matchings.mp M.property).2 hme hmf hn
          ⟨y,(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp (mem_filter.mp hf).1).2⟩)]
    exact sum_congr rfl fun e _ => eventMass_matching_edge G a S e
  calc
    _ = eventMass wt P := (eventMass_free G a S x).symm
    _ ≤ _ := hStep
    _ ≤ eventMass wt (fun M => A M ∨ B M) + eventMass wt C := eventMass_or_le wt hw _ _
    _ ≤ (eventMass wt A + eventMass wt B) + eventMass wt C :=
      add_le_add (eventMass_or_le wt hw _ _) le_rfl
    _ = _ := by rw [show eventMass wt A = _ from eventMass_both_free G a S x y,hIn]

omit [Fintype V] in
/-- On a simple host there is at most one incident edge leading to
each prescribed opposite endpoint. -/
theorem internal_incident_card_le (G : SimpleGraph V) (S : Finset G.edgeSet)
    (y : V) (W : Finset V) :
    ((incidentEdges G S y).filter fun e => oppositeEndpoint G e y ∈ W).card ≤ W.card := by
  apply card_le_card_of_injOn (fun e => oppositeEndpoint G e y)
  · exact fun e he => (mem_filter.mp he).2
  · intro e he f hf h
    have he' : y ∈ e.val := (mem_filter.mp (mem_filter.mp he).1).2
    have hf' : y ∈ f.val := (mem_filter.mp (mem_filter.mp hf).1).2
    apply Subtype.ext
    have h' : Sym2.Mem.other he' = Sym2.Mem.other hf' := by
      simpa only [oppositeEndpoint,dite_eq_left he',dite_eq_left hf'] using h
    exact (Sym2.other_spec he').symm.trans ((congrArg (fun z => s(y,z)) h').trans (Sym2.other_spec hf'))

end Graph

end OverfullWork.Kahn
