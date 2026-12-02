module

public import OverfullWork.KahnUniformPriorities
public import OverfullWork.KahnPriorityConcentration

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]
variable {n : ℕ} {A : Fin n → Type*} [∀ j, Fintype (A j)]

/-- The edges of a fixed finite host assigned to a color in a tie
outcome. -/
noncomputable def assignedEdges {C : Type*} [DecidableEq C] (G : SimpleGraph V) (S : Finset G.edgeSet)
    (t : ↥S → Option C) (j : C) : Finset G.edgeSet :=
  (univ.filter fun e : ↥S => t e = some j).map (Function.Embedding.subtype _)

omit [DecidableEq V] in
theorem mem_assignedEdges {C : Type*} [DecidableEq C] (G : SimpleGraph V) (S : Finset G.edgeSet)
    (t : ↥S → Option C) (j : C) (e : G.edgeSet) :
    e ∈ assignedEdges G S t j ↔ ∃ he : e ∈ S, t ⟨e,he⟩ = some j := by
  simp only [assignedEdges,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨e',he'⟩,ht,rfl⟩
    exact ⟨he',ht⟩
  · rintro ⟨he,ht⟩
    exact ⟨⟨e,he⟩,ht,rfl⟩

/-- Kahn's sum of truncated marginals, written directly in terms of
the sampled matchings and the edge assignments. -/
noncomputable def uniformTruncatedMarginalMass (G : SimpleGraph V) (S : Finset G.edgeSet)
    (Q : Finset (Fin n)) (U M : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (r : ℕ) (e : G.edgeSet) (v : V) (t : ↥S → Option (Fin n)) : ℝ :=
  ∑ j ∈ Q, truncatedMarginal G (a j) r
    (filteredRoundSupport G (U j) (univ.biUnion M) (blockedBy G (assignedEdges G S t j))) e v

/-- On a fixed score grid, encoding the strict-priority round by its
assignment vector preserves the truncated statistic pointwise. -/
theorem uniformTruncatedMarginalMass_eq_priority {P : Type*} [LinearOrder P]
    (G : SimpleGraph V) (S : Finset G.edgeSet) (Q : Finset (Fin n))
    (U M : Fin n → Finset G.edgeSet) (hM : ∀ j, M j ⊆ S) (a : Fin n → G.edgeSet → ℝ)
    (score : Fin n → G.edgeSet → P) (r : ℕ) (e : G.edgeSet) (v : V) :
    uniformTruncatedMarginalMass G S Q U M a r e v
      (fun f => rankAssignment (univ.filter fun j => f.val ∈ M j) (fun j => score j f.val)) =
      roundTruncatedMarginalMass G Q univ U M a score r e v := by
  unfold uniformTruncatedMarginalMass roundTruncatedMarginalMass
  apply sum_congr rfl
  intro j _
  have hEq : assignedEdges G S
      (fun f => rankAssignment (univ.filter fun j => f.val ∈ M j) (fun j => score j f.val)) j =
      priorityAssigned G univ M score j := by
    ext f
    rw [mem_assignedEdges]
    constructor
    · rintro ⟨hf,h⟩
      exact (priorityAssigned_iff_rankAssignment G univ M score j (mem_univ _) f).mpr h
    · intro h
      exact ⟨hM j (priorityAssigned_subset_sample G univ M score j h),
        (priorityAssigned_iff_rankAssignment G univ M score j (mem_univ _) f).mp h⟩
  rw [hEq]


/-- Equations (52) and (53) under the exact uniform assignment law.
The sample law is an arbitrary finite product whose coordinates
satisfy the matching, activity, mass and survival bounds. -/
theorem uniform_round_edge_concentration
    (G : SimpleGraph V) (S : Finset G.edgeSet) (U : Fin n → Finset G.edgeSet)
    (a : Fin n → G.edgeSet → ℝ)
    (sample : ∀ j, A j → Finset G.edgeSet) (q : ∀ j, A j → ℝ) (z : ∀ j, A j)
    (r m : ℕ) (e : G.edgeSet) (v : V) (hv : v ∈ e.val)
    (K L B D : ℝ) (hK : 0 < K) (hL : 0 ≤ L) (hB : 0 ≤ B) (hD : 0 < D)
    (hDegree : ∀ u, residualDegree G S u ≤ D) (hm : (m:ℝ) ≤ L*D)
    (hU : ∀ j, U j ⊆ S) (ha : ∀ j f, 0 ≤ a j f ∧ a j f ≤ K/D)
    (he : ∀ j : Fin n, j.val < m → e ∈ U j)
    (hSample : ∀ j b, sample j b ∈ matchings (edgeConflict G) (U j))
    (hSurvive : ∀ j b, e ∉ sample j b)
    (hEmpty : ∀ j : Fin n, m ≤ j.val → sample j (z j) = ∅)
    (hq : ∀ j b, 0 ≤ q j b) (hNorm : ∀ j, ∑ b, q j b = 1)
    (hMass : ∀ f, (∑ j ∈ univ.filter (fun j : Fin n => m ≤ j.val),
      ∑ b, if f ∈ sample j b then q j b else 0) ≤ B) :
    let Q := univ.filter (fun j : Fin n => j.val < m)
    let s := fun (x : ∀ j, A j) (f : ↥S) => univ.filter fun j => f.val ∈ sample j (x j)
    let X := fun (x : ∀ j, A j) =>
      uniformTruncatedMarginalMass G S Q U (fun j => sample j (x j)) a r e v
    let w := fun (x : ∀ j, A j) => ∏ j, q j (x j)
    let C := priorityRoundMomentConstant K L B r
    let μ := uniformRoundMean w s X
    (∀ η, |η| ≤ D/C →
      uniformRoundMean w s (fun x t => Real.exp (η*(X x t-μ))) ≤ Real.exp (C*η^2/D)) ∧
    ∀ β, 0 ≤ β → β ≤ 2 →
      uniformRoundMean w s (fun x t => if β ≤ |X x t-μ| then 1 else 0) ≤
        2*Real.exp (-β^2*D/(4*C)) := by
  intro Q s X w C μ
  have hw (x : ∀ j, A j) : 0 ≤ w x := prod_nonneg fun j _ => hq j (x j)
  have hwNorm : ∑ x, w x = 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum q]
    simp only [hNorm,prod_const_one]
  have hMoment : ∀ η, |η| ≤ D/C →
      uniformRoundMean w s (fun x t => Real.exp (η*(X x t-μ))) ≤ Real.exp (C*η^2/D) := by
    intro η hη
    apply uniformRound_centered_moment_le w s X hw hwNorm η _
    intro N hN
    let q' (j : Fin n) (t : A j × (↥S → Fin N)) := q j t.1 * ∏ _i : ↥S, (1/(N:ℝ))
    let sample' (j : Fin n) (t : A j × (↥S → Fin N)) := sample j t.1
    let zeroRank : Fin N := ⟨0,hN⟩
    let score' (_j : Fin n) (t : A _j × (↥S → Fin N)) (d : G.edgeSet) : Fin N :=
      if hd : d ∈ S then t.2 ⟨d,hd⟩ else zeroRank
    let z' (j : Fin n) : A j × (↥S → Fin N) := (z j,fun _ => zeroRank)
    have hRanks : (∑ _t : ↥S → Fin N, ∏ _i : ↥S, (1/(N:ℝ))) = 1 := uniformRankMass_sum N hN
    have hq' (j : Fin n) (t : A j × (↥S → Fin N)) : 0 ≤ q' j t :=
      mul_nonneg (hq j t.1) (prod_nonneg fun _ _ => by positivity)
    have hPush (j : Fin n) (W : A j → ℝ) :
        (∑ t : A j × (↥S → Fin N), q' j t * W t.1) = ∑ t : A j, q j t*W t := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro b _
      have hTerm (t : ↥S → Fin N) : q' j (b,t)*W b =
          (q j b*W b)*(∏ _i : ↥S, (1/(N:ℝ))) := by dsimp only [q']; ring
      simp_rw [hTerm]
      rw [← mul_sum,hRanks,mul_one]
    have hNorm' (j : Fin n) : ∑ t, q' j t = 1 := by
      simpa only [mul_one,hNorm] using hPush j (fun _ => 1)
    have hMass' (d : G.edgeSet) :
        (∑ j ∈ univ.filter (fun j : Fin n => m ≤ j.val),
          ∑ t, if d ∈ sample' j t then q' j t else 0) ≤ B := by
      refine (Eq.le ?_).trans (hMass d)
      apply sum_congr rfl
      intro j _
      have hTerm (t : A j × (↥S → Fin N)) : (if d ∈ sample' j t then q' j t else 0) =
          q' j t*(if d ∈ sample j t.1 then 1 else 0) := by
        by_cases h : d ∈ sample j t.1 <;> simp [sample',h]
      simp_rw [hTerm]
      rw [hPush j (fun t => if d ∈ sample j t then 1 else 0)]
      simp_rw [mul_ite,mul_one,mul_zero]
    let X' := fun (x : ∀ j, A j × (↥S → Fin N)) =>
      roundTruncatedMarginalMass G Q univ U (fun j => sample' j (x j)) a (fun j => score' j (x j)) r e v
    have hX (x : ∀ j, A j × (↥S → Fin N)) :
        X (fun j => (x j).1) (fun f => rankAssignment (s (fun j => (x j).1) f) (fun j => (x j).2 f)) = X' x := by
      have hScore (f : ↥S) (j : Fin n) : score' j (x j) f.val = (x j).2 f := by
        simp only [score',dite_eq_left f.prop]
      have hM (j : Fin n) : sample j (x j).1 ⊆ S := (mem_matchings.mp (hSample j (x j).1)).1.trans (hU j)
      simpa only [X,X',s,sample',hScore] using
        uniformTruncatedMarginalMass_eq_priority G S Q U (fun j => sample j (x j).1) hM a
          (fun j => score' j (x j)) r e v
    have hMap (F : ℝ → ℝ) :
        gridRoundMean w s N (fun x t => F (X x t)) = productMean q' (fun x => F (X' x)) := by
      rw [gridRoundMean_eq_product_colors]
      simp_rw [hX]
      rfl
    have hMean : gridRoundMean w s N X = productMean q' X' := hMap id
    rw [hMean,hMap (fun t => Real.exp (η*(t-productMean q' X')))]
    exact (priority_round_edge_concentration G S U a sample' score' q' z' r m e v hv K L B D
      hK hL hB hD hDegree hm hU ha he (fun j t => hSample j t.1) (fun j t => hSurvive j t.1)
      (fun j hj => hEmpty j hj) hq' hNorm' hMass').1 η hη
  refine ⟨hMoment,?_⟩
  intro β hβ hβ₂
  let Ω := (∀ j, A j) × (↥S → Option (Fin n))
  let ρ (y : Ω) := w y.1 * ∏ f, uniformAssignmentMass (s y.1 f) (y.2 f)
  let Y (y : Ω) := X y.1 y.2-μ
  have hSum (F : ℝ → ℝ) : (∑ y : Ω, ρ y*F (Y y)) = uniformRoundMean w s (fun x t => F (X x t-μ)) := by
    rw [Fintype.sum_prod_type]
    unfold uniformRoundMean productMean
    simp_rw [mul_sum]
    simp only [ρ,Y,mul_assoc]
  have hρ (y : Ω) : 0 ≤ ρ y := by
    refine mul_nonneg (hw y.1) (prod_nonneg fun f _ => ?_)
    cases y.2 f <;> simp only [uniformAssignmentMass] <;> split <;> positivity
  have hC : 0 < C := priorityRoundMomentConstant_pos K L B r hK hL
  have hRange : β ≤ (D/C)*(2*C/D) := by
    rw [show (D/C)*(2*C/D) = 2 by field_simp]
    exact hβ₂
  have hTail := two_sided_tail_of_exp_moment ρ Y hρ (D/C) (2*C/D) β
    (by positivity) hβ hRange (by
      intro η hη
      rw [hSum (fun t => Real.exp (η*t)),show η^2*(2*C/D)/2 = C*η^2/D by ring]
      exact hMoment η hη)
  rw [show -β^2/(2*(2*C/D)) = -β^2*D/(4*C) by field_simp; norm_num] at hTail
  rw [← hSum (fun t => if β ≤ |t| then 1 else 0)]
  simpa only [mul_ite,mul_one,mul_zero] using hTail

end OverfullWork.Kahn
