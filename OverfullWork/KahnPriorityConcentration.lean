module

public import OverfullWork.KahnPriorityRound
import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V P : Type*} [DecidableEq V] [LinearOrder P]
  {n : ℕ} {A : Fin n → Type*} [∀ j, Fintype (A j)]

/-- A constant in the centered moment and tail estimates, independent
of the number of priority values. -/
noncomputable def priorityRoundMomentConstant (K L B : ℝ) (r : ℕ) : ℝ :=
  let g := ∑ t ∈ range (r+1), K^t
  let c := K*(1+4*(1+K*L)*g)
  let f := 2*K*B*(1+K*L)*g
  max c (2*c*(L*c+f))

theorem priorityRoundMomentConstant_pos (K L B : ℝ) (r : ℕ)
    (hK : 0 < K) (hL : 0 ≤ L) : 0 < priorityRoundMomentConstant K L B r := by
  unfold priorityRoundMomentConstant
  exact (mul_pos hK (by positivity)).trans_le (le_max_left _ _)

/-- Equations (52) and (53) for the ordered priority round on a
finite product of color states. The query belongs to the support of
each of the first `m` colors and survives every sampled state.
Late colors may be compared to their empty matching. -/
theorem priority_round_edge_concentration
    (G : SimpleGraph V) (S : Finset G.edgeSet) (U : Fin n → Finset G.edgeSet)
    (a : Fin n → G.edgeSet → ℝ)
    (sample : ∀ j, A j → Finset G.edgeSet) (score : ∀ j, A j → G.edgeSet → P)
    (q : ∀ j, A j → ℝ) (z : ∀ j, A j)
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
    let X := fun (x : ∀ j, A j) =>
      roundTruncatedMarginalMass G Q univ U (fun j => sample j (x j)) a (fun j => score j (x j)) r e v
    let C := priorityRoundMomentConstant K L B r
    (∀ η, |η| ≤ D/C →
      productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤ Real.exp (C*η^2/D)) ∧
    ∀ β, 0 ≤ β → β ≤ 2 →
      (∑ x, if β ≤ |X x-productMean q X| then ∏ j, q j (x j) else 0) ≤
        2*Real.exp (-β^2*D/(4*C)) := by
  intro Q X C
  let g := ∑ t ∈ range (r+1), K^t
  let c := K*(1+4*(1+K*L)*g)
  let f := 2*K*B*(1+K*L)*g
  let k := K/D
  let J := univ.filter (fun j : Fin n => m ≤ j.val)
  let T (x : ∀ j, A j) := Q.biUnion
    (priorityAssigned G Q (fun j => sample j (x j)) (fun j => score j (x j)))
  let w := oppositeEndpoint G e v
  let VCost (x : ∀ j, A j) (M : Finset G.edgeSet) (u : V) :=
    ((incidentEdges G (T x ∩ M) u).card:ℝ)
  let ECost (M : Finset G.edgeSet) (d : G.edgeSet) := if d ∈ M then (Q.card:ℝ) else 0
  let I (x : ∀ j, A j) (M S' : Finset G.edgeSet) (u : V) :=
    vertexEdgeInfluence G (fun _ => k) (VCost x M) (ECost M) r S' u
  let b (x : ∀ j, A j) (j : Fin n) (t : A j) :=
    if j.val < m then c/D else k*(I x (sample j t) S v + I x (sample j t) (deleteVertexEdges G S v) w)
  have hk : 0 ≤ k := (div_pos hK hD).le
  have hg : 0 ≤ g := sum_nonneg fun i _ => pow_nonneg hK.le i
  have hc : 0 < c := by
    dsimp only [c]
    exact mul_pos hK (by positivity)
  have hC : 0 < C := priorityRoundMomentConstant_pos K L B r hK hL
  have hCapS : IncidentActivityBound G (fun _ => k) S K :=
    incidentActivityBound_of_round_caps G _ S K D hK.le hD (fun _ _ => le_rfl) hDegree
  have hCapV := incidentActivityBound_delete G (fun _ => k) (fun _ => hk) S K hCapS v
  have hMatch (j : Fin n) (t : A j) : sample j t ∈ matchings (edgeConflict G) S :=
    mem_matchings.mpr ⟨(mem_matchings.mp (hSample j t)).1.trans (hU j),(mem_matchings.mp (hSample j t)).2⟩
  have hCard : (Q.card:ℝ) ≤ m := by
    exact_mod_cast (show Q.card ≤ m from (Fin.card_filter_val_lt (n := n) (m := m)).trans_le (min_le_right _ _))
  have hCardD : (Q.card:ℝ) ≤ L*D := hCard.trans hm
  have hCardMul : k*Q.card ≤ K*L := by
    have h := mul_le_mul_of_nonneg_left hCardD hk
    have hEq : k*(L*D) = K*L := by dsimp [k]; field_simp
    exact h.trans_eq hEq
  have hTSub (x : ∀ j, A j) : T x ⊆ S := by
    intro d hd
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hd
    exact (mem_matchings.mp (hMatch j (x j))).1
      (priorityAssigned_subset_sample G Q (fun i => sample i (x i)) (fun i => score i (x i)) j h)
  have hTdeg (x : ∀ j, A j) (u : V) : ((incidentEdges G (T x) u).card:ℝ) ≤ D := by
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hTSub x)))).trans (hDegree u)
  have hEarlyBound (S' T' M : Finset G.edgeSet) (hCap : IncidentActivityBound G (fun _ => k) S' K)
      (hM : ∀ u, (incidentEdges G M u).card ≤ 2) (u : V) :
      vertexEdgeInfluence G (fun _ => k) (fun i => ((incidentEdges G (T' ∩ M) i).card:ℝ))
        (fun d => if d ∈ M then (Q.card:ℝ) else 0) r S' u ≤ (2*(1+K*L))*g := by
    refine (aggregate_early_influence_le G S' T' M k K Q.card hk hK.le (by positivity)
      hCap hM r u).trans ?_
    have h := mul_le_mul_of_nonneg_right hCardMul hg
    nlinarith only [h]
  have hCombine (y t : ℝ) (hy : y ≤ (2*(1+K*L))*g) (ht : t ≤ (2*(1+K*L))*g) :
      k+k*(y+t) ≤ c/D := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hy ht) hk
    have hcEq : c/D = k+k*((2*(1+K*L))*g+(2*(1+K*L))*g) := by
      dsimp only [c,k]
      ring
    rw [hcEq]
    exact add_le_add le_rfl h
  have hCosts : ∀ x j t, 0 ≤ b x j t ∧ b x j t ≤ c/D := by
    intro x j t
    by_cases hj : j.val < m
    · simp only [b,hj,ite_true]
      exact ⟨(div_pos hc hD).le,le_rfl⟩
    · have hM (u : V) : (incidentEdges G (sample j t) u).card ≤ 2 :=
        (matching_one_incident G S _ (hMatch j t) u).trans (by decide)
      have hV (u : V) : 0 ≤ VCost x (sample j t) u := Nat.cast_nonneg _
      have hE (d : G.edgeSet) : 0 ≤ ECost (sample j t) d := by
        unfold ECost
        split <;> positivity
      have hNonneg (S' : Finset G.edgeSet) (u : V) : 0 ≤ I x (sample j t) S' u :=
        vertexEdgeInfluence_nonneg G _ _ _ (fun _ => hk) hV hE r S' u
      simp only [b,hj,ite_false]
      exact ⟨mul_nonneg hk (add_nonneg (hNonneg _ _) (hNonneg _ _)),
        (le_add_of_nonneg_left hk).trans (hCombine _ _ (hEarlyBound S (T x) _ hCapS hM v)
          (hEarlyBound _ (T x) _ hCapV hM w))⟩
  have hPrefix : ∀ j x y, (∀ i, i < j → x i = y i) → b x j = b y j := by
    intro j x y hxy
    funext t
    by_cases hj : j.val < m
    · simp [b,hj]
    · have hT : T x = T y := by
        apply biUnion_congr rfl
        intro i hi
        have hlt (u : Fin n) (hu : u ∈ Q) : u < j :=
          (mem_filter.mp hu).2.trans_le (Nat.le_of_not_gt hj)
        ext d
        simp only [priorityAssigned,mem_filter,hxy i (hlt i hi)]
        have hSame := fun u hu => hxy u (hlt u hu)
        constructor <;> intro hh
        · refine ⟨hh.1,fun u hu hu' h => ?_⟩
          simpa only [hSame u hu] using hh.2 u hu hu' (by simpa only [hSame u hu] using h)
        · refine ⟨hh.1,fun u hu hu' h => ?_⟩
          simpa only [hSame u hu] using hh.2 u hu hu' (by simpa only [hSame u hu] using h)
      simp [b,hj,I,VCost,hT]
  have hChange : ∀ j (x y : ∀ i, A i), x j = z j → (∀ i, i ≠ j → x i = y i) →
      |X y-X x| ≤ b x j (y j) := by
    intro j x y hx hDifferent
    let M := fun i => sample i (x i)
    let N := fun i => sample i (y i)
    let p := fun i => score i (x i)
    let p' := fun i => score i (y i)
    let T' := (Q.erase j).biUnion (priorityAssigned G (univ.erase j) M p)
    let L' := M j ∪ N j
    let dV (u : V) := ((incidentEdges G (T' ∩ L') u).card:ℝ)
    let dE (d : G.edgeSet) := if d ∈ L' then ((Q.erase j).card:ℝ) else 0
    have hNo (R : Fin n → Finset G.edgeSet) (h : ∀ i, e ∉ R i) : e ∉ univ.biUnion R := by
      intro he'
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he'
      exact h i hi
    have hChange' := roundTruncatedMarginalMass_resample_le G Q univ (subset_univ _) j (mem_univ _) S U
      M N a (fun _ => k) (fun _ => hk) (fun i _ d => (ha i d).1) (fun i _ d => (ha i d).2)
      (fun i _ => hU i) p p' (fun i hi => by simp [M,N,hDifferent i hi])
      (fun i hi => by simp [p,p',hDifferent i hi]) r e v hv
      (fun i hi => he i (mem_filter.mp hi).2)
      (hNo M (fun i => hSurvive i (x i))) (hNo N (fun i => hSurvive i (y i)))
    change |X x-X y| ≤ (if j ∈ Q then k else 0)+k*(
      vertexEdgeInfluence G (fun _ => k) dV dE r S v+
      vertexEdgeInfluence G (fun _ => k) dV dE r (deleteVertexEdges G S v) w) at hChange'
    rw [abs_sub_comm]
    refine hChange'.trans ?_
    by_cases hj : j.val < m
    · have hjQ : j ∈ Q := mem_filter.mpr ⟨mem_univ _,hj⟩
      have hL' (u : V) := incidentEdges_union_matchings_card_le_two G S (M j) (N j)
        (hMatch j (x j)) (hMatch j (y j)) u
      have hStep (S' : Finset G.edgeSet) (u : V) :
          vertexEdgeInfluence G (fun _ => k) dV dE r S' u ≤
            vertexEdgeInfluence G (fun _ => k) dV (fun d => if d ∈ L' then (Q.card:ℝ) else 0) r S' u := by
        apply vertexEdgeInfluence_mono G _ _ _ _ _ (fun _ => hk) (fun _ => le_rfl) _ _ _ r S' S' Subset.rfl u
        · intro d
          dsimp only [dE]
          split
          · exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
          · exact le_rfl
        · intro u
          exact Nat.cast_nonneg _
        · intro d
          split <;> positivity
      simp only [hjQ,b,hj,ite_true]
      exact hCombine _ _ ((hStep S v).trans (hEarlyBound S T' L' hCapS hL' v))
        ((hStep _ w).trans (hEarlyBound _ T' L' hCapV hL' w))
    · have hjQ : j ∉ Q := fun h => hj (mem_filter.mp h).2
      have hL' : L' = sample j (y j) := by simp [L',M,N,hx,hEmpty j (Nat.le_of_not_gt hj)]
      have hT' : T' ⊆ T x := by
        dsimp only [T',T]
        rw [erase_eq_of_notMem hjQ]
        exact priorityAssigned_biUnion_early G Q univ M p (subset_univ _) j hjQ
      have hStep (S' : Finset G.edgeSet) (u : V) :
          vertexEdgeInfluence G (fun _ => k) dV dE r S' u ≤ I x (sample j (y j)) S' u := by
        apply vertexEdgeInfluence_mono G _ _ _ _ _ (fun _ => hk) _ _ _ _ r S' S' Subset.rfl u
        · intro u
          dsimp only [dV,VCost]
          rw [hL']
          exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (inter_subset_inter hT' Subset.rfl)))
        · intro d
          simp [dE,ECost,hL',erase_eq_of_notMem hjQ]
        · intro u
          exact Nat.cast_nonneg _
        · intro d
          unfold ECost
          split <;> positivity
      simp only [hjQ,b,hj,ite_false,zero_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (hStep _ _) (hStep _ _)) hk
  have hBudget (x : ∀ j, A j) : (∑ j, ∑ t, q j t*b x j t) ≤ L*c+f := by
    have hQ : (∑ j ∈ Q, ∑ t, q j t*b x j t) ≤ L*c := by
      have hTerm (j : Fin n) (hj : j ∈ Q) : (∑ t, q j t*b x j t) = c/D := by
        simp only [b,(mem_filter.mp hj).2,ite_true,← sum_mul,hNorm,one_mul]
      rw [sum_congr rfl hTerm,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hCardD (div_pos hc hD).le).trans_eq (by field_simp)
    have hLate (S' : Finset G.edgeSet) (u : V) (hCap : IncidentActivityBound G (fun _ => k) S' K) :
        (∑ j ∈ J, ∑ t, q j t*I x (sample j t) S' u) ≤ (B*(D+K*Q.card))*g :=
      aggregate_late_mean_influence_le G J q hq sample S' (T x) k K Q.card D B hk hK.le
        (Nat.cast_nonneg _) hD.le hB hCap (hTdeg x) hMass r u
    have hJ : (∑ j ∈ J, ∑ t, q j t*b x j t) ≤ f := by
      have hTerm (j : Fin n) (hj : j ∈ J) :
          (∑ t, q j t*b x j t) =
          k*((∑ t, q j t*I x (sample j t) S v)+
             ∑ t, q j t*I x (sample j t) (deleteVertexEdges G S v) w) := by
        have hj' : ¬ j.val < m := Nat.not_lt.mpr (mem_filter.mp hj).2
        simp only [b,hj',ite_false]
        simp_rw [mul_left_comm (q j _),mul_add,sum_add_distrib,← mul_sum]
      rw [sum_congr rfl hTerm,← mul_sum,sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add (hLate S v hCapS) (hLate _ w hCapV)) hk).trans ?_
      have hCardK : K*Q.card ≤ K*(L*D) := mul_le_mul_of_nonneg_left hCardD hK.le
      have hPay := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl D) hCardK) hB) hg) hk
      have hEq : f = 2*(k*(B*(D+K*(L*D))*g)) := by dsimp only [k,f]; field_simp
      rw [hEq]
      nlinarith only [hPay]
    have hComp : J = univ \ Q := by ext j; simp [J,Q]
    have hTotal := sum_sdiff (s₁ := Q) (f := fun j => ∑ t, q j t*b x j t) (subset_univ Q)
    rw [← hComp] at hTotal
    rw [← hTotal]
    linarith only [hJ,hQ]
  have hMoment : ∀ η, |η| ≤ D/C →
      productMean q (fun x => Real.exp (η*(X x-productMean q X))) ≤ Real.exp (C*η^2/D) := by
    intro η hη
    have hRange : |η| * (c/D) ≤ 1 := by
      calc
        _ ≤ (D/C)*(c/D) := mul_le_mul_of_nonneg_right hη (div_pos hc hD).le
        _ = c/C := by field_simp
        _ ≤ 1 := (div_le_one hC).mpr (le_max_left _ _)
    have hAdaptive := fin_product_adaptive_exp_moment_le q b z (fun _ => c/D) X η ((c/D)*(L*c+f))
      hq hNorm hCosts (fun _ => hRange) hPrefix hChange (fun x => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hBudget x) (div_pos hc hD).le)
    refine hAdaptive.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right (le_max_right c (2*c*(L*c+f))) (sq_nonneg η)
    have h' := div_le_div_of_nonneg_right h hD.le
    calc
      _ = (2*c*(L*c+f))*η^2/D := by ring
      _ ≤ _ := h'
  exact ⟨hMoment,fun β hβ hβ₂ => edge_marginal_tail_of_moment q X D C β hq hD hC hβ hβ₂ hMoment⟩

end OverfullWork.Kahn
