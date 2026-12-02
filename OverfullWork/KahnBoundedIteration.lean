module

public import OverfullWork.KahnRoundTolerances

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u

/-- The bounded-list iteration starts with activity cap `K/T`. At each
step the residual scale is comparable to `T` and lists only shrink. -/
theorem simple_list_colouring_of_bounded_lists (K P : ℝ) (hK : 0 < K) (hP : 0 ≤ P) :
    ∃ T₀ > (0:ℝ),
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (p : ℕ)
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L : G.edgeSet → Finset (Fin p)) (activity : Fin p → G.edgeSet → ℝ) (T : ℝ),
        T₀ ≤ T → (G.maxDegree : ℝ) ≤ T →
        (∀ v, residualDegree G univ v ≤ T) →
        (∀ e, ((L e).card : ℝ) ≤ P*T) →
        (∀ e c, c ∈ L e → 0 < activity c e ∧ activity c e ≤ K/T) →
        (∀ e, marginalMass G univ L activity e = 1) →
        ∃ D : G.lineGraph.Coloring (Fin p), ∀ e : G.edgeSet, D e ∈ L e := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log (4*K)+1)
  have hSmall : 4*K*Real.exp (-(n:ℝ)) < Real.exp (-1) := by
    rw [← Real.exp_log (show 0 < 4*K by positivity), ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  let Q := Real.exp (n:ℝ)
  have hQ : 0 < Q := Real.exp_pos _
  have hParam (ζ : ℝ) (hζ : 0 < ζ) :=
    bounded_multiplicative_round.{u} (2*K) (P*Q) Q ζ (by positivity) (mul_nonneg hP hQ.le) hQ.le hζ
  let ξ (ζ : ℝ) : ℝ := if h : 0 < ζ then (hParam ζ h).choose else 1
  have hParam' (ζ : ℝ) (hζ : 0 < ζ) := (hParam ζ hζ).choose_spec
  let threshold (ζ : ℝ) : ℝ := if h : 0 < ζ then (hParam' ζ h).2.choose else 1
  have hξ (ζ : ℝ) (hζ : 0 < ζ) : 0 < ξ ζ := by
    simpa only [ξ,dite_eq_left hζ] using (hParam' ζ hζ).1
  have hThreshold (ζ : ℝ) (hζ : 0 < ζ) : 0 < threshold ζ := by
    simpa only [threshold,dite_eq_left hζ] using (hParam' ζ hζ).2.choose_spec.1
  obtain ⟨T₀,hT₀,ε,hε,hεNext,hSchedule⟩ := exists_iteration_schedule_at ξ threshold hξ hThreshold n
  refine ⟨T₀,hT₀,?_⟩
  intro V _ _ p G _ L activity T hT hAmbient hDegree hList hActivity hInit
  have hTpos := hT₀.trans_le hT
  obtain ⟨B,hStart,hEnd,hB,hLower,hStep⟩ := hSchedule T hT
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ ⟨v,he,hf⟩ => ⟨v,hf,he⟩⟩
  let a (j : Fin p) := paddedActivity G (univ.filter fun e => j ∈ L e) (activity j) (K/T)
  have haPos (j : Fin p) (e : G.edgeSet) : 0 < a j e :=
    paddedActivity_pos G _ (activity j) (K/T) (div_pos hK hTpos)
      (fun f hf => (hActivity f j (mem_filter.mp hf).2).1) e
  have haEq (j : Fin p) (e : G.edgeSet) (hj : j ∈ L e) : a j e = activity j e := by
    unfold a paddedActivity
    have h : e ∈ (univ.filter fun f : G.edgeSet => j ∈ L f) := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [ite_eq_left h]
  have hInit' (e : G.edgeSet) : marginalMass G univ L a e = 1 := by
    rw [← hInit e]
    unfold marginalMass
    apply sum_congr rfl
    intro j _
    exact marginal_congr_support (fun f hf => haEq j f (mem_filter.mp hf).2) e
  have hIterate (r : ℕ) (hr : r ≤ n) (U : Finset G.edgeSet) (A : G.edgeSet → Finset (Fin p))
      (hD : ∀ v, residualDegree G U v ≤ B r)
      (hSub : ∀ e, A e ⊆ L e)
      (hMass : ∀ e ∈ U, Real.exp (-(ε r)) < marginalMass G U A a e ∧
        marginalMass G U A a e < Real.exp (ε r)) :
      ∃ d : G.edgeSet → Option (Fin p),
        (∀ e ∈ U, ∃ c ∈ A e, d e = some c) ∧
        ∀ e ∈ U, ∀ f ∈ U, e ≠ f → edgeConflict G e f → d e ≠ d f := by
    induction r generalizing U A with
    | zero =>
      apply greedy_list_colouring (edgeConflict G) hSymm U A
      refine residual_lists_exceed_conflicts (edgeConflict G) hSymm U A
        a (fun c e => (haPos c e).le) n K T hK hTpos hSmall ?_ ?_ ?_
      · intro e _
        have hConf := simple_residual_conflict_bound G U (B 0) hD e
        rw [hEnd] at hConf
        have hEq : (U.erase e).filter (edgeConflict G e) =
            (U.erase e).filter (fun f => ∃ v : V, v ∈ e.val ∧ v ∈ f.val) := by
          ext f
          simp only [mem_filter,edgeConflict]
        rw [hEq]
        linarith only [hConf]
      · intro e _ c hc
        rw [haEq c e (hSub e hc)]
        exact (hActivity e c (hSub e hc)).2
      · intro e he
        exact (Real.exp_le_exp.mpr (neg_le_neg (hε 0).2)).trans (hMass e he).1.le
    | succ r ih =>
      have hR : r < n := by omega
      have hζ := (hε r).1
      have hChoose := (hParam' (ε r) hζ).2.choose_spec.2
      have hAllowed : K/T ≤ (2*K)/B (r+1) := by
        apply (div_le_div_iff₀ hTpos (hB (r+1)).1).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (hB (r+1)).2 hK.le]
      have hIn (e : G.edgeSet) (he : e ∈ U) :
          Real.exp (-(ξ (ε r))) < marginalMass G U A a e ∧
          marginalMass G U A a e < Real.exp (ξ (ε r)) :=
        ⟨(Real.exp_lt_exp.mpr (neg_lt_neg (hεNext r))).trans (hMass e he).1,
          (hMass e he).2.trans (Real.exp_lt_exp.mpr (hεNext r))⟩
      have hStepAt := hStep r hR
      have hTolEq : ξ (ε r) = (hParam (ε r) hζ).choose := dite_eq_left hζ
      have hThresholdEq : threshold (ε r) = (hParam' (ε r) hζ).2.choose := dite_eq_left hζ
      rw [hTolEq] at hIn hStepAt
      rw [hThresholdEq] at hStepAt
      have hLists (f : G.edgeSet) (_ : f ∈ U) : ((A f).card : ℝ) ≤ (P*Q)*B (r+1) := by
        calc
          _ ≤ ((L f).card : ℝ) := Nat.cast_le.mpr (card_le_card (hSub f))
          _ ≤ P*T := hList f
          _ ≤ P*(Q*B (r+1)) := mul_le_mul_of_nonneg_left (hLower _) hP
          _ = _ := by ring
      have hCap (c : Fin p) (e : G.edgeSet) (_ : e ∈ U) (hc : c ∈ A e) :
          0 < a c e ∧ a c e ≤ (2*K)/B (r+1) := by
        rw [haEq c e (hSub e hc)]
        exact ⟨(hActivity e c (hSub e hc)).1,(hActivity e c (hSub e hc)).2.trans hAllowed⟩
      obtain ⟨F,hF,hAfterDegree,hAfterMass⟩ :=
        hChoose V p G U A a (B (r+1)) G.maxDegree hStepAt.1
          (hAmbient.trans (hLower _)) G.degree_le_maxDegree hD hLists hCap hIn
      have hNextSub (e : G.edgeSet) : listsAfterRound (edgeConflict G) A F e ⊆ L e := by
        intro c hc
        simp only [listsAfterRound,mem_filter] at hc
        exact hSub e hc.1
      obtain ⟨d,hd,hProper⟩ := ih (by omega) _ _
        (fun v => (hAfterDegree v).trans hStepAt.2) hNextSub hAfterMass
      exact glue_matching_round (edgeConflict G) hSymm U A F hF d hd hProper
  have hInitialMass (e : G.edgeSet) (_ : e ∈ (univ : Finset G.edgeSet)) :
      Real.exp (-(ε n)) < marginalMass G univ L a e ∧
        marginalMass G univ L a e < Real.exp (ε n) := by
    rw [hInit' e,← Real.exp_zero]
    exact ⟨Real.exp_lt_exp.mpr (neg_lt_zero.mpr (hε n).1),Real.exp_lt_exp.mpr (hε n).1⟩
  obtain ⟨d,hd,hProper⟩ := hIterate n le_rfl univ L (fun v => (hDegree v).trans hStart)
    (fun _ => Subset.rfl) hInitialMass
  exact simple_list_colouring_of_assignment G L d (fun e => hd e (mem_univ e))
    (fun e f => hProper e (mem_univ e) f (mem_univ f))

end OverfullWork.Kahn
