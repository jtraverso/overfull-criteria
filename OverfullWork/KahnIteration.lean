module

public import OverfullWork.KahnSimpleListBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u w

/-- Choose the marginal tolerances backwards, so the tolerance at the
start of a round is strictly below the input allowance of that round. -/
private noncomputable def roundTolerance (ξ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => min 1 (ξ (roundTolerance ξ r)) / 2

private theorem roundTolerance_bounds (ξ : ℝ → ℝ) (hξ : ∀ ζ > 0, 0 < ξ ζ)
    (r : ℕ) : 0 < roundTolerance ξ r ∧ roundTolerance ξ r ≤ 1 := by
  induction r with
  | zero => simp [roundTolerance]
  | succ r ih =>
    rw [roundTolerance]
    have hMin := lt_min (show (0:ℝ) < 1 by norm_num) (hξ _ ih.1)
    exact ⟨half_pos hMin, by linarith only [min_le_left (1:ℝ) (ξ (roundTolerance ξ r))]⟩

/-- The degree bound is indexed by the number of rounds still to run. -/
private noncomputable def roundDegree (ξ : ℝ → ℝ) (n : ℕ) (T : ℝ) (r : ℕ) : ℝ :=
  (1 + roundTolerance ξ r) * Real.exp (-((n-r:ℕ):ℝ)) * T

/-- Quantitative scheduling for Kahn's iteration. All the thresholds are
chosen before the initial degree is known. -/
theorem exists_iteration_schedule_at (ξ threshold : ℝ → ℝ)
    (hξ : ∀ ζ > 0, 0 < ξ ζ) (hThreshold : ∀ ζ > 0, 0 < threshold ζ) (n : ℕ) :
    ∃ T₀ > (0:ℝ), ∃ ε : ℕ → ℝ,
      (∀ r, 0 < ε r ∧ ε r ≤ 1) ∧
      (∀ r, ε (r+1) < ξ (ε r)) ∧
      ∀ T ≥ T₀, ∃ B : ℕ → ℝ,
        T ≤ B n ∧ B 0 = 2*Real.exp (-(n:ℝ))*T ∧
        (∀ r, 0 < B r ∧ B r ≤ 2*T) ∧ (∀ r, T ≤ Real.exp (n:ℝ)*B r) ∧
        ∀ r < n, threshold (ε r) < B (r+1) ∧
          ((1+ε r)/(1+ξ (ε r)))*Real.exp (-1)*B (r+1) ≤ B r := by
  let ε := roundTolerance ξ
  have hε : ∀ r, 0 < ε r ∧ ε r ≤ 1 := roundTolerance_bounds ξ hξ
  have hεNext (r : ℕ) : ε (r+1) < ξ (ε r) := by
    change min 1 (ξ (ε r))/2 < ξ (ε r)
    linarith only [min_le_right (1:ℝ) (ξ (ε r)),hξ _ (hε r).1]
  have hExp (a : ℕ) : 0 < Real.exp (-(a:ℝ)) := Real.exp_pos _
  let S := ∑ r ∈ range n, threshold (ε r)
  have hS : 0 ≤ S := sum_nonneg fun r _ => (hThreshold _ (hε r).1).le
  let T₀ := Real.exp (n:ℝ)*S+1
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  refine ⟨T₀,hT₀,ε,hε,hεNext,?_⟩
  intro T hT
  have hTPos := hT₀.trans_le hT
  let B := roundDegree ξ n T
  have hB (r : ℕ) : 0 < B r ∧ B r ≤ 2*T := by
    change 0 < (1+ε r)*Real.exp (-((n-r:ℕ):ℝ))*T ∧
      (1+ε r)*Real.exp (-((n-r:ℕ):ℝ))*T ≤ 2*T
    have hFactor : 0 < 1+ε r := by linarith only [(hε r).1]
    have hENonpos : -((n-r:ℕ):ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
    exact ⟨by positivity, mul_le_mul_of_nonneg_right
      (by nlinarith only [(hε r).2,Real.exp_le_one_iff.mpr hENonpos,
        mul_nonneg hFactor.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hENonpos))])
      hTPos.le⟩
  refine ⟨B,?_,?_,hB,?_,?_⟩
  · change T ≤ (1+ε n)*Real.exp (-((n-n:ℕ):ℝ))*T
    simp only [Nat.sub_self,Nat.cast_zero,neg_zero,Real.exp_zero,mul_one]
    nlinarith only [mul_nonneg (hε n).1.le hTPos.le]
  · change (1+(1:ℝ))*Real.exp (-((n-0:ℕ):ℝ))*T = _
    norm_num
  · intro r
    have hExpBound : Real.exp (-(n:ℝ)) ≤ Real.exp (-((n-r:ℕ):ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (by exact_mod_cast Nat.sub_le n r)
    have hLower : Real.exp (-(n:ℝ))*T ≤ B r := by
      apply (mul_le_mul_of_nonneg_right hExpBound hTPos.le).trans
      change _ ≤ (1+ε r)*Real.exp (-((n-r:ℕ):ℝ))*T
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le
        (by linarith only [(hε r).1])) hTPos.le
    have h := mul_le_mul_of_nonneg_left hLower (Real.exp_pos (n:ℝ)).le
    rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
  · intro r hr
    have hOne : 0 < 1+ξ (ε r) := by linarith only [hξ _ (hε r).1]
    have hFactor : 0 < 1+ε (r+1) := by linarith only [(hε (r+1)).1]
    have hCost : threshold (ε r) ≤ S :=
      single_le_sum (f := fun j => threshold (ε j)) (fun j _ => (hThreshold _ (hε j).1).le)
        (mem_range.mpr hr)
    have hPay : Real.exp (n:ℝ)*S < T := by dsimp [T₀] at hT; linarith only [hT]
    have hInv : Real.exp (n:ℝ)*Real.exp (-(n:ℝ)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hExpBound : Real.exp (-(n:ℝ)) ≤ Real.exp (-((n-(r+1):ℕ):ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (by exact_mod_cast Nat.sub_le n (r+1))
    constructor
    · change threshold (ε r) < (1+ε (r+1))*Real.exp (-((n-(r+1):ℕ):ℝ))*T
      have hPay' := mul_lt_mul_of_pos_left hPay (hExp n)
      rw [← mul_assoc, mul_comm (Real.exp (-(n:ℝ))),hInv,one_mul] at hPay'
      calc
        threshold (ε r) ≤ S := hCost
        _ < Real.exp (-(n:ℝ))*T := hPay'
        _ ≤ Real.exp (-((n-(r+1):ℕ):ℝ))*T := mul_le_mul_of_nonneg_right hExpBound hTPos.le
        _ ≤ (1+ε (r+1))*Real.exp (-((n-(r+1):ℕ):ℝ))*T := by
          apply mul_le_mul_of_nonneg_right _ hTPos.le
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (by linarith only [(hε (r+1)).1] : 1 ≤ 1+ε (r+1))
              (Real.exp_pos _).le
    · have hIndex : (n-r:ℕ) = (n-(r+1):ℕ)+1 := by omega
      have hExpStep : Real.exp (-1)*Real.exp (-((n-(r+1):ℕ):ℝ)) =
          Real.exp (-((n-r:ℕ):ℝ)) := by
        rw [← Real.exp_add, hIndex, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      have hRatio : (1+ε (r+1))/(1+ξ (ε r)) ≤ 1 :=
        (div_le_one hOne).mpr (by linarith only [hεNext r])
      change ((1+ε r)/(1+ξ (ε r)))*Real.exp (-1)*
        ((1+ε (r+1))*Real.exp (-((n-(r+1):ℕ):ℝ))*T) ≤
        (1+ε r)*Real.exp (-((n-r:ℕ):ℝ))*T
      calc
        _ = ((1+ε (r+1))/(1+ξ (ε r)))*((1+ε r)*
            (Real.exp (-1)*Real.exp (-((n-(r+1):ℕ):ℝ)))*T) := by ring
        _ ≤ _ := by
          rw [hExpStep]
          have hNonneg : 0 ≤ (1+ε r)*Real.exp (-((n-r:ℕ):ℝ))*T := (hB r).1.le
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hRatio hNonneg

/-- Quantitative scheduling for Kahn's iteration. All the thresholds are
chosen before the initial degree is known. -/
theorem exists_iteration_schedule (ξ threshold : ℝ → ℝ)
    (hξ : ∀ ζ > 0, 0 < ξ ζ) (hThreshold : ∀ ζ > 0, 0 < threshold ζ) (K : ℝ) (hK : 0 < K) :
    ∃ n : ℕ, ∃ T₀ > (0:ℝ), ∃ ε : ℕ → ℝ,
      4*K*Real.exp (-(n:ℝ)) < Real.exp (-1) ∧
      (∀ r, 0 < ε r ∧ ε r ≤ 1) ∧
      (∀ r, ε (r+1) < ξ (ε r)) ∧
      ∀ T ≥ T₀, ∃ B : ℕ → ℝ,
        T ≤ B n ∧ B 0 = 2*Real.exp (-(n:ℝ))*T ∧
        (∀ r, 0 < B r ∧ B r ≤ 2*T) ∧
        ∀ r < n, threshold (ε r) < B (r+1) ∧
          ((1+ε r)/(1+ξ (ε r)))*Real.exp (-1)*B (r+1) ≤ B r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log (4*K)+1)
  have hSmall : 4*K*Real.exp (-(n:ℝ)) < Real.exp (-1) := by
    rw [← Real.exp_log (show 0 < 4*K by positivity), ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨T₀,hT₀,ε,hε,hεNext,hSchedule⟩ := exists_iteration_schedule_at ξ threshold hξ hThreshold n
  refine ⟨n,T₀,hT₀,ε,hSmall,hε,hεNext,?_⟩
  intro T hT
  obtain ⟨B,hStart,hEnd,hB,_,hStep⟩ := hSchedule T hT
  exact ⟨B,hStart,hEnd,hB,hStep⟩

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The conflict relation on labelled edges of a simple graph. -/
def edgeConflict (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∃ v : V, v ∈ e.val ∧ v ∈ f.val

omit [Fintype V] [DecidableEq V] in
private theorem edgeConflict_symm (G : SimpleGraph V) : Std.Symm (edgeConflict G) :=
  ⟨fun _ _ h => h.imp (fun _ hv => hv.symm)⟩

/-- The degree of a vertex in the residual edge set. -/
noncomputable def residualDegree (G : SimpleGraph V) (U : Finset G.edgeSet) (v : V) : ℝ :=
  ((U.filter fun e => v ∈ e.val).card : ℝ)

/-- Total hard-core marginal mass at a residual edge, with the hard-core
law for each color computed on the edges still allowing that color. -/
noncomputable def marginalMass (G : SimpleGraph V) (U : Finset G.edgeSet)
    (L : G.edgeSet → Finset C) (activity : C → G.edgeSet → ℝ) (e : G.edgeSet) : ℝ :=
  ∑ c ∈ L e, marginal (edgeConflict G) (activity c) (U.filter fun f => c ∈ L f) e

/-- Kahn's single-round statement (Lemma 3.1), specialized to a simple
host with a finite palette. The tolerance and degree threshold are
uniform over hosts, activity functions and lists. -/
def SimpleListRound : Prop :=
  ∀ K ζ : ℝ, 0 < K → 0 < ζ → ∃ ξ > (0:ℝ), ∃ threshold > (0:ℝ),
    ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (G : SimpleGraph V) (U : Finset G.edgeSet) (L : G.edgeSet → Finset C)
      (activity : C → G.edgeSet → ℝ) (D : ℝ),
      threshold < D →
      (∀ c e, 0 < activity c e) →
      (∀ e ∈ U, ∀ c ∈ L e, activity c e ≤ K/D) →
      (∀ v, residualDegree G U v ≤ D) →
      (∀ e ∈ U, Real.exp (-ξ) < marginalMass G U L activity e ∧
        marginalMass G U L activity e < Real.exp ξ) →
      ∃ F : C → Finset G.edgeSet,
        (∀ c, F c ∈ matchings (edgeConflict G) (U.filter fun e => c ∈ L e)) ∧
        let U' := edgesAfterRound U F
        let L' := listsAfterRound (edgeConflict G) L F
        (∀ v, residualDegree G U' v ≤ ((1+ζ)/(1+ξ))*Real.exp (-1)*D) ∧
        ∀ e ∈ U', Real.exp (-ζ) < marginalMass G U' L' activity e ∧
          marginalMass G U' L' activity e < Real.exp ζ

set_option linter.unusedSectionVars false in
/-- Once the single-round estimates are supplied, the initial marginal
and activity bounds suffice for list coloring. The degree threshold
is uniform over all finite simple hosts and palettes. -/
theorem simple_list_colouring_of_single_round (hRound : SimpleListRound.{u, w})
    (K : ℝ) (hK : 0 < K) :
    ∃ T₀ > (0:ℝ),
      ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L : G.edgeSet → Finset C) (activity : C → G.edgeSet → ℝ) (T : ℝ),
        T₀ ≤ T →
        (∀ v, residualDegree G univ v ≤ T) →
        (∀ c e, 0 < activity c e) →
        (∀ e c, c ∈ L e → activity c e ≤ K/T) →
        (∀ e, marginalMass G univ L activity e = 1) →
        ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e := by
  classical
  have hParam (ζ : ℝ) (hζ : 0 < ζ) := hRound (2*K) ζ (by positivity) hζ
  let ξ (ζ : ℝ) : ℝ := if h : 0 < ζ then (hParam ζ h).choose else 1
  have hParam' (ζ : ℝ) (hζ : 0 < ζ) := (hParam ζ hζ).choose_spec
  let threshold (ζ : ℝ) : ℝ := if h : 0 < ζ then (hParam' ζ h).2.choose else 1
  have hξ (ζ : ℝ) (hζ : 0 < ζ) : 0 < ξ ζ := by
    simpa only [ξ,dite_eq_left hζ] using (hParam' ζ hζ).1
  have hThreshold (ζ : ℝ) (hζ : 0 < ζ) : 0 < threshold ζ := by
    simpa only [threshold,dite_eq_left hζ] using (hParam' ζ hζ).2.choose_spec.1
  obtain ⟨n,T₀,hT₀,ε,hSmall,hε,hεNext,hSchedule⟩ :=
    exists_iteration_schedule ξ threshold hξ hThreshold K hK
  refine ⟨T₀,hT₀,?_⟩
  intro V C _ _ _ _ G _ L activity T hT hDegree hActivity hActCap hInit
  have hTpos := hT₀.trans_le hT
  obtain ⟨B,hStart,hEnd,hB,hStep⟩ := hSchedule T hT
  have hIterate (r : ℕ) (hr : r ≤ n) (U : Finset G.edgeSet) (A : G.edgeSet → Finset C)
      (hD : ∀ v, residualDegree G U v ≤ B r)
      (hCap : ∀ e ∈ U, ∀ c ∈ A e, activity c e ≤ K/T)
      (hMass : ∀ e ∈ U, Real.exp (-(ε r)) < marginalMass G U A activity e ∧
        marginalMass G U A activity e < Real.exp (ε r)) :
      ∃ d : G.edgeSet → Option C,
        (∀ e ∈ U, ∃ c ∈ A e, d e = some c) ∧
        ∀ e ∈ U, ∀ f ∈ U, e ≠ f → edgeConflict G e f → d e ≠ d f := by
    induction r generalizing U A with
    | zero =>
      apply greedy_list_colouring (edgeConflict G) (edgeConflict_symm G) U A
      refine residual_lists_exceed_conflicts (edgeConflict G) (edgeConflict_symm G) U A
        activity (fun c e => (hActivity c e).le) n K T hK hTpos hSmall ?_ hCap ?_
      · intro e _
        have hConf := simple_residual_conflict_bound G U (B 0) hD e
        rw [hEnd] at hConf
        have hEq : (U.erase e).filter (edgeConflict G e) =
            (U.erase e).filter (fun f => ∃ v : V, v ∈ e.val ∧ v ∈ f.val) := by
          ext f
          simp only [mem_filter,edgeConflict]
        rw [hEq]
        linarith only [hConf]
      · intro e he
        have hLower := Real.exp_le_exp.mpr (neg_le_neg (hε 0).2)
        exact hLower.trans (hMass e he).1.le
    | succ r ih =>
      have hR : r < n := by omega
      have hζ := (hε r).1
      have hChoose := (hParam' (ε r) hζ).2.choose_spec.2
      have hRoundAt := hChoose V C G U A activity (B (r+1))
      have hAllowed : K/T ≤ (2*K)/B (r+1) := by
        apply (div_le_div_iff₀ hTpos (hB (r+1)).1).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (hB (r+1)).2 hK.le]
      have hIn (e : G.edgeSet) (he : e ∈ U) :
          Real.exp (-(ξ (ε r))) < marginalMass G U A activity e ∧
            marginalMass G U A activity e < Real.exp (ξ (ε r)) :=
        ⟨(Real.exp_lt_exp.mpr (neg_lt_neg (hεNext r))).trans (hMass e he).1,
          (hMass e he).2.trans (Real.exp_lt_exp.mpr (hεNext r))⟩
      have hStepAt := hStep r hR
      have hTolEq : ξ (ε r) = (hParam (ε r) hζ).choose := dite_eq_left hζ
      have hThresholdEq : threshold (ε r) = (hParam' (ε r) hζ).2.choose := dite_eq_left hζ
      rw [hTolEq] at hIn hStepAt
      rw [hThresholdEq] at hStepAt
      obtain ⟨F,hF,hAfterDegree,hAfterMass⟩ :=
        hRoundAt hStepAt.1 hActivity (fun e he c hc => (hCap e he c hc).trans hAllowed) hD hIn
      have hNextCap (e : G.edgeSet) (he : e ∈ edgesAfterRound U F)
          (c : C) (hc : c ∈ listsAfterRound (edgeConflict G) A F e) :
          activity c e ≤ K/T := by
        simp only [listsAfterRound,mem_filter] at hc
        exact hCap e (mem_sdiff.mp he).1 c hc.1
      obtain ⟨d,hd,hProper⟩ := ih (by omega) _ _
        (fun v => (hAfterDegree v).trans hStepAt.2) hNextCap hAfterMass
      exact glue_matching_round (edgeConflict G) (edgeConflict_symm G) U A F hF d hd hProper
  have hInitialMass (e : G.edgeSet) (_ : e ∈ (univ : Finset G.edgeSet)) :
      Real.exp (-(ε n)) < marginalMass G univ L activity e ∧
        marginalMass G univ L activity e < Real.exp (ε n) := by
    rw [hInit e,← Real.exp_zero]
    exact ⟨Real.exp_lt_exp.mpr (neg_lt_zero.mpr (hε n).1), Real.exp_lt_exp.mpr (hε n).1⟩
  obtain ⟨d,hd,hProper⟩ := hIterate n le_rfl univ L (fun v => (hDegree v).trans hStart)
    (fun e _ c hc => hActCap e c hc) hInitialMass
  exact simple_list_colouring_of_assignment G L d (fun e => hd e (mem_univ e))
    (fun e f => hProper e (mem_univ e) f (mem_univ f))

end OverfullWork.Kahn
