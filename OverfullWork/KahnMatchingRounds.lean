module

public import OverfullWork.KahnGreedyFinish
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {E C : Type*} [DecidableEq E] [DecidableEq C] [Fintype C]

/-- Remove edges assigned by at least one color in the current round. -/
noncomputable def edgesAfterRound (U : Finset E) (F : C → Finset E) : Finset E :=
  U \ univ.biUnion F

/-- Remove a color from a remaining edge when its round matching
occupies either endpoint. -/
noncomputable def listsAfterRound (conflict : E → E → Prop) (L : E → Finset C)
    (F : C → Finset E) (e : E) : Finset C :=
  (L e).filter fun c => ∀ f ∈ F c, ¬conflict f e

/-- The matchings chosen in one round may assign several colors to
an edge. Any one of those colors can be kept, and the coloring of
the residual instance then extends to the original lists. -/
theorem glue_matching_round (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : Finset E) (L : E → Finset C) (F : C → Finset E)
    (hF : ∀ c, F c ∈ matchings conflict (U.filter fun e => c ∈ L e))
    (d : E → Option C)
    (hD : ∀ e ∈ edgesAfterRound U F, ∃ j ∈ listsAfterRound conflict L F e, d e = some j)
    (hProper : ∀ e ∈ edgesAfterRound U F, ∀ f ∈ edgesAfterRound U F,
      e ≠ f → conflict e f → d e ≠ d f) :
    ∃ c : E → Option C,
      (∀ e ∈ U, ∃ j ∈ L e, c e = some j) ∧
      (∀ e ∈ U, ∀ f ∈ U, e ≠ f → conflict e f → c e ≠ c f) := by
  let covered := (univ : Finset C).biUnion F
  have hChoice (e : E) (he : e ∈ covered) : ∃ j : C, e ∈ F j := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    exact ⟨j,hj⟩
  let c (e : E) : Option C := if h : e ∈ covered then some (hChoice e h).choose else d e
  have hCover (e : E) (he : e ∈ covered) : c e = some (hChoice e he).choose := by simp [c,he]
  have hUncover (e : E) (he : e ∉ covered) : c e = d e := by simp [c,he]
  have hConflict (e f : E) (he : e ∈ covered) (hf : f ∉ covered)
      (hfU : f ∈ U) (hef : conflict e f) : c e ≠ c f := by
    intro hEq
    let j := (hChoice e he).choose
    have hj : e ∈ F j := (hChoice e he).choose_spec
    obtain ⟨i,hi,hdi⟩ := hD f (mem_sdiff.mpr ⟨hfU,hf⟩)
    have hji : j = i := Option.some.inj ((hCover e he).symm.trans
      (hEq.trans ((hUncover f hf).trans hdi)))
    exact (mem_filter.mp hi).2 e (hji ▸ hj) hef
  refine ⟨c,?_,?_⟩
  · intro e he
    by_cases hc : e ∈ covered
    · let j := (hChoice e hc).choose
      have hj : e ∈ F j := (hChoice e hc).choose_spec
      exact ⟨j,(mem_filter.mp ((mem_matchings.mp (hF j)).1 hj)).2,hCover e hc⟩
    · obtain ⟨j,hj,hd⟩ := hD e (mem_sdiff.mpr ⟨he,hc⟩)
      exact ⟨j,(mem_filter.mp hj).1,(hUncover e hc).trans hd⟩
  · intro e he f hf hne hef
    by_cases he' : e ∈ covered <;> by_cases hf' : f ∈ covered
    · intro h
      let j := (hChoice e he').choose
      let i := (hChoice f hf').choose
      have hj : e ∈ F j := (hChoice e he').choose_spec
      have hi : f ∈ F i := (hChoice f hf').choose_spec
      have hji : j = i := Option.some.inj ((hCover e he').symm.trans (h.trans (hCover f hf')))
      exact (mem_matchings.mp (hF j)).2 hj (hji.symm ▸ hi) hne hef
    · exact hConflict e f he' hf' hf hef
    · exact (hConflict f e hf' he' he (hSymm.symm _ _ hef)).symm
    · rw [hUncover e he',hUncover f hf']
      exact hProper e (mem_sdiff.mpr ⟨he,he'⟩) f (mem_sdiff.mpr ⟨hf,hf'⟩) hne hef

/-- The deterministic assembly in Kahn §3. Once the stochastic
rounds supply compatible matchings and the final residual lists
exceed the conflict degrees, the original instance is colorable. -/
theorem colourable_of_matching_rounds (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : ℕ → Finset E) (L : ℕ → E → Finset C) (F : ℕ → C → Finset E) (n : ℕ)
    (hF : ∀ i < n, ∀ c, F i c ∈ matchings conflict ((U i).filter fun e => c ∈ L i e))
    (hU : ∀ i < n, U (i+1) = edgesAfterRound (U i) (F i))
    (hL : ∀ i < n, L (i+1) = listsAfterRound conflict (L i) (F i))
    (hLast : ∀ e ∈ U n, (((U n).erase e).filter (conflict e)).card < (L n e).card) :
    ∃ c : E → Option C,
      (∀ e ∈ U 0, ∃ j ∈ L 0 e, c e = some j) ∧
      (∀ e ∈ U 0, ∀ f ∈ U 0, e ≠ f → conflict e f → c e ≠ c f) := by
  have hBack (r : ℕ) (hr : r ≤ n) :
      ∃ c : E → Option C,
        (∀ e ∈ U (n-r), ∃ j ∈ L (n-r) e, c e = some j) ∧
        (∀ e ∈ U (n-r), ∀ f ∈ U (n-r), e ≠ f → conflict e f → c e ≠ c f) := by
    induction r with
    | zero =>
      simpa only [Nat.sub_zero] using greedy_list_colouring conflict hSymm (U n) (L n) hLast
    | succ r ih =>
      have hi : n-(r+1) < n := by omega
      obtain ⟨d,hd,hProper⟩ := ih (by omega)
      have hIndex : n-r = (n-(r+1))+1 := by omega
      rw [hIndex,hU _ hi,hL _ hi] at hd
      rw [hIndex,hU _ hi] at hProper
      exact glue_matching_round conflict hSymm (U (n-(r+1))) (L (n-(r+1))) (F (n-(r+1)))
        (hF _ hi) d hd hProper
  simpa only [Nat.sub_self] using hBack n le_rfl

omit [Fintype C] in
/-- Kahn's terminal marginal test guarantees that each residual list
is larger than the number of residual edges that conflict with it. -/
theorem residual_lists_exceed_conflicts
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : Finset E) (L : E → Finset C) (activity : C → E → ℝ)
    (hAct : ∀ c e, 0 ≤ activity c e) (n : ℕ) (K T : ℝ)
    (hK : 0 < K) (hT : 0 < T)
    (hSmall : 4*K*Real.exp (-(n:ℝ)) < Real.exp (-1))
    (hConflict : ∀ e ∈ U, ((((U.erase e).filter (conflict e)).card:ℝ)) ≤
      4*Real.exp (-(n:ℝ))*T)
    (hCap : ∀ e ∈ U, ∀ c ∈ L e, activity c e ≤ K/T)
    (hMass : ∀ e ∈ U, Real.exp (-1) ≤
      ∑ c ∈ L e, marginal conflict (activity c) (U.filter fun f => c ∈ L f) e) :
    ∀ e ∈ U, ((U.erase e).filter (conflict e)).card < (L e).card := by
  intro e he
  let d := ((U.erase e).filter (conflict e)).card
  apply list_card_gt_of_residual_marginals conflict hSymm (U) (L) activity hAct (K/T)
    (div_pos hK hT) d e (hCap e he)
  have hPay := mul_le_mul_of_nonneg_right (hConflict e he) (div_nonneg hK.le hT.le)
  have hProduct : 4*Real.exp (-(n:ℝ))*T*(K/T) = 4*K*Real.exp (-(n:ℝ)) := by
    field_simp [hT.ne']
  rw [hProduct] at hPay
  exact (hPay.trans_lt hSmall).trans_le (hMass e he)


/-- The final test in Kahn §3, applied after any number of compatible
rounds. Each conflict bound is twice the residual degree bound. -/
theorem colourable_of_matching_rounds_and_terminal_mass
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : ℕ → Finset E) (L : ℕ → E → Finset C) (F : ℕ → C → Finset E) (n : ℕ)
    (hF : ∀ i < n, ∀ c, F i c ∈ matchings conflict ((U i).filter fun e => c ∈ L i e))
    (hU : ∀ i < n, U (i+1) = edgesAfterRound (U i) (F i))
    (hL : ∀ i < n, L (i+1) = listsAfterRound conflict (L i) (F i))
    (activity : C → E → ℝ) (hAct : ∀ c e, 0 ≤ activity c e) (K T : ℝ)
    (hK : 0 < K) (hT : 0 < T)
    (hSmall : 4*K*Real.exp (-(n:ℝ)) < Real.exp (-1))
    (hConflict : ∀ e ∈ U n, ((((U n).erase e).filter (conflict e)).card:ℝ) ≤
      4*Real.exp (-(n:ℝ))*T)
    (hCap : ∀ e ∈ U n, ∀ c ∈ L n e, activity c e ≤ K/T)
    (hMass : ∀ e ∈ U n, Real.exp (-1) ≤
      ∑ c ∈ L n e, marginal conflict (activity c) ((U n).filter fun f => c ∈ L n f) e) :
    ∃ c : E → Option C,
      (∀ e ∈ U 0, ∃ j ∈ L 0 e, c e = some j) ∧
      (∀ e ∈ U 0, ∀ f ∈ U 0, e ≠ f → conflict e f → c e ≠ c f) := by
  apply colourable_of_matching_rounds conflict hSymm U L F n hF hU hL
  exact residual_lists_exceed_conflicts conflict hSymm (U n) (L n) activity hAct n K T
    hK hT hSmall hConflict hCap hMass

end OverfullWork.Kahn
