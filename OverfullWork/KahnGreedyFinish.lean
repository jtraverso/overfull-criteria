module

public import OverfullWork.KahnHardCore
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {E C : Type*} [DecidableEq E] [DecidableEq C]

/-- A labelled edge family can be colored from its lists whenever
each list is larger than the number of conflicting edges. -/
theorem greedy_list_colouring (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : Finset E) (L : E → Finset C)
    (hList : ∀ e ∈ U, ((U.erase e).filter (conflict e)).card < (L e).card) :
    ∃ c : E → Option C,
      (∀ e ∈ U, ∃ j ∈ L e, c e = some j) ∧
      (∀ e ∈ U, ∀ f ∈ U, e ≠ f → conflict e f → c e ≠ c f) := by
  suffices hBuild : ∀ W ⊆ U, ∃ c : E → Option C,
      (∀ e ∈ W, ∃ j ∈ L e, c e = some j) ∧
      (∀ e ∈ W, ∀ f ∈ W, e ≠ f → conflict e f → c e ≠ c f) by
    exact hBuild U Subset.rfl
  intro W
  induction W using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => none,by simp,by simp⟩
  | @insert e W he ih =>
    intro hSub
    have heU := hSub (mem_insert_self _ _)
    have hWU : W ⊆ U := fun _ hf => hSub (mem_insert_of_mem hf)
    obtain ⟨c,hC,hProper⟩ := ih hWU
    let forbidden := (W.filter (conflict e)).image c
    have hCount : (W.filter (conflict e)).card ≤ ((U.erase e).filter (conflict e)).card := by
      apply card_le_card
      intro f hf
      obtain ⟨hfW,hAdj⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => he (h ▸ hfW),hWU hfW⟩,hAdj⟩
    have hCard : forbidden.card < ((L e).image some).card := by
      rw [card_image_of_injective _ (Option.some_injective C)]
      exact (card_image_le.trans hCount).trans_lt (hList e heU)
    obtain ⟨z,hz,hFree⟩ := exists_mem_notMem_of_card_lt_card hCard
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    let d (f : E) := if f = e then some j else c f
    have hKeep (f : E) (hf : f ∈ W) : d f = c f := by
      have hne : f ≠ e := fun h => he (h ▸ hf)
      exact ite_eq_right hne
    have hNew : d e = some j := ite_eq_left rfl
    have hSafe (f : E) (hf : f ∈ W) (hAdj : conflict e f) : some j ≠ c f := by
      intro heq
      exact hFree (mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hAdj⟩,heq.symm⟩)
    refine ⟨d,?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with h | h
      · subst f
        exact ⟨j,hj,hNew⟩
      · obtain ⟨i,hi,hci⟩ := hC f h
        exact ⟨i,hi,(hKeep f h).trans hci⟩
    · intro f hf g hg hne hAdj
      rcases mem_insert.mp hf with hf' | hf' <;> rcases mem_insert.mp hg with hg' | hg'
      · exact (hne (hf'.trans hg'.symm)).elim
      · subst f
        rw [hNew,hKeep g hg']
        exact hSafe g hg' hAdj
      · subst g
        rw [hKeep f hf',hNew]
        exact (hSafe f hf' (hSymm.symm _ _ hAdj)).symm
      · rw [hKeep f hf',hKeep g hg']
        exact hProper f hf' g hg' hne hAdj

/-- The activity cap converts residual marginal mass into a lower
bound on the number of available colors. -/
theorem list_card_gt_of_residual_marginals
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : Finset E) (L : E → Finset C) (activity : C → E → ℝ)
    (hAct : ∀ c e, 0 ≤ activity c e) (cap : ℝ) (hcap : 0 < cap) (d : ℕ)
    (e : E) (hCap : ∀ c ∈ L e, activity c e ≤ cap)
    (hMass : (d:ℝ)*cap <
      ∑ c ∈ L e, marginal conflict (activity c) (U.filter fun f => c ∈ L f) e) :
    d < (L e).card := by
  have hBound : (∑ c ∈ L e,
      marginal conflict (activity c) (U.filter fun f => c ∈ L f) e) ≤ ((L e).card:ℝ)*cap := by
    calc
      _ ≤ ∑ _ ∈ L e, cap := sum_le_sum fun c hc =>
        (marginal_le_activity hSymm (activity c) (hAct c) _ e).trans (hCap c hc)
      _ = _ := by simp
  exact_mod_cast (lt_of_mul_lt_mul_right (hMass.trans_le hBound) hcap.le)

/-- The final step of Kahn §3. The residual marginal mass and the
activity cap force enough available colors to finish greedily. -/
theorem complete_from_residual_marginals
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : Finset E) (L : E → Finset C) (activity : C → E → ℝ)
    (hAct : ∀ c e, 0 ≤ activity c e) (cap : ℝ) (hcap : 0 < cap) (d : ℕ)
    (hConflict : ∀ e ∈ U, ((U.erase e).filter (conflict e)).card ≤ d)
    (hCap : ∀ e ∈ U, ∀ c ∈ L e, activity c e ≤ cap)
    (hMass : ∀ e ∈ U, (d:ℝ)*cap <
      ∑ c ∈ L e, marginal conflict (activity c) (U.filter fun f => c ∈ L f) e) :
    ∃ c : E → Option C,
      (∀ e ∈ U, ∃ j ∈ L e, c e = some j) ∧
      (∀ e ∈ U, ∀ f ∈ U, e ≠ f → conflict e f → c e ≠ c f) := by
  apply greedy_list_colouring conflict hSymm U L
  intro e he
  exact (hConflict e he).trans_lt
    (list_card_gt_of_residual_marginals conflict hSymm U L activity hAct cap hcap d e
      (hCap e he) (hMass e he))

end OverfullWork.Kahn
