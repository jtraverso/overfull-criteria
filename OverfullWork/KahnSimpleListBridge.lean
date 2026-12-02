module

public import OverfullWork.KahnActivities
public import OverfullWork.KahnMatchingRounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The initial activity cap reduces to the probability that the
two endpoints are both uncovered in the initial hard-core law. -/
theorem exists_initial_simple_list_activities_with_cap
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C) (t : ℕ)
    (ht : G.maxDegree+1 < t) (hSize : ∀ e, (L e).card = t)
    (q : ℝ) (hq : 0 < q) :
    let conflict := fun e f : G.edgeSet => ∃ v : V, v ∈ e.val ∧ v ∈ f.val
    let U := fun c : C => univ.filter (fun e : G.edgeSet => c ∈ L e)
    (∀ c activity, (∀ e : G.edgeSet, 0 < activity e) →
      (∀ e ∈ U c, marginal conflict activity (U c) e = 1/(t:ℝ)) →
      ∀ e ∈ U c, q ≤ partition conflict activity (residual conflict (U c) {e}) /
        partition conflict activity (U c)) →
    ∃ activity : C → G.edgeSet → ℝ, (∀ c e, 0 < activity c e) ∧
      (∀ e c, c ∈ L e → activity c e ≤ 1/(q*t)) ∧
      ∀ e, ∑ c ∈ L e, marginal conflict (activity c) (U c) e = 1 := by
  intro conflict U hAvoidance
  obtain ⟨activity,hActivity,hMarginal,hTotal⟩ :=
    exists_initial_hard_core_activities_for_simple_lists G L t ht hSize
  have hSymm : Std.Symm conflict := ⟨fun _ _ h => h.imp (fun _ hv => hv.symm)⟩
  refine ⟨activity,hActivity,?_,hTotal⟩
  intro e c hc
  have he : e ∈ U c := mem_filter.mpr ⟨mem_univ _,hc⟩
  have hInit (f : G.edgeSet) (hf : f ∈ U c) :
      marginal conflict (activity c) (U c) f = 1/(t:ℝ) :=
    hMarginal f c (mem_filter.mp hf).2
  exact activity_le_of_avoidance hSymm (activity c) (fun f => (hActivity c f).le)
    he t q hq (hInit e he) (hAvoidance c (activity c) (hActivity c) hInit e he)

/-- Translate a completed assignment of colors to labelled edges
into the line-graph coloring used in Chen–Shan's list interface. -/
theorem simple_list_colouring_of_assignment
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C)
    (d : G.edgeSet → Option C)
    (hList : ∀ e, ∃ j ∈ L e, d e = some j)
    (hProper : ∀ e f, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) → d e ≠ d f) :
    ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e := by
  let c (e : G.edgeSet) := (hList e).choose
  have hc (e : G.edgeSet) : d e = some (c e) := (hList e).choose_spec.2
  refine ⟨⟨c,?_⟩,fun e => (hList e).choose_spec.1⟩
  intro e f hEf hColor
  obtain ⟨hne,hShare⟩ := lineGraph_adj_iff_exists.mp hEf
  exact hProper e f hne hShare ((hc e).trans ((congrArg some hColor).trans (hc f).symm))

/-- Each edge has at most twice the residual degree bound many
conflicts, counted in the actual set of residual edges. -/
theorem simple_residual_conflict_bound
    (G : SimpleGraph V) (U : Finset G.edgeSet) (D : ℝ)
    (hDegree : ∀ v : V, ((U.filter fun e => v ∈ e.val).card:ℝ) ≤ D)
    (e : G.edgeSet) :
    (((U.erase e).filter fun f => ∃ v : V, v ∈ e.val ∧ v ∈ f.val).card:ℝ) ≤ 2*D := by
  rcases e with ⟨e,hE⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    let e : G.edgeSet := ⟨s(x,y),hE⟩
    let A := U.filter fun f => x ∈ f.val
    let B := U.filter fun f => y ∈ f.val
    have hSub : ((U.erase e).filter fun f => ∃ v : V, v ∈ e.val ∧ v ∈ f.val) ⊆ A ∪ B := by
      intro f hf
      obtain ⟨hfU,v,hv,hvf⟩ := mem_filter.mp hf
      have hv' : v = x ∨ v = y := Sym2.mem_iff.mp hv
      rcases hv' with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp hfU).2,hvf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp hfU).2,hvf⟩)
    have hBound : (((U.erase e).filter fun f => ∃ v : V, v ∈ e.val ∧ v ∈ f.val).card:ℝ) ≤
        (A.card:ℝ)+B.card := by
      exact_mod_cast (card_le_card hSub).trans (card_union_le A B)
    linarith only [hBound,hDegree x,hDegree y]

/-- Kahn's deterministic finish, in the simple-graph list interface.
The stochastic estimates enter through the compatible rounds,
residual degrees, activities and final marginal mass. -/
theorem simple_list_colouring_of_hard_core_rounds [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : ℕ → Finset G.edgeSet) (L : ℕ → G.edgeSet → Finset C)
    (F : ℕ → C → Finset G.edgeSet) (n : ℕ) (hStart : U 0 = univ)
    (activity : C → G.edgeSet → ℝ) (hAct : ∀ c e, 0 ≤ activity c e)
    (K T : ℝ) (hK : 0 < K) (hT : 0 < T)
    (hSmall : 4*K*Real.exp (-(n:ℝ)) < Real.exp (-1)) :
    let conflict := fun e f : G.edgeSet => ∃ v : V, v ∈ e.val ∧ v ∈ f.val
    (∀ i < n, ∀ c, F i c ∈ matchings conflict ((U i).filter fun e => c ∈ L i e)) →
    (∀ i < n, U (i+1) = edgesAfterRound (U i) (F i)) →
    (∀ i < n, L (i+1) = listsAfterRound conflict (L i) (F i)) →
    (∀ v : V, (((U n).filter fun e => v ∈ e.val).card:ℝ) ≤ 2*Real.exp (-(n:ℝ))*T) →
    (∀ e ∈ U n, ∀ c ∈ L n e, activity c e ≤ K/T) →
    (∀ e ∈ U n, Real.exp (-1) ≤
      ∑ c ∈ L n e, marginal conflict (activity c) ((U n).filter fun f => c ∈ L n f) e) →
    ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L 0 e := by
  intro conflict hF hU hL hDegree hCap hMass
  have hSymm : Std.Symm conflict := ⟨fun _ _ h => h.imp (fun _ hv => hv.symm)⟩
  have hConflict (e : G.edgeSet) (_ : e ∈ U n) :
      ((@Finset.filter _ (conflict e) (fun a => Classical.propDecidable (conflict e a))
        ((U n).erase e)).card:ℝ) ≤ 4*Real.exp (-(n:ℝ))*T := by
    have h := simple_residual_conflict_bound G (U n) (2*Real.exp (-(n:ℝ))*T) hDegree e
    have hEq : @Finset.filter _ (conflict e) (fun a => Classical.propDecidable (conflict e a))
        ((U n).erase e) = ((U n).erase e).filter (conflict e) := by
      ext f
      simp only [mem_filter]
    rw [hEq]
    linarith only [h]
  obtain ⟨d,hLists,hProper⟩ := colourable_of_matching_rounds_and_terminal_mass conflict hSymm
    U L F n hF hU hL activity hAct K T hK hT hSmall hConflict hCap hMass
  rw [hStart] at hLists hProper
  exact simple_list_colouring_of_assignment G (L 0) d
    (fun e => hLists e (mem_univ _)) (fun e f => hProper e (mem_univ _) f (mem_univ _))

end OverfullWork.Kahn
