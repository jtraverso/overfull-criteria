module

public import OverfullWork.KahnIteration
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u w

/-- The joint endpoint avoidance estimate needed from Kahn–Kayll.
Only uniform marginals on a subset of a simple host are needed here. -/
def UniformSimpleAvoidance : Prop :=
  ∀ η : ℝ, 0 < η → ∃ q > (0:ℝ),
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : Finset G.edgeSet) (activity : G.edgeSet → ℝ) (t : ℕ),
      (1+η)*((G.maxDegree:ℝ)+1) ≤ (t:ℝ) →
      (∀ e, 0 < activity e) →
      (∀ e ∈ U, marginal (edgeConflict G) activity U e = 1/(t:ℝ)) →
      ∀ e ∈ U, q ≤ partition (edgeConflict G) activity (residual (edgeConflict G) U {e}) /
        partition (edgeConflict G) activity U

private theorem residualDegree_univ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    residualDegree G univ v = G.degree v := by
  unfold residualDegree
  rw [← G.card_incidenceFinset_eq_degree]
  congr 1
  refine card_bij (fun (e : G.edgeSet) _ => e.val) ?_ ?_ ?_
  · intro e he
    exact mem_incidenceFinset.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨hEdge,hV⟩ := mem_incidenceFinset.mp he
    exact ⟨⟨e,hEdge⟩,mem_filter.mpr ⟨mem_univ _,hV⟩,rfl⟩

/-- Chen–Shan Lemma 5.14(2) follows from the restricted joint
avoidance estimate and the stochastic round. This form allows lists
of unequal sizes and gives an integral threshold on maximum degree. -/
theorem asymptotic_simple_list_colouring (hAvoidance : UniformSimpleAvoidance.{u})
    (hRound : SimpleListRound.{u,w}) (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C),
        Δ₀ ≤ G.maxDegree →
        (∀ e, (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ)) →
        ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e := by
  classical
  obtain ⟨q,hq,hJoint⟩ := hAvoidance η hη
  have hK : 0 < 1/q := by positivity
  obtain ⟨T₀,hT₀,hColour⟩ := simple_list_colouring_of_single_round hRound (1/q) hK
  refine ⟨⌈T₀⌉₊,Nat.ceil_pos.mpr hT₀,?_⟩
  intro V C _ _ _ _ G _ L hΔ hLists
  let T : ℝ := G.maxDegree
  have hT : T₀ ≤ T := (Nat.le_ceil T₀).trans (by dsimp [T]; exact_mod_cast hΔ)
  have hTpos := hT₀.trans_le hT
  let t := ⌈(1+η)*(T+1)⌉₊
  have hPalette : (1+η)*(T+1) ≤ (t:ℝ) := Nat.le_ceil _
  have hTOne : 0 < T+1 := by linarith only [hTpos]
  have ht : G.maxDegree+1 < t := by
    have hLt : T+1 < (t:ℝ) :=
      (by nlinarith only [mul_pos hη hTOne] : T+1 < (1+η)*(T+1)).trans_le hPalette
    dsimp [T] at hLt
    exact_mod_cast hLt
  have hSub (e : G.edgeSet) := exists_subset_card_eq (Nat.ceil_le.mpr (hLists e))
  choose A hA hCard using hSub
  obtain ⟨activity,hActivity,hCap,hMass⟩ :=
    exists_initial_simple_list_activities_with_cap G A t ht hCard q hq
      (fun c weights hWeights hMarginals => hJoint V G (univ.filter fun e => c ∈ A e) weights t hPalette hWeights hMarginals)
  have hCompare : 1/(q*(t:ℝ)) ≤ (1/q)/T := by
    rw [div_div]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hq hTpos)
    apply mul_le_mul_of_nonneg_left _ hq.le
    have hLt : T+1 < (t:ℝ) := by dsimp [T]; exact_mod_cast ht
    linarith only [hLt]
  obtain ⟨D,hD⟩ := hColour V C G A activity T hT
    (fun v => by rw [residualDegree_univ]; dsimp [T]; exact_mod_cast G.degree_le_maxDegree v)
    hActivity (fun e c hc => (hCap e c hc).trans hCompare) hMass
  exact ⟨D,fun e => hA e (hD e)⟩

end OverfullWork.Kahn
