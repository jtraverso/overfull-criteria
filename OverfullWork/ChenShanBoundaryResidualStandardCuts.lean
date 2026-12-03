module

public import OverfullWork.ChenShanBoundaryResidualGraph

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V]

theorem boundary_graph_of_copies_mult_le (G : MultiGraph V) (F : Finset (Copies G))
    (e : Sym2 V) : (boundaryGraphOfCopies G F).mult e ≤ G.mult e := by
  change (F.filter (fun c => c.1 = e)).card ≤ _
  rw [← edge_fibre_card G e]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

/-- A whole cut can only use exterior incidences at a core vertex. -/
theorem boundary_whole_cut_crossing_le_exterior (G R : MultiGraph V)
    (X S : Finset V) (b : Bool) (v : V) (hv : v ∈ S)
    (hS : ∀ w ∈ S, w ∈ X ↔ b = true) (hCopies : ∀ e, R.mult e ≤ G.mult e) :
    crossingIncidence R X v ≤ crossingIncidence G S v := by
  unfold crossingIncidence
  rw [ite_eq_left hv]
  have hSub : (if v ∈ X then Xᶜ else X) ⊆ Sᶜ := by
    intro w hw
    apply mem_compl.mpr
    intro h
    by_cases hvX : v ∈ X
    · rw [ite_eq_left hvX] at hw
      exact (mem_compl.mp hw) ((hS w h).mpr ((hS v hv).mp hvX))
    · rw [ite_eq_right hvX] at hw
      exact hvX ((hS v hv).mpr ((hS w h).mp hw))
  exact (sum_le_sum (fun w _ => hCopies s(v,w))).trans
    (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _))

set_option maxHeartbeats 500000 in
/-- The numerical selection and exact residual cut identity verify
both families of standard odd cuts in Step 2 of Lemma 5.18. -/
theorem boundary_residual_standard_odd_cuts {I : Type*} [Fintype I]
    (G R : MultiGraph V) (k h a : ℕ)
    (hG : G.IsRegularOfDegree k) (hR : R.IsRegularOfDegree h)
    (hCopies : ∀ e, R.mult e ≤ G.mult e)
    (hOddG : ∀ X : Finset V, Odd X.card → k ≤ G.cutSize X)
    (M : I → SimpleGraph V) (weight : I → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) (hTotal : (∑ i, weight i) = k)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
    (A B : Finset V) (hAB : Disjoint A B)
    (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ)
    (hCount : ∀ p, (count p : ℝ) ≤ boundaryPatternWeight
      (fun i => boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ) weight p)
    (hDegree : (h : ℝ) = (k : ℝ) - ∑ p, (count p : ℝ))
    (hOutside : ∀ b : Bool, ∀ v ∈ (if b then B else A),
      crossingIncidence G (if b then B else A) v ≤ a)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V)) :
    let X := boundaryWholeShore A B x
    let loss := ∑ p, count p * boundaryPatternCut p x.2.2 x.1 x.2.1
    R.cutSize X + loss = G.cutSize X →
    (Even X.card → (2 : ℝ) * a ≤ (G.cutSize X : ℝ) -
        ∑ p, (count p : ℝ) * boundaryPatternCut p x.2.2 x.1 x.2.1 ∨
      ∀ p, 0 < count p → boundaryPatternCut p x.2.2 x.1 x.2.1 = 0) →
    (Odd X.card → h ≤ R.cutSize X) ∧
    (Even X.card → ∀ v ∈ A ∪ B, h ≤ R.cutSize (if v ∈ X then X.erase v else insert v X)) := by
  intro X loss hEq hTests
  obtain ⟨hA,hB,hT⟩ := boundary_whole_shore_membership A B hAB x
  have hEqR : (R.cutSize X : ℝ) =
      (G.cutSize X : ℝ) - ∑ p, (count p : ℝ) * boundaryPatternCut p x.2.2 x.1 x.2.1 := by
    have hCast : (R.cutSize X : ℝ) + (loss : ℝ) = (G.cutSize X : ℝ) := by exact_mod_cast hEq
    simpa only [loss,Nat.cast_sum,Nat.cast_mul] using eq_sub_of_add_eq hCast
  constructor
  · intro hOdd
    have hw := boundary_pattern_residual_odd_cut_le G M weight hWeight hMarg hPerfect
      A B X x.1 x.2.1 hAB hA hB hOdd count hCount
    rw [hTotal,hT,← hDegree,← hEqR] at hw
    exact_mod_cast hw
  · intro hEven v hv
    have hCross : crossingIncidence R X v ≤ a := by
      rcases mem_union.mp hv with h | h
      · exact (boundary_whole_cut_crossing_le_exterior G R X A x.1 v h hA hCopies).trans
          (hOutside false v h)
      · exact (boundary_whole_cut_crossing_le_exterior G R X B x.2.1 v h hB hCopies).trans
          (hOutside true v h)
    have hEvenCut : 2 * a ≤ R.cutSize X ∨ R.cutSize X = G.cutSize X := by
      rcases hTests hEven with hLarge | hZero
      · rw [← hEqR] at hLarge
        exact Or.inl (by exact_mod_cast hLarge)
      · have hLoss : loss = 0 := by
          apply sum_eq_zero
          intro p _
          by_cases hp : 0 < count p
          · rw [hZero p hp,mul_zero]
          · rw [Nat.eq_zero_of_not_pos hp,zero_mul]
        exact Or.inr (by simpa only [hLoss,add_zero] using hEq)
    exact boundary_residual_toggle_cut_bound G R hG hR hOddG hCopies X v hEven hCross hEvenCut

end OverfullWork.ChenShan
