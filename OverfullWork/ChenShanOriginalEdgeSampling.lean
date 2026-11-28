module

public import OverfullWork.IndependentBernoulliSampling
public import OverfullWork.SignedEdgeSplit
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph IndependentBernoulliSampling
open scoped Classical

variable {V J : Type*} [Fintype V] [Fintype J]

private theorem exists_bernoulli_counts_of_budget {E : Type*} [Fintype E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hpOne : ∀ e, p e ≤ 1)
    (tests : J → Finset E) (M D : J → ℝ) (hM : ∀ j, 0 < M j)
    (hMean : ∀ j, mean p (tests j) ≤ M j)
    (hD : ∀ j, 0 ≤ D j) (hD' : ∀ j, D j ≤ 2*M j)
    (hUnion : (∑ j, 2 * Real.exp (-(D j ^ 2 / (4*M j)))) < 1) :
    ∃ s : E → Bool, ∀ j, |count (tests j) s - mean p (tests j)| < D j := by
  obtain ⟨s,hs⟩ := exists_avoiding_finite_events (mass p) (mass_nonneg p hp hpOne)
    (sum_mass p) (fun j s => D j ≤ |count (tests j) s-mean p (tests j)|)
    (fun j => 2*Real.exp (-(D j^2/(4*M j))))
    (fun j => abs_tail_bound_of_mean_le p hp hpOne (tests j) (hM j)
      (hMean j) (hD j) (hD' j)) hUnion
  exact ⟨s,fun j => lt_of_not_ge (hs j)⟩

/-- Use one Bernoulli variable per undirected edge, with rates allowed
to differ across coarse pairs. Each degree or rectangle test counts
an unordered edge at most once. -/
theorem exists_original_edge_sample_of_ordered_tests (O : SimpleGraph V)
    (p : Sym2 V → ℝ) (hp : ∀ e, 0 ≤ p e) (hpOne : ∀ e, p e ≤ 1)
    (P : J → Finset (V × V))
    (hEdge : ∀ j q, q ∈ P j → O.Adj q.1 q.2)
    (hInj : ∀ j, Set.InjOn (fun q : V × V => s(q.1,q.2)) (↑(P j) : Set (V × V)))
    (M D : J → ℝ) (hM : ∀ j, 0 < M j)
    (hMean : ∀ j, (∑ q ∈ P j, p s(q.1,q.2)) ≤ M j)
    (hD : ∀ j, 0 ≤ D j) (hD' : ∀ j, D j ≤ 2*M j)
    (hUnion : (∑ j, 2 * Real.exp (-(D j ^ 2 / (4*M j)))) < 1) :
    ∃ S : SimpleGraph V, S ≤ O ∧ ∀ j,
      |(((P j).filter (fun q => S.Adj q.1 q.2)).card : ℝ) -
        ∑ q ∈ P j, p s(q.1,q.2)| < D j := by
  let f (q : V × V) := s(q.1,q.2)
  let E (j : J) := (P j).image f
  have hCenter (j : J) : mean p (E j) = ∑ q ∈ P j, p (f q) := by
    change (∑ e ∈ (P j).image f, p e) = _
    exact sum_image (hInj j)
  obtain ⟨s,hs⟩ := exists_bernoulli_counts_of_budget p hp hpOne E M D hM
    (fun j => (hCenter j).trans_le (hMean j)) hD hD' hUnion
  let S := SignedEdgeSplit.selected O s
  refine ⟨S,SignedEdgeSplit.selected_le _ _,fun j => ?_⟩
  have hFilter : ((E j).filter (fun e => s e)) =
      ((P j).filter (fun q => S.Adj q.1 q.2)).image f := by
    unfold E
    rw [filter_image]
    congr 1
    ext q
    simp only [mem_filter]
    exact and_congr_right fun hq => by
      change s (f q) = true ↔ (SignedEdgeSplit.selected O s).Adj q.1 q.2
      rw [SignedEdgeSplit.selected_adj,and_iff_right (hEdge j q hq)]
  have hCard : count (E j) s = (((P j).filter (fun q => S.Adj q.1 q.2)).card : ℝ) := by
    unfold count
    rw [hFilter,card_image_of_injOn ((hInj j).mono (fun _ h => (mem_filter.mp h).1))]
  have hh := hs j
  rw [hCard,hCenter] at hh
  exact hh

end OverfullWork.ChenShan
