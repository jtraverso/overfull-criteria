module

public import OverfullWork.ChenShanCycleDestinationGeometry
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

/-- The transfer slots and the visits in the expanded cycle give the
same three physical cells, with slot zero at the successor visit. -/
noncomputable def transferVisitEquiv : Fin 3 ≃ ExpandedCycleVisit where
  toFun := ofTransferIndex
  invFun
    | .betweenSuccessors => 0
    | .betweenPredecessors => 1
    | .forward => 2
  left_inv := by intro i; fin_cases i <;> simp [ofTransferIndex]
  right_inv := by intro i; cases i <;> simp [ofTransferIndex]

/-- A transfer batch on one side of an interval embeds into the
expanded cycle without identifying different physical cells. -/
noncomputable def transferCopyEmbedding {I W K : Type*} (w : W) (base : K ↪ I) :
    K × Fin 3 ↪ Copy W I where
  toFun p := (w,base p.1,ofTransferIndex p.2)
  inj' := by
    intro p p' h
    exact Prod.ext (base.injective (congrArg (fun a : Copy W I => a.2.1) h))
      (transferVisitEquiv.injective (congrArg (fun a : Copy W I => a.2.2) h))

/-- Realize the routes of one transfer batch using the regularity of
the host on every required pair of the physical destination. The
contracted graph supplies routes on base clusters, while the tests
and actual vertex moves refer to the host graph. -/
theorem exists_tested_equalization_on_expanded_cycle
    {I W K V L Q : Type*} [Fintype I] [Fintype W] [Fintype K] [Fintype V]
    [Fintype L] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : SimpleGraph I) (s : I ≃ I) (r : W ≃ W) (start : I) (w : W)
    (base opposite : K ↪ I) (hMatched : ∀ i, opposite i = s (base i))
    (hCycle : ∀ i, R.Adj i (s i))
    (P : I → Finset V) (B : K × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (A : K → Finset V) (hA : ∀ i, A i ⊆ B (i,0))
    (added : K → ℕ) (m u c : ℕ) (hm : 0 < m) (hc : 4*c ≤ m)
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (hSize : ∀ i, m ≤ (A i).card)
    {q : ℕ} (src : Fin q → K) (dst : Fin q → K × Fin 3)
    (hSrc : ∀ i, (univ.filter (fun j => src j = i)).card = added i-u)
    (hDst : ∀ i k, (univ.filter (fun j => dst j = (i,k))).card =
      if k = 0 then u-added i else u)
    (tails : Fin q → List K)
    (hPath : ∀ j, Route (chenShanTransferGraph R base opposite)
      (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup)
    (hCap : ∀ i, transferDepartureCount src (fun j => (dst j).1) tails
      (fun j => decide ((dst j).2 ≠ 0)) i ≤ c)
    (O : L → Copy W I × Q → Finset V) (size : L → ℕ)
    (loss : L → Copy W I × Q → ℕ)
    (d η ε μ σ : ℝ) (hd : 0 ≤ d) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hσ : 0 ≤ σ) (hErr : 2*η ≤ ε) (hSlice : η ≤ ε*σ)
    (hHalf : d ≤ μ/4) (hDensityMargin : η+ε ≤ μ)
    (hBudget : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card Q*ε ≤ 1/2)
    (hSource : ∀ i, A i ⊆ P (base i))
    (hSourceSize : ∀ i, ((P (base i)).card:ℝ)*σ ≤ (A i).card)
    (hReg : ∀ a b, R.Adj a b → G.IsUniform η (P b) (P a) ∧
      2*μ ≤ (G.edgeDensity (P b) (P a):ℝ))
    (hNonempty : ∀ a, (P a).Nonempty)
    (hOld : ∀ l b q, O l (b,q) ⊆ P b.2.1)
    (hOldSize : ∀ l b q, ((P b.2.1).card:ℝ)*ε ≤ (O l (b,q)).card)
    (hGrow : ∀ l b q, size l ≤ 2*(O l (b,q)).card)
    (hLoss : ∀ l b q, (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card)
    (ω : V → ℝ) (hω : ∀ x, 0 ≤ ω x) :
    let copy := transferCopyEmbedding w base
    let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
    ∃ (C : K × Fin 3 → Finset V) (f : (Σ j, (E j : Type _)) → V),
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ p, (C p).card = m+u) ∧ Function.Injective f ∧
      (∑ e, ω (f e)) ≤ (4*(c:ℝ)/m)*(∑ v ∈ univ.biUnion A, ω v) ∧
      ThreeCellAdjustmentBounds B C c u ∧
      (∀ p x, x ∈ C p \ B p ↔ ∃ e, e.2.val.2 = p ∧ f e = x) ∧
      ∃ tests : ∀ i : K, K × Fin 3 → TransferDestinationTests (J := L × (Copy W I × Q)) G (A i),
        (∀ (e : Σ j, (E j : Type _)) j, j ∈ (tests e.2.val.1.1 e.2.val.2).indices →
          (tests e.2.val.1.1 e.2.val.2).threshold j ≤
            PrunedCore.neighboursIn G ((tests e.2.val.1.1 e.2.val.2).target j) (f e)) ∧
        (∀ (e : Σ j, (E j : Type _)) b q, required s r start (copy e.2.val.2) b → ∀ l,
          (l,(b,q)) ∈ (tests e.2.val.1.1 e.2.val.2).indices ∧
          (tests e.2.val.1.1 e.2.val.2).target (l,(b,q)) = O l (b,q) ∧
          ⌈d*size l+loss l (b,q)⌉₊ ≤ (tests e.2.val.1.1 e.2.val.2).threshold (l,(b,q))) := by
  intro copy E
  let D := chenShanTransferGraph R base opposite
  have hArc (i j) (h : D.Adj i j) : R.Adj (base i) (s (base j)) := by
    change i ≠ j ∧ R.Adj (base i) (opposite j) at h
    simpa only [hMatched j] using h.2
  have hLocal (i p) (h : admissibleThreeCellStep D (i,0) p) :
      ∃ tests : TransferDestinationTests (J := L × (Copy W I × Q)) G (A i),
        ∀ b q, required s r start (copy p) b → ∀ l,
          (l,(b,q)) ∈ tests.indices ∧ tests.target (l,(b,q)) = O l (b,q) ∧
          ⌈d*size l+loss l (b,q)⌉₊ ≤ tests.threshold (l,(b,q)) := by
    exact exists_transfer_tests G s r start R.Adj (fun _ _ h => h.symm) hCycle
      P (base i) (copy p) (A i)
      (transfer_move_of_admissible_step s R.Adj base D hArc h) O size loss
      d η ε μ σ hd hε hεOne hσ hErr hSlice hHalf hDensityMargin hBudget (hSource i) (hSourceSize i)
      (hReg (base i)) (fun a _ => hNonempty a) (fun l b q _ => hOld l b q)
      (fun l b q _ => hOldSize l b q) (fun l b q _ => hGrow l b q) (fun l b q _ => hLoss l b q)
  let emptyTest (i : K) : TransferDestinationTests (J := L × (Copy W I × Q)) G (A i) :=
    { indices := ∅, parent := fun _ => ∅, target := fun _ => ∅,
      threshold := fun _ => 0, density := fun _ => 0, error := ε, error_pos := hε,
      budget := by simp, parent_nonempty := by simp, target_subset := by simp,
      target_size := by simp, regular := by simp, density_lower := by simp, degree_margin := by simp }
  let tests (i : K) (p : K × Fin 3) :=
    if h : admissibleThreeCellStep D (i,0) p then (hLocal i p h).choose else emptyTest i
  have hEligible (i p) (_ : admissibleThreeCellStep D (i,0) p) :
      (tests i p).eligible ⊆ A i ∧ m ≤ 2*(tests i p).eligible.card := by
    obtain ⟨hSub,hCount⟩ := (tests i p).eligible_spec (card_pos.mp (hm.trans_le (hSize i)))
    exact ⟨hSub,(hSize i).trans hCount⟩
  obtain ⟨C,f,hCD,hCover,hSizes,hInj,hMoves,hWeight,hChange,hArrive⟩ :=
    exists_equalization_with_destination_eligibility_and_changes D B hDis A hA added
      m u c hm hc hInitial src dst hSrc hDst tails hPath hCap
      (fun i p => (tests i p).eligible) hEligible ω hω
  refine ⟨C,f,hCD,hCover,hSizes,hInj,hWeight,hChange,hArrive,tests,?_,?_⟩
  · intro e j hj
    exact (mem_filter.mp (hMoves e).1).2 j hj
  · intro e
    have hp := lifted_transfer_arc_admissible (hPath e.1).1 e.2.property
    have hZero : e.2.val.1.2 = 0 := hp.1
    have hStep : admissibleThreeCellStep D (e.2.val.1.1,0) e.2.val.2 := by
      convert hp using 1
      exact Prod.ext rfl hZero.symm
    simpa only [tests,dite_eq_left hStep] using (hLocal _ _ hStep).choose_spec

end OverfullWork.ChenShan.ExpandedCycleVisit
