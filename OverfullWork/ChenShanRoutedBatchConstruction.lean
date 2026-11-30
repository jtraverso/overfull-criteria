module

public import OverfullWork.ChenShanCommonRoutedScales
public import OverfullWork.ChenShanRoutedDestinationTests
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

/-- Generate and realize the routes of a label and block using the same
departure and loss budgets as the spanning refinement. The common scale
bounds supply the rounding margin in every labelled target cell. -/
theorem exists_routed_batch_with_common_cost_bounds
    {I W K V L J T : Type*} [Fintype I] [Fintype W] [Fintype K] [Fintype V]
    [Fintype L] [Fintype J] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : SimpleGraph I) [DecidableRel R.Adj] (s : I ≃ I) (r : W ≃ W) (start : I) (w : W)
    (base opposite : K ↪ I) (hMatched : ∀ i, opposite i = s (base i))
    (hCycle : ∀ i, R.Adj i (s i))
    (P : I → Finset V) (B : K × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (A : K → Finset V) (hA : ∀ i, A i ⊆ B (i,0))
    (m u : L → ℕ) (cap : L → T → ℕ) (label : L) (block : T)
    (O : L → Copy W I × (J × T) → Finset V) (mark : Copy W I → J)
    (added : K → ℕ) (reach width forbidden congestion startCap : ℕ)
    (reachAfter : ℕ)
    (hExpand : BipartiteRobustMargin.ExpandsTo R (univ.map base) (univ.map opposite)
      (reach+1) width)
    (hReach : 0 < reachAfter) (hForbidden : forbidden+reachAfter ≤ reach)
    (hOut : ∀ i, width+forbidden+1 ≤ PrunedCore.neighboursIn R (univ.map opposite) (base i))
    (hIn : ∀ i, width+1 ≤ PrunedCore.neighboursIn R (univ.map base) (opposite i))
    (hCongestion : Fintype.card K ≤ congestion*(forbidden+1))
    (hTotal : (∑ i, added i) = 3*Fintype.card K*(Fintype.card J*u label))
    (hStarts : ∀ i, added i-Fintype.card J*u label ≤ startCap)
    (hCap : 3*congestion*(Fintype.card K/reachAfter+3)*(Fintype.card J*u label)+1+
      startCap+2*(Fintype.card J*u label) ≤ cap label block)
    (hEnough : 4*cap label block ≤ Fintype.card J*m label)
    (hVisits : 0 < Fintype.card J) (hm : 0 < m label)
    (hInitial : ∀ i k, (B (i,k)).card = Fintype.card J*m label+(if k = 0 then added i else 0))
    (hSize : ∀ i, Fintype.card J*m label ≤ (A i).card)
    (d η ε μ σ : ℝ) (hd : 0 ≤ d) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hσ : 0 ≤ σ) (hErr : 2*η ≤ ε) (hSlice : η ≤ ε*σ)
    (hHalf : d ≤ μ/4) (hDensityMargin : η+ε ≤ μ)
    (hBudget : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card (J × T)*ε ≤ 1/2)
    (hSource : ∀ i, A i ⊆ P (base i))
    (hSourceSize : ∀ i, ((P (base i)).card:ℝ)*σ ≤ (A i).card)
    (hReg : ∀ a b, R.Adj a b → G.IsUniform η (P b) (P a) ∧
      2*μ ≤ (G.edgeDensity (P b) (P a):ℝ))
    (hNonempty : ∀ a, (P a).Nonempty)
    (hOld : ∀ l b q, O l (b,q) ⊆ P b.2.1)
    (hOldSize : ∀ l b q, ((P b.2.1).card:ℝ)*ε ≤ (O l (b,q)).card)
    (hOldCard : ∀ l b q, (O l (b,q)).card = m l)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l))
    (ω : V → ℝ) (hω : ∀ x, 0 ≤ ω x) :
    let copy := transferCopyEmbedding w base
    let q := ∑ i, (added i-Fintype.card J*u label)
    let loss (l : L) (i : Copy W I × (J × T)) :=
      cap l i.2.2 + if i.2.1 = mark i.1 then Fintype.card J*u l+cap l i.2.2 else 0
    ∃ (src : Fin q → K) (dst : Fin q → K × Fin 3) (tails : Fin q → List K),
      (∀ j, Route (chenShanTransferGraph R base opposite)
        (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup ∧
        (tails j).length ≤ Fintype.card K/reachAfter+3) ∧
    let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
    ∃ (C : K × Fin 3 → Finset V) (f : (Σ j, (E j : Type _)) → V),
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ p, (C p).card = Fintype.card J*(m label+u label)) ∧ Function.Injective f ∧
      (∑ e, ω (f e)) ≤ (4*(cap label block:ℝ)/(Fintype.card J*m label))*(∑ v ∈ univ.biUnion A, ω v) ∧
      ThreeCellAdjustmentBounds B C (cap label block) (Fintype.card J*u label) ∧
      (∀ p x, x ∈ C p \ B p ↔ ∃ e, e.2.val.2 = p ∧ f e = x) ∧
      ∃ tests : ∀ i : K, K × Fin 3 → TransferDestinationTests (J := L × (Copy W I × (J × T))) G (A i),
        (∀ (e : Σ j, (E j : Type _)) j, j ∈ (tests e.2.val.1.1 e.2.val.2).indices →
          (tests e.2.val.1.1 e.2.val.2).threshold j ≤
            PrunedCore.neighboursIn G ((tests e.2.val.1.1 e.2.val.2).target j) (f e)) ∧
        (∀ (e : Σ j, (E j : Type _)) b q, required s r start (copy e.2.val.2) b → ∀ l,
          (l,(b,q)) ∈ (tests e.2.val.1.1 e.2.val.2).indices ∧
          (tests e.2.val.1.1 e.2.val.2).target (l,(b,q)) = O l (b,q) ∧
          ⌈d*(m l+u l)+loss l (b,q)⌉₊ ≤ (tests e.2.val.1.1 e.2.val.2).threshold (l,(b,q))) := by
  intro copy q loss
  obtain ⟨src,dst,tails,hSrc,hDst,hRoutes,hDepart⟩ :=
    exists_chenShan_three_cell_reduced_schedule R base opposite
      reach reachAfter width forbidden (Fintype.card J*u label) congestion startCap
      hExpand hReach hForbidden hOut hIn hCongestion added hTotal hStarts
  have hCosts (l : L) (t : T) :=
    marked_capacity_and_rounded_margin_of_edit_budget (m l) (u l) (cap l t)
      (Fintype.card J) γ μ hγ hγOne hγSmall (hRound l) (hEdit l t)
  have hGrow (l) (b) (p : J × T) : m l+u l ≤ 2*(O l (b,p)).card := by
    rw [hOldCard]
    exact (hCosts l p.2).2.1
  have hLoss (l) (b) (p : J × T) : (loss l (b,p):ℝ)+1 ≤ (μ/2)*(O l (b,p)).card := by
    have hNat : loss l (b,p) ≤ Fintype.card J*u l+2*cap l p.2 := by
      dsimp [loss]
      split_ifs <;> omega
    rw [hOldCard]
    have hReal : (loss l (b,p):ℝ) ≤ (↑(Fintype.card J*u l+2*cap l p.2):ℝ) := by
      exact_mod_cast hNat
    exact (add_le_add_left hReal 1).trans (hCosts l p.2).2.2
  have hM := Nat.mul_pos hVisits hm
  obtain ⟨C,f,hCD,hCover,hCard,hInj,hWeight,hChange,hArrive,tests,hPassed,hTargets⟩ :=
    exists_tested_equalization_on_expanded_cycle G R s r start w base opposite hMatched hCycle
      P B hDis A hA added (Fintype.card J*m label) (Fintype.card J*u label) (cap label block)
      hM hEnough hInitial hSize src dst hSrc hDst tails
      (fun j => ⟨(hRoutes j).1,(hRoutes j).2.1⟩) (fun i => (hDepart i).trans hCap)
      O (fun l => m l+u l) loss d η ε μ σ hd hε hεOne hσ hErr hSlice hHalf hDensityMargin hBudget
      hSource hSourceSize hReg hNonempty hOld hOldSize hGrow hLoss ω hω
  refine ⟨src,dst,tails,hRoutes,C,f,hCD,hCover,?_,hInj,(by simpa only [Nat.cast_mul] using hWeight),hChange,hArrive,tests,hPassed,?_⟩
  · intro p
    rw [Nat.mul_add]
    exact hCard p
  · intro e b p h l
    simpa only [Nat.cast_add] using hTargets e b p h l

end OverfullWork.ChenShan.ExpandedCycleVisit
