module

public import OverfullWork.ChenShanJointTransferBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Assemble all tested transfer batches on the actual coarse index type.
The same edit budget gives marked-visit capacity and the rounded margin.
The resulting partition and the destination tests use the same labels,
product cells, and losses. -/
theorem exists_tested_spanning_refinement_after_transfers {V K L J T : Type*}
    [Fintype V] [Fintype K] [Fintype L] [Fintype J] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (labels : L → Finset V)
    (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    {support : Finset V}
    (hLabelsSpan : univ.biUnion labels = support)
    (O : L → K × (J × T) → Finset V)
    (B P : L → K × T → Finset V)
    (mark : K → J) (m u : L → ℕ) (c : L → T → ℕ)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hBefore : ∀ l, univ.biUnion (B l) = labels l)
    (hSub : ∀ l a t, univ.biUnion (fun j => O l (a,(j,t))) ⊆ B l (a,t))
    (hTransfer : ∀ l t, univ.biUnion (fun a => P l (a,t)) =
      univ.biUnion (fun a => B l (a,t)))
    (hBeforeDis : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (hBatchDis : ∀ l t, Pairwise (fun a b => Disjoint (P l (a,t)) (P l (b,t))))
    (hSize : ∀ l a, (P l a).card = Fintype.card J*(m l+u l))
    (hDepart : ∀ l a t, (B l (a,t) \ P l (a,t)).card ≤ c l t)
    (γ μ d : ℝ) (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*c l t ≤ γ*((m l:ℝ)+u l))
    (required : K → K → Prop) {M : L → T → Type*}
    (dest : ∀ l t, M l t → K) (moved : ∀ l t, M l t → V)
    (hArrivals : ∀ l a t x, x ∈ P l (a,t) \ B l (a,t) →
      ∃ e, dest l t e = a ∧ moved l t e = x)
    (source : ∀ l t, M l t → Finset V)
    (tests : ∀ l t e, TransferDestinationTests (J := L × (K × (J × T))) G (source l t e))
    (hPassed : ∀ l t e i, i ∈ (tests l t e).indices →
      (tests l t e).threshold i ≤
        PrunedCore.neighboursIn G ((tests l t e).target i) (moved l t e)) :
    let initial l a t := univ.biUnion (fun j => O l (a,(j,t)))
    let clean a := univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let final a := univ.biUnion (fun t => labelledCell P (a,t))
    let loss (l : L) (i : K × (J × T)) :=
      c l i.2.2 + if i.2.1 = mark i.1 then Fintype.card J*u l+c l i.2.2 else 0
    (∀ l a t x, x ∈ B l (a,t) \ initial l a t →
      ∀ b q, required a b → ∀ j,
        ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) →
    (∀ l t e b q, required (dest l t e) b → ∀ j,
      (j,(b,q)) ∈ (tests l t e).indices ∧ (tests l t e).target (j,(b,q)) = O j (b,q) ∧
      ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ (tests l t e).threshold (j,(b,q))) →
    (∀ l a q, m l+u l ≤ 2*(O l (a,q)).card ∧
      (loss l (a,q):ℝ)+1 ≤ (μ/2)*(O l (a,q)).card) ∧
    (∀ x ∈ coarseAdded clean final, ∀ a b q, x ∈ final a → required a b → ∀ j,
      ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) ∧
    Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = support ∧
      ∃ C : L → K × (J × T) → Finset V,
        (∀ l a t, univ.biUnion (fun j => C l (a,(j,t))) = P l (a,t)) ∧
        (∀ l i, C l i ⊆ labels l) ∧
        (∀ l a q, (O l (a,q) \ C l (a,q)).card ≤ loss l (a,q)) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)),
          (∀ a q, (F a).cells q = labelledCell C (a,q)) ∧
          ∀ a j, j ≠ mark a → (F a).row j ⊆ clean a := by
  intro initial clean final loss hInserted hTargets
  have hCosts (l : L) (t : T) :=
    marked_capacity_and_rounded_margin_of_edit_budget (m l) (u l) (c l t)
      (Fintype.card J) γ μ hγ hγOne hγSmall (hRound l) (hEdit l t)
  obtain ⟨hDis,hCover,C,hCovers,hC,hLoss,F,hCells,hMarked⟩ :=
    exists_spanning_refinement_after_transfers labels hLabels hLabelsSpan O B P mark m u c
      hOldDis hOldSize hBefore hSub hTransfer hBeforeDis hBatchDis hSize hDepart
      (fun l t => (hCosts l t).1)
  have hInitial (l : L) (a : K) (t : T) : initial l a t ⊆ clean a := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨(j,t),mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hj⟩⟩
  refine ⟨?_,?_,hDis,hCover,C,hCovers,hC,fun l a q => hLoss l a q.1 q.2,F,hCells,hMarked⟩
  · rintro l a ⟨j,t⟩
    rw [hOldSize]
    have hBound : loss l (a,(j,t)) ≤ Fintype.card J*u l+2*c l t := by
      dsimp [loss]
      split_ifs <;> omega
    exact ⟨(hCosts l t).2.1,
      (add_le_add_left (show (loss l (a,(j,t)):ℝ) ≤ (↑(Fintype.card J*u l+2*c l t):ℝ) by
        exact_mod_cast hBound) 1).trans (hCosts l t).2.2⟩
  · simpa only [Nat.cast_add] using rounded_tests_of_labelled_arrivals G O
      (fun l i => initial l i.1 i.2) B P hInitial hDis required (fun l => m l+u l) loss d
      (fun l a t x hx b q h j => by simpa only [Nat.cast_add] using hInserted l a t x hx b q h j)
      dest moved hArrivals source tests hPassed
      (fun l t e b q h j => by simpa only [Nat.cast_add] using hTargets l t e b q h j)

end OverfullWork.ChenShan
