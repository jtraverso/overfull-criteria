module

public import OverfullWork.ChenShanInitialJointProfiles
public import OverfullWork.ChenShanJointTransferBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

/-- Use the same labelled cell witnesses before and after transfer.
The final refinement gives the total cell size. The original vertex
loss and the rounded destination tests are accounted for label by label. -/
theorem normalization_inputs_of_labelled_transfer_cells
    {V K L J T : Type*} [Fintype V] [Fintype K] [Fintype L] [Fintype J] [Fintype T] [Nonempty J] [Nonempty T]
    (G : SimpleGraph V) (labels : L → Finset V)
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (O C : L → K × (J × T) → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (final : K → Finset V) (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (m u : L → ℕ) (hOldSize : ∀ l i, (O l i).card = m l)
    (F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)))
    (hCells : ∀ a q, (F a).cells q = labelledCell C (a,q))
    (mark : K → J) (c : L → T → ℕ)
    (hLoss : ∀ l a j t, (O l (a,(j,t)) \ C l (a,(j,t))).card ≤
      c l t + if j = mark a then Fintype.card J*u l+c l t else 0)
    (owner : V → K) (hOwner : ∀ x, x ∈ final (owner x))
    (required : K → K → Prop) (ρ : K → K → ℝ)
    (d η κ εProduct γ α : ℝ) (hη : 0 ≤ η) (hProduct : 0 ≤ εProduct)
    (hCombined : εProduct+γ ≤ α)
    (hMargin : ∀ a b, required a b → η+κ ≤ ρ a b)
    (hBudget : ∀ a b, required a b → η*(ρ a b+κ)+κ ≤ εProduct)
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*c l t ≤ γ*((m l:ℝ)+u l)) :
    let old := fun a q => labelledCell O (a,q)
    let clean := fun a => univ.biUnion (old a)
    let U := coarseAdded clean final
    let loss := fun l (i : K × (J × T)) =>
      c l i.2.2 + if i.2.1 = mark i.1 then Fintype.card J*u l+c l i.2.2 else 0
    (∀ a q, UniformProfileCell (outProfile (retainedDigraph G))
      (clean a) (old a q) (Fintype.card (J × T)) η) →
    (∀ a b, required a b →
      IsSuperregularPair (retainedDigraph G) κ (ρ a b) (clean a) (clean b)) →
    (∀ x ∈ U, ∀ b q, required (owner x) b → ∀ l,
      ⌈d*(m l+u l)+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card) →
    (∀ a q, (max (old a q \ ((F a).cells q \ U)).card
      (((F a).cells q \ U) \ old a q).card:ℝ) +
      |((old a q).card:ℝ)-((F a).cells q).card| ≤ γ*((F a).cells q).card) ∧
    (∀ a q, εProduct*(old a q).card +
      (max (old a q \ ((F a).cells q \ U)).card (((F a).cells q \ U) \ old a q).card:ℝ) +
      |((old a q).card:ℝ)-((F a).cells q).card| ≤ α*((F a).cells q).card) ∧
    (∀ x ∈ U, ∀ b q, required (owner x) b →
      ⌈d*((F b).cells q).card+((old b q \ ((F b).cells q \ U)).card:ℝ)⌉₊ ≤
        ((old b q).filter (G.Adj x)).card) ∧
    (∀ x ∉ U, ∀ b q, required (owner x) b →
      |(((old b q).filter (G.Adj x)).card:ℝ)-ρ (owner x) b*(old b q).card| ≤
        εProduct*(old b q).card) := by
  intro old clean U loss hUniform hClean hTests
  have hOld (a : K) (q : J × T) : old a q ⊆ clean a :=
    subset_biUnion_of_mem _ (mem_univ q)
  have hFinal (a : K) (q : J × T) : (F a).cells q ⊆ final a :=
    (subset_biUnion_of_mem (F a).cells (mem_univ q)).trans_eq (F a).cover
  have hOldCard (a : K) (q : J × T) : (old a q).card = ∑ l, m l := by
    change (labelledCell O (a,q)).card = _
    rw [labelledCell_card labels hLabels O hO]
    simp only [hOldSize]
  have hGrow (a : K) (q : J × T) : ((F a).cells q).card = (old a q).card+∑ l, u l := by
    rw [(F a).size q,hOldCard,sum_add_distrib]
  have hBudgetSum (a : K) (q : J × T) :
      (∑ l, ((loss l (a,q):ℝ)+2*u l)) ≤ γ*((F a).cells q).card := by
    rw [(F a).size q,Nat.cast_sum]
    simp only [Nat.cast_add]
    refine (sum_le_sum (fun l _ => ?_)).trans
      (joint_transfer_edit_budget m u c (Fintype.card J) γ hEdit q.2)
    apply add_le_add_left
    exact_mod_cast (Nat.add_le_add_left (show
      (if q.1 = mark a then Fintype.card J*u l+c l q.2 else 0) ≤ Fintype.card J*u l+c l q.2
        by split_ifs <;> omega) (c l q.2))
  have hLossSum (a : K) (q : J × T) :
      (old a q \ ((F a).cells q \ U)).card ≤ ∑ l, loss l (a,q) := by
    rw [hCells]
    have he := labelled_original_cell_loss_eq labels hLabels O C hO hC clean final Prod.fst hDis
      (a,q) (hOld a q) (hCells a q ▸ hFinal a q)
    change (old a q \ (labelledCell C (a,q) \ U)).card = _ at he
    rw [he]
    exact sum_le_sum (fun l _ => hLoss l a q.1 q.2)
  have hCellEdit (a : K) (q : J × T) :
      (max (old a q \ ((F a).cells q \ U)).card (((F a).cells q \ U) \ old a q).card:ℝ) +
        |((old a q).card:ℝ)-((F a).cells q).card| ≤ γ*((F a).cells q).card := by
    have hLoss' : (old a q \ (F a).cells q).card ≤ ∑ l, loss l (a,q) :=
      (card_le_card (sdiff_subset_sdiff Subset.rfl sdiff_subset)).trans (hLossSum a q)
    have h := original_cell_edit_budget (old a q) ((F a).cells q) (clean a)
      (hOld a q) hLoss' (hGrow a q)
    rw [← cell_sdiff_coarseAdded clean final hDis (hFinal a q)] at h
    refine h.trans ((le_of_eq ?_).trans (hBudgetSum a q))
    rw [Nat.cast_sum,Nat.cast_sum,mul_sum,←sum_add_distrib]
  have hOldPair (a : K) : Pairwise (fun q r => Disjoint (old a q) (old a r)) :=
    fun _ _ h => labelledCell_pairwise_disjoint labels hLabels O hO hOldDis
      (fun e => h (congrArg Prod.snd e))
  refine ⟨hCellEdit,?_,?_,original_product_degrees_of_cleaned_pairs G old
    (fun _ => ∑ l, m l) hOldPair hOldCard final owner required ρ η κ εProduct hη
    hMargin hBudget hOwner hUniform hClean⟩
  · intro a q
    have hLe : ((old a q).card:ℝ) ≤ ((F a).cells q).card := by
      exact_mod_cast ((hGrow a q).symm ▸ Nat.le_add_right (old a q).card (∑ l, u l))
    have hScale := mul_le_mul_of_nonneg_left hLe hProduct
    have hAlpha := mul_le_mul_of_nonneg_right hCombined (Nat.cast_nonneg (α := ℝ) ((F a).cells q).card)
    linarith only [hScale,hAlpha,hCellEdit a q]
  · intro x hx b q hr
    let Q := univ.filter (G.Adj x)
    have hFilter (A : Finset V) : A ∩ Q = A.filter (G.Adj x) := by ext y; simp [Q]
    apply Nat.ceil_le.mpr
    rw [←hFilter]
    change _ ≤ profileCount (labelledCell O (b,q)) Q
    rw [labelledCell_profileCount labels hLabels O hO]
    have hCard : ((F b).cells q).card = ∑ l, (m l+u l) := (F b).size q
    have hPart : (∑ l, (d*((m l:ℝ)+u l)+loss l (b,q))) ≤
        ∑ l, profileCount (O l (b,q)) Q := by
      refine sum_le_sum (fun l _ => ?_)
      have ht := Nat.ceil_le.mp (hTests x hx b q hr l)
      rw [←hFilter] at ht
      simpa only [Nat.cast_add,profileCount] using ht
    refine le_trans ?_ hPart
    rw [hCard,Nat.cast_sum]
    simp only [Nat.cast_add]
    rw [mul_sum]
    calc
      _ ≤ (∑ l : L, d*((m l:ℝ)+u l))+(∑ l : L, (loss l (b,q):ℝ)) :=
        add_le_add le_rfl (by exact_mod_cast hLossSum b q)
      _ = _ := sum_add_distrib.symm

/-- The old and final product refinements determine the growth of the
parent exactly. Thus the product-cell edit estimate also preserves both
marginal neighborhood profiles on the same final rows and columns. -/
theorem uniform_marginals_of_joint_profiles_after_transfers
    {V J T X : Type*} [Fintype J] [Fintype T]
    {Pold P : Finset V} {mold m : ℕ}
    (F₀ : ProductRefinement (J := J) (K := T) Pold mold)
    (F : ProductRefinement (J := J) (K := T) P m)
    (U : Finset V) (profiles : X → Finset V)
    (hGrow : mold ≤ m) {η γ ε : ℝ}
    (hη : 0 ≤ η) (hThreshold : η+2*γ ≤ ε) (hOrder : η ≤ ε)
    (hError : (2+η)*(2*γ) ≤ (ε-η)*ε)
    (hEdit : ∀ q, (max (F₀.cells q \ (F.cells q \ U)).card
      ((F.cells q \ U) \ F₀.cells q).card:ℝ) +
      |((F₀.cells q).card:ℝ)-(F.cells q).card| ≤ γ*(F.cells q).card)
    (hRows : ∀ j, UniformProfileCell profiles Pold (F₀.row j) (Fintype.card J) η)
    (hCols : ∀ t, UniformProfileCell profiles Pold (F₀.column t) (Fintype.card T) η) :
    (∀ j, UniformProfileCell profiles P (F.row j) (Fintype.card J) ε) ∧
    (∀ t, UniformProfileCell profiles P (F.column t) (Fintype.card T) ε) := by
  have hSize : Pold.card ≤ P.card := by
    rw [F₀.parent_card,F.parent_card]
    exact Nat.mul_le_mul_left _ hGrow
  refine F.uniform_marginals_after_product_cell_changes F₀.cells U profiles F₀.disjoint
    hη hOrder ?_ hError (fun q => by simpa only [Nat.cast_max] using hEdit q) ?_ ?_
  · rw [F₀.cover]
    calc
      _ ≤ η*(P.card:ℝ)+(2*γ)*P.card := add_le_add
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hSize) hη) le_rfl
      _ = (η+2*γ)*P.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hThreshold (by positivity)
  · intro j
    simpa only [F₀.cover,ProductRefinement.row] using hRows j
  · intro t
    simpa only [F₀.cover,ProductRefinement.column] using hCols t

end OverfullWork.ChenShan
