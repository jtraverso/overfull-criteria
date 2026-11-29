module

public import OverfullWork.ChenShanProductRefinementUniformity
public import OverfullWork.ChenShanSpecialReserveTransfer
public import OverfullWork.OsthusStadenCloseRefinement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

/-- The additions to a cell are paid by the loss of old vertices
together with the change in cell size. -/
theorem added_card_le_product_cell_changes {V : Type*} (B A U : Finset V) :
    ((A ∩ U).card:ℝ) ≤
      (max (B \ (A \ U)).card ((A \ U) \ B).card:ℕ) + |(B.card:ℝ)-A.card| := by
  have hParts : ((A \ U).card:ℝ)+((A ∩ U).card:ℝ) = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A U
  have hOld : (B.card:ℝ) ≤ ((B \ (A \ U)).card:ℝ)+((A \ U).card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card : B.card ≤ _)
  have hEdits : ((B \ (A \ U)).card:ℝ) ≤
      (max (B \ (A \ U)).card ((A \ U) \ B).card:ℕ) := by
    exact_mod_cast (le_max_left _ _ : (B \ (A \ U)).card ≤ max _ ((A \ U) \ B).card)
  have hSize : (A.card:ℝ)-B.card ≤ |(B.card:ℝ)-A.card| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith only [hParts,hOld,hEdits,hSize]

private theorem profile_change_of_product_cell_edits {V : Type*} (B A U Q : Finset V) {γ : ℝ}
    (hBudget : (max (B \ (A \ U)).card ((A \ U) \ B).card:ℕ) +
      |(B.card:ℝ)-A.card| ≤ γ*A.card) :
    |profileCount A Q-profileCount B Q| ≤ (2*γ)*A.card := by
  have hOld := profile_count_dist_le (A \ U) B Q
  rw [max_comm] at hOld
  have hNew := profile_count_dist_le A (A \ U) Q
  have hAdded : A \ (A \ U) = A ∩ U := by
    ext x
    simp
  rw [hAdded,sdiff_eq_empty_iff_subset.mpr sdiff_subset,card_empty,_root_.max_zero] at hNew
  change |profileCount A Q-profileCount (A \ U) Q| ≤ _ at hNew
  change |profileCount (A \ U) Q-profileCount B Q| ≤ _ at hOld
  have hTri := abs_sub_le (profileCount A Q) (profileCount (A \ U) Q) (profileCount B Q)
  have hSize := added_card_le_product_cell_changes B A U
  linarith only [hOld,hNew,hTri,hSize,hBudget,abs_nonneg ((B.card:ℝ)-A.card)]

private theorem profile_count_biUnion {V I : Type*} [Fintype I] (C : I → Finset V)
    (hC : Pairwise (fun i j => Disjoint (C i) (C j))) (Q : Finset V) :
    profileCount (univ.biUnion C) Q = ∑ i, profileCount (C i) Q := by
  unfold profileCount
  rw [biUnion_inter,card_biUnion (fun i _ j _ hij =>
    (hC hij).mono inter_subset_left inter_subset_left),Nat.cast_sum]

private theorem profile_discrepancy_biUnion {V I : Type*} [Fintype I] (A B : I → Finset V)
    (hA : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) (Q : Finset V) {δ : ℝ}
    (hCell : ∀ i, |profileCount (A i) Q-profileCount (B i) Q| ≤ δ*(A i).card) :
    |profileCount (univ.biUnion A) Q-profileCount (univ.biUnion B) Q| ≤
      δ*(univ.biUnion A).card := by
  rw [profile_count_biUnion A hA,profile_count_biUnion B hB,← sum_sub_distrib,
    card_biUnion (fun i _ j _ h => hA h),Nat.cast_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hCell i)

private theorem profile_count_biUnion_centered {V I : Type*} [Fintype I]
    (A : I → Finset V) (hA : Pairwise (fun i j => Disjoint (A i) (A j))) (Q : Finset V)
    (b η : ℝ) (h : ∀ i, |profileCount (A i) Q-b| ≤ η*b) :
    |profileCount (univ.biUnion A) Q-(Fintype.card I:ℝ)*b| ≤ η*((Fintype.card I:ℝ)*b) := by
  have hConst : (∑ _ : I, b) = (Fintype.card I:ℝ)*b := by simp
  rw [profile_count_biUnion A hA,← hConst,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

/-- The two projections of a uniform product partition are uniform with
the same error. This applies to the initial cells obtained by nested
splits, before vertices are moved between clusters. -/
theorem uniform_projections_of_product_cells {V J T X : Type*} [Fintype J] [Fintype T]
    [Nonempty J] [Nonempty T] (old : J × T → Finset V) (profiles : X → Finset V)
    (hDis : Pairwise (fun q r => Disjoint (old q) (old r))) {η : ℝ}
    (hUniform : ∀ q, UniformProfileCell profiles (univ.biUnion old) (old q)
      (Fintype.card (J × T)) η) :
    (∀ j, UniformProfileCell profiles (univ.biUnion old)
      (univ.biUnion (fun t => old (j,t))) (Fintype.card J) η) ∧
    (∀ t, UniformProfileCell profiles (univ.biUnion old)
      (univ.biUnion (fun j => old (j,t))) (Fintype.card T) η) := by
  have hJ : (0:ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hT : (0:ℝ) < Fintype.card T := by exact_mod_cast (Fintype.card_pos (α := T))
  constructor
  · intro j x hx
    have h := profile_count_biUnion_centered (fun t : T => old (j,t))
      (fun _ _ h => hDis (fun e => h (congrArg Prod.snd e))) (profiles x)
      (profileCount (univ.biUnion old) (profiles x)/(Fintype.card (J × T):ℝ)) η
      (fun t => hUniform (j,t) x hx)
    rw [Fintype.card_prod,Nat.cast_mul] at h
    have hScale (z : ℝ) : (Fintype.card T:ℝ)*(z/((Fintype.card J:ℝ)*Fintype.card T)) =
        z/(Fintype.card J:ℝ) := by field_simp
    rwa [hScale] at h
  · intro t x hx
    have h := profile_count_biUnion_centered (fun j : J => old (j,t))
      (fun _ _ h => hDis (fun e => h (congrArg Prod.fst e))) (profiles x)
      (profileCount (univ.biUnion old) (profiles x)/(Fintype.card (J × T):ℝ)) η
      (fun j => hUniform (j,t) x hx)
    rw [Fintype.card_prod,Nat.cast_mul] at h
    have hScale (z : ℝ) : (Fintype.card J:ℝ)*(z/((Fintype.card J:ℝ)*Fintype.card T)) =
        z/(Fintype.card T:ℝ) := by field_simp
    rwa [hScale] at h

namespace ProductRefinement

/-- One budget on the product cells controls the parent cluster and the
two projected refinements. The initial tests may include every vertex
of the final graph, including the vertices placed during adjustment. -/
theorem uniform_marginals_after_product_cell_changes {V J T X : Type*} [Fintype J] [Fintype T]
    {P : Finset V} {m : ℕ} (F : ProductRefinement (J := J) (K := T) P m)
    (old : J × T → Finset V) (U : Finset V) (profiles : X → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (old i) (old j)))
    {γ η ε : ℝ} (hη : 0 ≤ η) (hOrder : η ≤ ε)
    (hThreshold : η*((univ.biUnion old).card:ℝ)+(2*γ)*P.card ≤ ε*P.card)
    (hError : (2+η)*(2*γ) ≤ (ε-η)*ε)
    (hBudget : ∀ q, (max (old q \ (F.cells q \ U)).card
      ((F.cells q \ U) \ old q).card:ℕ) + |((old q).card:ℝ)-(F.cells q).card| ≤
        γ*(F.cells q).card)
    (hRows : ∀ j, UniformProfileCell profiles (univ.biUnion old)
      (univ.biUnion (fun t => old (j,t))) (Fintype.card J) η)
    (hCols : ∀ t, UniformProfileCell profiles (univ.biUnion old)
      (univ.biUnion (fun j => old (j,t))) (Fintype.card T) η) :
    (∀ j, UniformProfileCell profiles P (F.row j) (Fintype.card J) ε) ∧
    (∀ t, UniformProfileCell profiles P (F.column t) (Fintype.card T) ε) := by
  have hCell (q : J × T) (x : X) :
      |profileCount (F.cells q) (profiles x)-profileCount (old q) (profiles x)| ≤
        (2*γ)*(F.cells q).card :=
    profile_change_of_product_cell_edits (old q) (F.cells q) U (profiles x) (hBudget q)
  have hParent (x : X) :
      |profileCount P (profiles x)-profileCount (univ.biUnion old) (profiles x)| ≤ (2*γ)*P.card := by
    rw [← F.cover]
    exact profile_discrepancy_biUnion _ _ F.disjoint hDis (profiles x) (fun q => hCell q x)
  have hMove (B A : Finset V) (l : ℕ) (hl : 0 < l) (hSize : P.card = l*A.card)
      (hBase : UniformProfileCell profiles (univ.biUnion old) B l η)
      (hDiscrepancy : ∀ x, |profileCount A (profiles x)-profileCount B (profiles x)| ≤
        (2*γ)*A.card) : UniformProfileCell profiles P A l ε := by
    apply uniformProfileCell_of_adjusted_scaled_discrepancies profiles profiles
      (univ.biUnion old) B P A hl hSize (p := 1) (δ := 2*γ) one_pos hη hOrder
    · simpa only [one_mul] using hThreshold
    · exact hError
    · exact hBase
    · simpa only [one_mul] using hParent
    · simpa only [one_mul] using hDiscrepancy
  constructor
  · intro j
    apply hMove _ _ _ (Fintype.card_pos_iff.mpr ⟨j⟩)
      (by rw [F.parent_card,F.row_card,Nat.mul_assoc]) (hRows j)
    intro x
    exact profile_discrepancy_biUnion _ _
      (fun _ _ h => F.disjoint (fun he => h (congrArg Prod.snd he)))
      (fun _ _ h => hDis (fun he => h (congrArg Prod.snd he))) (profiles x)
      (fun t => hCell (j,t) x)
  · intro t
    apply hMove _ _ _ (Fintype.card_pos_iff.mpr ⟨t⟩)
      (by rw [F.parent_card,F.column_card,Nat.mul_comm (Fintype.card J),Nat.mul_assoc]) (hCols t)
    intro x
    exact profile_discrepancy_biUnion _ _
      (fun _ _ h => F.disjoint (fun he => h (congrArg Prod.fst he)))
      (fun _ _ h => hDis (fun he => h (congrArg Prod.fst he))) (profiles x)
      (fun j => hCell (j,t) x)

end ProductRefinement

end OverfullWork.ChenShan
