module

public import OverfullWork.ChenShanAdjustedRefinementUniformity
public import OverfullWork.ChenShanOrdinaryWalkSampling
public import OverfullWork.ChenShanDesignatedVisitPlacement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

/-- Added vertices are determined by the cleaned coarse cluster, even
when the final product cell differs from the initial product cell. -/
noncomputable def coarseAdded {V K : Type*} [Fintype K]
    (clean final : K → Finset V) : Finset V :=
  univ.biUnion (fun a => final a \ clean a)

theorem mem_coarseAdded_iff {V K : Type*} [Fintype K]
    (clean final : K → Finset V) (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    {a : K} {x : V} (hx : x ∈ final a) :
    x ∈ coarseAdded clean final ↔ x ∉ clean a := by
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp h
    have hab : a = b := by
      by_contra hne
      exact disjoint_left.mp (hDis hne) hx (mem_sdiff.mp hb).1
    subst b
    exact (mem_sdiff.mp hb).2
  · intro h
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_sdiff.mpr ⟨hx,h⟩⟩

/-- Original vertices in a final cell are exactly the vertices of that
cell that were in its cleaned coarse cluster. -/
theorem cell_sdiff_coarseAdded {V K : Type*} [Fintype K]
    (clean final : K → Finset V) (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    {a : K} {A : Finset V} (hA : A ⊆ final a) :
    A \ coarseAdded clean final = A ∩ clean a := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,hU⟩ := mem_sdiff.mp h
    exact mem_inter.mpr ⟨hx,not_not.mp (fun hc =>
      hU ((mem_coarseAdded_iff clean final hDis (hA hx)).mpr hc))⟩
  · intro h
    obtain ⟨hx,hc⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hx,fun hU => (mem_coarseAdded_iff clean final hDis (hA hx)).mp hU hc⟩

/-- Keeping the arrivals from outside the cleaned cluster in the
designated rows suffices for the ordinary steps of the refined walk.
Moving an original vertex to another row cannot create an added vertex. -/
theorem original_rows_of_unrequired_walk_step {V K J : Type*} [Fintype K] {l : ℕ}
    (clean final : K → Finset V) (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (A : K × J → Finset V) (hSub : ∀ i, A i ⊆ final i.1)
    (visit : Fin l → K × J) (required : K → K → Prop)
    (hArrivals : ∀ w, ¬(A (visit w) ⊆ clean (visit w).1) →
      required (visit ((finRotate l).symm w)).1 (visit w).1 ∧
      required (visit w).1 (visit (finRotate l w)).1)
    {w : Fin l} (hw : ¬required (visit w).1 (visit (finRotate l w)).1) :
    A (visit w) ⊆ clean (visit w).1 ∧
      A (visit (finRotate l w)) ⊆ clean (visit (finRotate l w)).1 := by
  have hAdded (w' : Fin l) :
      (A (visit w') ∩ coarseAdded clean final).Nonempty →
        required (visit ((finRotate l).symm w')).1 (visit w').1 ∧
        required (visit w').1 (visit (finRotate l w')).1 := by
    rintro ⟨x,hx⟩
    obtain ⟨hxA,hxU⟩ := mem_inter.mp hx
    exact hArrivals w' (fun h =>
      (mem_coarseAdded_iff clean final hDis (hSub _ hxA)).mp hxU (h hxA))
  obtain ⟨hA,hB⟩ := ordinary_cells_of_unrequired_cyclic_step (A ∘ visit)
    (coarseAdded clean final) (Prod.fst ∘ visit) required hAdded hw
  exact ⟨fun x hx => not_not.mp (fun h => disjoint_left.mp hA hx
      ((mem_coarseAdded_iff clean final hDis (hSub _ hx)).mpr h)),
    fun x hx => not_not.mp (fun h => disjoint_left.mp hB hx
      ((mem_coarseAdded_iff clean final hDis (hSub _ hx)).mpr h))⟩

private theorem sdiff_card_le_sum_of_changes {V : Type*} (A B C : Finset V) :
    (A \ C).card ≤ (A \ B).card+(B \ C).card := by
  have hSub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨hA,hC⟩
    by_cases hB : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hB,hC⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hA,hB⟩)
  exact (card_le_card hSub).trans (card_union_le _ _)

/-- Equalizing the visit classes within a cluster keeps all arrivals
in the designated class. The vertices used to fill other classes
belong to the cleaned coarse cluster. -/
theorem exists_equalized_visits_preserving_coarse_arrivals {V J : Type*} [Fintype J]
    (B : J → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (clean : Finset V) (k : J) (m : ℕ)
    (hInside : ∀ j ≠ k, B j ⊆ clean)
    (hAddedSize : (B k \ clean).card ≤ m)
    (hTotal : (∑ j, (B j).card) = Fintype.card J*m)
    (hSmall : ∀ j ≠ k, (B j).card ≤ m) :
    ∃ C : J → Finset V,
      (∀ j, (C j).card = m) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      univ.biUnion C = univ.biUnion B ∧
      C k \ clean = B k \ clean ∧ C k ⊆ B k ∧ (B k \ C k).card = (B k).card-m ∧
      (∀ j ≠ k, B j ⊆ C j ∧ C j ⊆ clean ∧
        (C j \ B j).card = m-(B j).card) ∧
      (∀ (O : J → Finset V) j, (O j \ C j).card ≤ (O j \ B j).card +
        if j = k then (B k).card-m else 0) := by
  obtain ⟨C,hSize,hCD,hCover,hKeep,hCk,hLoss,hRest⟩ := exists_equalize_designated_visit
    B hDis k (B k \ clean) m sdiff_subset hAddedSize hTotal hSmall
  refine ⟨C,hSize,hCD,hCover,?_,hCk,hLoss,?_,?_⟩
  · apply le_antisymm (sdiff_subset_sdiff hCk Subset.rfl)
    intro x hx
    exact mem_sdiff.mpr ⟨hKeep hx,(mem_sdiff.mp hx).2⟩
  · intro j hj
    obtain ⟨hOld,hNew,_,hCount⟩ := hRest j hj
    refine ⟨hOld,?_,hCount⟩
    intro x hx
    by_cases hxOld : x ∈ B j
    · exact hInside j hj hxOld
    · have hxMoved := hNew (mem_sdiff.mpr ⟨hx,hxOld⟩)
      exact not_not.mp fun h => (mem_sdiff.mp hxMoved).2
        (mem_sdiff.mpr ⟨(mem_sdiff.mp hxMoved).1,h⟩)

  · intro O j
    refine (sdiff_card_le_sum_of_changes (O j) (B j) (C j)).trans ?_
    by_cases hj : j = k
    · subst j
      simp only [hLoss,ite_true,le_refl]
    · rw [sdiff_eq_empty_iff_subset.mpr (hRest j hj).1,card_empty,ite_eq_right hj]

/-- If the old aligned cell contains only originals and the new cell
grows by `u`, a loss bound `c` controls the discrepancy of the original
part by `c + u`. The separate size term costs `u` again. -/
theorem original_cell_edit_budget {V : Type*} (O C P : Finset V) {c u : ℕ}
    (hOld : O ⊆ P) (hLoss : (O \ C).card ≤ c) (hSize : C.card = O.card+u) :
    (max (O \ (C ∩ P)).card ((C ∩ P) \ O).card:ℝ) +
      |(O.card:ℝ)-C.card| ≤ (c:ℝ)+2*u := by
  have hEq : O \ (C ∩ P) = O \ C := by
    ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,fun hx => h.2 ⟨hx,hOld h.1⟩⟩,
      fun h => ⟨h.1,fun hx => h.2 hx.1⟩⟩
  have hGain : (C \ O).card = (O \ C).card+u := by
    have hC := card_sdiff_add_card_inter C O
    have hO := card_sdiff_add_card_inter O C
    rw [inter_comm C O,hSize] at hC
    omega
  have hMax : max (O \ (C ∩ P)).card ((C ∩ P) \ O).card ≤ c+u := by
    rw [hEq]
    refine max_le (hLoss.trans (Nat.le_add_right _ _)) ?_
    exact (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.rfl : O ⊆ O))).trans
      (hGain.le.trans (Nat.add_le_add_right hLoss u))
  have hAbs : |(O.card:ℝ)-C.card| = u := by
    rw [hSize,Nat.cast_add,show (O.card:ℝ)-((O.card:ℝ)+u) = -(u:ℝ) by ring,
      abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hAbs]
  have hMaxR : (max (O \ (C ∩ P)).card ((C ∩ P) \ O).card:ℝ) ≤ (c:ℝ)+u := by
    exact_mod_cast hMax
  linarith only [hMaxR]

/-- Sum the per-label losses and account for growth without treating
moves within the same coarse cluster as arrivals. -/
theorem labelled_cell_edit_budget {V K I L : Type*} [Fintype K] [Fintype L]
    (labels : L → Finset V) (hLabels : Pairwise (fun a b => Disjoint (labels a) (labels b)))
    (O C : L → I → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (clean final : K → Finset V) (parent : I → K)
    (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (hOld : ∀ i, labelledCell O i ⊆ clean (parent i))
    (hFinal : ∀ i, labelledCell C i ⊆ final (parent i))
    (loss : L → I → ℕ) (u : L → ℕ)
    (hLoss : ∀ l i, (O l i \ C l i).card ≤ loss l i)
    (hSize : ∀ l i, (C l i).card = (O l i).card+u l) (i : I) :
    let A := labelledCell C i
    let B := labelledCell O i
    let U := coarseAdded clean final
    (max (B \ (A \ U)).card ((A \ U) \ B).card:ℝ) + |(B.card:ℝ)-A.card| ≤
      ∑ l, ((loss l i:ℝ)+2*u l) := by
  intro A B U
  have hLoss' : (B \ A).card ≤ ∑ l, loss l i := by
    change (labelledCell O i \ labelledCell C i).card ≤ _
    rw [labelledCell_sdiff_card labels hLabels O C hO hC]
    exact sum_le_sum fun l _ => hLoss l i
  have hSize' : A.card = B.card+∑ l, u l := by
    change (labelledCell C i).card = (labelledCell O i).card+_
    rw [labelledCell_card labels hLabels C hC,labelledCell_card labels hLabels O hO]
    simp only [hSize,sum_add_distrib]
  change (max (B \ (A \ coarseAdded clean final)).card
    ((A \ coarseAdded clean final) \ B).card:ℝ) + _ ≤ _
  rw [cell_sdiff_coarseAdded clean final hDis (hFinal i)]
  have h := original_cell_edit_budget B A (clean (parent i)) (hOld i) hLoss' hSize'
  simpa only [sum_add_distrib,← mul_sum,Nat.cast_sum] using h

/-- The exact one-sided loss of originals in an aligned cell is the
sum of old vertices removed in the separate labels. An old vertex
that remains in the aligned cell is always an original. -/
theorem labelled_original_cell_loss_eq {V K I L : Type*} [Fintype K] [Fintype L]
    (labels : L → Finset V) (hLabels : Pairwise (fun a b => Disjoint (labels a) (labels b)))
    (O C : L → I → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (clean final : K → Finset V) (parent : I → K)
    (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (i : I) (hOld : labelledCell O i ⊆ clean (parent i))
    (hFinal : labelledCell C i ⊆ final (parent i)) :
    (labelledCell O i \ (labelledCell C i \ coarseAdded clean final)).card =
      ∑ l, (O l i \ C l i).card := by
  rw [cell_sdiff_coarseAdded clean final hDis hFinal]
  have hEq : labelledCell O i \ (labelledCell C i ∩ clean (parent i)) =
      labelledCell O i \ labelledCell C i := by
    ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,fun hx => h.2 ⟨hx,hOld h.1⟩⟩,
      fun h => ⟨h.1,fun hx => h.2 hx.1⟩⟩
  rw [hEq,labelledCell_sdiff_card labels hLabels O C hO hC]

/-- The rounded local destination tests pay the global one-sided
loss. Their sum supplies the exact threshold required by retained
normalization on the assembled product cell. -/
theorem labelled_rounded_destination_tests_pay_original_loss {V K I L : Type*}
    [Fintype K] [Fintype L]
    (labels : L → Finset V) (hLabels : Pairwise (fun a b => Disjoint (labels a) (labels b)))
    (O C : L → I → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (clean final : K → Finset V) (parent : I → K)
    (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (i : I) (hOld : labelledCell O i ⊆ clean (parent i))
    (hFinal : labelledCell C i ⊆ final (parent i))
    (Q : Finset V) (d : ℝ) (loss : L → ℕ)
    (hLoss : ∀ l, (O l i \ C l i).card ≤ loss l)
    (hTest : ∀ l, ⌈d*(C l i).card+loss l⌉₊ ≤ ((O l i) ∩ Q).card) :
    ⌈d*(labelledCell C i).card+
      ((labelledCell O i \ (labelledCell C i \ coarseAdded clean final)).card:ℝ)⌉₊ ≤
        (labelledCell O i ∩ Q).card := by
  apply Nat.ceil_le.mpr
  change _ ≤ profileCount (labelledCell O i) Q
  rw [labelled_original_cell_loss_eq labels hLabels O C hO hC clean final parent hDis i hOld hFinal,
    labelledCell_card labels hLabels C hC,
    labelledCell_profileCount labels hLabels O hO i Q,Nat.cast_sum,Nat.cast_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro l _
  have h := Nat.ceil_le.mp (hTest l)
  change d*(C l i).card+loss l ≤ profileCount (O l i) Q at h
  exact (add_le_add_right (by exact_mod_cast hLoss l) _).trans h

/-- On the assembled product refinement, the inserted and transferred
vertices may supply their local rounded tests independently. The
result is the rounded hypothesis for the oriented reserve construction. -/
theorem labelled_product_refinement_rounded_capacity
    {V K L J T : Type*} [Fintype V] [Fintype K] [Fintype L] [Fintype J] [Fintype T]
    (G : SimpleGraph V)
    (labels : L → Finset V) (hLabels : Pairwise (fun a b => Disjoint (labels a) (labels b)))
    (O C : L → K × (J × T) → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (hDis : ∀ l, Pairwise (fun i j => Disjoint (C l i) (C l j)))
    (final : K → Finset V)
    (hCover : ∀ a, univ.biUnion (fun q : J × T => labelledCell C (a,q)) = final a)
    (hFinalDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (size : L → ℕ) (hSize : ∀ l i, (C l i).card = size l)
    (owner : V → K) (required : K → K → Prop) (d : ℝ)
    (loss : L → K × (J × T) → ℕ)
    (hLoss : ∀ l i, (O l i \ C l i).card ≤ loss l i) :
    let old := fun a q => labelledCell O (a,q)
    let clean := fun a => univ.biUnion (old a)
    let U := coarseAdded clean final
    let F := labelledProductRefinement labels hLabels C hC hDis final size hSize hCover
    (∀ x ∈ U, ∀ b q, required (owner x) b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card) →
    ∀ x ∈ U, ∀ b q, required (owner x) b →
      ⌈d*((F b).cells q).card+((old b q \ ((F b).cells q \ U)).card:ℝ)⌉₊ ≤
        ((old b q).filter (G.Adj x)).card := by
  intro old clean U F hTests x hx b q hr
  let Q := univ.filter (G.Adj x)
  have hFilter (A : Finset V) : A ∩ Q = A.filter (G.Adj x) := by
    ext y
    simp [Q]
  have hOld : labelledCell O (b,q) ⊆ clean b := by
    intro y hy
    exact mem_biUnion.mpr ⟨q,mem_univ _,hy⟩
  have hFinal : labelledCell C (b,q) ⊆ final b := by
    intro y hy
    rw [← hCover b]
    exact mem_biUnion.mpr ⟨q,mem_univ _,hy⟩
  have hQuota := labelled_rounded_destination_tests_pay_original_loss labels hLabels O C hO hC
    clean final Prod.fst hFinalDis (b,q) hOld hFinal Q d (fun l => loss l (b,q))
    (fun l => hLoss l (b,q)) (fun l => by rw [hFilter,hSize]; exact hTests x hx b q hr l)
  rw [hFilter] at hQuota
  exact hQuota

/-- The product refinement assembled from the adjusted labels, with
the edit bound in the form consumed by the reserve geometry. The
return to the initial coarse cluster ignores reallocations between
its own product cells. -/
theorem labelled_product_refinement_edit_budget
    {V K L J T : Type*} [Fintype K] [Fintype L] [Fintype J] [Fintype T]
    (labels : L → Finset V) (hLabels : Pairwise (fun a b => Disjoint (labels a) (labels b)))
    (O C : L → K × (J × T) → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (hDis : ∀ l, Pairwise (fun i j => Disjoint (C l i) (C l j)))
    (final : K → Finset V)
    (hCover : ∀ a, univ.biUnion (fun q : J × T => labelledCell C (a,q)) = final a)
    (hFinalDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (m u : L → ℕ) (loss : L → K × (J × T) → ℕ)
    (hLoss : ∀ l i, (O l i \ C l i).card ≤ loss l i)
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hNewSize : ∀ l i, (C l i).card = m l+u l)
    (γ : ℝ)
    (hBudget : ∀ a q, (∑ l, ((loss l (a,q):ℝ)+2*u l)) ≤ γ*(∑ l, ((m l:ℝ)+u l))) :
    let old := fun a q => labelledCell O (a,q)
    let clean := fun a => univ.biUnion (old a)
    let U := coarseAdded clean final
    let F := labelledProductRefinement labels hLabels C hC hDis final
      (fun l => m l+u l) hNewSize hCover
    ∀ a q, (max (old a q \ ((F a).cells q \ U)).card
      (((F a).cells q \ U) \ old a q).card:ℝ) +
      |((old a q).card:ℝ)-((F a).cells q).card| ≤ γ*((F a).cells q).card := by
  intro old clean U F a q
  have hOld (i : K × (J × T)) : labelledCell O i ⊆ clean i.1 := by
    intro x hx
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hFinal (i : K × (J × T)) : labelledCell C i ⊆ final i.1 := by
    intro x hx
    rw [← hCover i.1]
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hGrow (l : L) (i : K × (J × T)) : (C l i).card = (O l i).card+u l := by
    rw [hOldSize,hNewSize]
  have hEdits := labelled_cell_edit_budget labels hLabels O C hO hC clean final Prod.fst
    hFinalDis hOld hFinal loss u hLoss hGrow (a,q)
  change (max (old a q \ ((F a).cells q \ U)).card
    (((F a).cells q \ U) \ old a q).card:ℝ) + _ ≤ _
  refine hEdits.trans ((hBudget a q).trans_eq ?_)
  rw [(F a).size q,Nat.cast_sum]
  simp only [Nat.cast_add]

/-- When the labelwise adjustments leave arrivals in their designated
visits, the assembled refinement satisfies the placement hypothesis
of the oriented reserve theorem. -/
theorem labelled_product_refinement_added_visits
    {V K L J T : Type*} [Fintype K] [Fintype L] [Fintype J] [Fintype T] {n : ℕ}
    (labels : L → Finset V) (hLabels : Pairwise (fun a b => Disjoint (labels a) (labels b)))
    (O C : L → K × (J × T) → Finset V)
    (hC : ∀ l i, C l i ⊆ labels l)
    (hDis : ∀ l, Pairwise (fun i j => Disjoint (C l i) (C l j)))
    (final : K → Finset V)
    (hCover : ∀ a, univ.biUnion (fun q : J × T => labelledCell C (a,q)) = final a)
    (hFinalDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (size : L → ℕ) (hSize : ∀ l i, (C l i).card = size l)
    (designated : L → K → T → J) (visit : Fin n → K × J) (required : K → K → Prop)
    (hInside : ∀ l a j t, j ≠ designated l a t →
      C l (a,(j,t)) ⊆ univ.biUnion (fun q : J × T => labelledCell O (a,q)))
    (hNeighbours : ∀ w l t, (visit w).2 = designated l (visit w).1 t →
      required (visit ((finRotate n).symm w)).1 (visit w).1 ∧
      required (visit w).1 (visit (finRotate n w)).1) :
    let clean := fun a => univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let U := coarseAdded clean final
    let F := labelledProductRefinement labels hLabels C hC hDis final size hSize hCover
    ∀ w, (((F (visit w).1).row (visit w).2) ∩ U).Nonempty →
      required (visit ((finRotate n).symm w)).1 (visit w).1 ∧
      required (visit w).1 (visit (finRotate n w)).1 := by
  intro clean U F w
  rintro ⟨x,hx⟩
  obtain ⟨hxRow,hxAdded⟩ := mem_inter.mp hx
  change x ∈ univ.biUnion (fun t : T => labelledCell C ((visit w).1,((visit w).2,t))) at hxRow
  obtain ⟨t,_,hxCell⟩ := mem_biUnion.mp hxRow
  have hxCoarse : x ∈ final (visit w).1 := by
    rw [← hCover (visit w).1]
    exact mem_biUnion.mpr ⟨((visit w).2,t),mem_univ _,hxCell⟩
  have hxForeign := (mem_coarseAdded_iff clean final hFinalDis hxCoarse).mp hxAdded
  obtain ⟨l,_,hxLabel⟩ := mem_biUnion.mp hxCell
  exact hNeighbours w l t (by
    by_contra h
    exact hxForeign (hInside l (visit w).1 (visit w).2 t h hxLabel))

end OverfullWork.ChenShan
