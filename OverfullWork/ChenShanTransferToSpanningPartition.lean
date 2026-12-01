module

public import OverfullWork.ChenShanSpanningLabelledPartition
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- A loss from the cleaned cluster is also a departure from the
cluster just before transfer. The exact arrival count therefore gives
the capacity required for the marked visit. -/
theorem marked_capacity_of_transfer {V J : Type*} [Fintype J]
    (O : J → Finset V) (B P : Finset V) (m u c : ℕ)
    (hDis : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOld : ∀ j, (O j).card = m)
    (hSub : univ.biUnion O ⊆ B)
    (hSize : P.card = Fintype.card J*(m+u))
    (hLoss : (B \ P).card ≤ c) (hCap : Fintype.card J*u+c ≤ m+u) :
    (P \ univ.biUnion O).card ≤ m+u := by
  rw [coarse_arrival_card_of_growth O P m u hDis hOld hSize]
  exact (Nat.add_le_add_left ((card_le_card (sdiff_subset_sdiff hSub Subset.rfl)).trans hLoss) _).trans hCap

/-- The actual transfer cover is counted batch by batch. Within a
label, a batch is indexed by the second-refinement class and may keep
the two sides separate by preserving each side union independently. -/
theorem labelled_transfer_spans {V K L T : Type*}
    [Fintype V] [Fintype K] [Fintype L] [Fintype T]
    (labels : L → Finset V) (B P : L → K × T → Finset V)
    (hBefore : ∀ l, univ.biUnion (B l) = labels l)
    (hTransfer : ∀ l t, univ.biUnion (fun a => P l (a,t)) =
      univ.biUnion (fun a => B l (a,t)))
    {support : Finset V}
    (hLabelsSpan : univ.biUnion labels = support) :
    (∀ l i, P l i ⊆ labels l) ∧ univ.biUnion (labelledCell P) = support := by
  have hCover (l : L) : univ.biUnion (P l) = labels l := by
    rw [← hBefore l]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a,t⟩,_,hp⟩ := mem_biUnion.mp hx
      have h : x ∈ univ.biUnion (fun k => B l (k,t)) :=
        hTransfer l t ▸ mem_biUnion.mpr ⟨a,mem_univ _,hp⟩
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨(b,t),mem_univ _,hb⟩
    · intro hx
      obtain ⟨⟨a,t⟩,_,hb⟩ := mem_biUnion.mp hx
      have h : x ∈ univ.biUnion (fun k => P l (k,t)) :=
        (hTransfer l t).symm ▸ mem_biUnion.mpr ⟨a,mem_univ _,hb⟩
      obtain ⟨b,_,hp⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨(b,t),mem_univ _,hp⟩
  refine ⟨fun l i => (subset_biUnion_of_mem (P l) (mem_univ i)).trans_eq (hCover l),?_⟩
  rw [← hLabelsSpan]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨l,mem_univ _,hCover l ▸ mem_biUnion.mpr ⟨i,mem_univ _,hl⟩⟩
  · intro hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((hCover l).symm ▸ hl)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hi⟩⟩

/-- Disjointness across different batches follows from disjointness
before transfer and the unchanged vertex union of each batch. -/
theorem labelled_transfer_disjoint {V K L T : Type*} [Fintype K]
    (B P : L → K × T → Finset V)
    (hBeforeDis : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (hCover : ∀ l t, univ.biUnion (fun a => P l (a,t)) =
      univ.biUnion (fun a => B l (a,t)))
    (hBatchDis : ∀ l t, Pairwise (fun a b => Disjoint (P l (a,t)) (P l (b,t)))) :
    ∀ l, Pairwise (fun i j => Disjoint (P l i) (P l j)) := by
  rintro l ⟨a,t⟩ ⟨b,v⟩ hn
  by_cases ht : t = v
  · subst v
    exact hBatchDis l t (fun h => hn (Prod.ext h rfl))
  · apply disjoint_left.mpr
    intro x ha hb
    have hx : x ∈ univ.biUnion (fun k => B l (k,t)) :=
      hCover l t ▸ mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
    have hy : x ∈ univ.biUnion (fun k => B l (k,v)) :=
      hCover l v ▸ mem_biUnion.mpr ⟨b,mem_univ _,hb⟩
    obtain ⟨a',_,ha'⟩ := mem_biUnion.mp hx
    obtain ⟨b',_,hb'⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hBeforeDis l (fun h => ht (congrArg Prod.snd h))) ha' hb'

/-- Build the spanning coarse clusters and the equal product refinement
from the outputs of the labelled transfers. The size budget for
placing arrivals charges their net growth and the departure bound. -/
theorem exists_spanning_refinement_after_transfers {V K L J T : Type*}
    [Fintype V] [Fintype K] [Fintype L] [Fintype J] [Fintype T]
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
    (hCap : ∀ l t, Fintype.card J*u l+c l t ≤ m l+u l) :
    let clean (a : K) := univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let final (a : K) := univ.biUnion (fun t => labelledCell P (a,t))
    Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = support ∧
      ∃ C : L → K × (J × T) → Finset V,
        (∀ l a t, univ.biUnion (fun j => C l (a,(j,t))) = P l (a,t)) ∧
        (∀ l i, C l i ⊆ labels l) ∧
        (∀ l a j t, (O l (a,(j,t)) \ C l (a,(j,t))).card ≤
          c l t + if j = mark a then Fintype.card J*u l+c l t else 0) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)),
          (∀ a q, (F a).cells q = labelledCell C (a,q)) ∧
          ∀ a j, j ≠ mark a → (F a).row j ⊆ clean a := by
  intro clean final
  obtain ⟨hLabel,hSpan⟩ := labelled_transfer_spans labels B P hBefore hTransfer hLabelsSpan
  have hLocalDis (l : L) (a : K) (t : T) :
      Pairwise (fun j k : J => Disjoint (O l (a,(j,t))) (O l (a,(k,t)))) :=
    fun _ _ hjk => hOldDis l (fun h => hjk (congrArg (fun p : K × (J × T) => p.2.1) h))
  have hArr (l : L) (a : K) (t : T) :
      (P l (a,t) \ univ.biUnion (fun j => O l (a,(j,t)))).card ≤ Fintype.card J*u l+c l t := by
    rw [coarse_arrival_card_of_growth _ _ _ _ (hLocalDis l a t) (fun j => hOldSize l (a,(j,t))) (hSize l _)]
    exact Nat.add_le_add_left
      ((card_le_card (sdiff_subset_sdiff (hSub l a t) Subset.rfl)).trans (hDepart l a t)) _
  obtain ⟨C,hCovers,hCLabel,_,hLoss,hFinalDis,hFinalCov,F,hCells,hRows⟩ :=
    exists_spanning_labelled_product_refinement labels hLabels O P mark m u
      hOldDis hOldSize hLabel (labelled_transfer_disjoint B P hBeforeDis hTransfer hBatchDis) hSize hSpan (fun l a t => (hArr l a t).trans (hCap l t))
  refine ⟨hFinalDis,hFinalCov,C,hCovers,hCLabel,?_,F,hCells,hRows⟩
  intro l a j t
  have hSubcell : O l (a,(j,t)) ⊆ B l (a,t) :=
    (subset_biUnion_of_mem (fun k => O l (a,(k,t))) (mem_univ j)).trans (hSub l a t)
  refine (hLoss l a j t).trans (Nat.add_le_add
    ((card_le_card (sdiff_subset_sdiff hSubcell Subset.rfl)).trans (hDepart l a t)) ?_)
  split_ifs
  · exact hArr l a t
  · exact le_rfl

/-- Build the spanning coarse clusters and the equal product refinement
from the outputs of the three-cell transfers. The only size budget for
placing arrivals charges their net growth and the published departure
bound at the first slot. -/
theorem exists_spanning_refinement_after_three_cell_transfers {V I L J T : Type*}
    [Fintype V] [Fintype I] [Fintype L] [Fintype J] [Fintype T]
    (labels : L → Finset V)
    (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    (hLabelsSpan : univ.biUnion labels = univ)
    (O : L → (I × Fin 3) × (J × T) → Finset V)
    (B P : L → (I × Fin 3) × T → Finset V)
    (mark : I × Fin 3 → J) (m u : L → ℕ) (c : L → T → ℕ)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hBefore : ∀ l, univ.biUnion (B l) = labels l)
    (hSub : ∀ l a t, univ.biUnion (fun j => O l (a,(j,t))) ⊆ B l (a,t))
    (hTransfer : ∀ l t, univ.biUnion (fun a => P l (a,t)) =
      univ.biUnion (fun a => B l (a,t)))
    (hBeforeDis : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (hBatchDis : ∀ l t, Pairwise (fun a b => Disjoint (P l (a,t)) (P l (b,t))))
    (hSize : ∀ l a, (P l a).card = Fintype.card J*(m l+u l))
    (hChanges : ∀ l t, ThreeCellAdjustmentBounds (fun a => B l (a,t)) (fun a => P l (a,t))
      (c l t) (Fintype.card J*u l))
    (hCap : ∀ l t, Fintype.card J*u l+c l t ≤ m l+u l) :
    let clean (a : I × Fin 3) := univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let final (a : I × Fin 3) := univ.biUnion (fun t => labelledCell P (a,t))
    Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = univ ∧
      ∃ C : L → (I × Fin 3) × (J × T) → Finset V,
        (∀ l a t, univ.biUnion (fun j => C l (a,(j,t))) = P l (a,t)) ∧
        (∀ l i, C l i ⊆ labels l) ∧
        (∀ l a j t, (O l (a,(j,t)) \ C l (a,(j,t))).card ≤
          c l t + if j = mark a then Fintype.card J*u l+c l t else 0) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)),
          (∀ a q, (F a).cells q = labelledCell C (a,q)) ∧
          ∀ a j, j ≠ mark a → (F a).row j ⊆ clean a := by
  apply exists_spanning_refinement_after_transfers labels hLabels hLabelsSpan O B P mark m u c
    hOldDis hOldSize hBefore hSub hTransfer hBeforeDis hBatchDis hSize _ hCap
  intro l a t
  exact ((hChanges l t).removed a).trans (by split_ifs <;> omega)

end OverfullWork.ChenShan
