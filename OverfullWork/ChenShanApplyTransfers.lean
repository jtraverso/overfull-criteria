module

public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Number of moves with the specified origin or destination. -/
noncomputable def cellTransferCount {K M : Type*} [Fintype M] (cell : M → K) (k : K) : ℕ :=
  (univ.filter (fun e => cell e = k)).card

/-- Account for the changes of the actual cells, alongside the exact
net size identity. -/
structure CellTransferAccounting {K M V : Type*} [Fintype M]
    (B C : K → Finset V) (src dst : M → K) : Prop where
  balance : ∀ k, (C k).card + cellTransferCount src k =
    (B k).card + cellTransferCount dst k
  removed : ∀ k, (B k \ C k).card ≤ cellTransferCount src k
  inserted : ∀ k, (C k \ B k).card ≤ cellTransferCount dst k

/-- Simultaneously move the distinct selected vertices. Intermediate
times are unnecessary: every move takes its vertex from its initial
cell. The union and disjointness are preserved, and the exact size
identity charges one loss and one gain for each move. -/
theorem exists_apply_cell_transfers_with_accounting {K M V : Type*} [Fintype K] [Fintype M]
    (B : K → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (src dst : M → K) (v : M → V) (hInj : Function.Injective v)
    (hSource : ∀ e, v e ∈ B (src e)) :
    ∃ C : K → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ e, v e ∈ C (dst e)) ∧
      CellTransferAccounting B C src dst := by
  let loss (k : K) := (univ.filter (fun e => src e = k)).image v
  let gain (k : K) := (univ.filter (fun e => dst e = k)).image v
  let stay (k : K) := B k \ loss k
  have hLoss (k : K) : loss k ⊆ B k := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp he).2]
    exact hSource e
  have hInGain (e : M) : v e ∈ gain (dst e) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have hInLoss (e : M) : v e ∈ loss (src e) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have hStayGain (i j : K) : Disjoint (stay i) (gain j) := by
    apply disjoint_left.mpr
    intro x hs hg
    obtain ⟨e,_,rfl⟩ := mem_image.mp hg
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hs
    by_cases he : i = src e
    · rw [he] at hn
      exact hn (hInLoss e)
    · exact disjoint_left.mp (hDis he) hi (hSource e)
  have hGainGain (i j : K) (h : i ≠ j) : Disjoint (gain i) (gain j) := by
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨e',he',hv⟩ := mem_image.mp hj
    obtain rfl := hInj hv
    exact h ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2)
  let C (k : K) := stay k ∪ gain k
  refine ⟨C,?_,?_,fun e => mem_union_right _ (hInGain e),?_⟩
  · intro i j hij
    simp only [C,disjoint_union_left,disjoint_union_right]
    exact ⟨⟨(hDis hij).mono sdiff_subset sdiff_subset,(hStayGain j i).symm⟩,
      ⟨hStayGain i j,hGainGain i j hij⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      rcases mem_union.mp hi with hs | hg
      · exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_sdiff.mp hs).1⟩
      · obtain ⟨e,_,rfl⟩ := mem_image.mp hg
        exact mem_biUnion.mpr ⟨src e,mem_univ _,hSource e⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      by_cases hs : x ∈ loss i
      · obtain ⟨e,_,rfl⟩ := mem_image.mp hs
        exact mem_biUnion.mpr ⟨dst e,mem_univ _,mem_union_right _ (hInGain e)⟩
      · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_sdiff.mpr ⟨hi,hs⟩)⟩
  · refine ⟨?_,?_,?_⟩
    · intro k
      unfold cellTransferCount
      have hl : (loss k).card = (univ.filter (fun e => src e = k)).card :=
        card_image_of_injective _ hInj
      have hg : (gain k).card = (univ.filter (fun e => dst e = k)).card :=
        card_image_of_injective _ hInj
      have hs : (stay k).card + (loss k).card = (B k).card := card_sdiff_add_card_eq_card (hLoss k)
      rw [show (C k).card = (stay k).card+(gain k).card from card_union_of_disjoint (hStayGain k k),
        ← hl,← hg]
      omega
    · intro k
      have hSub : B k \ C k ⊆ loss k := by
        intro v hv
        obtain ⟨hB,hC⟩ := mem_sdiff.mp hv
        by_contra hn
        exact hC (mem_union_left _ (mem_sdiff.mpr ⟨hB,hn⟩))
      exact (card_le_card hSub).trans_eq (card_image_of_injective _ hInj)
    · intro k
      have hSub : C k \ B k ⊆ gain k := by
        intro v hv
        obtain ⟨hC,hB⟩ := mem_sdiff.mp hv
        exact (mem_union.mp hC).resolve_left (fun h => hB (mem_sdiff.mp h).1)
      exact (card_le_card hSub).trans_eq (card_image_of_injective _ hInj)

/-- Every new member of a cell comes from an incoming move. Since the
selected vertices are distinct and no move has the same source and
destination, the arrival bound is attained. -/
theorem cell_transfer_arrivals_iff {K M V : Type*} [Fintype M]
    (B C : K → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (src dst : M → K) (v : M → V) (hInj : Function.Injective v)
    (hSource : ∀ e, v e ∈ B (src e)) (hDest : ∀ e, v e ∈ C (dst e))
    (hDifferent : ∀ e, src e ≠ dst e) (hCounts : CellTransferAccounting B C src dst)
    (k : K) (x : V) :
    x ∈ C k \ B k ↔ ∃ e, dst e = k ∧ v e = x := by
  let gain := (univ.filter (fun e => dst e = k)).image v
  have hSub : gain ⊆ C k \ B k := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    have hk := (mem_filter.mp he).2
    exact mem_sdiff.mpr ⟨hk ▸ hDest e,fun hy =>
      disjoint_left.mp (hDis (fun h => hDifferent e (h.trans hk.symm))) (hSource e) hy⟩
  have hGain : gain.card = cellTransferCount dst k := card_image_of_injective _ hInj
  have hEq : gain = C k \ B k :=
    eq_of_subset_of_card_le hSub ((hCounts.inserted k).trans_eq hGain.symm)
  rw [← hEq]
  simp only [gain,mem_image,mem_filter,mem_univ,true_and]

/-- Apply distinct moves and obtain the exact size identity. -/
theorem exists_apply_cell_transfers {K M V : Type*} [Fintype K] [Fintype M]
    (B : K → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (src dst : M → K) (v : M → V) (hInj : Function.Injective v)
    (hSource : ∀ e, v e ∈ B (src e)) :
    ∃ C : K → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ e, v e ∈ C (dst e)) ∧
      ∀ k, (C k).card + (univ.filter (fun e => src e = k)).card =
        (B k).card + (univ.filter (fun e => dst e = k)).card := by
  obtain ⟨C,hDisC,hCover,hMove,hCount⟩ :=
    exists_apply_cell_transfers_with_accounting B hDis src dst v hInj hSource
  exact ⟨C,hDisC,hCover,hMove,hCount.balance⟩

end OverfullWork.ChenShan
