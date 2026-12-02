module

public import OverfullWork.ChenShanCrossingMatchingHistory
public import OverfullWork.DenseHall

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Neighbors in the two shores, read from an edge set of ordered pairs. -/
noncomputable def crossingRow (H : Finset (L × R)) (x : L) : Finset R :=
  univ.filter (fun y => (x,y) ∈ H)

noncomputable def crossingColumn (H : Finset (L × R)) (y : R) : Finset L :=
  univ.filter (fun x => (x,y) ∈ H)

omit [Fintype L] in
@[simp] theorem mem_crossingRow {H : Finset (L × R)} {x : L} {y : R} :
    y ∈ crossingRow H x ↔ (x,y) ∈ H := by simp [crossingRow]

omit [Fintype R] in
@[simp] theorem mem_crossingColumn {H : Finset (L × R)} {x : L} {y : R} :
    x ∈ crossingColumn H y ↔ (x,y) ∈ H := by simp [crossingColumn]

theorem crossingRows_card_sum (H : Finset (L × R)) : ∑ x, (crossingRow H x).card = H.card := by
  have hEq (x : L) :
      (crossingRow H x).map ⟨fun y => (x,y),fun _ _ h => congrArg Prod.snd h⟩ =
        H.filter (fun e => e.1 = x) := by
    ext ⟨a,b⟩
    simp only [mem_map,mem_crossingRow,mem_filter]
    constructor
    · rintro ⟨y,hy,he⟩
      cases he
      exact ⟨hy,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨b,h,rfl⟩
  calc
    _ = ∑ x, (H.filter (fun e => e.1 = x)).card := by simp only [← hEq,card_map]
    _ = _ := (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

theorem crossingColumns_card_sum (H : Finset (L × R)) : ∑ y, (crossingColumn H y).card = H.card := by
  have hEq (y : R) :
      (crossingColumn H y).map ⟨fun x => (x,y),fun _ _ h => congrArg Prod.fst h⟩ =
        H.filter (fun e => e.2 = y) := by
    ext ⟨a,b⟩
    simp only [mem_map,mem_crossingColumn,mem_filter]
    constructor
    · rintro ⟨x,hx,he⟩
      cases he
      exact ⟨hx,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨a,h,rfl⟩
  calc
    _ = ∑ y, (H.filter (fun e => e.2 = y)).card := by simp only [← hEq,card_map]
    _ = _ := (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

/-- The reserve edges in a repaired matching are indexed by exactly
the vertices where the reserve repair was applied. -/
theorem crossing_matching_reserve_card {X : Finset L} {Y : Finset R}
    (f : ↥Xᶜ ≃ ↥Yᶜ) (P : Finset (L × R)) (U : Finset ↥Xᶜ)
    (h : ∀ x : ↥Xᶜ, (x.val,(f x).val) ∈ P ↔ x ∈ U) :
    (crossingMatchingEdges f ∩ P).card = U.card := by
  let e : ↥Xᶜ ↪ L × R := ⟨fun x => (x.val,(f x).val),
    fun _ _ he => Subtype.ext (congrArg Prod.fst he)⟩
  have he : crossingMatchingEdges f ∩ P = U.map e := by
    ext ⟨x,y⟩
    simp only [mem_inter,mem_crossingMatchingEdges,mem_map]
    constructor
    · rintro ⟨⟨a,rfl,rfl⟩,ha⟩
      exact ⟨a,(h a).mp ha,rfl⟩
    · rintro ⟨a,ha,he⟩
      change (a.val,(f a).val) = (x,y) at he
      cases he
      exact ⟨⟨a,rfl,rfl⟩,(h a).mpr ha⟩
  rw [he,card_map]

/-- Deleting used edges from a reserve loses at most the largest
used reserve degree, both in degrees and in every neighborhood test. -/
theorem crossing_reserve_after_used_edges (P U : Finset (L × R)) (cap r t : ℕ)
    (hP : ∀ S : Finset L, t ≤ S.card → S.card+t ≤ Fintype.card L →
      S.card+(r+cap) ≤ (univ.filter (fun y : R =>
        r+cap ≤ (S.filter fun x => (x,y) ∈ P).card)).card)
    (hCap : ∀ y, (crossingColumn (P ∩ U) y).card ≤ cap) :
    ∀ S : Finset L, t ≤ S.card → S.card+t ≤ Fintype.card L →
      S.card+r ≤ (univ.filter (fun y : R => r ≤ (S.filter (fun x => (x,y) ∈ P \ U)).card)).card := by
  intro S hLo hHi
  have hSub : (univ.filter (fun y : R =>
      r+cap ≤ (S.filter fun x => (x,y) ∈ P).card)) ⊆
      (univ.filter (fun y : R => r ≤ (S.filter fun x => (x,y) ∈ P \ U).card)) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hDecomp : (S.filter fun x => (x,y) ∈ P) ⊆
        (S.filter fun x => (x,y) ∈ P \ U) ∪ crossingColumn (P ∩ U) y := by
      intro x hx
      obtain ⟨hxS,hxP⟩ := mem_filter.mp hx
      by_cases hu : (x,y) ∈ U
      · exact mem_union_right _ (mem_crossingColumn.mpr (mem_inter.mpr ⟨hxP,hu⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hxS,mem_sdiff.mpr ⟨hxP,hu⟩⟩)
    have hCount := (card_le_card hDecomp).trans (card_union_le _ _)
    have hOld := (mem_filter.mp hy).2
    have hLoss := hCap y
    omega
  have h := (hP S hLo hHi).trans (card_le_card hSub)
  omega

/-- The size of a set of vertices whose used reserve degree has
reached the cap is paid by the total number of used reserve edges. -/
theorem crossing_saturated_rows_card (F : Finset (L × R)) (cap : ℕ) :
    cap*(univ.filter (fun x => cap ≤ (crossingRow F x).card)).card ≤ F.card := by
  let A := univ.filter (fun x => cap ≤ (crossingRow F x).card)
  calc
    _ = ∑ _x ∈ A, cap := by simp [A,Nat.mul_comm]
    _ ≤ ∑ x ∈ A, (crossingRow F x).card := sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ ∑ x, (crossingRow F x).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := crossingRows_card_sum F

theorem crossing_saturated_columns_card (F : Finset (L × R)) (cap : ℕ) :
    cap*(univ.filter (fun y => cap ≤ (crossingColumn F y).card)).card ≤ F.card := by
  let B := univ.filter (fun y => cap ≤ (crossingColumn F y).card)
  calc
    _ = ∑ _y ∈ B, cap := by simp [B,Nat.mul_comm]
    _ ≤ ∑ y ∈ B, (crossingColumn F y).card := sum_le_sum fun y hy => (mem_filter.mp hy).2
    _ ≤ ∑ y, (crossingColumn F y).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := crossingColumns_card_sum F

/-- Extend the used-reserve certificate through one disjoint matching.
At vertices hit by its reserve edges the old load is strictly below
the cap, and the total reserve count increases by exactly the new
reserve edges. -/
theorem crossing_matching_reserve_update {X : Finset L} {Y : Finset R}
    (f : ↥Xᶜ ≃ ↥Yᶜ) (P U : Finset (L × R)) (cap : ℕ)
    (hDis : Disjoint (crossingMatchingEdges f) U)
    (hLeft : ∀ x, (crossingRow (U ∩ P) x).card ≤ cap)
    (hRight : ∀ y, (crossingColumn (U ∩ P) y).card ≤ cap)
    (hRoom : ∀ x : ↥Xᶜ, (x.val,(f x).val) ∈ P →
      (crossingRow (U ∩ P) x.val).card < cap ∧
      (crossingColumn (U ∩ P) (f x).val).card < cap) :
    let V := U ∪ crossingMatchingEdges f
    (∀ x, (crossingRow (V ∩ P) x).card ≤ cap) ∧
    (∀ y, (crossingColumn (V ∩ P) y).card ≤ cap) ∧
      (V ∩ P).card = (U ∩ P).card+(crossingMatchingEdges f ∩ P).card := by
  intro V
  let F := crossingMatchingEdges f ∩ P
  have hUnion : V ∩ P = (U ∩ P) ∪ F := by ext e; simp only [V,F,mem_inter,mem_union]; tauto
  have hApart : Disjoint (U ∩ P) F := hDis.symm.mono inter_subset_left inter_subset_left
  rw [hUnion,card_union_of_disjoint hApart]
  refine ⟨?_,?_,rfl⟩
  · intro x
    have he : crossingRow ((U ∩ P) ∪ F) x = crossingRow (U ∩ P) x ∪ crossingRow F x := by
      ext y
      simp only [mem_crossingRow,mem_union]
    rw [he]
    by_cases hx : (crossingRow F x).Nonempty
    · obtain ⟨y,hy⟩ := hx
      obtain ⟨a,rfl,hya⟩ := (mem_crossingMatchingEdges f x y).mp (mem_inter.mp (mem_crossingRow.mp hy)).1
      have ha := (mem_inter.mp (mem_crossingRow.mp hy)).2
      have h₁ : (crossingRow F a.val).card ≤ 1 := by
        apply card_le_one.mpr
        intro w hw z hz
        obtain ⟨b,hb,hwb⟩ := (mem_crossingMatchingEdges f a.val w).mp
          (mem_inter.mp (mem_crossingRow.mp hw)).1
        obtain ⟨c,hc,hzc⟩ := (mem_crossingMatchingEdges f a.val z).mp
          (mem_inter.mp (mem_crossingRow.mp hz)).1
        have he : b = c := Subtype.ext (hb.trans hc.symm)
        exact hwb.symm.trans (he ▸ hzc)
      have ha' : (a.val,(f a).val) ∈ P := by simpa only [hya] using ha
      have hCap := (hRoom a ha').1
      exact (card_union_le _ _).trans (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hx,union_empty]
      exact hLeft x
  · intro y
    have he : crossingColumn ((U ∩ P) ∪ F) y = crossingColumn (U ∩ P) y ∪ crossingColumn F y := by
      ext x
      simp only [mem_crossingColumn,mem_union]
    rw [he]
    by_cases hy : (crossingColumn F y).Nonempty
    · obtain ⟨x,hx⟩ := hy
      obtain ⟨a,hax,rfl⟩ := (mem_crossingMatchingEdges f x y).mp (mem_inter.mp (mem_crossingColumn.mp hx)).1
      have ha := (mem_inter.mp (mem_crossingColumn.mp hx)).2
      have h₁ : (crossingColumn F (f a).val).card ≤ 1 := by
        apply card_le_one.mpr
        intro w hw z hz
        obtain ⟨b,hwb,hb⟩ := (mem_crossingMatchingEdges f w (f a).val).mp
          (mem_inter.mp (mem_crossingColumn.mp hw)).1
        obtain ⟨c,hzc,hc⟩ := (mem_crossingMatchingEdges f z (f a).val).mp
          (mem_inter.mp (mem_crossingColumn.mp hz)).1
        have he : b = c := f.injective (Subtype.ext (hb.trans hc.symm))
        exact hwb.symm.trans (he ▸ hzc)
      have ha' : (a.val,(f a).val) ∈ P := by simpa only [hax] using ha
      have hCap := (hRoom a ha').2
      exact (card_union_le _ _).trans (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hy,union_empty]
      exact hRight y

end OverfullWork.ChenShan
