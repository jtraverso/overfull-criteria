module

public import OverfullWork.ChenShanAugmentationBudget

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Assign surplus matchings to extra colors, avoiding the colors blocked
by the initial matchings and keeping the number of additions bounded. -/
theorem exists_surplus_palette_assignment {T C : Type*}
    (items : Finset T) (palette : Finset C) (conflict : T → T → Prop)
    (blocked : T → Finset C) (cap bad : ℕ)
    (hSymm : Std.Symm conflict)
    (hBad : ∀ i ∈ items, (blocked i).card +
      ((items.erase i).filter (conflict i)).card ≤ bad)
    (hRoom : bad * cap + items.card < palette.card * cap) :
    ∃ f : T → C,
      (∀ i ∈ items, f i ∈ palette ∧ f i ∉ blocked i) ∧
      (∀ i ∈ items, ∀ j ∈ items, i ≠ j → conflict i j → f i ≠ f j) ∧
      ∀ c ∈ palette, (items.filter (fun i => f i = c)).card ≤ cap := by
  have hPos : 0 < palette.card := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hRoom)
  obtain ⟨initial,_⟩ := card_pos.mp hPos
  suffices h : ∀ S ⊆ items, ∃ f : T → C,
      (∀ i ∈ S, f i ∈ palette ∧ f i ∉ blocked i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → conflict i j → f i ≠ f j) ∧
      ∀ c ∈ palette, (S.filter (fun i => f i = c)).card ≤ cap by
    exact h items Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => initial,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    intro hS
    have hSub : S ⊆ items := (subset_insert _ _).trans hS
    have hiI : i ∈ items := hS (mem_insert_self _ _)
    obtain ⟨f,hF,hProper,hCap⟩ := ih hSub
    let load (c : C) := (S.filter (fun j => f j = c)).card
    let sat := palette.filter (fun c => cap ≤ load c)
    let avoid := (blocked i) ∪ (S.filter (conflict i)).image f
    have hAvoid : avoid.card ≤ bad := by
      have hNbr : S.filter (conflict i) ⊆ (items.erase i).filter (conflict i) := by
        intro j hj
        obtain ⟨hj,hij⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hi (h ▸ hj),hSub hj⟩,hij⟩
      exact (card_union_le _ _).trans
        ((Nat.add_le_add_left (card_image_le.trans (card_le_card hNbr)) _).trans (hBad i hiI))
    have hSat : sat.card * cap ≤ S.card := by
      apply (augmentation_saturated_card_mul_le palette load cap).trans
      rw [show (∑ c ∈ palette, load c) = S.card from
        (card_eq_sum_card_fiberwise (fun j hj => (hF j hj).1)).symm]
    have hFree : (palette \ (avoid ∪ sat)).Nonempty := by
      by_contra hn
      have hContained := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
      have hBound := (card_le_card hContained).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right hAvoid sat.card))
      have hMul := Nat.mul_le_mul_right cap hBound
      rw [Nat.add_mul] at hMul
      have hLe := hSat.trans (card_le_card hSub)
      omega
    obtain ⟨c,hc⟩ := hFree
    obtain ⟨hcP,hcOut⟩ := mem_sdiff.mp hc
    have hcA : c ∉ avoid := fun h => hcOut (mem_union_left _ h)
    have hcSat : load c < cap := by
      by_contra! h
      exact hcOut (mem_union_right _ (mem_filter.mpr ⟨hcP,h⟩))
    have hcSafe (j : T) (hj : j ∈ S) (hij : conflict i j) : c ≠ f j :=
      fun e => hcA (mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hij⟩,e.symm⟩))
    let f' := Function.update f i c
    have hUpdate (j : T) (hj : j ∈ S) : f' j = f j := by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact Function.update_of_ne hji _ _
    have hAt : f' i = c := Function.update_self _ _ _
    refine ⟨f',?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hAt]
        exact ⟨hcP,fun h => hcA (mem_union_left _ h)⟩
      · rw [hUpdate j hj]
        exact hF j hj
    · intro j hj l hl hne hConflict
      obtain hjI | hjS := mem_insert.mp hj
      · subst j
        obtain hlI | hlS := mem_insert.mp hl
        · exact (hne hlI.symm).elim
        · rw [hAt,hUpdate l hlS]
          exact hcSafe l hlS hConflict
      · obtain hlI | hlS := mem_insert.mp hl
        · subst l
          rw [hAt,hUpdate j hjS]
          exact (hcSafe j hjS (hSymm.symm _ _ hConflict)).symm
        · rw [hUpdate j hjS,hUpdate l hlS]
          exact hProper j hjS l hlS hne hConflict
    · intro b hb
      have hSame : S.filter (fun j => f' j = b) = S.filter (fun j => f j = b) :=
        filter_congr (fun j hj => by rw [hUpdate j hj])
      rw [filter_insert,hAt,hSame]
      split
      · rename_i e
        subst b
        exact (card_insert_le _ _).trans (Nat.succ_le_of_lt hcSat)
      · exact hCap b hb

/-- Assign surplus matchings with a uniform bound on their vertex sets. -/
theorem exists_surplus_palette_assignment_of_vertex_budget {T C V : Type*}
    (items : Finset T) (palette : Finset C) (vertices : T → Finset V)
    (occupied : C → Finset V) (b a cap : ℕ)
    (hSmall : ∀ i ∈ items, (vertices i).card ≤ b)
    (hUse : ∀ v, (items.filter (fun i => v ∈ vertices i)).card +
      (palette.filter (fun c => v ∈ occupied c)).card ≤ a)
    (hRoom : b * a * cap + items.card < palette.card * cap) :
    ∃ f : T → C,
      (∀ i ∈ items, f i ∈ palette ∧ Disjoint (vertices i) (occupied (f i))) ∧
      (∀ i ∈ items, ∀ j ∈ items, i ≠ j → f i = f j → Disjoint (vertices i) (vertices j)) ∧
      ∀ c ∈ palette, (items.filter (fun i => f i = c)).card ≤ cap := by
  let blocked (i : T) := palette.filter (fun c => ¬ Disjoint (vertices i) (occupied c))
  let conflict (i j : T) := ¬ Disjoint (vertices i) (vertices j)
  have hSymm : Std.Symm conflict := ⟨fun _ _ h hDis => h hDis.symm⟩
  have hBad (i : T) (hi : i ∈ items) : (blocked i).card +
      ((items.erase i).filter (conflict i)).card ≤ b * a := by
    let U (v : V) := items.filter (fun j => v ∈ vertices j)
    let W (v : V) := palette.filter (fun c => v ∈ occupied c)
    have hB : blocked i ⊆ (vertices i).biUnion W := by
      intro c hc
      obtain ⟨hp,hconf⟩ := mem_filter.mp hc
      obtain ⟨v,hiV,hcV⟩ := not_disjoint_iff.mp hconf
      exact mem_biUnion.mpr ⟨v,hiV,mem_filter.mpr ⟨hp,hcV⟩⟩
    have hN : (items.erase i).filter (conflict i) ⊆ (vertices i).biUnion U := by
      intro j hj
      obtain ⟨hjI,hconf⟩ := mem_filter.mp hj
      obtain ⟨v,hiV,hjV⟩ := not_disjoint_iff.mp hconf
      exact mem_biUnion.mpr ⟨v,hiV,mem_filter.mpr ⟨(mem_erase.mp hjI).2,hjV⟩⟩
    calc
      _ ≤ (∑ v ∈ vertices i, (W v).card) + ∑ v ∈ vertices i, (U v).card :=
        Nat.add_le_add ((card_le_card hB).trans card_biUnion_le)
          ((card_le_card hN).trans card_biUnion_le)
      _ ≤ ∑ _v ∈ vertices i, a := by
        rw [← sum_add_distrib]
        exact sum_le_sum (fun v _ => by simpa only [Nat.add_comm] using hUse v)
      _ ≤ b * a := by
        simpa using Nat.mul_le_mul_right a (hSmall i hi)
  have hBad' (i : T) (hi : i ∈ items) : (blocked i).card +
      (@Finset.filter T (conflict i) (fun j => Classical.propDecidable (conflict i j))
        (items.erase i)).card ≤ b * a := by
    convert hBad i hi using 2 <;> congr!
  obtain ⟨f,hF,hProper,hCap⟩ :=
    exists_surplus_palette_assignment items palette conflict blocked cap (b * a) hSymm hBad' hRoom
  refine ⟨f,?_,?_,hCap⟩
  · intro i hi
    obtain ⟨hp,hn⟩ := hF i hi
    exact ⟨hp,not_not.mp (fun h => hn (mem_filter.mpr ⟨hp,h⟩))⟩
  · intro i hi j hj hne hEq
    exact not_not.mp (fun h => hProper i hi j hj hne h hEq)

/-- In the application in Lemma 5.18, each surplus circuit lifts to
a two-edge matching whose at most four endpoints forbid colors. -/
theorem exists_surplus_palette_assignment_of_incidence_budget {T C V : Type*}
    (items : Finset T) (palette : Finset C) (vertices : T → Finset V)
    (occupied : C → Finset V) (a cap : ℕ)
    (hSmall : ∀ i ∈ items, (vertices i).card ≤ 4)
    (hUse : ∀ v, (items.filter (fun i => v ∈ vertices i)).card +
      (palette.filter (fun c => v ∈ occupied c)).card ≤ a)
    (hRoom : 4 * a * cap + items.card < palette.card * cap) :
    ∃ f : T → C,
      (∀ i ∈ items, f i ∈ palette ∧ Disjoint (vertices i) (occupied (f i))) ∧
      (∀ i ∈ items, ∀ j ∈ items, i ≠ j → f i = f j → Disjoint (vertices i) (vertices j)) ∧
      ∀ c ∈ palette, (items.filter (fun i => f i = c)).card ≤ cap :=
  exists_surplus_palette_assignment_of_vertex_budget items palette vertices occupied 4 a cap
    hSmall hUse hRoom

/-- A cap of twice the quotient plus two suffices when fewer than half
the colors can be forbidden by incidence. -/
theorem surplus_palette_room_of_vertex_budget (b a n r : ℕ) (hr : 2 * (b * a) < r) :
    b * a * (2 * (n / r + 1)) + n < r * (2 * (n / r + 1)) := by
  have hrPos : 0 < r := by omega
  have hItems : n < r * (n / r + 1) := by
    have hDecomp := Nat.mod_add_div n r
    have hRem := Nat.mod_lt n hrPos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hForbid := Nat.mul_lt_mul_of_pos_right hr (Nat.succ_pos (n / r))
  nlinarith only [hItems, hForbid]

/-- The extra colors can use an integer cap of twice the quotient
plus two when their number exceeds eight times the local degree bound. -/
theorem surplus_palette_room (a n r : ℕ) (hr : 8 * a < r) :
    4 * a * (2 * (n / r + 1)) + n < r * (2 * (n / r + 1)) :=
  surplus_palette_room_of_vertex_budget 4 a n r (by omega)

end OverfullWork.ChenShan
