module

public import OverfullWork.ChenShanSurplusPalette

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Pair the selected surplus matchings with distinct unused path
matchings that avoid their endpoints, and reserve further unused
paths. The uniform incidence cap bounds how many path choices one
surplus matching can forbid. -/
theorem exists_boundary_path_partners {T C V : Type*} [DecidableEq C]
    (items : Finset T) (paths used : Finset C) (hUsed : used ⊆ paths)
    (surplus : T → Finset V) (vertices : C → Finset V) (b a r : ℕ)
    (hSmall : ∀ i ∈ items, (surplus i).card ≤ b)
    (hLoads : ∀ v, (paths.filter (fun c => v ∈ vertices c)).card ≤ a)
    (hRoom : used.card + items.card + b * a + r < paths.card) :
    ∃ (f : T → C) (extra : Finset C),
      Set.InjOn f items ∧
      (∀ i ∈ items, f i ∈ paths \ used ∧ Disjoint (surplus i) (vertices (f i))) ∧
      extra ⊆ paths \ (used ∪ items.image f) ∧ extra.card = r := by
  let free := paths \ used
  let blocked (i : T) := free.filter (fun c => ¬ Disjoint (surplus i) (vertices c))
  have hBad (i : T) (hi : i ∈ items) : (blocked i).card ≤ b * a := by
    have hSub : blocked i ⊆ (surplus i).biUnion (fun v => paths.filter (fun c => v ∈ vertices c)) := by
      intro c hc
      obtain ⟨hFree,hN⟩ := mem_filter.mp hc
      rw [Finset.disjoint_left,not_forall] at hN
      obtain ⟨v,hv⟩ := hN
      push Not at hv
      exact mem_biUnion.mpr ⟨v,hv.1,mem_filter.mpr ⟨(mem_sdiff.mp hFree).1,hv.2⟩⟩
    calc
      _ ≤ ∑ v ∈ surplus i, (paths.filter (fun c => v ∈ vertices c)).card :=
        (card_le_card hSub).trans card_biUnion_le
      _ ≤ ∑ _v ∈ surplus i, a := sum_le_sum (fun v _ => hLoads v)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right a (hSmall i hi)
  have hFree : free.card = paths.card - used.card := card_sdiff_of_subset hUsed
  have hAssign : b * a * 1 + items.card < free.card * 1 := by rw [hFree]; omega
  obtain ⟨f,hF,_,hCap⟩ := exists_surplus_palette_assignment items free (fun _ _ => False)
    blocked 1 (b * a) ⟨fun _ _ h => h⟩
    (fun i hi => by simpa using hBad i hi) hAssign
  have hInj : Set.InjOn f items := by
    letI : DecidableEq C := Classical.decEq _
    intro i hi j hj hf
    have h := hCap (f i) (hF i hi).1
    apply card_le_one.mp h i (mem_filter.mpr ⟨hi,rfl⟩) j (mem_filter.mpr ⟨hj,hf.symm⟩)
  have hIm : items.image f ⊆ free := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact (hF i hi).1
  have hCut : used ∪ items.image f ⊆ paths :=
    union_subset hUsed (hIm.trans sdiff_subset)
  have hN : r ≤ (paths \ (used ∪ items.image f)).card := by
    rw [card_sdiff_of_subset hCut]
    have hCard := (card_union_le used (items.image f)).trans
      (Nat.add_le_add_left card_image_le _)
    omega
  obtain ⟨extra,hExtra,hCard⟩ := exists_subset_card_eq hN
  refine ⟨f,extra,hInj,?_,hExtra,hCard⟩
  intro i hi
  obtain ⟨hf,hBlocked⟩ := hF i hi
  exact ⟨hf,not_not.mp (fun h => hBlocked (mem_filter.mpr ⟨hf,h⟩))⟩

end OverfullWork.ChenShan
