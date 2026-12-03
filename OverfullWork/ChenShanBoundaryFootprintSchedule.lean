module

public import OverfullWork.ChenShanBoundaryBundleRealization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Schedule bundles with a bound on the footprint of each request. -/
theorem exists_boundary_footprint_schedule_of_card {J C E V : Type*}
    (bundles : Finset J) (colors : J → Finset C) (copies : J → Finset E)
    (footprint : E → Finset V) (initial : C → Finset V) (size t a : ℕ)
    (hOccupied : ∀ c,
      (initial c).card + size * (bundles.filter (fun j => c ∈ colors j)).card ≤ t)
    (hFootprint : ∀ e, (footprint e).card ≤ size)
    (hEndpoint : ∀ j ∈ bundles, ∀ v, ((copies j).filter (fun e => v ∈ footprint e)).card ≤ a)
    (hBudget : ∀ j ∈ bundles, (colors j).card + t * a ≤ (copies j).card) :
    ∃ assign : ∀ j : ↥bundles, ↥(colors j.val) ↪ ↥(copies j.val),
      (∀ j c, Disjoint (footprint (assign j c).val) (initial c.val)) ∧
      ∀ (j j' : ↥bundles) (c : ↥(colors j.val)) (c' : ↥(colors j'.val)),
        j ≠ j' → c.val = c'.val → Disjoint (footprint (assign j c).val) (footprint (assign j' c').val) := by
  suffices go : ∀ S ⊆ bundles, ∃ assign : ∀ j : ↥S, ↥(colors j.val) ↪ ↥(copies j.val),
      (∀ j c, Disjoint (footprint (assign j c).val) (initial c.val)) ∧
      ∀ (j j' : ↥S) (c : ↥(colors j.val)) (c' : ↥(colors j'.val)),
        j ≠ j' → c.val = c'.val → Disjoint (footprint (assign j c).val) (footprint (assign j' c').val) by
    exact go bundles Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun j => (notMem_empty j.val j.property).elim,?_,?_⟩
    · intro j
      exact (notMem_empty j.val j.property).elim
    · intro j
      exact (notMem_empty j.val j.property).elim
  | @insert k S hk ih =>
    intro hSub
    have hS : S ⊆ bundles := (subset_insert _ _).trans hSub
    have hkB : k ∈ bundles := hSub (mem_insert_self _ _)
    obtain ⟨old,hInitial,hSeparate⟩ := ih hS
    let piece (c : C) (j : ↥S) : Finset V :=
      if hc : c ∈ colors j.val then footprint (old j ⟨c,hc⟩).val else ∅
    let occupied (c : C) := initial c ∪ S.attach.biUnion (piece c)
    have hRoom (c : C) : (occupied c).card ≤ t := by
      have hPiece (j : ↥S) : (piece c j).card ≤ if c ∈ colors j.val then size else 0 := by
        by_cases h : c ∈ colors j.val
        · simpa [piece,h] using hFootprint (old j ⟨c,h⟩).val
        · simp [piece,h]
      have hCount : (S.attach.biUnion (piece c)).card ≤ size * (S.filter (fun j => c ∈ colors j)).card := by
        apply card_biUnion_le.trans
        refine (sum_le_sum fun j _ => hPiece j).trans ?_
        rw [← sum_filter]
        simp only [sum_const,smul_eq_mul]
        have hMap : (S.attach.filter (fun j => c ∈ colors j.val)).map
            (Function.Embedding.subtype _) = S.filter (fun j => c ∈ colors j) := by
          ext j
          constructor
          · rintro hj
            obtain ⟨u,hu,rfl⟩ := mem_map.mp hj
            exact mem_filter.mpr ⟨u.property,(mem_filter.mp hu).2⟩
          · intro hj
            obtain ⟨hjS,hc⟩ := mem_filter.mp hj
            exact mem_map.mpr ⟨⟨j,hjS⟩,mem_filter.mpr ⟨mem_attach _ _,hc⟩,rfl⟩
        rw [← hMap,card_map,Nat.mul_comm]
      exact (card_union_le _ _).trans
        ((Nat.add_le_add_left (hCount.trans (Nat.mul_le_mul_left size (card_le_card (filter_subset_filter _ hS)))) _).trans
          (hOccupied c))
    obtain ⟨fresh,hFresh⟩ := exists_boundary_footprint_realization_of_card (colors k) (copies k)
      footprint occupied t a (fun c _ => hRoom c) (hEndpoint k hkB) (hBudget k hkB)
    let prev (j : ↥(insert k S)) (hj : j.val ≠ k) : ↥S :=
      ⟨j.val,(mem_insert.mp j.property).resolve_left hj⟩
    let assign (j : ↥(insert k S)) : ↥(colors j.val) ↪ ↥(copies j.val) :=
      if hj : j.val = k then hj.symm ▸ fresh else old (prev j hj)
    let last : ↥(insert k S) := ⟨k,mem_insert_self _ _⟩
    have hLast : assign last = fresh := by simp [assign,last]
    have hPrev (j : ↥(insert k S)) (hj : j.val ≠ k) :
        assign j = old (prev j hj) := dite_eq_right hj
    have hNewOld (j : ↥S) (c : ↥(colors k)) (c' : ↥(colors j.val)) (he : c.val = c'.val) :
        Disjoint (footprint (fresh c).val) (footprint (old j c').val) := by
      apply disjoint_left.mpr
      intro v hv hOld
      apply disjoint_left.mp (hFresh c) hv
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨j,mem_attach _ _,?_⟩
      rw [he]
      simpa [piece,c'.property] using hOld
    refine ⟨assign,?_,?_⟩
    · intro j c
      by_cases hj : j.val = k
      · have h : j = last := Subtype.ext hj
        subst j
        rw [hLast]
        exact (hFresh c).mono_right (subset_union_left)
      · rw [hPrev j hj]
        exact hInitial (prev j hj) c
    · intro j j' c c' hne he
      by_cases hj : j.val = k
      · have h : j = last := Subtype.ext hj
        subst j
        have hj' : j'.val ≠ k := fun h => hne (Subtype.ext h.symm)
        rw [hLast,hPrev j' hj']
        exact hNewOld (prev j' hj') c c' he
      · by_cases hj' : j'.val = k
        · have h : j' = last := Subtype.ext hj'
          subst j'
          rw [hPrev j hj,hLast]
          exact (hNewOld (prev j hj) c' c he.symm).symm
        · rw [hPrev j hj,hPrev j' hj']
          exact hSeparate (prev j hj) (prev j' hj') c c'
            (fun h => hne (Subtype.ext (congrArg (fun i : ↥S => i.val) h))) he

end OverfullWork.ChenShan
