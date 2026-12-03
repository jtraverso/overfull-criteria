module

public import OverfullWork.ChenShanBoundaryBundleSchedule
public import OverfullWork.ChenShanAugmentedQuotient

@[expose] public section

namespace OverfullWork.ChenShan

open Finset ShannonColouring
open scoped Classical

theorem assemble_boundary_placements {J C E V : Type*} [DecidableEq E]
    (bundles : Finset J) (colors : J → Finset C) (copies : J → Finset E)
    (ends : E → V × V) (base : C → Finset E)
    (place : ∀ j : ↥bundles, ↥(colors j.val) ↪ ↥(copies j.val))
    (hBaseMatch : ∀ c v, (quotientIncidences ends (base c) v).card ≤ 1)
    (hBaseDisjoint : ∀ c c', c ≠ c' → Disjoint (base c) (base c'))
    (hBaseCopies : ∀ c j, j ∈ bundles → Disjoint (base c) (copies j))
    (hBundleDisjoint : ∀ j ∈ bundles, ∀ j' ∈ bundles, j ≠ j' → Disjoint (copies j) (copies j'))
    (hOldNew : ∀ (j : ↥bundles) (c : ↥(colors j.val)) (e : E), e ∈ base c.val →
      ∀ v : V, Incident ends e v → ¬ Incident ends (place j c).val v)
    (hNewNew : ∀ (j j' : ↥bundles) (c : C) (hc : c ∈ colors j.val) (hc' : c ∈ colors j'.val),
      j ≠ j' → ∀ v : V, Incident ends (place j ⟨c,hc⟩).val v →
        ¬ Incident ends (place j' ⟨c,hc'⟩).val v) :
    ∃ A : C → Finset E,
      (∀ c, base c ⊆ A c ∧ A c ⊆ base c ∪ bundles.biUnion copies) ∧
      (∀ c v, (quotientIncidences ends (A c) v).card ≤ 1) ∧
      (∀ c c', c ≠ c' → Disjoint (A c) (A c')) ∧
      (∀ c j, j ∈ bundles → ((A c) ∩ copies j).card = if c ∈ colors j then 1 else 0) := by
  let pick (j : ↥bundles) (c : C) : Finset E :=
    if hc : c ∈ colors j.val then {(place j ⟨c,hc⟩).val} else ∅
  let added (c : C) := bundles.attach.biUnion (fun j => pick j c)
  let A (c : C) := base c ∪ added c
  have hAdded (c : C) (e : E) :
      e ∈ added c ↔ ∃ (j : ↥bundles) (hc : c ∈ colors j.val), e = (place j ⟨c,hc⟩).val := by
    constructor
    · intro he
      obtain ⟨j,_,he⟩ := mem_biUnion.mp he
      by_cases hc : c ∈ colors j.val
      · exact ⟨j,hc,by simpa [pick,hc] using he⟩
      · simp [pick,hc] at he
    · rintro ⟨j,hc,rfl⟩
      exact mem_biUnion.mpr ⟨j,mem_attach _ _,by simp [pick,hc]⟩
  have hCopyUnique (j j' : ↥bundles) (c : ↥(colors j.val)) (c' : ↥(colors j'.val))
      (hEq : (place j c).val = (place j' c').val) : j = j' := by
    by_contra hne
    exact Finset.disjoint_left.mp (hBundleDisjoint j.val j.property j'.val j'.property
      (fun h => hne (Subtype.ext h))) (place j c).property (hEq.symm ▸ (place j' c').property)
  refine ⟨A,?_,?_,?_,?_⟩
  · intro c
    refine ⟨subset_union_left,union_subset subset_union_left ?_⟩
    intro e he
    obtain ⟨j,hc,rfl⟩ := (hAdded c e).mp he
    exact mem_union_right _ (mem_biUnion.mpr ⟨j.val,j.property,(place j ⟨c,hc⟩).property⟩)
  · intro c v
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he,hev⟩ := mem_filter.mp he
    obtain ⟨hf,hfv⟩ := mem_filter.mp hf
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact card_le_one.mp (hBaseMatch c v) e (mem_filter.mpr ⟨he,hev⟩) f (mem_filter.mpr ⟨hf,hfv⟩)
    · obtain ⟨j,hc,rfl⟩ := (hAdded c f).mp hf
      exact (hOldNew j ⟨c,hc⟩ e he v hev hfv).elim
    · obtain ⟨j,hc,rfl⟩ := (hAdded c e).mp he
      exact (hOldNew j ⟨c,hc⟩ f hf v hfv hev).elim
    · obtain ⟨j,hc,rfl⟩ := (hAdded c e).mp he
      obtain ⟨j',hc',rfl⟩ := (hAdded c f).mp hf
      by_cases h : j = j'
      · subst j'
        rfl
      · exact (hNewNew j j' c hc hc' h v hev hfv).elim
  · intro c c' hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact Finset.disjoint_left.mp (hBaseDisjoint c c' hne) he hf
    · obtain ⟨j,hc,rfl⟩ := (hAdded c' e).mp hf
      exact Finset.disjoint_left.mp (hBaseCopies c j.val j.property) he (place j ⟨c',hc⟩).property
    · obtain ⟨j,hc,rfl⟩ := (hAdded c e).mp he
      exact Finset.disjoint_left.mp (hBaseCopies c' j.val j.property) hf (place j ⟨c,hc⟩).property
    · obtain ⟨j,hc,rfl⟩ := (hAdded c e).mp he
      obtain ⟨j',hc',heq⟩ := (hAdded c' _).mp hf
      have h := hCopyUnique j j' ⟨c,hc⟩ ⟨c',hc'⟩ heq
      subst j'
      exact hne (congrArg Subtype.val ((place j).injective (Subtype.ext heq)))
  · intro c j hj
    by_cases hc : c ∈ colors j
    · have hEq : A c ∩ copies j = {(place ⟨j,hj⟩ ⟨c,hc⟩).val} := by
        ext e
        constructor
        · intro he
          obtain ⟨heA,heC⟩ := mem_inter.mp he
          rcases mem_union.mp heA with hB | hE
          · exact (Finset.disjoint_left.mp (hBaseCopies c j hj) hB heC).elim
          · obtain ⟨j',hc',rfl⟩ := (hAdded c e).mp hE
            have h : j'.val = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBundleDisjoint j'.val j'.property j hj hne)
                (place j' ⟨c,hc'⟩).property heC
            have h' : j' = ⟨j,hj⟩ := Subtype.ext h
            subst j'
            exact mem_singleton_self _
        · intro he
          obtain rfl := mem_singleton.mp he
          exact mem_inter.mpr ⟨mem_union_right _ ((hAdded _ _).mpr ⟨⟨j,hj⟩,hc,rfl⟩),
            (place ⟨j,hj⟩ ⟨c,hc⟩).property⟩
      rw [hEq,card_singleton,ite_eq_left hc]
    · have hEq : A c ∩ copies j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heA,heC⟩ := mem_inter.mp he
        rcases mem_union.mp heA with hB | hE
        · exact Finset.disjoint_left.mp (hBaseCopies c j hj) hB heC
        · obtain ⟨j',hc',rfl⟩ := (hAdded c e).mp hE
          have hne : j'.val ≠ j := fun h => hc (h ▸ hc')
          exact Finset.disjoint_left.mp (hBundleDisjoint j'.val j'.property j hj hne)
            (place j' ⟨c,hc'⟩).property heC
      rw [hEq,card_empty,ite_eq_right hc]

/-- Complete the prescribed assignments to the cores once the joining
copies and the exceptional pairs have been placed. The resulting colors
are edge-disjoint matchings and use exactly one copy from each bundle
requested in that color. -/
theorem exists_boundary_matching_assembly {J C E V : Type*}
    (bundles : Finset J) (colors : J → Finset C) (copies : J → Finset E)
    (ends : E → V × V) (anchor : J → V) (endpoint : E → V) (core : Finset V)
    (base : C → Finset E) (t a : ℕ) (η : ℝ)
    (hShape : ∀ j ∈ bundles, ∀ e ∈ copies j,
      ends e = (anchor j,endpoint e) ∨ ends e = (endpoint e,anchor j))
    (hCore : ∀ j ∈ bundles, ∀ e ∈ copies j, endpoint e ∈ core)
    (hAnchor : ∀ j ∈ bundles, anchor j ∉ core)
    (hUnique : ∀ j ∈ bundles, ∀ j' ∈ bundles, ∀ c ∈ colors j, c ∈ colors j' →
      anchor j = anchor j' → j = j')
    (hBaseAnchor : ∀ j ∈ bundles, ∀ c ∈ colors j, ∀ e ∈ base c,
      ¬ Incident ends e (anchor j))
    (hBaseMatch : ∀ c v, (quotientIncidences ends (base c) v).card ≤ 1)
    (hBaseDisjoint : ∀ c c', c ≠ c' → Disjoint (base c) (base c'))
    (hBaseCopies : ∀ c j, j ∈ bundles → Disjoint (base c) (copies j))
    (hBundleDisjoint : ∀ j ∈ bundles, ∀ j' ∈ bundles, j ≠ j' → Disjoint (copies j) (copies j'))
    (hOccupied : ∀ c,
      (core.filter (fun v => ∃ e ∈ base c, Incident ends e v)).card +
        (bundles.filter (fun j => c ∈ colors j)).card ≤ t)
    (hEndpoint : ∀ j ∈ bundles, ∀ v, ((copies j).filter (fun e => endpoint e = v)).card ≤ a)
    (hColors : ∀ j ∈ bundles, ((colors j).card : ℝ) ≤ (1 - η) * (copies j).card)
    (hMargin : ∀ j ∈ bundles, ((t * a : ℕ) : ℝ) ≤ η * (copies j).card) :
    ∃ A : C → Finset E,
      (∀ c, base c ⊆ A c ∧ A c ⊆ base c ∪ bundles.biUnion copies) ∧
      (∀ c v, (quotientIncidences ends (A c) v).card ≤ 1) ∧
      (∀ c c', c ≠ c' → Disjoint (A c) (A c')) ∧
      (∀ c j, j ∈ bundles → ((A c) ∩ copies j).card = if c ∈ colors j then 1 else 0) := by
  let initial (c : C) := core.filter (fun v => ∃ e ∈ base c, Incident ends e v)
  obtain ⟨place,hInitial,hSeparate⟩ := exists_boundary_bundle_schedule bundles colors copies
    endpoint initial t a η hOccupied hEndpoint hColors hMargin
  have hInc (j : ↥bundles) (c : ↥(colors j.val)) (v : V) :
      Incident ends (place j c).val v ↔ anchor j.val = v ∨ endpoint (place j c).val = v := by
    rcases hShape j.val j.property _ (place j c).property with h | h <;> simp [Incident,h,or_comm]
  have hOldNew (j : ↥bundles) (c : ↥(colors j.val)) (e : E) (he : e ∈ base c.val) (v : V)
      (hev : Incident ends e v) : ¬ Incident ends (place j c).val v := by
    intro h
    rcases (hInc j c v).mp h with h | h
    · exact hBaseAnchor j.val j.property c.val c.property e he (h ▸ hev)
    · apply hInitial j c
      exact mem_filter.mpr ⟨hCore j.val j.property _ (place j c).property,e,he,h ▸ hev⟩
  have hNewNew (j j' : ↥bundles) (c : C) (hc : c ∈ colors j.val) (hc' : c ∈ colors j'.val)
      (hne : j ≠ j') (v : V) (hv : Incident ends (place j ⟨c,hc⟩).val v) :
      ¬ Incident ends (place j' ⟨c,hc'⟩).val v := by
    intro hv'
    rcases (hInc j ⟨c,hc⟩ v).mp hv with h | h <;>
      rcases (hInc j' ⟨c,hc'⟩ v).mp hv' with h' | h'
    · exact hne (Subtype.ext (hUnique j.val j.property j'.val j'.property c hc hc' (h.trans h'.symm)))
    · exact hAnchor j.val j.property ((h.trans h'.symm).symm ▸
        hCore j'.val j'.property _ (place j' ⟨c,hc'⟩).property)
    · exact hAnchor j'.val j'.property ((h'.trans h.symm).symm ▸
        hCore j.val j.property _ (place j ⟨c,hc⟩).property)
    · exact hSeparate j j' ⟨c,hc⟩ ⟨c,hc'⟩ hne rfl (h.trans h'.symm)
  exact assemble_boundary_placements bundles colors copies ends base place
    hBaseMatch hBaseDisjoint hBaseCopies hBundleDisjoint hOldNew hNewNew

/-- Place the internal exceptional pairs and the optional joining copy
before processing the vertex-to-core bundles. For each color the
requested slots have disjoint endpoint sets. -/
theorem exists_boundary_seed_matchings {J C E V : Type*}
    (slots : Finset J) (colors : J → Finset C) (copies : J → Finset E) (ends : E → V × V)
    (hCapacity : ∀ j ∈ slots, (colors j).card ≤ (copies j).card)
    (hDisjoint : ∀ j ∈ slots, ∀ j' ∈ slots, j ≠ j' → Disjoint (copies j) (copies j'))
    (hEndpoints : ∀ j ∈ slots, ∀ j' ∈ slots, j ≠ j' → ∀ c ∈ colors j, c ∈ colors j' →
      ∀ e ∈ copies j, ∀ e' ∈ copies j', ∀ v, Incident ends e v → ¬ Incident ends e' v) :
    ∃ A : C → Finset E,
      (∀ c, A c ⊆ slots.biUnion copies) ∧
      (∀ c v, (quotientIncidences ends (A c) v).card ≤ 1) ∧
      (∀ c c', c ≠ c' → Disjoint (A c) (A c')) ∧
      (∀ c j, j ∈ slots → ((A c) ∩ copies j).card = if c ∈ colors j then 1 else 0) := by
  let place (j : ↥slots) : ↥(colors j.val) ↪ ↥(copies j.val) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hCapacity j.val j.property)).some
  obtain ⟨A,hSub,hMatch,hCopies,hCount⟩ :=
    assemble_boundary_placements slots colors copies ends (fun _ => ∅) place
      (by intro c v; simp [quotientIncidences]) (by simp) (by simp) hDisjoint
      (fun _ _ _ he => (notMem_empty _ he).elim)
      (fun j j' c h h' hne v hi =>
        hEndpoints j.val j.property j'.val j'.property (fun h => hne (Subtype.ext h)) c h h'
          _ (place j ⟨c,h⟩).property _ (place j' ⟨c,h'⟩).property v hi)
  exact ⟨A,fun c => by simpa using (hSub c).2,hMatch,hCopies,hCount⟩

/-- A whole cut sees either every copy from a given bundle or none of
them. The assembled matching therefore has exactly its prescribed cut
contribution once the initial pairs and joining copy are counted. -/
theorem boundary_matching_cut_count {J E : Type*}
    (bundles : Finset J) (copies : J → Finset E) (base A : Finset E)
    (cross : E → Prop) (crossBundle : J → Prop) (uses : J → Prop)
    (hBase : base ⊆ A) (hCover : A ⊆ base ∪ bundles.biUnion copies)
    (hBaseCopies : ∀ j ∈ bundles, Disjoint base (copies j))
    (hBundleDisjoint : ∀ j ∈ bundles, ∀ j' ∈ bundles, j ≠ j' → Disjoint (copies j) (copies j'))
    (hUniform : ∀ j ∈ bundles, ∀ e ∈ copies j, cross e ↔ crossBundle j)
    (hCount : ∀ j ∈ bundles, (A ∩ copies j).card = if uses j then 1 else 0) :
    (A.filter cross).card =
      (base.filter cross).card + (bundles.filter (fun j => uses j ∧ crossBundle j)).card := by
  let piece (j : J) := (A ∩ copies j).filter cross
  have hDecomp : A.filter cross = base.filter cross ∪ bundles.biUnion piece := by
    ext e
    constructor
    · intro he
      obtain ⟨heA,heX⟩ := mem_filter.mp he
      rcases mem_union.mp (hCover heA) with heB | heBundle
      · exact mem_union_left _ (mem_filter.mpr ⟨heB,heX⟩)
      · obtain ⟨j,hj,heJ⟩ := mem_biUnion.mp heBundle
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_inter.mpr ⟨heA,heJ⟩,heX⟩⟩)
    · intro he
      rcases mem_union.mp he with heB | heBundle
      · obtain ⟨heB,heX⟩ := mem_filter.mp heB
        exact mem_filter.mpr ⟨hBase heB,heX⟩
      · obtain ⟨j,_,heJ⟩ := mem_biUnion.mp heBundle
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp heJ).1).1,(mem_filter.mp heJ).2⟩
  have hPieceSub (j : J) : piece j ⊆ copies j :=
    (filter_subset _ _).trans inter_subset_right
  have hDis : Disjoint (base.filter cross) (bundles.biUnion piece) := by
    apply Finset.disjoint_left.mpr
    intro e heB he
    obtain ⟨j,hj,heJ⟩ := mem_biUnion.mp he
    exact Finset.disjoint_left.mp (hBaseCopies j hj) (mem_filter.mp heB).1 (hPieceSub j heJ)
  have hPieces : (bundles : Set J).PairwiseDisjoint piece := by
    intro i hi j hj hij
    exact disjoint_of_subset_left (hPieceSub i)
      (disjoint_of_subset_right (hPieceSub j) (hBundleDisjoint i hi j hj hij))
  rw [hDecomp,card_union_of_disjoint hDis,card_biUnion hPieces]
  congr 1
  rw [card_filter]
  apply sum_congr rfl
  intro j hj
  by_cases hCross : crossBundle j
  · have hEq : piece j = A ∩ copies j := filter_eq_self.mpr
      (fun e he => (hUniform j hj e (mem_inter.mp he).2).mpr hCross)
    rw [hEq,hCount j hj]
    simp [hCross]
  · have hEq : piece j = ∅ := filter_eq_empty_iff.mpr
      (fun e he hx => hCross ((hUniform j hj e (mem_inter.mp he).2).mp hx))
    simp [hCross,hEq]

/-- Each color incident with a fixed vertex consumes at least one
copy there, and the copies used in distinct colors are disjoint. -/
theorem boundary_matching_vertex_load {C E V : Type*}
    (S : Finset C) (A : C → Finset E) (available : Finset E) (ends : E → V × V) (v : V)
    (hSub : ∀ c ∈ S, A c ⊆ available)
    (hDisjoint : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (A c) (A c')) :
    (S.filter (fun c => (quotientIncidences ends (A c) v).Nonempty)).card ≤
      (quotientIncidences ends available v).card := by
  let used (c : C) := quotientIncidences ends (A c) v
  have hDis : (S : Set C).PairwiseDisjoint used := by
    intro c hc c' hc' hne
    exact disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) (hDisjoint c hc c' hc' hne))
  have hUnion : S.biUnion used ⊆ quotientIncidences ends available v := by
    intro e he
    obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
    obtain ⟨he,hInc⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hSub c hc he,hInc⟩
  calc
    _ ≤ ∑ c ∈ S, (used c).card := by
      rw [card_filter]
      apply sum_le_sum
      intro c _
      by_cases h : (used c).Nonempty
      · rw [ite_eq_left h]
        exact card_pos.mpr h
      · simp only [used] at h ⊢
        rw [ite_eq_right h]
        exact Nat.zero_le _
    _ = (S.biUnion used).card := (card_biUnion hDis).symm
    _ ≤ _ := card_le_card hUnion

/-- The seed of a color covers at most two core vertices. All seed
copies outside the joining pool avoid the core, and at most one joining
copy belongs to that color. -/
theorem boundary_seed_core_load {E V : Type*}
    (base joining : Finset E) (ends : E → V × V) (core : Finset V)
    (hJoin : (base ∩ joining).card ≤ 1)
    (hExternal : ∀ e ∈ base, e ∉ joining → (ends e).1 ∉ core ∧ (ends e).2 ∉ core) :
    (core.filter (fun v => ∃ e ∈ base, Incident ends e v)).card ≤ 2 := by
  let endpoints (e : E) : Finset V := {(ends e).1,(ends e).2}
  have hSub : core.filter (fun v => ∃ e ∈ base, Incident ends e v) ⊆
      (base ∩ joining).biUnion endpoints := by
    intro v hv
    obtain ⟨hvC,e,he,hInc⟩ := mem_filter.mp hv
    have heJ : e ∈ joining := by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := hExternal e he hn
      exact hInc.elim (fun h => h₁ (h.symm ▸ hvC)) (fun h => h₂ (h.symm ▸ hvC))
    exact mem_biUnion.mpr ⟨e,mem_inter.mpr ⟨he,heJ⟩,by simpa [endpoints,Incident,eq_comm] using hInc⟩
  calc
    _ ≤ ∑ e ∈ base ∩ joining, (endpoints e).card := (card_le_card hSub).trans card_biUnion_le
    _ ≤ ∑ _e ∈ base ∩ joining, 2 := sum_le_sum (fun e _ =>
      (card_insert_le _ _).trans (by simp))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right 2 hJoin

/-- Each additional bundle copy occupies at most one core vertex.
This supplies the per-color endpoint budget for the completion lemma. -/
theorem boundary_matching_core_load {J E V : Type*}
    (bundles : Finset J) (copies : J → Finset E) (base A : Finset E)
    (core : Finset V) (ends : E → V × V) (endpoint : E → V) (uses : J → Prop)
    (hCover : A ⊆ base ∪ bundles.biUnion copies)
    (hCoreEndpoint : ∀ j ∈ bundles, ∀ e ∈ copies j, ∀ v ∈ core,
      Incident ends e v → v = endpoint e)
    (hCount : ∀ j ∈ bundles, (A ∩ copies j).card = if uses j then 1 else 0) :
    (core.filter (fun v => ∃ e ∈ A, Incident ends e v)).card ≤
      (core.filter (fun v => ∃ e ∈ base, Incident ends e v)).card +
        (bundles.filter uses).card := by
  let seed := core.filter (fun v => ∃ e ∈ base, Incident ends e v)
  let piece (j : J) := (A ∩ copies j).image endpoint
  have hSub : core.filter (fun v => ∃ e ∈ A, Incident ends e v) ⊆
      seed ∪ bundles.biUnion piece := by
    intro v hv
    obtain ⟨hvC,e,he,hInc⟩ := mem_filter.mp hv
    rcases mem_union.mp (hCover he) with heB | heBundle
    · exact mem_union_left _ (mem_filter.mpr ⟨hvC,e,heB,hInc⟩)
    · obtain ⟨j,hj,heJ⟩ := mem_biUnion.mp heBundle
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨j,hj,mem_image.mpr ⟨e,mem_inter.mpr ⟨he,heJ⟩,(hCoreEndpoint j hj e heJ v hvC hInc).symm⟩⟩)
  have hLoad : (bundles.biUnion piece).card ≤ (bundles.filter uses).card := by
    apply card_biUnion_le.trans
    rw [card_filter]
    apply sum_le_sum
    intro j hj
    exact card_image_le.trans (hCount j hj).le
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hLoad _))

/-- The cut contribution of a prepared matching is exactly the number of
core vertices it covers, provided the matching contains no internal core
copies. This transfers parity of the cut statistic to the covered set. -/
theorem boundary_matching_core_card_eq_crossing {E V : Type*}
    (A : Finset E) (ends : E → V × V) (core : Finset V)
    (hMatch : ∀ v, (quotientIncidences ends A v).card ≤ 1)
    (hNoInternal : ∀ e ∈ A, ¬ ((ends e).1 ∈ core ∧ (ends e).2 ∈ core)) :
    (core.filter (fun v => ∃ e ∈ A, Incident ends e v)).card =
      (crossingCopies ends A core).card := by
  let endpoint (e : E) := if (ends e).1 ∈ core then (ends e).1 else (ends e).2
  have hEndpoint (e : E) (he : e ∈ crossingCopies ends A core) :
      endpoint e ∈ core ∧ Incident ends e (endpoint e) := by
    rcases (mem_filter.mp he).2 with h | h
    · simp [endpoint,Incident,h.1]
    · simp [endpoint,Incident,h.1,h.2]
  symm
  apply card_bij (fun e _ => endpoint e)
  · intro e he
    exact mem_filter.mpr ⟨(hEndpoint e he).1,e,(mem_filter.mp he).1,(hEndpoint e he).2⟩
  · intro e he e' he' heq
    exact card_le_one.mp (hMatch (endpoint e')) e
      (mem_filter.mpr ⟨(mem_filter.mp he).1,heq ▸ (hEndpoint e he).2⟩) e'
      (mem_filter.mpr ⟨(mem_filter.mp he').1,(hEndpoint e' he').2⟩)
  · intro v hv
    obtain ⟨hvC,e,he,hInc⟩ := mem_filter.mp hv
    have hNo := hNoInternal e he
    rcases hInc with h | h
    · have h₁ : (ends e).1 ∈ core := h.symm ▸ hvC
      have h₂ : (ends e).2 ∉ core := fun ht => hNo ⟨h₁,ht⟩
      exact ⟨e,mem_filter.mpr ⟨he,Or.inl ⟨h₁,h₂⟩⟩,by simp only [endpoint,ite_eq_left h₁,h]⟩
    · have h₂ : (ends e).2 ∈ core := h.symm ▸ hvC
      have h₁ : (ends e).1 ∉ core := fun ht => hNo ⟨ht,h₂⟩
      exact ⟨e,mem_filter.mpr ⟨he,Or.inr ⟨h₂,h₁⟩⟩,by simp only [endpoint,ite_eq_right h₁,h]⟩

/-- Once the actual copies realize the cut statistic of a positive-weight
pattern, the number of covered vertices in the shore has the required
parity for the matching-completion step. -/
theorem boundary_matching_covered_parity {E V I : Type*} [Fintype V] [Fintype I]
    (F : Finset E) (ends : E → V × V)
    (M : I → SimpleGraph V) (weight : I → ℝ)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (hPerfect : ∀ i v, ∃! u, (M i).Adj v u)
    (hMatch : ∀ v, (quotientIncidences ends F v).card ≤ 1)
    (hNoInternal : ∀ e ∈ F, ¬ ((ends e).1 ∈ X ∧ (ends e).2 ∈ X))
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (hWeight : 0 < boundaryPatternWeight
      (fun i => boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ) weight p)
    (hCut : (crossingCopies ends F X).card =
      boundaryPatternCut p ((univ : Finset ↥((A ∪ B)ᶜ : Finset V)).filter (fun z => z.val ∈ X)) a b) :
    (X.filter (fun v => ∃ e ∈ F, Incident ends e v)).card % 2 = X.card % 2 := by
  let pat := fun i => boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ
  have hReal : ∃ i, pat i = p := by
    by_contra! h
    have hEmpty : univ.filter (fun i => pat i = p) = ∅ :=
      filter_eq_empty_iff.mpr (fun i _ => h i)
    change 0 < ∑ i ∈ univ.filter (fun i => pat i = p), weight i at hWeight
    simp [hEmpty] at hWeight
  obtain ⟨i,hi⟩ := hReal
  rw [boundary_matching_core_card_eq_crossing F ends X hMatch hNoInternal,hCut,← hi]
  exact boundaryPatternCut_parity_of_perfect_matching (M i) A B X a b hAB hA hB (hPerfect i)

/-- Summing the prescribed cut contributions over completed colors
counts the crossing copies removed once each. -/
theorem boundary_removal_cut_count {C E V : Type*}
    (S : Finset C) (A : C → Finset E) (ends : E → V × V) (X : Finset V)
    (hDisjoint : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (A c) (A c')) :
    (crossingCopies ends (S.biUnion A) X).card =
      ∑ c ∈ S, (crossingCopies ends (A c) X).card := by
  let cross (c : C) := crossingCopies ends (A c) X
  have hUnion : crossingCopies ends (S.biUnion A) X = S.biUnion cross := by
    ext e
    simp only [crossingCopies,cross,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨c,hc,he⟩,hX⟩
      exact ⟨c,hc,he,hX⟩
    · rintro ⟨c,hc,he,hX⟩
      exact ⟨⟨c,hc,he⟩,hX⟩
  rw [hUnion,card_biUnion]
  intro c hc c' hc' hne
  exact disjoint_of_subset_left (filter_subset _ _)
    (disjoint_of_subset_right (filter_subset _ _) (hDisjoint c hc c' hc' hne))

end OverfullWork.ChenShan
