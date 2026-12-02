module

public import OverfullWork.ChenShanMatchingReserveRound

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {L R I : Type*} [Fintype L] [Fintype R]

/-- Edges of a matching on the two shores after the given omissions.
The ordered pairs have one coordinate in each shore. -/
noncomputable def crossingMatchingEdges {X : Finset L} {Y : Finset R} (f : ↥Xᶜ ≃ ↥Yᶜ) :
    Finset (L × R) :=
  univ.image fun x : ↥Xᶜ => (x.val,(f x).val)

theorem mem_crossingMatchingEdges {X : Finset L} {Y : Finset R} (f : ↥Xᶜ ≃ ↥Yᶜ)
    (x : L) (y : R) :
    (x,y) ∈ crossingMatchingEdges f ↔ ∃ a : ↥Xᶜ, a.val = x ∧ (f a).val = y := by
  simp only [crossingMatchingEdges,mem_image,mem_univ,true_and,Prod.mk.injEq]

private theorem disjoint_union_card_with_omissions {V : Type*} (S : Finset I) (p : I → Prop) [DecidablePred p]
    (C : ↥S → Finset V) (hC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hSize : ∀ i, (C i).card = if p i.val then 0 else 1) :
    ((univ : Finset ↥S).biUnion C).card+(S.filter p).card = S.card := by
  rw [card_biUnion (fun i _ j _ hij => hC hij),sum_congr rfl (fun i _ => hSize i)]
  have h : (∑ i : ↥S, if p i.val then (0:ℕ) else 1) = (S.filter (fun i => ¬ p i)).card := by
    calc
      _ = ((univ : Finset ↥S).filter (fun i => ¬ p i.val)).card := by
        rw [card_filter]
        exact sum_congr rfl fun i _ => by by_cases hi : p i.val <;> simp [hi]
      _ = _ := by
        rw [← card_map (Function.Embedding.subtype (· ∈ S))]
        congr 1
        ext i
        simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
        exact ⟨by rintro ⟨j,hj,rfl⟩; exact ⟨j.prop,hj⟩,
          fun hi => ⟨⟨i,hi.1⟩,hi.2,rfl⟩⟩
  rw [h,add_comm]
  exact card_filter_add_card_filter_not p

/-- The exact number of used edges at a vertex is the number of
completed rounds minus the number in which it was omitted. -/
theorem crossing_history_incidence_counts (S : Finset I) (X : I → Finset L) (Y : I → Finset R)
    (M : ∀ i : ↥S, ↥(X i.val)ᶜ ≃ ↥(Y i.val)ᶜ)
    (hDis : Pairwise (fun i j : ↥S => Disjoint (crossingMatchingEdges (M i))
      (crossingMatchingEdges (M j)))) :
    let U := (univ : Finset ↥S).biUnion fun i => crossingMatchingEdges (M i)
    (∀ x, (univ.filter (fun y => (x,y) ∈ U)).card+(S.filter (fun i => x ∈ X i)).card = S.card) ∧
    (∀ y, (univ.filter (fun x => (x,y) ∈ U)).card+(S.filter (fun i => y ∈ Y i)).card = S.card) := by
  intro U
  constructor
  · intro x
    let C (i : ↥S) : Finset R := univ.filter fun y => (x,y) ∈ crossingMatchingEdges (M i)
    have hEq : (univ.filter (fun y => (x,y) ∈ U)) = (univ : Finset ↥S).biUnion C := by
      ext y
      simp only [U,C,mem_filter,mem_biUnion,mem_univ,true_and]
    rw [hEq]
    apply disjoint_union_card_with_omissions S (fun i => x ∈ X i) C
    · intro i j hij
      exact disjoint_left.mpr fun y hi hj => disjoint_left.mp (hDis hij)
        ((mem_filter.mp hi).2) ((mem_filter.mp hj).2)
    · intro i
      by_cases h : x ∈ X i.val
      · suffices C i = ∅ by simp [this,h]
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨a,ha,_⟩ := (mem_crossingMatchingEdges (M i) x y).mp (mem_filter.mp hy).2
        exact (mem_compl.mp a.prop) (ha.symm ▸ h)
      · let a : ↥(X i.val)ᶜ := ⟨x,mem_compl.mpr h⟩
        suffices C i = {(M i a).val} by simp [this,h]
        ext y
        simp only [C,mem_filter,mem_univ,true_and,mem_singleton,mem_crossingMatchingEdges]
        constructor
        · rintro ⟨b,hb,hy⟩
          have he : b = a := Subtype.ext hb
          exact (he ▸ hy).symm
        · rintro rfl
          exact ⟨a,rfl,rfl⟩
  · intro y
    let C (i : ↥S) : Finset L := univ.filter fun x => (x,y) ∈ crossingMatchingEdges (M i)
    have hEq : (univ.filter (fun x => (x,y) ∈ U)) = (univ : Finset ↥S).biUnion C := by
      ext x
      simp only [U,C,mem_filter,mem_biUnion,mem_univ,true_and]
    rw [hEq]
    apply disjoint_union_card_with_omissions S (fun i => y ∈ Y i) C
    · intro i j hij
      exact disjoint_left.mpr fun x hi hj => disjoint_left.mp (hDis hij)
        ((mem_filter.mp hi).2) ((mem_filter.mp hj).2)
    · intro i
      by_cases h : y ∈ Y i.val
      · suffices C i = ∅ by simp [this,h]
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨a,_,ha⟩ := (mem_crossingMatchingEdges (M i) x y).mp (mem_filter.mp hx).2
        exact (mem_compl.mp (M i a).prop) (ha.symm ▸ h)
      · let b : ↥(Y i.val)ᶜ := ⟨y,mem_compl.mpr h⟩
        suffices C i = {((M i).symm b).val} by simp [this,h]
        ext x
        simp only [C,mem_filter,mem_univ,true_and,mem_singleton,mem_crossingMatchingEdges]
        constructor
        · rintro ⟨a,hx,hy⟩
          have he : M i a = b := Subtype.ext hy
          rw [← hx,← he,(M i).symm_apply_apply]
        · rintro rfl
          exact ⟨(M i).symm b,rfl,congrArg Subtype.val ((M i).apply_symm_apply b)⟩

/-- The contribution of a used reserve edge is added back when
computing the degree outside both the reserve and the used edges.
Omitting vertices costs at most the number omitted on the other shore. -/
theorem crossing_remaining_degree_identity {V : Type*}
    (host reserve used omitted : Finset V) (hReserve : reserve ⊆ host) (hUsed : used ⊆ host) :
    let outside := host \ (reserve ∪ used)
    let loss := (outside ∩ omitted).card
    loss ≤ omitted.card ∧
      (outside \ omitted).card + loss + reserve.card + used.card =
        host.card+(reserve ∩ used).card := by
  intro outside loss
  have h₁ : outside.card+(reserve ∪ used).card = host.card :=
    card_sdiff_add_card_eq_card (union_subset hReserve hUsed)
  have h₂ := card_union_add_card_inter reserve used
  have h₃ := card_sdiff_add_card_inter outside omitted
  change (outside \ omitted).card+loss = outside.card at h₃
  exact ⟨card_le_card inter_subset_right,by omega⟩

/-- Degree estimates (3.10) with the exact load from the prefix and
with the number of omissions on the opposite shore accounted for. -/
theorem crossing_outside_reserve_degree_bounds {V : Type*}
    (host reserve used omitted : Finset V) (hReserve : reserve ⊆ host) (hUsed : used ⊆ host)
    (s absences : ℕ) (hCount : used.card+absences = s) (Δ p error : ℝ)
    (hHost : |(host.card:ℝ)-Δ| ≤ error)
    (hSample : |(reserve.card:ℝ)-p*Δ| ≤ 2*error)
    (hAbsent : (absences:ℝ) ≤ error) (hOmit : (omitted.card:ℝ) ≤ error) :
    let d := (1-p)*Δ-s
    let D := ((host \ (reserve ∪ used)) \ omitted).card
    d-4*error ≤ (D:ℝ) ∧ (D:ℝ) ≤ d+4*error+((reserve ∩ used).card:ℝ) := by
  intro d D
  obtain ⟨hLoss,hExact⟩ := crossing_remaining_degree_identity host reserve used omitted hReserve hUsed
  have hReal : (D:ℝ) + ((((host \ (reserve ∪ used)) ∩ omitted).card):ℝ) +
      (reserve.card:ℝ)+(used.card:ℝ) = (host.card:ℝ)+((reserve ∩ used).card:ℝ) := by exact_mod_cast hExact
  have hBound : ((((host \ (reserve ∪ used)) ∩ omitted).card):ℝ) ≤ error :=
    (show ((((host \ (reserve ∪ used)) ∩ omitted).card):ℝ) ≤ omitted.card by exact_mod_cast hLoss).trans hOmit
  have hUsedCount : (used.card:ℝ)+(absences:ℝ) = s := by exact_mod_cast hCount
  obtain ⟨hHL,hHU⟩ := abs_le.mp hHost
  obtain ⟨hSL,hSU⟩ := abs_le.mp hSample
  have hLoad := Nat.cast_nonneg (α := ℝ) (reserve ∩ used).card
  have hZero := Nat.cast_nonneg (α := ℝ) (((host \ (reserve ∪ used)) ∩ omitted).card)
  have hAbsences := Nat.cast_nonneg (α := ℝ) absences
  dsimp only [d]
  exact ⟨by linarith only [hReal,hBound,hUsedCount,hHL,hSU,hLoad,hAbsences],
    by linarith only [hReal,hZero,hUsedCount,hHU,hSL,hAbsent]⟩

/-- The matchings already chosen in a packing, retaining their
individual edge identities and the omissions of their own rounds. -/
structure CrossingMatchingHistory
    (X : I → Finset L) (Y : I → Finset R) (G : L → R → Prop) (S : Finset I) where
  matching : ∀ i : ↥S, ↥(X i.val)ᶜ ≃ ↥(Y i.val)ᶜ
  supported : ∀ i (x : ↥(X i.val)ᶜ), G x.val (matching i x).val
  disjoint : Pairwise (fun i j : ↥S => Disjoint (crossingMatchingEdges (matching i))
    (crossingMatchingEdges (matching j)))

namespace CrossingMatchingHistory

variable {X : I → Finset L} {Y : I → Finset R} {G : L → R → Prop} {S : Finset I}

/-- The physical edges of the completed matching rounds. -/
noncomputable def used (H : CrossingMatchingHistory X Y G S) : Finset (L × R) :=
  (univ : Finset ↥S).biUnion (fun i => crossingMatchingEdges (H.matching i))

theorem used_supported (H : CrossingMatchingHistory X Y G S) {x : L} {y : R}
    (h : (x,y) ∈ H.used) : G x y := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨a,rfl,hy⟩ := (mem_crossingMatchingEdges (H.matching i) x y).mp hi
  exact hy ▸ H.supported i a

noncomputable def empty : CrossingMatchingHistory X Y G (∅ : Finset I) :=
  ⟨fun i => (notMem_empty _ i.prop).elim,fun i => (notMem_empty _ i.prop).elim,
   fun i => (notMem_empty _ i.prop).elim⟩

/-- Extend the history by one matching which uses only previously
unused edges of the host. -/
noncomputable def insert [DecidableEq I] (H : CrossingMatchingHistory X Y G S) {j : I} (_hj : j ∉ S)
    (f : ↥(X j)ᶜ ≃ ↥(Y j)ᶜ) (hG : ∀ x, G x.val (f x).val)
    (hF : Disjoint (crossingMatchingEdges f) H.used) :
    CrossingMatchingHistory X Y G (Insert.insert j S) := by
  let M (i : ↥(Insert.insert j S)) : ↥(X i.val)ᶜ ≃ ↥(Y i.val)ᶜ :=
    if hi : i.val = j then hi.symm ▸ f else H.matching ⟨i.val,(mem_insert.mp i.prop).resolve_left hi⟩
  have hOld (i : ↥(Insert.insert j S)) (hi : i.val ≠ j) :
      M i = H.matching ⟨i.val,(mem_insert.mp i.prop).resolve_left hi⟩ := by
    simp only [M,dite_eq_right hi]
  have hNew : M ⟨j,mem_insert_self _ _⟩ = f := by simp [M]
  have hSub (i : ↥(Insert.insert j S)) (hi : i.val ≠ j) :
      crossingMatchingEdges (M i) ⊆ H.used := by
    rw [hOld i hi]
    exact fun _ h => mem_biUnion.mpr ⟨_,mem_univ _,h⟩
  refine ⟨M,?_,?_⟩
  · rintro ⟨i,hi⟩
    by_cases he : i = j
    · subst i
      rw [hNew]
      exact hG
    · rw [hOld _ he]
      exact H.supported ⟨i,(mem_insert.mp hi).resolve_left he⟩
  · rintro ⟨i,hi⟩ ⟨k,hk⟩ hik
    have hNE : i ≠ k := fun h => hik (Subtype.ext h)
    by_cases hi' : i = j
    · subst i
      rw [hNew]
      exact hF.mono_right (hSub _ hNE.symm)
    · by_cases hk' : k = j
      · subst k
        rw [hNew]
        exact hF.symm.mono_left (hSub _ hNE)
      · rw [hOld _ hi',hOld _ hk']
        exact H.disjoint (fun h => hNE (congrArg Subtype.val h))

theorem used_insert [DecidableEq I] (H : CrossingMatchingHistory X Y G S) {j : I} (hj : j ∉ S)
    (f : ↥(X j)ᶜ ≃ ↥(Y j)ᶜ) (hG : ∀ x, G x.val (f x).val)
    (hF : Disjoint (crossingMatchingEdges f) H.used) :
    (H.insert hj f hG hF).used = H.used ∪ crossingMatchingEdges f := by
  have hNew : (H.insert hj f hG hF).matching ⟨j,mem_insert_self _ _⟩ = f := by
    simp [insert]
  ext e
  simp only [used,mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨⟨i,hi⟩,he⟩
    by_cases h : i = j
    · subst i
      exact Or.inr (hNew ▸ he)
    · have hOld : (H.insert hj f hG hF).matching ⟨i,hi⟩ =
          H.matching ⟨i,(mem_insert.mp hi).resolve_left h⟩ := by
        simp only [insert,dite_eq_right h]
      exact Or.inl ⟨_,hOld ▸ he⟩
  · rintro (⟨⟨i,hi⟩,he⟩ | he)
    · have h : i ≠ j := fun he => hj (he ▸ hi)
      have hOld : (H.insert hj f hG hF).matching ⟨i,mem_insert_of_mem hi⟩ = H.matching ⟨i,hi⟩ := by
        simp only [insert,dite_eq_right h]
      exact ⟨⟨i,mem_insert_of_mem hi⟩,hOld.symm ▸ he⟩
    · exact ⟨⟨j,mem_insert_self _ _⟩,hNew.symm ▸ he⟩

end CrossingMatchingHistory

end OverfullWork.ChenShan
