module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The neighbours of a set in a finite bipartite relation. -/
noncomputable def matchingNeighbours (E : L → R → Prop) (S : Finset L) : Finset R :=
  univ.filter fun y => ∃ x ∈ S, E x y

/-- Hall's theorem with a bounded deficit and vertices that must be
covered. Add equally many dummy vertices to both sides and allow a
dummy to cover only an unprotected vertex or another dummy. -/
theorem exists_matching_with_deficit_covering (E : L → R → Prop) (A : Finset L) (B : Finset R)
    (b : ℕ) (hSize : Fintype.card L = Fintype.card R)
    (hHall : ∀ S : Finset L, S.card ≤ (matchingNeighbours E S).card+b)
    (hA : ∀ x ∈ A, A.card ≤ (univ.filter (E x)).card)
    (hB : ∀ y ∈ B, B.card ≤ (univ.filter (fun x => E x y)).card) :
    ∃ F : (L ⊕ Fin b) ≃ (R ⊕ Fin b),
      (∀ x y, F (.inl x) = .inl y → E x y) ∧
      (∀ x ∈ A, ∃ y : R, F (.inl x) = .inl y) ∧
      (∀ y ∈ B, ∃ x : L, F (.inl x) = .inl y) ∧
      ((univ : Finset L).filter (fun x => ∃ j, F (.inl x) = .inr j)).card ≤ b ∧
      ((univ : Finset R).filter (fun y => ∃ j, F.symm (.inl y) = .inr j)).card ≤ b := by
  let D : L ⊕ Fin b → R ⊕ Fin b → Prop
    | .inl x, .inl y => E x y
    | .inl x, .inr _ => x ∉ A
    | .inr _, .inl y => y ∉ B
    | .inr _, .inr _ => True
  have hD (S : Finset (L ⊕ Fin b)) : S.card ≤ (matchingNeighbours D S).card := by
    let T := matchingNeighbours D S
    have hLeft : matchingNeighbours E S.toLeft ⊆ T.toLeft := by
      intro y hy
      obtain ⟨x,hx,he⟩ := (mem_filter.mp hy).2
      exact mem_toLeft.mpr (mem_filter.mpr ⟨mem_univ _,.inl x,mem_toLeft.mp hx,he⟩)
    rw [← card_toLeft_add_card_toRight (u := S)]
    change S.toLeft.card+S.toRight.card ≤ T.card
    rw [← card_toLeft_add_card_toRight (u := T)]
    by_cases hDummy : S.toRight.Nonempty
    · obtain ⟨j,hj⟩ := hDummy
      have hRight : T.toRight = univ := by
        apply eq_univ_of_forall
        intro i
        exact mem_toRight.mpr (mem_filter.mpr ⟨mem_univ _,.inr j,mem_toRight.mp hj,trivial⟩)
      have hMissing : T.toLeftᶜ ⊆ B := by
        intro y hy
        by_contra hn
        exact (mem_compl.mp hy) (mem_toLeft.mpr
          (mem_filter.mpr ⟨mem_univ _,.inr j,mem_toRight.mp hj,hn⟩))
      have hMiss : T.toLeftᶜ.card ≤ S.toLeftᶜ.card := by
        by_cases ht : T.toLeftᶜ.Nonempty
        · obtain ⟨y,hy⟩ := ht
          have hAway : (univ.filter (fun x => E x y)) ⊆ S.toLeftᶜ := by
            intro x hx
            apply mem_compl.mpr
            intro hxS
            exact (mem_compl.mp hy) (hLeft (mem_filter.mpr ⟨mem_univ _,x,hxS,(mem_filter.mp hx).2⟩))
          exact (card_le_card hMissing).trans ((hB y (hMissing hy)).trans (card_le_card hAway))
        · simp [not_nonempty_iff_eq_empty.mp ht]
      have hS := card_add_card_compl S.toLeft
      have hT := card_add_card_compl T.toLeft
      have hSlots : S.toRight.card ≤ b := by
        simpa using card_le_univ S.toRight
      rw [hRight,card_univ,Fintype.card_fin]
      omega
    · have hEmpty := not_nonempty_iff_eq_empty.mp hDummy
      rw [hEmpty,card_empty,add_zero]
      by_cases hFree : S.toLeft ⊆ A
      · by_cases hS : S.toLeft.Nonempty
        · obtain ⟨x,hx⟩ := hS
          have hRow : (univ.filter (E x)) ⊆ T.toLeft :=
            fun y hy => hLeft (mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp hy).2⟩)
          exact (card_le_card hFree).trans ((hA x (hFree hx)).trans
            ((card_le_card hRow).trans (Nat.le_add_right _ _)))
        · simp [not_nonempty_iff_eq_empty.mp hS]
      · obtain ⟨x,hx,hxA⟩ := Finset.not_subset.mp hFree
        have hRight : T.toRight = univ := by
          apply eq_univ_of_forall
          intro i
          exact mem_toRight.mpr (mem_filter.mpr ⟨mem_univ _,.inl x,mem_toLeft.mp hx,hxA⟩)
        rw [hRight,card_univ,Fintype.card_fin]
        exact (hHall _).trans (Nat.add_le_add_right (card_le_card hLeft) _)
  obtain ⟨f,hInj,hAdj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective D).mp hD
  have hBijection := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hInj,by simp only [Fintype.card_sum,hSize]⟩
  let F := Equiv.ofBijective f hBijection
  have hFE (x : L ⊕ Fin b) : D x (F x) := hAdj x
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · intro x y he
    have hh := hFE (.inl x)
    rwa [he] at hh
  · intro x hx
    cases he : F (.inl x) with
    | inl y => exact ⟨y,rfl⟩
    | inr j =>
      have hh := hFE (.inl x)
      rw [he] at hh
      exact (hh hx).elim
  · intro y hy
    obtain ⟨w,hw⟩ := F.surjective (.inl y)
    cases w with
    | inl x => exact ⟨x,hw⟩
    | inr j =>
      have hh := hFE (.inr j)
      rw [hw] at hh
      exact (hh hy).elim
  · let S := (univ : Finset L).filter (fun x => ∃ j, F (.inl x) = .inr j)
    have hHit (x : S) : ∃ j, F (.inl x.val) = .inr j := (mem_filter.mp x.prop).2
    let g (x : S) : Fin b := (hHit x).choose
    have hg : Function.Injective g := by
      intro x y he
      exact Subtype.ext (Sum.inl.inj (F.injective ((hHit x).choose_spec.trans
        ((congrArg Sum.inr he).trans (hHit y).choose_spec.symm))))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g hg
  · let S := (univ : Finset R).filter (fun y => ∃ j, F.symm (.inl y) = .inr j)
    have hHit (y : S) : ∃ j, F.symm (.inl y.val) = .inr j := (mem_filter.mp y.prop).2
    let g (y : S) : Fin b := (hHit y).choose
    have hg : Function.Injective g := by
      intro x y he
      exact Subtype.ext (Sum.inl.inj (F.symm.injective ((hHit x).choose_spec.trans
        ((congrArg Sum.inr he).trans (hHit y).choose_spec.symm))))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g hg

/-- Pair the uncovered vertices arbitrarily to obtain coordinates on
one shore. The original matching remains on the complement of the
hole set, and every protected vertex is outside the holes. -/
theorem exists_pairing_with_matching_holes (E : L → R → Prop) (A : Finset L) (B : Finset R)
    (b : ℕ) (hSize : Fintype.card L = Fintype.card R)
    (hHall : ∀ S : Finset L, S.card ≤ (matchingNeighbours E S).card+b)
    (hA : ∀ x ∈ A, A.card ≤ (univ.filter (E x)).card)
    (hB : ∀ y ∈ B, B.card ≤ (univ.filter fun x => E x y).card) :
    ∃ (K : Finset L) (e : L ≃ R),
      K.card ≤ b ∧ Disjoint K A ∧
      (∀ x ∈ K, e x ∉ B) ∧ (∀ x ∉ K, E x (e x)) := by
  obtain ⟨F,hReal,hFA,hFB,hLow,_⟩ := exists_matching_with_deficit_covering E A B b hSize hHall hA hB
  let K := (univ : Finset L).filter (fun x => ∃ j, F (.inl x) = .inr j)
  have hLift (x : ↥Kᶜ) : ∃ y, F (.inl x.val) = .inl y := by
    cases h : F (.inl x.val) with
    | inl y => exact ⟨y,rfl⟩
    | inr j =>
      exact ((mem_compl.mp x.prop) (mem_filter.mpr ⟨mem_univ _,j,h⟩)).elim
  let e₀ : L ≃ R := Fintype.equivOfCardEq hSize
  let g (x : ↥Kᶜ) : R := (hLift x).choose
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact Sum.inl.inj (F.injective ((hLift x).choose_spec.trans
      ((congrArg Sum.inl h).trans (hLift y).choose_spec.symm)))
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥Kᶜ => e₀ x.val) g
    (e₀.injective.comp Subtype.val_injective) hg
  let e := e₀.trans π
  have he (x : L) (hx : x ∉ K) : F (.inl x) = .inl (e x) := by
    let v : ↥Kᶜ := ⟨x,mem_compl.mpr hx⟩
    change F (.inl x) = .inl (π (e₀ x))
    rw [show π (e₀ x) = g v from hπ v]
    exact (hLift v).choose_spec
  refine ⟨K,e,hLow,disjoint_left.mpr ?_,?_,fun x hx => hReal x _ (he x hx)⟩
  · intro x hx hA'
    obtain ⟨y,hy⟩ := hFA x hA'
    obtain ⟨j,hj⟩ := (mem_filter.mp hx).2
    rw [hy] at hj
    cases hj
  · intro x hx hB'
    obtain ⟨v,hv⟩ := hFB (e x) hB'
    have hvK : v ∉ K := by
      intro h
      obtain ⟨j,hj⟩ := (mem_filter.mp h).2
      rw [hv] at hj
      cases hj
    have heq : e v = e x := Sum.inl.inj ((he v hvK).symm.trans hv)
    exact hvK (e.injective heq ▸ hx)

/-- The incidence bound used in (3.11). A uniform degree error and a
one-sided vertex load bound pay the Hall deficit of every source set. -/
theorem matching_hall_deficit_of_degree_bounds
    (E : L → R → Prop) (m b : ℕ) (d ε : ℝ) (load : R → ℝ)
    (hmL : Fintype.card L ≤ m) (hmR : Fintype.card R ≤ m)
    (hd : 0 < d) (hε : 0 ≤ ε) (hLoad : ∀ y, 0 ≤ load y)
    (hLow : ∀ x, d-ε ≤ ((univ.filter (E x)).card:ℝ))
    (hHigh : ∀ y, ((univ.filter (fun x => E x y)).card:ℝ) ≤ d+ε+load y)
    (hBudget : 2*ε*m+(∑ y, load y) < d*(b+1)) :
    ∀ S : Finset L, S.card ≤ (matchingNeighbours E S).card+b := by
  intro S
  let T := matchingNeighbours E S
  change S.card ≤ T.card+b
  by_contra! hGap
  have hIncidences :
      ∑ x ∈ S, (((univ : Finset R).filter (E x)).card:ℝ) =
        ∑ y ∈ T, (((S.filter fun x => E x y)).card:ℝ) := by
    have hRows (x : L) (hx : x ∈ S) : univ.filter (E x) = T.filter (E x) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun hy => ⟨mem_filter.mpr ⟨mem_univ _,x,hx,hy⟩,hy⟩,And.right⟩
    calc
      _ = ∑ x ∈ S, ((T.filter (E x)).card:ℝ) :=
        sum_congr rfl fun x hx => by rw [hRows x hx]
      _ = ∑ x ∈ S, ∑ y ∈ T, if E x y then (1:ℝ) else 0 := by
        simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      _ = ∑ y ∈ T, ∑ x ∈ S, if E x y then (1:ℝ) else 0 := sum_comm
      _ = _ := by simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have hLower : (d-ε)*(S.card:ℝ) ≤ ∑ x ∈ S, (((univ : Finset R).filter (E x)).card:ℝ) := by
    calc
      _ = ∑ _ ∈ S, (d-ε) := by simp only [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun x _ => hLow x
  have hUpper : ∑ y ∈ T, ((S.filter fun x => E x y).card:ℝ) ≤
      (d+ε)*(T.card:ℝ)+(∑ y, load y) := by
    calc
      _ ≤ ∑ y ∈ T, (d+ε+load y) := by
        apply sum_le_sum
        intro y _
        have h := card_le_card (filter_subset_filter _ (subset_univ S) :
          (S.filter fun x => E x y) ⊆ univ.filter (fun x => E x y))
        exact (by exact_mod_cast h : ((S.filter fun x => E x y).card:ℝ) ≤
          ((univ.filter fun x => E x y).card:ℝ)).trans (hHigh y)
      _ = (d+ε)*(T.card:ℝ)+∑ y ∈ T, load y := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]; ring
      _ ≤ _ := add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun y _ _ => hLoad y)) _
  have hS : (S.card:ℝ) ≤ m := by exact_mod_cast (card_le_univ S).trans hmL
  have hT : (T.card:ℝ) ≤ m := by exact_mod_cast (card_le_univ T).trans hmR
  have hDeficit : (T.card:ℝ)+(b+1) ≤ S.card := by
    exact_mod_cast (show T.card+(b+1) ≤ S.card by omega)
  have hPayS := mul_le_mul_of_nonneg_left hS hε
  have hPayT := mul_le_mul_of_nonneg_left hT hε
  have hPayD := mul_le_mul_of_nonneg_left hDeficit hd.le
  rw [hIncidences] at hLower
  linarith only [hLower,hUpper,hPayS,hPayT,hPayD,hBudget]

end OverfullWork.ChenShan
