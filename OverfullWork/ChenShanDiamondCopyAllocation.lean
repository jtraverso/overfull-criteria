module

public import OverfullWork.ChenShanDiamondSquareObstruction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

private theorem exists_subset_with_label_counts {E L : Type*} [Fintype L]
    (B : Finset E) (label : E → L) (g : L → ℕ)
    (hg : ∀ l, g l ≤ (B.filter (fun e => label e = l)).card) :
    ∃ A ⊆ B, ∀ l, (A.filter (fun e => label e = l)).card = g l := by
  choose P hP hCard using fun l => exists_subset_card_eq (hg l)
  let A := (univ : Finset L).biUnion P
  refine ⟨A, ?_, ?_⟩
  · intro e he
    obtain ⟨l,_,hel⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (hP l hel)).1
  · intro l
    have heq : A.filter (fun e => label e = l) = P l := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hl⟩ := mem_filter.mp he
        obtain ⟨r,_,hr⟩ := mem_biUnion.mp he
        have hr' := (mem_filter.mp (hP r hr)).2
        exact (hr'.symm.trans hl) ▸ hr
      · intro he
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨l,mem_univ _,he⟩,(mem_filter.mp (hP l he)).2⟩
    rw [heq,hCard]

/-- Partition the actual diagonal copies between the two tips. At the
opposite hub, adjoining the selected copies leaves each incidence
label at most half the size of the enlarged arm. -/
theorem exists_diamond_diagonal_copy_allocation_of_constant_hub
    {E L : Type*} [Fintype L] (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (r : L)
    (hMono : ∀ u e, e ∈ diamondBundle ends F (some (u,h)) → label (diamondHub h) e = r) :
    let A (u : Bool) := diamondBundle ends F (some (u,h))
    let J (u : Bool) := diamondBundle ends F (some (u,!h))
    let B := diamondBundle ends F none
    let col := label (diamondHub (!h))
    ∃ D : Bool → Finset E, Disjoint (D false) (D true) ∧ D false ∪ D true = B ∧
      (∀ u, (D u).card = (A u).card) ∧ ∀ u l,
        2 * (((J u ∪ D u).filter (fun e => col e = l)).card) ≤ (A u).card + (J u).card := by
  intro A J B col
  obtain ⟨g,hG,hSplit,hCap⟩ := exists_diamond_diagonal_allocation_of_constant_hub
    ends label F hS hAdm hEven hBound h r hMono
  dsimp only at hG hSplit hCap
  have hD (l : L) : diamondFiber ends label F none (diamondHub (!h)) l =
      B.filter (fun e => col e = l) :=
    diamondFiber_eq_filter_of_endpoint ends label F none (diamondHub (!h)) l (diamond_hub_endpoint (!h))
  have hJ (u : Bool) (l : L) : diamondFiber ends label F (some (u,!h)) (diamondHub (!h)) l =
      (J u).filter (fun e => col e = l) :=
    diamondFiber_eq_filter_of_endpoint ends label F (some (u,!h)) (diamondHub (!h)) l (Or.inl rfl)
  simp only [hD] at hSplit
  simp only [hJ] at hCap
  obtain ⟨P,hPB,hPG⟩ := exists_subset_with_label_counts B col (g false)
    (fun l => by have := hSplit l; omega)
  let D (u : Bool) := if u then B \ P else P
  have hUnion : D false ∪ D true = B := by
    change P ∪ (B \ P) = B
    rw [union_comm,sdiff_union_of_subset hPB]
  have hSub (u : Bool) : D u ⊆ B := by
    cases u
    · exact hPB
    · exact sdiff_subset
  have hDG (u : Bool) (l : L) : ((D u).filter (fun e => col e = l)).card = g u l := by
    cases u
    · exact hPG l
    · change ((B \ P).filter (fun e => col e = l)).card = g true l
      have hDiff : (B \ P).filter (fun e => col e = l) =
          (B.filter (fun e => col e = l)) \ (P.filter (fun e => col e = l)) := by
        ext e
        simp only [mem_filter,mem_sdiff]
        tauto
      rw [hDiff]
      have hSubFilter := filter_subset_filter (p := fun e => col e = l) hPB
      rw [card_sdiff_of_subset hSubFilter,hPG,← hSplit]
      omega
  refine ⟨D,?_,hUnion,?_,?_⟩
  · change Disjoint P (B \ P)
    exact disjoint_sdiff
  · intro u
    rw [card_eq_sum_card_fiberwise (f := col) (t := univ) (fun _ _ => mem_univ _)]
    simpa only [hDG] using hG u
  · intro u l
    have hDis : Disjoint (J u) (D u) :=
      (diamondBundle_disjoint ends F (some (u,!h)) none (by simp)).mono_right (hSub u)
    rw [filter_union,card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _)),hDG]
    exact hCap u l

/-- Two distinct labels on each side admit a pairing that avoids equal
labels. The two coordinate pairings can be chosen independently. -/
theorem exists_two_copy_label_exchange {L : Type*} (a b x y : L) (hab : a ≠ b) (hxy : x ≠ y) :
    (a ≠ x ∧ b ≠ y) ∨ (b ≠ x ∧ a ≠ y) := by
  by_cases h : a = x
  · exact Or.inr ⟨fun he => hab (h.trans he.symm),fun he => hxy (h.symm.trans he)⟩
  by_cases h' : b = y
  · exact Or.inr ⟨fun he => hxy (he.symm.trans h'),fun he => hab (he.trans h'.symm)⟩
  · exact Or.inl ⟨h,h'⟩

private theorem exists_coordinate_exchange {E L : Type*} (f : E → L) (a b x y : E)
    (hxA : x ≠ a) (hxB : x ≠ b) (hyA : y ≠ a) (hyB : y ≠ b)
    (hab : f a ≠ f b) (hxy : f x ≠ f y) :
    ∃ p : Equiv.Perm E, (∀ e, e ≠ a → e ≠ b → p e = e) ∧
      f (p a) ≠ f (p x) ∧ f (p b) ≠ f (p y) := by
  rcases exists_two_copy_label_exchange (f a) (f b) (f x) (f y) hab hxy with h | h
  · exact ⟨Equiv.refl E,fun _ _ _ => rfl,h⟩
  · refine ⟨Equiv.swap a b,fun e hea heb => Equiv.swap_apply_of_ne_of_ne hea heb,?_⟩
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxA hxB,Equiv.swap_apply_of_ne_of_ne hyA hyB]
    exact h

/-- A pair of marked copies and a pair of ordinary copies can be
replaced by two mixed pairs. Each endpoint coordinate of the marked
copies can be reassigned by a transposition, leaving other labels fixed. -/
theorem exists_mixed_pair_exchange
    {E L R : Type*} (left : E → L) (right : E → R)
    (a b x y : E) (hxA : x ≠ a) (hxB : x ≠ b) (hyA : y ≠ a) (hyB : y ≠ b)
    (hLA : left a ≠ left b) (hLX : left x ≠ left y)
    (hRA : right a ≠ right b) (hRX : right x ≠ right y) :
    ∃ p q : Equiv.Perm E,
      (∀ e, e ≠ a → e ≠ b → p e = e ∧ q e = e) ∧
      left (p a) ≠ left (p x) ∧ left (p b) ≠ left (p y) ∧
      right (q a) ≠ right (q x) ∧ right (q b) ≠ right (q y) := by
  obtain ⟨p,hp,hpA,hpB⟩ := exists_coordinate_exchange left a b x y hxA hxB hyA hyB hLA hLX
  obtain ⟨q,hq,hqA,hqB⟩ := exists_coordinate_exchange right a b x y hxA hxB hyA hyB hRA hRX
  exact ⟨p,q,fun e hea heb => ⟨hp e hea heb,hq e hea heb⟩,hpA,hpB,hqA,hqB⟩

private theorem exists_empty_pair_of_double_mark {I E : Type*} [Fintype I]
    (S : Finset E) (φ : I × Bool ≃ E) (hSize : S.card ≤ Fintype.card I)
    (i : I) (ha : φ (i,false) ∈ S) (hb : φ (i,true) ∈ S) :
    ∃ j, φ (j,false) ∉ S ∧ φ (j,true) ∉ S := by
  by_contra hn
  push Not at hn
  let pick (j : I) := φ (j,if φ (j,false) ∈ S then false else true)
  have hInj : Function.Injective pick := fun _ _ he => congrArg Prod.fst (φ.injective he)
  have hCover : (univ.image pick) ⊆ S := by
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    by_cases h : φ (j,false) ∈ S
    · simpa [pick,h]
    · simpa [pick,h] using hn j h
  have hMissing : φ (i,true) ∉ univ.image pick := by
    intro he
    obtain ⟨j,_,hj⟩ := mem_image.mp he
    have heq := φ.injective (show φ (j,if φ (j,false) ∈ S then false else true) = φ (i,true) from hj)
    have hij : j = i := congrArg Prod.fst heq
    subst j
    simp [ha] at heq
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCover,fun he => hMissing (he ▸ hb)⟩)
  rw [card_image_of_injective _ hInj,card_univ] at hlt
  omega

/-- Starting from compatible pairs with at most half of the copies marked,
make each pair use at most one marked copy. The labels at each endpoint
may be permuted separately among the marked copies. -/
theorem exists_pairing_with_at_most_one_mark {I E L R : Type*} [Fintype I]
    (S : Finset E) (left : E → L) (right : E → R)
    (hSize : S.card ≤ Fintype.card I) (φ₀ : I × Bool ≃ E)
    (hLeft : ∀ i, left (φ₀ (i,false)) ≠ left (φ₀ (i,true)))
    (hRight : ∀ i, right (φ₀ (i,false)) ≠ right (φ₀ (i,true))) :
    ∃ (φ : I × Bool ≃ E) (p q : Equiv.Perm E),
      (∀ e ∉ S, p e = e ∧ q e = e) ∧
      (∀ i, left (p (φ (i,false))) ≠ left (p (φ (i,true))) ∧
        right (q (φ (i,false))) ≠ right (q (φ (i,true)))) ∧
      ∀ i, φ (i,false) ∈ S → φ (i,true) ∉ S := by
  let bad (φ : I × Bool ≃ E) := (univ : Finset I).filter (fun i => φ (i,false) ∈ S ∧ φ (i,true) ∈ S)
  let P (n : ℕ) := ∃ (φ : I × Bool ≃ E) (p q : Equiv.Perm E),
    (∀ e ∉ S, p e = e ∧ q e = e) ∧
    (∀ i, left (p (φ (i,false))) ≠ left (p (φ (i,true))) ∧
      right (q (φ (i,false))) ≠ right (q (φ (i,true)))) ∧ (bad φ).card = n
  have hExists : ∃ n, P n := ⟨_,φ₀,Equiv.refl _,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,
    fun i => ⟨hLeft i,hRight i⟩,rfl⟩
  obtain ⟨φ,p,q,hFix,hGood,hMin⟩ := Nat.find_spec hExists
  refine ⟨φ,p,q,hFix,hGood,?_⟩
  intro i ha hb
  obtain ⟨j,hx,hy⟩ := exists_empty_pair_of_double_mark S φ hSize i ha hb
  have hij : i ≠ j := fun he => hx (he ▸ ha)
  let a := φ (i,false)
  let b := φ (i,true)
  let x := φ (j,false)
  let y := φ (j,true)
  have hxA : x ≠ a := fun he => hij (congrArg Prod.fst (φ.injective he)).symm
  have hxB : x ≠ b := fun he => hij (congrArg Prod.fst (φ.injective he)).symm
  have hyA : y ≠ a := fun he => hij (congrArg Prod.fst (φ.injective he)).symm
  have hyB : y ≠ b := fun he => hij (congrArg Prod.fst (φ.injective he)).symm
  obtain ⟨p₁,q₁,hSwap,hL₀,hL₁,hR₀,hR₁⟩ := exists_mixed_pair_exchange (left ∘ p) (right ∘ q)
    a b x y hxA hxB hyA hyB (hGood i).1 (hGood j).1 (hGood i).2 (hGood j).2
  let φ' := (Equiv.swap (i,true) (j,false)).trans φ
  have hi₀ : φ' (i,false) = a := by
    change φ (Equiv.swap (i,true) (j,false) (i,false)) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hij)]
  have hi₁ : φ' (i,true) = x := by
    change φ (Equiv.swap (i,true) (j,false) (i,true)) = x
    rw [Equiv.swap_apply_left]
  have hj₀ : φ' (j,false) = b := by
    change φ (Equiv.swap (i,true) (j,false) (j,false)) = b
    rw [Equiv.swap_apply_right]
  have hj₁ : φ' (j,true) = y := by
    change φ (Equiv.swap (i,true) (j,false) (j,true)) = y
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hij.symm) (by simp)]
  have hOther (k : I) (hki : k ≠ i) (hkj : k ≠ j) (t : Bool) : φ' (k,t) = φ (k,t) := by
    change φ (Equiv.swap (i,true) (j,false) (k,t)) = φ (k,t)
    rw [Equiv.swap_apply_of_ne_of_ne (fun he => hki (congrArg Prod.fst he))
      (fun he => hkj (congrArg Prod.fst he))]
  have hNew : P (bad φ').card := by
    refine ⟨φ',p₁.trans p,q₁.trans q,?_,?_,rfl⟩
    · intro e he
      obtain ⟨hp₁,hq₁⟩ := hSwap e (fun he' => he (he'.symm ▸ ha)) (fun he' => he (he'.symm ▸ hb))
      simpa only [Equiv.trans_apply,hp₁,hq₁] using hFix e he
    · intro k
      by_cases hki : k = i
      · subst k
        simpa only [hi₀,hi₁,Equiv.trans_apply,Function.comp_apply] using And.intro hL₀ hR₀
      by_cases hkj : k = j
      · subst k
        simpa only [hj₀,hj₁,Equiv.trans_apply,Function.comp_apply] using And.intro hL₁ hR₁
      have hLab (t : Bool) := hSwap (φ (k,t))
        (fun he => hki (congrArg Prod.fst (φ.injective he)))
        (fun he => hki (congrArg Prod.fst (φ.injective he)))
      simpa only [Equiv.trans_apply,hOther k hki hkj,(hLab false).1,(hLab false).2,
        (hLab true).1,(hLab true).2] using hGood k
  have hNoI : i ∉ bad φ' := by
    intro he
    have hm := (mem_filter.mp he).2.2
    rw [hi₁] at hm
    exact hx hm
  have hNoJ : j ∉ bad φ' := by
    intro he
    have hm := (mem_filter.mp he).2.2
    rw [hj₁] at hm
    exact hy hm
  have hSub : bad φ' ⊆ bad φ := by
    intro k hk
    have hki : k ≠ i := fun he => hNoI (he ▸ hk)
    have hkj : k ≠ j := fun he => hNoJ (he ▸ hk)
    obtain ⟨hkU,hk₀,hk₁⟩ := mem_filter.mp hk
    rw [hOther k hki hkj] at hk₀ hk₁
    exact mem_filter.mpr ⟨hkU,hk₀,hk₁⟩
  have hlt : (bad φ').card < (bad φ).card := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun he => hNoI (he.symm ▸ mem_filter.mpr ⟨mem_univ i,ha,hb⟩)⟩)
  exact (not_lt_of_ge (Nat.find_min' hExists hNew)) (hMin ▸ hlt)

/-- The two endpoint capacities suffice for pairs with at most one
marked copy, when the endpoint assignments of the marked copies
may be permuted independently. -/
theorem exists_balanced_incidence_pairing_with_marks
    {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    (S : Finset E) (left : E → L) (right : E → R) (k : ℕ)
    (hCount : Fintype.card E = 2*k) (hSize : S.card ≤ k)
    (hL : ∀ l, (univ.filter (fun e => left e = l)).card ≤ k)
    (hR : ∀ r, (univ.filter (fun e => right e = r)).card ≤ k) :
    ∃ (φ : Fin k × Bool ≃ E) (p q : Equiv.Perm E),
      (∀ e ∉ S, p e = e ∧ q e = e) ∧
      (∀ i, left (p (φ (i,false))) ≠ left (p (φ (i,true))) ∧
        right (q (φ (i,false))) ≠ right (q (φ (i,true)))) ∧
      ∀ i, φ (i,false) ∈ S → φ (i,true) ∉ S := by
  obtain ⟨c,hSizeC,hCompat⟩ := exists_balanced_incidence_pairing left right k hCount hL hR
  let bij (i : Fin k) : Bool ≃ {e // c e = i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_bool,Fintype.card_subtype,hSizeC])
  let φ := (Equiv.sigmaEquivProd (Fin k) Bool).symm.trans
    ((Equiv.sigmaCongrRight bij).trans (Equiv.sigmaFiberEquiv c))
  have hColour (i : Fin k) (t : Bool) : c (φ (i,t)) = i := (bij i t).2
  have hNe (i : Fin k) : φ (i,false) ≠ φ (i,true) := fun he =>
    Bool.false_ne_true (congrArg Prod.snd (φ.injective he))
  apply exists_pairing_with_at_most_one_mark S left right (by simpa using hSize) φ
  · intro i he
    exact hNe i (hCompat _ _ ((hColour i false).trans (hColour i true).symm) (Or.inl he))
  · intro i he
    exact hNe i (hCompat _ _ ((hColour i false).trans (hColour i true).symm) (Or.inr he))

private theorem card_subtype_filter_label {E L : Type*} (B : Finset E) (f : E → L) (l : L) :
    Fintype.card {e : ↥B // f e.val = l} = (B.filter (fun e => f e = l)).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ B) (fun e => f e = l)).trans
    (Equiv.subtypeEquivRight fun e => by
      change (e ∈ B ∧ f e = l) ↔ e ∈ B.filter (fun e => f e = l)
      exact (@Finset.mem_filter E (fun x => f x = l) _ B e).symm))

private theorem card_filter_sum_labels {E L : Type*} {A B : Finset E}
    (f g : E → L) (l : L) :
    (univ.filter (fun e : ↥A ⊕ ↥B => Sum.elim (f ∘ Subtype.val) (g ∘ Subtype.val) e = l)).card =
      (A.filter (fun e => f e = l)).card + (B.filter (fun e => g e = l)).card := by
  rw [← Fintype.card_subtype, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  change Fintype.card {e : ↥A // f e.val = l} + Fintype.card {e : ↥B // g e.val = l} = _
  rw [card_subtype_filter_label,card_subtype_filter_label]

private theorem card_filter_sum_labels_equiv {E L : Type*} {A B D : Finset E}
    (β : ↥B ≃ ↥D) (f : E → L) (l : L) :
    (univ.filter (fun e : ↥A ⊕ ↥B =>
      Sum.elim (f ∘ Subtype.val) (f ∘ Subtype.val ∘ β) e = l)).card =
      (A.filter (fun e => f e = l)).card + (D.filter (fun e => f e = l)).card := by
  rw [← Fintype.card_subtype, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  change Fintype.card {e : ↥A // f e.val = l} + Fintype.card {e : ↥B // f (β e).val = l} = _
  rw [card_subtype_filter_label]
  congr 1
  rw [← card_subtype_filter_label]
  exact Fintype.card_congr (Equiv.subtypeEquiv β (fun _ => Iff.rfl))

private theorem restrict_perm_of_fixed_left {A J : Type*}
    (p : Equiv.Perm (J ⊕ A)) (hFix : ∀ e : J, p (.inl e) = .inl e) :
    ∃ q : Equiv.Perm A, ∀ e : A, p (.inr e) = .inr (q e) := by
  have hr (e : A) : ∃ x : A, p (.inr e) = .inr x := by
    cases he : p (.inr e) with
    | inl j => exact (Sum.inr_ne_inl (p.injective (he.trans (hFix j).symm))).elim
    | inr a => exact ⟨a,rfl⟩
  choose f hf using hr
  have hInj : Function.Injective f := fun a b he =>
    Sum.inr.inj (p.injective ((hf a).trans ((congrArg Sum.inr he).trans (hf b).symm)))
  have hSurj : Function.Surjective f := by
    intro a
    obtain ⟨b,hb⟩ := p.surjective (Sum.inr a)
    cases b with
    | inl b => exact (Sum.inl_ne_inr ((hFix b).symm.trans hb)).elim
    | inr b => exact ⟨b,Sum.inr.inj ((hf b).symm.trans hb)⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSurj⟩,hf⟩

/-- For each tip, pair the larger arm copies with one another or with
a marked copy. A marked copy has the label of a diagonal copy at the
opposite hub and the label of a smaller arm copy at the tip. The
independent permutations retain every original endpoint assignment. -/
theorem exists_diamond_tip_pairing_of_constant_hub
    {E L : Type*} [Fintype L] (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (r : L)
    (hMono : ∀ u e, e ∈ diamondBundle ends F (some (u,h)) → label (diamondHub h) e = r) :
    let A (u : Bool) := diamondBundle ends F (some (u,h))
    let J (u : Bool) := diamondBundle ends F (some (u,!h))
    ∃ D : Bool → Finset E, Disjoint (D false) (D true) ∧
      D false ∪ D true = diamondBundle ends F none ∧
      ∀ u, ∃ (k : ℕ) (δ : ↥(A u) ≃ ↥(D u)) (α : Equiv.Perm ↥(A u))
        (φ : Fin k × Bool ≃ ↥(J u) ⊕ ↥(A u)),
        let left := Sum.elim (label (diamondHub (!h)) ∘ Subtype.val)
          (label (diamondHub (!h)) ∘ Subtype.val ∘ δ)
        let right := Sum.elim (label (diamondTip u) ∘ Subtype.val)
          (label (diamondTip u) ∘ Subtype.val ∘ α)
        (∀ i, left (φ (i,false)) ≠ left (φ (i,true)) ∧
          right (φ (i,false)) ≠ right (φ (i,true))) ∧
        ∀ i (e e' : ↥(A u)), φ (i,false) = .inr e → φ (i,true) ≠ .inr e' := by
  intro A J
  obtain ⟨D,hDDis,hDUnion,hDSize,hDCap⟩ := exists_diamond_diagonal_copy_allocation_of_constant_hub
    ends label F hS hAdm hEven hBound h r hMono
  obtain ⟨_,hAJ,_⟩ := diamond_constant_hub_arms_profile ends label F hS hAdm hBound h r hMono
  refine ⟨D,hDDis,hDUnion,?_⟩
  intro u
  let I := ↥(J u) ⊕ ↥(A u)
  let β : ↥(A u) ≃ ↥(D u) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,hDSize])
  let left : I → L := Sum.elim (label (diamondHub (!h)) ∘ Subtype.val)
    (label (diamondHub (!h)) ∘ Subtype.val ∘ β)
  let right : I → L := Sum.elim (label (diamondTip u) ∘ Subtype.val) (label (diamondTip u) ∘ Subtype.val)
  let S : Finset I := (univ : Finset ↥(A u)).map Function.Embedding.inr
  have hCount : Fintype.card I = (J u).card + (A u).card := by
    simp [I]
  have hSizeTip : (crossingCopies ends F {diamondTip u}).card = (J u).card + (A u).card := by
    rw [(diamond_tipCut_counts ends label F hS u (diamondTip u) r).1]
    cases h <;> simp [J,A,Nat.add_comm]
  obtain ⟨k,hk⟩ := even_crossingCopies ends F {diamondTip u} (diamond_no_loops ends F hS) hEven
  rw [hSizeTip] at hk
  have h2 : (J u).card + (A u).card = 2*k := by omega
  have hSS : S.card ≤ k := by
    rw [show S.card = (A u).card by simp [S]]
    have hh : (A u).card ≤ (J u).card := hAJ u
    omega
  have hL (l : L) : (univ.filter (fun e => left e = l)).card ≤ k := by
    change (univ.filter (fun e : I => left e = l)).card ≤ k
    unfold left I
    rw [card_filter_sum_labels_equiv]
    have hh := hDCap u l
    have hSubD : D u ⊆ diamondBundle ends F none := by cases u <;>
      rw [← hDUnion] <;> first | exact subset_union_left | exact subset_union_right
    have hDis := (diamondBundle_disjoint ends F (some (u,!h)) none (by simp)).mono_right hSubD
    change 2 * (((J u ∪ D u).filter _).card) ≤ (A u).card + (J u).card at hh
    rw [filter_union,card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at hh
    change 2 * (((J u).filter (fun e => label (diamondHub (!h)) e = l)).card +
      ((D u).filter (fun e => label (diamondHub (!h)) e = l)).card) ≤ (A u).card + (J u).card at hh
    omega
  have hR (l : L) : (univ.filter (fun e => right e = l)).card ≤ k := by
    change (univ.filter (fun e : I => right e = l)).card ≤ k
    unfold right I
    rw [card_filter_sum_labels]
    have hh := hAdm {diamondTip u} (diamondTip u) l
    rw [(diamond_tipCut_counts ends label F hS u (diamondTip u) l).2,hSizeTip,
      diamondFiber_eq_filter_of_endpoint ends label F (some (u,false)) (diamondTip u) l (Or.inr rfl),
      diamondFiber_eq_filter_of_endpoint ends label F (some (u,true)) (diamondTip u) l (Or.inr rfl)] at hh
    have hBoundTip : 2 * (((J u).filter (fun e => label (diamondTip u) e = l)).card +
        ((A u).filter (fun e => label (diamondTip u) e = l)).card) ≤ (J u).card + (A u).card := by
      cases h <;> simpa only [A,J,Bool.not_false,Bool.not_true,Nat.add_comm] using hh
    omega
  obtain ⟨φ,p,q,hFix,hGood,hMark⟩ := exists_balanced_incidence_pairing_with_marks S left right k
    (hCount.trans h2) hSS hL hR
  have hIn (e : ↥(A u)) : Sum.inr e ∈ S := mem_map.mpr ⟨e,mem_univ _,rfl⟩
  have hOut (e : ↥(J u)) : Sum.inl e ∉ S := by
    intro he
    obtain ⟨z,_,hz⟩ := mem_map.mp he
    exact Sum.inr_ne_inl hz
  obtain ⟨pA,hpA⟩ := restrict_perm_of_fixed_left p (fun e => (hFix _ (hOut e)).1)
  obtain ⟨qA,hqA⟩ := restrict_perm_of_fixed_left q (fun e => (hFix _ (hOut e)).2)
  let δ := pA.trans β
  have hLeftEq (e : I) :
      (Sum.elim (label (diamondHub (!h)) ∘ Subtype.val)
        (label (diamondHub (!h)) ∘ Subtype.val ∘ δ)) e = left (p e) := by
    cases e with
    | inl e => rw [(hFix _ (hOut e)).1]; rfl
    | inr e => rw [hpA]; rfl
  have hRightEq (e : I) :
      (Sum.elim (label (diamondTip u) ∘ Subtype.val)
        (label (diamondTip u) ∘ Subtype.val ∘ qA)) e = right (q e) := by
    cases e with
    | inl e => rw [(hFix _ (hOut e)).2]; rfl
    | inr e => rw [hqA]; rfl
  refine ⟨k,δ,qA,φ,?_,?_⟩
  · intro i
    simpa only [hLeftEq,hRightEq] using hGood i
  · intro i e e' h₀ h₁
    exact hMark i (h₀.symm ▸ hIn e) (h₁.symm ▸ hIn e')

end OverfullWork.ChenShan
