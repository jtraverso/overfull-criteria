module

public import OverfullWork.ChenShanDiamondTriangles

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

private noncomputable def tipShore (u h k : Bool) : Finset (Fin 4) :=
  if u then diamondShore k h else diamondShore h k

private theorem tipShore_coordinates (u s t : Bool) :
    tipShore u (if u then t else s) (if u then s else t) = diamondShore s t := by
  cases u <;> rfl

/-- A tip singleton counts the two arms incident to the tip. -/
theorem diamond_tipCut_counts
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (u : Bool) (v : Fin 4) (l : L) :
    (crossingCopies ends F {diamondTip u}).card =
      (diamondBundle ends F (some (u,false))).card + (diamondBundle ends F (some (u,true))).card ∧
    (classCutCopies ends label F {diamondTip u} v l).card =
      (diamondFiber ends label F (some (u,false)) v l).card +
      (diamondFiber ends label F (some (u,true)) v l).card := by
  have hDis := diamondBundle_disjoint ends F (some (u,false)) (some (u,true)) (by simp)
  constructor
  · rw [crossingCopies_diamondTip ends F hSupport,card_union_of_disjoint hDis]
  · unfold classCutCopies quotientIncidences diamondFiber
    rw [filter_filter,crossingCopies_diamondTip ends F hSupport,filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]

private theorem tipShore_counts
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (u h k : Bool) (v : Fin 4) (l : L) :
    (crossingCopies ends F (tipShore u h k)).card =
      (diamondBundle ends F none).card + (diamondBundle ends F (some (u,h))).card +
        (diamondBundle ends F (some (!u,k))).card ∧
    (classCutCopies ends label F (tipShore u h k) v l).card =
      (diamondFiber ends label F none v l).card + (diamondFiber ends label F (some (u,h)) v l).card +
        (diamondFiber ends label F (some (!u,k)) v l).card := by
  cases u
  · exact ⟨diamond_crossingCopies_card ends F hSupport h k,
      diamond_classCutCopies_card ends label F hSupport h k v l⟩
  · constructor
    · simpa [tipShore,add_right_comm] using diamond_crossingCopies_card ends F hSupport k h
    · simpa [tipShore,add_right_comm] using diamond_classCutCopies_card ends label F hSupport k h v l

private theorem tip_minimum_attained (ends : E → Fin 4 × Fin 4) (F : Finset E) (u : Bool) :
    ∃ k : Bool, (diamondBundle ends F (some (u,k))).card = diamondTipMinimum ends F u := by
  by_cases h : (diamondBundle ends F (some (u,false))).card ≤ (diamondBundle ends F (some (u,true))).card
  · exact ⟨false,(min_eq_left h).symm⟩
  · exact ⟨true,(min_eq_right (le_of_not_ge h)).symm⟩

private theorem tip_minimum_le_size (ends : E → Fin 4 × Fin 4) (F : Finset E) (u c : Bool) :
    diamondTipMinimum ends F u ≤ (diamondBundle ends F (some (u,c))).card := by
  cases c
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem sum_fibers_le_of_labels_ne
    (A : Finset E) (f : E → L) (l r : L) (h : l ≠ r) :
    (A.filter (fun e => f e = l)).card + (A.filter (fun e => f e = r)).card ≤ A.card := by
  have := card_label_pair_partition A f l r h
  omega

private theorem large_subsets_meet
    (A C D : Finset E) (hC : C ⊆ A) (hD : D ⊆ A) (h : A.card < C.card + D.card) :
    (C ∩ D).Nonempty := by
  have hUnion := card_le_card (union_subset hC hD)
  have hSum := card_union_add_card_inter C D
  exact card_pos.mp (by omega)

private def ArmHubMark
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (u h : Bool) (d : E) (l : L) : Prop :=
  (2 * (classCutCopies ends label F {diamondTip u} (diamondHub h) l).card =
    (crossingCopies ends F {diamondTip u}).card) ∨
  (label (diamondHub h) d ≠ l ∧ ∃ k : Bool,
    2 * (classCutCopies ends label F (tipShore u h k) (diamondHub h) l).card =
      (crossingCopies ends F (tipShore u h k)).card)

/-- A forced tip has an admissible set of choices in each arm.
Its size exceeds half the difference between the arm size and the
sum of the diagonal size and the other tip's minimum arm. -/
private theorem exists_forced_tip_hub_choices
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (u h : Bool) (d : E) (hd : d ∈ diamondBundle ends F none)
    (hGap : (diamondBundle ends F none).card + diamondTipMinimum ends F (!u) ≤ diamondTipMinimum ends F u) :
    let A := diamondBundle ends F (some (u,h))
    let D := (diamondBundle ends F none).card + diamondTipMinimum ends F (!u)
    ∃ P ⊆ A, A.card < 2 * P.card + D ∧
      (∀ e ∈ P, label (diamondHub h) e ≠ label (diamondHub h) d ∧
        ∀ l, ArmHubMark ends label F u h d l → label (diamondHub h) e = l) := by
  intro A D
  let B := diamondBundle ends F none
  let H := diamondHub h
  let f := label H
  let g (l : L) := (A.filter (fun e => f e = l)).card
  let p := diamondTipMinimum ends F (!u)
  let J := diamondBundle ends F (some (u,!h))
  have hD : D = B.card + p := rfl
  have hJ : D ≤ J.card := hGap.trans (tip_minimum_le_size ends F u (!h))
  have hA : D ≤ A.card := hGap.trans (tip_minimum_le_size ends F u h)
  have hEnd : (diamondBundleEnds (some (u,h))).1 = H ∨
      (diamondBundleEnds (some (u,h))).2 = H := Or.inl rfl
  have hFiber (l : L) : (diamondFiber ends label F (some (u,h)) H l).card = g l := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ hEnd]
  obtain ⟨k0,hk0⟩ := tip_minimum_attained ends F (!u)
  change (diamondBundle ends F (some (!u,k0))).card = p at hk0
  have hDLabel (l : L) (hl : f d = l) :
      0 < (diamondFiber ends label F none H l).card := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)]
    exact card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,hl⟩⟩
  have hCap : 2 * g (f d) + 2 ≤ A.card + D := by
    obtain ⟨hCut,hClass⟩ := tipShore_counts ends label F hS u h k0 H (f d)
    have hb := hAdm (tipShore u h k0) H (f d)
    rw [hCut,hClass,hFiber,hk0] at hb
    change 2 * (_ + g (f d) + _) ≤ B.card + A.card + p at hb
    have hn := hDLabel (f d) rfl
    omega
  let T (l : L) := 2 * (classCutCopies ends label F {diamondTip u} H l).card =
    (crossingCopies ends F {diamondTip u}).card
  have hSingleton (l : L) (hl : T l) : 2 * g l = A.card + J.card := by
    obtain ⟨hCut,hClass⟩ := diamond_tipCut_counts ends label F hS u H l
    change 2 * (classCutCopies ends label F {diamondTip u} H l).card = _ at hl
    rw [hCut,hClass] at hl
    cases h
    · rw [diamond_arm_fiber_empty_at_other_hub ends label F u true false (by decide),card_empty,add_zero,hFiber] at hl
      exact hl
    · rw [diamond_arm_fiber_empty_at_other_hub ends label F u false true (by decide),card_empty,zero_add,hFiber] at hl
      exact hl.trans (Nat.add_comm _ _)
  have hMiss (l : L) (hl : f d ≠ l) (k : Bool)
      (ht : 2 * (classCutCopies ends label F (tipShore u h k) H l).card =
        (crossingCopies ends F (tipShore u h k)).card) :
      A.card + 2 ≤ 2 * g l + D := by
    obtain ⟨hCut,hClass⟩ := tipShore_counts ends label F hS u h k H l
    rw [hCut,hClass,hFiber] at ht
    have hDiag : (diamondFiber ends label F none H l).card < B.card := by
      rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro heq
      have he : d ∈ B.filter (fun e => f e = l) := heq.symm ▸ hd
      exact hl (mem_filter.mp he).2
    have hf := diamond_arm_fiber_le_size_add_min ends label F hS hAdm (!u) k H l
    change 2 * (diamondFiber ends label F (some (!u,k)) H l).card ≤
      (diamondBundle ends F (some (!u,k))).card + p at hf
    change 2 * (_ + g l + _) = B.card + A.card + _ at ht
    omega
  have hAvoid (l : L) (hl : ArmHubMark ends label F u h d l) : f d ≠ l := by
    rcases hl with ht | ⟨hn,_,_⟩
    · intro he
      have hEq := hSingleton l ht
      rw [he] at hCap
      omega
    · exact hn
  have hUnique (l r : L) (hl : ArmHubMark ends label F u h d l)
      (hr : ArmHubMark ends label F u h d r) : l = r := by
    by_contra! hNe
    have hSum : g l + g r ≤ A.card := sum_fibers_le_of_labels_ne A f l r hNe
    have hPos : 0 < D := Nat.zero_lt_of_lt (card_pos.mpr ⟨d,hd⟩ : 0 < B.card) |>.trans_le (Nat.le_add_right _ _)
    rcases hl with hl | ⟨hln,k,ht⟩
    · have h1 := hSingleton l hl
      rcases hr with hr | ⟨hrn,k',ht'⟩
      · have h2 := hSingleton r hr
        omega
      · have h2 := hMiss r hrn k' ht'
        omega
    · rcases hr with hr | ⟨hrn,k',ht'⟩
      · have h1 := hMiss l hln k ht
        have h2 := hSingleton r hr
        omega
      · have h1 : 2 * (classCutCopies ends label F (tipShore u h k) H l).card =
            (crossingCopies ends F (tipShore u h k)).card := ht
        cases u
        · exact hNe (diamond_missed_tight_hub_label_unique ends label F hS hAdm d hd h h k h k'
            l r h1 ht' hln hrn)
        · exact hNe (diamond_missed_tight_hub_label_unique ends label F hS hAdm d hd h k h k' h
            l r h1 ht' hln hrn)
  by_cases hm : ∃ l, ArmHubMark ends label F u h d l
  · obtain ⟨l,hl⟩ := hm
    have hBound : A.card < 2 * g l + D := by
      rcases hl with ht | ⟨hn,k,ht⟩
      · have := hSingleton l ht
        have hPos : 0 < J.card := (card_pos.mpr ⟨d,hd⟩ : 0 < B.card).trans_le ((Nat.le_add_right _ _).trans hJ)
        omega
      · have := hMiss l hn k ht
        omega
    refine ⟨A.filter (fun e => f e = l),filter_subset _ _,hBound,?_⟩
    intro e he
    have heq := (mem_filter.mp he).2
    refine ⟨fun hh => hAvoid l hl (hh.symm.trans heq),fun r hr => heq.trans (hUnique l r hl hr)⟩
  · let P := A.filter (fun e => f e ≠ f d)
    have hParts : g (f d) + P.card = A.card := by
      have hDis : Disjoint (A.filter (fun e => f e = f d)) P := by
        rw [Finset.disjoint_left]
        exact fun e he hp => (mem_filter.mp hp).2 (mem_filter.mp he).2
      have hUnion : A.filter (fun e => f e = f d) ∪ P = A := by
        ext e
        simp only [P,mem_union,mem_filter]
        tauto
      rw [← card_union_of_disjoint hDis,hUnion]
    refine ⟨P,filter_subset _ _,by omega,?_⟩
    intro e he
    exact ⟨(mem_filter.mp he).2,fun l hl => (hm ⟨l,hl⟩).elim⟩

private def TipPairHits (A B : Finset E) (f : E → L) (D : ℕ) (x y : E) : Prop :=
  f x ≠ f y ∧
  (∀ l, A.card + D ≤ 2 * (A.filter (fun e => f e = l)).card → f x = l) ∧
  (∀ l, B.card + D ≤ 2 * (B.filter (fun e => f e = l)).card → f y = l) ∧
  (∀ l, 2 * ((A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card) =
    A.card + B.card → f x = l ∨ f y = l)

private theorem choose_tip_pair_of_left
    (A B P Q : Finset E) (f : E → L) (D : ℕ) (hD : 0 < D)
    (hP : P ⊆ A) (hQ : Q ⊆ B) (hSzP : A.card < 2*P.card + D) (hSzQ : B.card < 2*Q.card + D)
    (hCap : ∀ l, 2 * ((A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card) ≤ A.card+B.card)
    (l : L) (hl : A.card+D ≤ 2*(A.filter (fun e => f e = l)).card) :
    ∃ x ∈ P, ∃ y ∈ Q, TipPairHits A B f D x y := by
  let fiber (C : Finset E) (r : L) := C.filter (fun e => f e = r)
  change A.card+D ≤ 2*(fiber A l).card at hl
  have hStrongUnique (C : Finset E) (r r' : L)
      (hr : C.card+D ≤ 2*(fiber C r).card) (hr' : C.card+D ≤ 2*(fiber C r').card) : r = r' := by
    by_contra! hne
    have hSum : (fiber C r).card + (fiber C r').card ≤ C.card := sum_fibers_le_of_labels_ne C f r r' hne
    omega
  have hSelect (C S : Finset E) (hs : S ⊆ C) (hSize : C.card < 2*S.card+D)
      (r : L) (hr : C.card+D ≤ 2*(fiber C r).card) : ∃ e ∈ S, f e = r := by
    obtain ⟨e,he⟩ := large_subsets_meet C S (fiber C r) hs (filter_subset _ _) (by omega)
    obtain ⟨he1,he2⟩ := mem_inter.mp he
    exact ⟨e,he1,(mem_filter.mp he2).2⟩
  obtain ⟨x,hx,hxl⟩ := hSelect A P hP hSzP l hl
  have hLeft (r : L) (hr : A.card+D ≤ 2*(fiber A r).card) : f x = r :=
    hxl.trans (hStrongUnique A l r hl hr)
  have hOther (r : L) (hr : r ≠ l)
      (ht : 2*((fiber A r).card+(fiber B r).card) = A.card+B.card) :
      B.card+D ≤ 2*(fiber B r).card := by
    have hSum : (fiber A r).card+(fiber A l).card ≤ A.card := sum_fibers_le_of_labels_ne A f r l hr
    omega
  by_cases hStrong : ∃ r, B.card+D ≤ 2*(fiber B r).card
  · obtain ⟨r,hr⟩ := hStrong
    obtain ⟨y,hy,hyr⟩ := hSelect B Q hQ hSzQ r hr
    have hNe : l ≠ r := by
      intro hEq
      have ht := hCap l
      change 2*((fiber A l).card+(fiber B l).card) ≤ A.card+B.card at ht
      rw [← hEq] at hr
      omega
    refine ⟨x,hx,y,hy,?_,hLeft,?_,?_⟩
    · exact fun he => hNe (hxl.symm.trans (he.trans hyr))
    · exact fun v hv => hyr.trans (hStrongUnique B r v hr hv)
    · intro v hv
      by_cases hv' : v = l
      · exact Or.inl (hxl.trans hv'.symm)
      · exact Or.inr (hyr.trans (hStrongUnique B r v hr (hOther v hv' hv)))
  · have hPos : (Q \ fiber B l).Nonempty := by
      have ht := hCap l
      change 2*((fiber A l).card+(fiber B l).card) ≤ A.card+B.card at ht
      exact sdiff_nonempty.mpr (fun hs => by have := card_le_card hs; omega)
    obtain ⟨y,hy⟩ := hPos
    obtain ⟨hy,hyn⟩ := mem_sdiff.mp hy
    have hyl : f y ≠ l := fun he => hyn (mem_filter.mpr ⟨hQ hy,he⟩)
    refine ⟨x,hx,y,hy,fun he => hyl (he.symm.trans hxl),hLeft,fun r hr => (hStrong ⟨r,hr⟩).elim,?_⟩
    intro r hr
    by_cases hEq : r = l
    · exact Or.inl (hxl.trans hEq.symm)
    · exact (hStrong ⟨r,hOther r hEq hr⟩).elim

private theorem choose_tip_pair
    (A B P Q : Finset E) (f : E → L) (D : ℕ) (hD : 0 < D)
    (hP : P ⊆ A) (hQ : Q ⊆ B) (hSzP : A.card < 2*P.card + D) (hSzQ : B.card < 2*Q.card + D)
    (hCap : ∀ l, 2 * ((A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card) ≤ A.card+B.card)
    (hStrong : ∃ l, A.card+D ≤ 2*(A.filter (fun e => f e = l)).card ∨
      B.card+D ≤ 2*(B.filter (fun e => f e = l)).card) :
    ∃ x ∈ P, ∃ y ∈ Q, TipPairHits A B f D x y := by
  obtain ⟨l,hl | hl⟩ := hStrong
  · exact choose_tip_pair_of_left A B P Q f D hD hP hQ hSzP hSzQ hCap l hl
  · obtain ⟨y,hy,x,hx,hne,hR,hL,hT⟩ :=
      choose_tip_pair_of_left B A Q P f D hD hQ hP hSzQ hSzP
        (fun l => by simpa only [Nat.add_comm] using hCap l) l hl
    refine ⟨x,hx,y,hy,hne.symm,hL,hR,?_⟩
    intro r hr
    exact (hT r (by simpa only [Nat.add_comm] using hr)).symm

private theorem tip_shore_tight_arm_fiber
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (u h k : Bool) (l : L)
    (ht : 2 * (classCutCopies ends label F (tipShore u h k) (diamondTip u) l).card =
      (crossingCopies ends F (tipShore u h k)).card) :
    (diamondBundle ends F (some (u,h))).card +
      ((diamondBundle ends F none).card + diamondTipMinimum ends F (!u)) ≤
      2 * ((diamondBundle ends F (some (u,h))).filter (fun e => label (diamondTip u) e = l)).card := by
  obtain ⟨hCut,hClass⟩ := tipShore_counts ends label F hS u h k (diamondTip u) l
  have hn : (!u) ≠ u := by cases u <;> decide
  rw [hCut,hClass,diamond_diag_fiber_empty_at_tip ends label F u l,
    diamond_arm_fiber_empty_at_other_tip ends label F (!u) u k hn,card_empty,zero_add,add_zero,
    diamondFiber_eq_filter_of_endpoint ends label F (some (u,h)) (diamondTip u) l (Or.inr rfl)] at ht
  have hMin := tip_minimum_le_size ends F (!u) k
  omega

/-- If a tip has a tight class on a diagonal cut, some compatible
triangle through that tip can be removed without losing admissibility. -/
theorem exists_removable_diamond_triangle_of_tight_tip
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hPos : 0 < (diamondBundle ends F none).card)
    (u s₀ t₀ : Bool) (l₀ : L)
    (hTight : 2 * (classCutCopies ends label F (diamondShore s₀ t₀) (diamondTip u) l₀).card =
      (crossingCopies ends F (diamondShore s₀ t₀)).card) :
    ∃ d ∈ diamondBundle ends F none,
      ∃ x ∈ diamondBundle ends F (some (u,false)),
        ∃ y ∈ diamondBundle ends F (some (u,true)),
          label 0 d ≠ label 0 x ∧ label 2 d ≠ label 2 y ∧
          label (diamondTip u) x ≠ label (diamondTip u) y ∧
          CutAdmissible ends label (F \ {d,x,y}) := by
  let A (h : Bool) := diamondBundle ends F (some (u,h))
  let D := (diamondBundle ends F none).card + diamondTipMinimum ends F (!u)
  let f := label (diamondTip u)
  have hGap := diamond_tip_tight_requires_minimum_gap ends label F hS hAdm s₀ t₀ u l₀ hTight
  have hD : 0 < D := hPos.trans_le (Nat.le_add_right _ _)
  have hGap' : diamondTipMinimum ends F (!u) < diamondTipMinimum ends F u := by omega
  obtain ⟨d,hd,hForced⟩ := exists_diamond_copy_covering_forced_labels ends label F hS hAdm hPos u hGap'
  obtain ⟨P,hP,hPSize,hPhit⟩ := exists_forced_tip_hub_choices ends label F hS hAdm u false d hd hGap
  obtain ⟨Q,hQ,hQSize,hQhit⟩ := exists_forced_tip_hub_choices ends label F hS hAdm u true d hd hGap
  have hTipFiber (h : Bool) (l : L) :
      diamondFiber ends label F (some (u,h)) (diamondTip u) l = (A h).filter (fun e => f e = l) :=
    diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (Or.inr rfl)
  have hCap (l : L) : 2 * (((A false).filter (fun e => f e = l)).card +
      ((A true).filter (fun e => f e = l)).card) ≤ (A false).card+(A true).card := by
    obtain ⟨hCut,hClass⟩ := diamond_tipCut_counts ends label F hS u (diamondTip u) l
    have hc := hAdm {diamondTip u} (diamondTip u) l
    rwa [hCut,hClass,hTipFiber,hTipFiber] at hc
  have hSome : ∃ l, (A false).card+D ≤ 2*((A false).filter (fun e => f e = l)).card ∨
      (A true).card+D ≤ 2*((A true).filter (fun e => f e = l)).card := by
    let h := if u then t₀ else s₀
    let k := if u then s₀ else t₀
    have hLocal : 2 * (classCutCopies ends label F (tipShore u h k) (diamondTip u) l₀).card =
        (crossingCopies ends F (tipShore u h k)).card := by
      change 2 * (classCutCopies ends label F (tipShore u (if u then t₀ else s₀) (if u then s₀ else t₀))
        (diamondTip u) l₀).card = _
      rw [tipShore_coordinates]
      exact hTight
    have hc := tip_shore_tight_arm_fiber ends label F hS u h k l₀ hLocal
    change (A h).card+D ≤ 2*((A h).filter (fun e => f e = l₀)).card at hc
    cases hh : h
    · rw [hh] at hc
      exact ⟨l₀,Or.inl hc⟩
    · rw [hh] at hc
      exact ⟨l₀,Or.inr hc⟩
  obtain ⟨x,hx,y,hy,hDiff,hStrongX,hStrongY,hTightTip⟩ :=
    choose_tip_pair (A false) (A true) P Q f D hD hP hQ hPSize hQSize hCap hSome
  let z (h : Bool) : E := if h then y else x
  have hz (h : Bool) : z h ∈ A h := by
    cases h
    · exact hP hx
    · exact hQ hy
  have hHub (h : Bool) : label (diamondHub h) (z h) ≠ label (diamondHub h) d ∧
      ∀ l, ArmHubMark ends label F u h d l → label (diamondHub h) (z h) = l := by
    cases h
    · exact hPhit x hx
    · exact hQhit y hy
  have hStrong (h : Bool) (l : L)
      (hl : (A h).card+D ≤ 2*((A h).filter (fun e => f e = l)).card) : f (z h) = l := by
    cases h
    · exact hStrongX l hl
    · exact hStrongY l hl
  have hzTip (h : Bool) : Incident ends (z h) (diamondTip u) :=
    (bundle_incident ends F _ _ (z h) (hz h) _).mpr (Or.inr rfl)
  have hzHub (h : Bool) : Incident ends (z h) (diamondHub h) :=
    (bundle_incident ends F _ _ (z h) (hz h) _).mpr (Or.inl rfl)
  have hdHub (h : Bool) : Incident ends d (diamondHub h) :=
    (bundle_incident ends F 0 2 d hd _).mpr (diamond_hub_endpoint h)
  have hVertices (v : Fin 4) : v = 0 ∨ v = 2 ∨ v = diamondTip u ∨ v = diamondTip (!u) := by
    cases u <;> fin_cases v <;> decide
  have hLeft : label 0 d ≠ label 0 x := Ne.symm ((hHub false).1)
  have hRight : label 2 d ≠ label 2 y := Ne.symm ((hHub true).1)
  refine ⟨d,hd,x,hP hx,y,hQ hy,hLeft,hRight,hDiff,?_⟩
  apply (diamond_triangle_removable_iff_five_cuts ends label F hS hAdm hEven u d x y
    hd (hP hx) (hQ hy) hLeft hRight hDiff).mpr
  constructor
  · intro s t v l ht
    let h := if u then t else s
    let k := if u then s else t
    have hSh : tipShore u h k = diamondShore s t := tipShore_coordinates u s t
    change ∃ e ∈ ({d,z h} : Finset E), Incident ends e v ∧ label v e = l
    have hCoverHub (j : Bool)
        (hT : 2 * (classCutCopies ends label F (diamondShore s t) (diamondHub j) l).card =
          (crossingCopies ends F (diamondShore s t)).card) :
        ∃ e ∈ ({d,z h} : Finset E), Incident ends e (diamondHub j) ∧ label (diamondHub j) e = l := by
      by_cases hLab : label (diamondHub j) d = l
      · exact ⟨d,mem_insert_self _ _,hdHub j,hLab⟩
      by_cases hj : h = j
      · subst j
        have hMark : ArmHubMark ends label F u h d l :=
          Or.inr ⟨hLab,k,by rw [hSh]; exact hT⟩
        exact ⟨z h,mem_insert_of_mem (mem_singleton_self _),hzHub h,(hHub h).2 l hMark⟩
      · have hEq := hForced j l ⟨s,t,hj,hT⟩
        exact (hLab hEq).elim
    rcases hVertices v with hv | hv | hv | hv <;> rw [hv] at ht ⊢
    · exact hCoverHub false ht
    · exact hCoverHub true ht
    · have hc := tip_shore_tight_arm_fiber ends label F hS u h k l (by rw [hSh]; exact ht)
      exact ⟨z h,mem_insert_of_mem (mem_singleton_self _),hzTip h,hStrong h l hc⟩
    · have heq := diamond_diagonal_tight_tips_are_unique ends label F hS hAdm hPos
        u (!u) s₀ t₀ s t l₀ l hTight ht
      cases u <;> cases heq
  · intro v l ht
    have hCoverHub (j : Bool)
        (hT : 2 * (classCutCopies ends label F {diamondTip u} (diamondHub j) l).card =
          (crossingCopies ends F {diamondTip u}).card) :
        ∃ e ∈ ({x,y} : Finset E), Incident ends e (diamondHub j) ∧ label (diamondHub j) e = l := by
      have hm : z j ∈ ({x,y} : Finset E) := by cases j <;> simp [z]
      exact ⟨z j,hm,hzHub j,(hHub j).2 l (Or.inl hT)⟩
    rcases hVertices v with hv | hv | hv | hv <;> rw [hv] at ht ⊢
    · exact hCoverHub false ht
    · exact hCoverHub true ht
    · obtain ⟨hCut,hClass⟩ := diamond_tipCut_counts ends label F hS u (diamondTip u) l
      rw [hCut,hClass,hTipFiber,hTipFiber] at ht
      rcases hTightTip l ht with hx' | hy'
      · exact ⟨x,mem_insert_self _ _,hzTip false,hx'⟩
      · exact ⟨y,mem_insert_of_mem (mem_singleton_self _),hzTip true,hy'⟩
    · obtain ⟨hCut,hClass⟩ := diamond_tipCut_counts ends label F hS u (diamondTip (!u)) l
      have hn : u ≠ (!u) := by cases u <;> decide
      rw [hCut,hClass,diamond_arm_fiber_empty_at_other_tip ends label F u (!u) false hn,
        diamond_arm_fiber_empty_at_other_tip ends label F u (!u) true hn,card_empty,zero_add] at ht
      have hSize : D ≤ (A false).card := hGap.trans (tip_minimum_le_size ends F u false)
      change 2 * 0 = (A false).card+(A true).card at ht
      omega

/-- The remaining diamond case has a bounded positive diagonal,
strict tip classes on the four diagonal cuts, all four arms nonempty,
and degree at least four at each tip. -/
theorem exists_compatible_decomposition_of_diamond_strict_tip_reduction [Fintype L]
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBase : ∀ A ⊆ F, IsDiamondSupport ends A → CutAdmissible ends label A →
      (∀ v, Even (quotientIncidences ends A v).card) →
      0 < (diamondBundle ends A none).card →
      (diamondBundle ends A none).card ≤ diamondArmMinTotal ends A →
      (∀ u s t : Bool, ∀ l,
        2 * (classCutCopies ends label A (diamondShore s t) (diamondTip u) l).card <
          (crossingCopies ends A (diamondShore s t)).card) →
      (∀ u h : Bool, (diamondBundle ends A (some (u,h))).Nonempty) →
      (∀ u : Bool, 4 ≤ (quotientIncidences ends A (diamondTip u)).card) →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ A, ∃! j, e ∈ C j)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  have hStep (D : Finset E) (hSub : D ⊆ F) (hCirc : IsQuotientCircuit ends D)
      (hCompat : RespectsIncidenceClasses ends label D) (hRest : CutAdmissible ends label (F \ D)) :
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ F, ∃! j, e ∈ C j) := by
    have hSmall : F \ D ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      obtain ⟨e,he⟩ := hCirc.1
      intro h
      exact (mem_sdiff.mp (h.symm ▸ hSub he)).2 he
    obtain ⟨k,C,hC,hCover⟩ := ih (F \ D) hSmall (fun e he => hS e (mem_sdiff.mp he).1)
      hRest (even_sdiff_compatible_circuit ends F D hSub hEven hCirc)
      (fun A hA => hBase A (hA.trans sdiff_subset))
    exact prepend_compatible_circuit ends label F D hSub hCirc hCompat k C hC hCover
  by_cases hPos : 0 < (diamondBundle ends F none).card
  swap
  · have hEmpty : diamondBundle ends F none = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hPos)
    exact exists_compatible_decomposition_of_cycleFour ends label F
      (diamond_support_is_square_of_empty_diagonal ends F hS hEmpty) hAdm hEven
  by_cases hArms : ∀ u h : Bool, (diamondBundle ends F (some (u,h))).Nonempty
  swap
  · push Not at hArms
    obtain ⟨u,h,he⟩ := hArms
    exact exists_compatible_decomposition_of_diamond_empty_arm ends label F hS hAdm hEven u h he
  by_cases hOne : ∃ u : Bool, (diamondBundle ends F (some (u,false))).card = 1 ∧
      (diamondBundle ends F (some (u,true))).card = 1
  · obtain ⟨u,hL,hR⟩ := hOne
    exact exists_compatible_decomposition_of_diamond_singleton_arms ends label F hS hAdm hEven u hL hR
  have hMinDegree (u : Bool) : 4 ≤ (quotientIncidences ends F (diamondTip u)).card := by
    have hEq : (quotientIncidences ends F (diamondTip u)).card =
        (diamondBundle ends F (some (u,false))).card + (diamondBundle ends F (some (u,true))).card := by
      rw [← crossingCopies_singleton_eq_incident ends F (diamondTip u) (diamond_no_loops ends F hS),
        crossingCopies_diamondTip ends F hS,
        card_union_of_disjoint (diamondBundle_disjoint ends F _ _ (by simp))]
    have hParity := Nat.even_iff.mp (hEven (diamondTip u))
    have hL := card_pos.mpr (hArms u false)
    have hR := card_pos.mpr (hArms u true)
    by_contra! hn
    apply hOne
    exact ⟨u,by omega,by omega⟩
  by_cases hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card
  · obtain ⟨D,hD,_,hc,hc',hr⟩ := exists_removable_digon_of_large_diamond_diagonal ends label F hS hAdm hEven hLarge
    exact hStep D (fun e he => ((mem_parallelBundle ends F 0 2 e).mp (hD he)).1) hc hc' hr
  by_cases hStrict : ∀ u s t : Bool, ∀ l,
      2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) l).card <
        (crossingCopies ends F (diamondShore s t)).card
  · exact hBase F Subset.rfl hS hAdm hEven hPos (le_of_not_gt hLarge) hStrict hArms hMinDegree
  · push Not at hStrict
    obtain ⟨u,s,t,l,ht⟩ := hStrict
    have hT := le_antisymm (hAdm (diamondShore s t) (diamondTip u) l) ht
    obtain ⟨d,hd,x,hx,y,hy,hL,hR,hTip,hRest⟩ :=
      exists_removable_diamond_triangle_of_tight_tip ends label F hS hAdm hEven hPos u s t l hT
    obtain ⟨hc,hCompat⟩ := triangle_is_compatible_circuit ends label F 0 2 (diamondTip u)
      (by decide) (by cases u <;> decide) (by cases u <;> decide) d x y hd hx hy hL hR hTip
    refine hStep {d,x,y} ?_ hc hCompat hRest
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with h | h | h
    · exact h.symm ▸ ((mem_parallelBundle ends F 0 2 d).mp hd).1
    · exact h.symm ▸ ((mem_parallelBundle ends F 0 (diamondTip u) x).mp hx).1
    · exact h.symm ▸ ((mem_parallelBundle ends F 2 (diamondTip u) y).mp hy).1

end OverfullWork.ChenShan
