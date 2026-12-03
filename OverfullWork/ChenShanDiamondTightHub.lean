module

public import OverfullWork.ChenShanDiamondSquares

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

private theorem hub_arm_fiber_eq
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (u h : Bool) (l : L) :
    diamondFiber ends label F (some (u,h)) (diamondHub h) l =
      (diamondBundle ends F (some (u,h))).filter (fun e => label (diamondHub h) e = l) :=
  diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (Or.inl rfl)

private theorem diamond_tip_at_hub_class_count
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (u h : Bool) (l : L) :
    (classCutCopies ends label F {diamondTip u} (diamondHub h) l).card =
      ((diamondBundle ends F (some (u,h))).filter (fun e => label (diamondHub h) e = l)).card := by
  have hC := (diamond_tipCut_counts ends label F hS u (diamondHub h) l).2
  cases h
  · rw [diamond_arm_fiber_empty_at_other_hub ends label F u true false (by decide),
      card_empty,add_zero,hub_arm_fiber_eq] at hC
    exact hC
  · rw [diamond_arm_fiber_empty_at_other_hub ends label F u false true (by decide),
      card_empty,zero_add,hub_arm_fiber_eq] at hC
    exact hC

/-- A class tight at a hub on the two-tip cut saturates both arm
allowances. A bounded diagonal then has size equal to the sum of the
opposite arms, and none of its copies carry that class at the hub. -/
theorem diamond_tight_hub_profile
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (l : L)
    (hTight : 2 * (classCutCopies ends label F {1,3} (diamondHub h) l).card = (crossingCopies ends F {1,3}).card) :
    let A (u : Bool) := diamondBundle ends F (some (u,h))
    let J (u : Bool) := diamondBundle ends F (some (u,!h))
    let B := diamondBundle ends F none
    (∀ u, 2 * ((A u).filter (fun e => label (diamondHub h) e = l)).card = (A u).card + (J u).card) ∧
    (∀ u, (J u).card ≤ (A u).card) ∧
    B.card = (J false).card + (J true).card ∧
    (B.filter (fun e => label (diamondHub h) e = l)).card = 0 := by
  intro A J B
  let f := label (diamondHub h)
  have hAt (u : Bool) :
      2 * ((A u).filter (fun e => f e = l)).card = (A u).card + (J u).card := by
    have he := diamond_tips_tight_implies_singleton_tight ends label F hS hAdm _ _ hTight u
    rw [diamond_tip_at_hub_class_count ends label F hS,
      (diamond_tipCut_counts ends label F hS u (diamondHub h) l).1] at he
    cases h
    · exact he
    · exact he.trans (Nat.add_comm _ _)
  have hMaj (u : Bool) : (J u).card ≤ (A u).card := by
    have h := hAt u
    have hLe := card_le_card (filter_subset (fun e => f e = l) (A u))
    omega
  have hLower : B.card ≤ (J false).card + (J true).card := by
    unfold diamondArmMinTotal at hBound
    cases h
    · exact hBound.trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _))
    · exact hBound.trans (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
  have hc := hAdm (diamondShore h h) (diamondHub h) l
  rw [diamond_crossingCopies_card ends F hS,diamond_classCutCopies_card ends label F hS,
    diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h),
    hub_arm_fiber_eq,hub_arm_fiber_eq] at hc
  change 2 * ((B.filter (fun e => f e = l)).card + ((A false).filter (fun e => f e = l)).card +
    ((A true).filter (fun e => f e = l)).card) ≤ B.card + (A false).card + (A true).card at hc
  have hL := hAt false
  have hR := hAt true
  exact ⟨hAt,hMaj,by omega,by change (B.filter (fun e => f e = l)).card = 0; omega⟩

/-- Any tight class on the two-tip cut is at a hub when both
tips have incident arm copies. -/
theorem diamond_tight_two_tip_cut_is_at_hub
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hArms : ∀ u h : Bool, (diamondBundle ends F (some (u,h))).Nonempty)
    (v : Fin 4) (l : L)
    (hTight : 2 * (classCutCopies ends label F {1,3} v l).card = (crossingCopies ends F {1,3}).card) :
    ∃ h, v = diamondHub h := by
  have hV : v = 0 ∨ v = 2 ∨ v = diamondTip false ∨ v = diamondTip true := by
    fin_cases v <;> decide
  have hNot (u : Bool) (hv : v = diamondTip u) : False := by
    subst v
    have ht := diamond_tips_tight_implies_singleton_tight ends label F hS hAdm _ _ hTight (!u)
    obtain ⟨hCut,hClass⟩ := diamond_tipCut_counts ends label F hS (!u) (diamondTip u) l
    have hn : (!u) ≠ u := by cases u <;> decide
    rw [hCut,hClass,diamond_arm_fiber_empty_at_other_tip ends label F (!u) u false hn,
      diamond_arm_fiber_empty_at_other_tip ends label F (!u) u true hn,card_empty,zero_add] at ht
    have hp := card_pos.mpr (hArms (!u) false)
    omega
  rcases hV with h | h | h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
  · exact (hNot false h).elim
  · exact (hNot true h).elim

private theorem exists_balanced_opposite_hub_partner
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (h : Bool) (hSize : (diamondBundle ends F none).card =
      (diamondBundle ends F (some (false,!h))).card + (diamondBundle ends F (some (true,!h))).card)
    (u : Bool) (y : E) (hy : y ∈ diamondBundle ends F (some (u,!h))) :
    ∃ d ∈ diamondBundle ends F none,
      label (diamondHub (!h)) d ≠ label (diamondHub (!h)) y ∧
      ∀ r, 2 * (classCutCopies ends label F (diamondShore (!h) (!h)) (diamondHub (!h)) r).card =
        (crossingCopies ends F (diamondShore (!h) (!h))).card →
        label (diamondHub (!h)) d = r ∨ label (diamondHub (!h)) y = r := by
  let q := !h
  let B := diamondBundle ends F none
  let J (u : Bool) := diamondBundle ends F (some (u,q))
  let N := J false ∪ J true
  let f := label (diamondHub q)
  change B.card = (J false).card + (J true).card at hSize
  have hDis : Disjoint (J false) (J true) := diamondBundle_disjoint ends F _ _ (by simp)
  have hN : N.card = B.card := by
    change ((J false) ∪ (J true)).card = B.card
    rw [card_union_of_disjoint hDis,← hSize]
  have hCounts (r : L) :
      (crossingCopies ends F (diamondShore q q)).card = B.card+B.card ∧
      (classCutCopies ends label F (diamondShore q q) (diamondHub q) r).card =
        (B.filter (fun e => f e = r)).card+(N.filter (fun e => f e = r)).card := by
    constructor
    · rw [diamond_crossingCopies_card ends F hS]
      change B.card+(J false).card+(J true).card = B.card+B.card
      omega
    · rw [diamond_classCutCopies_card ends label F hS,
        diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint q),
        hub_arm_fiber_eq,hub_arm_fiber_eq]
      change _ = (B.filter (fun e => f e = r)).card +
        (((J false) ∪ (J true)).filter (fun e => f e = r)).card
      rw [filter_union,card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _)),add_assoc]
  have hCap (r : L) : (B.filter (fun e => f e = r)).card+(N.filter (fun e => f e = r)).card ≤ B.card := by
    have hh := hAdm (diamondShore q q) (diamondHub q) r
    rw [(hCounts r).1,(hCounts r).2] at hh
    omega
  have hyN : y ∈ N := by cases u; exact mem_union_left _ hy; exact mem_union_right _ hy
  obtain ⟨d,hd,hDiff,hCover⟩ := exists_partner_covering_tight_labels B N f hN.symm hCap y hyN
  refine ⟨d,hd,hDiff,?_⟩
  intro r ht
  change 2 * (classCutCopies ends label F (diamondShore q q) (diamondHub q) r).card =
      (crossingCopies ends F (diamondShore q q)).card at ht
  rw [(hCounts r).1,(hCounts r).2] at ht
  exact hCover r (by omega)

/-- If the two-tip cut is tight at one hub, the diagonal bundle
can be paired with the smaller arms at the other hub. The pair
hits all tight labels on that hub's full diagonal cut. -/
theorem exists_diamond_tight_hub_opposite_pair
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (l : L)
    (hTight : 2 * (classCutCopies ends label F {1,3} (diamondHub h) l).card = (crossingCopies ends F {1,3}).card)
    (u : Bool) (y : E) (hy : y ∈ diamondBundle ends F (some (u,!h))) :
    ∃ d ∈ diamondBundle ends F none,
      label (diamondHub (!h)) d ≠ label (diamondHub (!h)) y ∧
      ∀ r, 2 * (classCutCopies ends label F (diamondShore (!h) (!h)) (diamondHub (!h)) r).card =
        (crossingCopies ends F (diamondShore (!h) (!h))).card →
        label (diamondHub (!h)) d = r ∨ label (diamondHub (!h)) y = r := by
  obtain ⟨_,_,hSize,_⟩ := diamond_tight_hub_profile ends label F hS hAdm hBound h l hTight
  exact exists_balanced_opposite_hub_partner ends label F hS hAdm h hSize u y hy

private theorem exists_tip_partner_in_arm_majority
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (h u : Bool) (P' : Finset E) (hP' : P' ⊆ diamondBundle ends F (some (u,h)))
    (hLarge : (crossingCopies ends F {diamondTip u}).card ≤ 2*P'.card)
    (hEven : Even (crossingCopies ends F {diamondTip u}).card) (y : E) (hy : y ∈ diamondBundle ends F (some (u,!h))) :
    ∃ x ∈ P',
      label (diamondTip u) x ≠ label (diamondTip u) y ∧
      ∀ r, 2 * (classCutCopies ends label F {diamondTip u} (diamondTip u) r).card =
        (crossingCopies ends F {diamondTip u}).card →
        label (diamondTip u) x = r ∨ label (diamondTip u) y = r := by
  let A := diamondBundle ends F (some (u,h))
  let J := diamondBundle ends F (some (u,!h))
  let X := crossingCopies ends F {diamondTip u}
  let f := label (diamondTip u)
  obtain ⟨half,hHalf⟩ := hEven
  have hHalf' : half ≤ P'.card := by omega
  obtain ⟨P,hP,hPCard⟩ := exists_subset_card_eq hHalf'
  let R := X \ P
  have hPA := hP.trans hP'
  have hX : X = A ∪ J := by
    dsimp only [X]
    rw [crossingCopies_diamondTip ends F hS]
    cases h
    · rfl
    · exact union_comm _ _
  have hSub : P ⊆ X := by
    rw [hX]
    exact hPA.trans subset_union_left
  have hSize : X.card = 2*P.card := by
    change X.card = _ at hHalf
    omega
  have hSame : P.card = R.card := by
    change P.card = (X \ P).card
    rw [card_sdiff_of_subset hSub,hSize]
    omega
  have hyR : y ∈ R := by
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · rw [hX]
      exact mem_union_right _ hy
    · intro hp
      exact Finset.disjoint_left.mp
        (diamondBundle_disjoint ends F (some (u,h)) (some (u,!h)) (by cases h <;> simp))
        (hPA hp) hy
  have hCover (r : L) :
      (classCutCopies ends label F {diamondTip u} (diamondTip u) r).card =
        (P.filter (fun e => f e = r)).card + (R.filter (fun e => f e = r)).card := by
    have hIdent : quotientIncidences ends X (diamondTip u) = X := by
      change quotientIncidences ends (crossingCopies ends F {diamondTip u}) (diamondTip u) =
        crossingCopies ends F {diamondTip u}
      have hEq := crossingCopies_singleton_eq_incident ends F (diamondTip u) (diamond_no_loops ends F hS)
      rw [hEq]
      exact filter_eq_self.mpr (fun _ he => (mem_filter.mp he).2)
    unfold classCutCopies
    change ((quotientIncidences ends X (diamondTip u)).filter (fun e => f e = r)).card = _
    rw [hIdent,← union_sdiff_of_subset hSub,filter_union,
      card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _))]
  obtain ⟨x,hx,hDiff,hT⟩ := exists_partner_covering_tight_labels P R f hSame
    (fun r => by
      have hh := hAdm {diamondTip u} (diamondTip u) r
      rw [hCover] at hh
      change 2 * _ ≤ X.card at hh
      omega) y hyR
  refine ⟨x,hP hx,hDiff,?_⟩
  intro r ht
  rw [hCover] at ht
  change 2 * _ = X.card at ht
  exact hT r (by omega)

private theorem exists_diamond_tight_hub_tip_partner
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (l : L)
    (hTight : 2 * (classCutCopies ends label F {1,3} (diamondHub h) l).card = (crossingCopies ends F {1,3}).card)
    (u : Bool) (y : E) (hy : y ∈ diamondBundle ends F (some (u,!h))) :
    ∃ x ∈ diamondBundle ends F (some (u,h)), label (diamondHub h) x = l ∧
      label (diamondTip u) x ≠ label (diamondTip u) y ∧
      ∀ r, 2 * (classCutCopies ends label F {diamondTip u} (diamondTip u) r).card =
        (crossingCopies ends F {diamondTip u}).card →
        label (diamondTip u) x = r ∨ label (diamondTip u) y = r := by
  let P := (diamondBundle ends F (some (u,h))).filter (fun e => label (diamondHub h) e = l)
  obtain ⟨hAt,_,_,_⟩ := diamond_tight_hub_profile ends label F hS hAdm hBound h l hTight
  have hSize : (crossingCopies ends F {diamondTip u}).card = 2*P.card := by
    rw [(diamond_tipCut_counts ends label F hS u (diamondHub h) l).1]
    have hh := hAt u
    cases h
    · exact hh.symm
    · exact (Nat.add_comm _ _).trans hh.symm
  have hEven : Even (crossingCopies ends F {diamondTip u}).card := ⟨P.card,by omega⟩
  obtain ⟨x,hx,hn,hHit⟩ := exists_tip_partner_in_arm_majority ends label F hS hAdm h u
    P (filter_subset _ _) hSize.le hEven y hy
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,hn,hHit⟩

private theorem diamond_triangle_of_balanced_opposite_hub
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hStrict : ∀ u s t : Bool, ∀ r,
      2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) r).card <
        (crossingCopies ends F (diamondShore s t)).card)
    (h u : Bool)
    (hSize : (diamondBundle ends F none).card =
      (diamondBundle ends F (some (false,!h))).card + (diamondBundle ends F (some (true,!h))).card)
    (hMaj : ∀ w : Bool, (diamondBundle ends F (some (w,!h))).card ≤ (diamondBundle ends F (some (w,h))).card)
    (d x y : E) (hd : d ∈ diamondBundle ends F none)
    (hx : x ∈ diamondBundle ends F (some (u,h))) (hy : y ∈ diamondBundle ends F (some (u,!h)))
    (hDiffH : label (diamondHub h) d ≠ label (diamondHub h) x)
    (hDiffQ : label (diamondHub (!h)) d ≠ label (diamondHub (!h)) y)
    (hDiffTip : label (diamondTip u) x ≠ label (diamondTip u) y)
    (hCoverQ : ∀ r, 2 * (classCutCopies ends label F (diamondShore (!h) (!h)) (diamondHub (!h)) r).card =
      (crossingCopies ends F (diamondShore (!h) (!h))).card →
      label (diamondHub (!h)) d = r ∨ label (diamondHub (!h)) y = r)
    (hCoverTip : ∀ r, 2 * (classCutCopies ends label F {diamondTip u} (diamondTip u) r).card =
      (crossingCopies ends F {diamondTip u}).card → label (diamondTip u) x = r ∨ label (diamondTip u) y = r)
    (hHubDiagonal : ∀ s t r,
      2 * (classCutCopies ends label F (diamondShore s t) (diamondHub h) r).card =
        (crossingCopies ends F (diamondShore s t)).card →
      label (diamondHub h) d = r ∨ ((if u then t else s) = h ∧ label (diamondHub h) x = r))
    (hHubTip : ∀ r, 2 * (classCutCopies ends label F {diamondTip u} (diamondHub h) r).card =
      (crossingCopies ends F {diamondTip u}).card → label (diamondHub h) x = r) :
    ∃ d ∈ diamondBundle ends F none, ∃ x ∈ diamondBundle ends F (some (u,false)),
      ∃ y ∈ diamondBundle ends F (some (u,true)), label 0 d ≠ label 0 x ∧
        label 2 d ≠ label 2 y ∧ label (diamondTip u) x ≠ label (diamondTip u) y ∧
        CutAdmissible ends label (F \ {d,x,y}) := by
  let q := !h
  let A (w : Bool) := diamondBundle ends F (some (w,h))
  let J (w : Bool) := diamondBundle ends F (some (w,q))
  let B := diamondBundle ends F none
  let selected (w k : Bool) := diamondBundle ends F (some (w,k))
  have hq : q ≠ h := by cases h <;> decide
  have hChoose (k : Bool) : k = h ∨ k = q := by cases h <;> cases k <;> simp [q]
  change B.card = (J false).card + (J true).card at hSize
  change ∀ w, (J w).card ≤ (A w).card at hMaj
  let fiber (w k : Bool) (z : Fin 4) (r : L) := (diamondFiber ends label F (some (w,k)) z r).card
  have hSizeArm (w k : Bool) : (J w).card ≤ (selected w k).card := by
    rcases hChoose k with hk | hk
    · rw [hk]
      exact hMaj w
    · rw [hk]
  have hFiberArm (w k : Bool) (r : L) :
      fiber w k (diamondHub q) r ≤ fiber w q (diamondHub q) r := by
    rcases hChoose k with hk | hk
    · rw [hk]
      dsimp only [fiber]
      rw [diamond_arm_fiber_empty_at_other_hub ends label F w h q hq.symm,card_empty]
      exact Nat.zero_le _
    · rw [hk]
  let pick (k : Bool) := if k = h then x else y
  have hPickH : pick h = x := by simp [pick]
  have hPickQ : pick q = y := by simp [pick,hq]
  have hPick (k : Bool) : pick k ∈ selected u k := by
    rcases hChoose k with hk | hk
    · rw [hk,hPickH]
      exact hx
    · rw [hk,hPickQ]
      exact hy
  have hPickHub (k : Bool) : Incident ends (pick k) (diamondHub k) :=
    (bundle_incident ends F _ _ (pick k) (hPick k) _).mpr (Or.inl rfl)
  have hPickTip (k : Bool) : Incident ends (pick k) (diamondTip u) :=
    (bundle_incident ends F _ _ (pick k) (hPick k) _).mpr (Or.inr rfl)
  have hdHub (k : Bool) : Incident ends d (diamondHub k) :=
    (bundle_incident ends F 0 2 d hd _).mpr (diamond_hub_endpoint k)
  have hLeft : label 0 d ≠ label 0 (pick false) := by
    cases h
    · exact hDiffH
    · exact hDiffQ
  have hRight : label 2 d ≠ label 2 (pick true) := by
    cases h
    · exact hDiffQ
    · exact hDiffH
  have hTip : label (diamondTip u) (pick false) ≠ label (diamondTip u) (pick true) := by
    cases h
    · exact hDiffTip
    · exact Ne.symm hDiffTip
  refine ⟨d,hd,pick false,hPick false,pick true,hPick true,hLeft,hRight,hTip,?_⟩
  apply (diamond_triangle_removable_iff_five_cuts ends label F hS hAdm hEven u d (pick false) (pick true)
    hd (hPick false) (hPick true) hLeft hRight hTip).mpr
  have hVertices (z : Fin 4) : z = diamondHub h ∨ z = diamondHub q ∨ z = diamondTip u ∨ z = diamondTip (!u) := by
    cases h <;> cases u <;> fin_cases z <;> decide
  constructor
  · intro s t z r ht
    let k := if u then t else s
    have hMembership : ({d,if k then pick true else pick false} : Finset E) = {d,pick k} := by
      cases k <;> rfl
    rw [hMembership]
    have hCut := diamond_crossingCopies_card ends F hS s t
    change _ = B.card + (selected false s).card + (selected true t).card at hCut
    rcases hVertices z with rfl | rfl | rfl | rfl
    · rcases hHubDiagonal s t r ht with hr | ⟨hk,hr⟩
      · exact ⟨d,mem_insert_self _ _,hdHub h,hr⟩
      · change k = h at hk
        refine ⟨pick k,mem_insert_of_mem (mem_singleton_self _),?_,?_⟩
        · rw [← hk]
          exact hPickHub k
        · rw [hk,hPickH]
          exact hr
    · have hTwinCut := diamond_crossingCopies_card ends F hS q q
      change _ = B.card+(J false).card+(J true).card at hTwinCut
      have hTwinClass := diamond_classCutCopies_card ends label F hS q q (diamondHub q) r
      change _ = _ + fiber false q (diamondHub q) r + fiber true q (diamondHub q) r at hTwinClass
      have hCap := hAdm (diamondShore q q) (diamondHub q) r
      rw [hTwinCut,hTwinClass] at hCap
      rw [hCut,diamond_classCutCopies_card ends label F hS] at ht
      change 2 * (_ + fiber false s (diamondHub q) r + fiber true t (diamondHub q) r) = _ at ht
      have hc₀ := hSizeArm false s
      have hc₁ := hSizeArm true t
      have hf₀ := hFiberArm false s r
      have hf₁ := hFiberArm true t r
      have hT : 2 * (classCutCopies ends label F (diamondShore q q) (diamondHub q) r).card =
          (crossingCopies ends F (diamondShore q q)).card := by
        rw [hTwinCut,hTwinClass]
        omega
      rcases hCoverQ r hT with hr | hr
      · exact ⟨d,mem_insert_self _ _,hdHub q,hr⟩
      · have hPos : 0 < fiber u q (diamondHub q) r := by
          dsimp only [fiber]
          rw [hub_arm_fiber_eq]
          exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hr⟩⟩
        have hk : k = q := by
          rcases hChoose k with hk | hk
          · have hZeroArm : fiber u k (diamondHub q) r = 0 := by
              rw [hk]
              dsimp only [fiber]
              rw [diamond_arm_fiber_empty_at_other_hub ends label F u h q hq.symm,card_empty]
            have hf : fiber u k (diamondHub q) r = fiber u q (diamondHub q) r := by
              cases u
              · change fiber false s (diamondHub q) r = fiber false q (diamondHub q) r
                omega
              · change fiber true t (diamondHub q) r = fiber true q (diamondHub q) r
                omega
            omega
          · exact hk
        exact ⟨pick k,mem_insert_of_mem (mem_singleton_self _),hk ▸ hPickHub k,by rw [hk,hPickQ]; exact hr⟩
    · exact ((hStrict u s t r).ne ht).elim
    · exact ((hStrict (!u) s t r).ne ht).elim
  · intro z r ht
    have hMem (k : Bool) : pick k ∈ ({pick false,pick true} : Finset E) := by cases k <;> simp
    have hCut := (diamond_tipCut_counts ends label F hS u z r).1
    have hCut' : (crossingCopies ends F {diamondTip u}).card = (A u).card + (J u).card := by
      cases h
      · exact hCut
      · exact hCut.trans (Nat.add_comm _ _)
    rcases hVertices z with rfl | rfl | rfl | rfl
    · exact ⟨pick h,hMem h,hPickHub h,by rw [hPickH]; exact hHubTip r ht⟩
    · have heq := diamond_tip_at_hub_class_count ends label F hS u q r
      rw [heq,hCut'] at ht
      change 2 * ((J u).filter (fun e => label (diamondHub q) e = r)).card =
        (A u).card + (J u).card at ht
      have hEq : (J u).filter (fun e => label (diamondHub q) e = r) = J u := by
        refine eq_of_subset_of_card_le (filter_subset _ _) ?_
        have hm := hMaj u
        omega
      have hr := (mem_filter.mp
        (show y ∈ (J u).filter (fun e => label (diamondHub q) e = r) from hEq.symm ▸ hy)).2
      exact ⟨pick q,hMem q,hPickHub q,by rw [hPickQ]; exact hr⟩
    · rcases hCoverTip r ht with hr | hr
      · exact ⟨pick h,hMem h,hPickTip h,by rw [hPickH]; exact hr⟩
      · exact ⟨pick q,hMem q,hPickTip q,by rw [hPickQ]; exact hr⟩
    · have hc := (diamond_tipCut_counts ends label F hS u (diamondTip (!u)) r).2
      have hn : u ≠ (!u) := by cases u <;> decide
      rw [hc,hCut',diamond_arm_fiber_empty_at_other_tip ends label F u (!u) false hn,
        diamond_arm_fiber_empty_at_other_tip ends label F u (!u) true hn,card_empty,zero_add] at ht
      have hp := card_pos.mpr ⟨y,hy⟩
      change 0 < (J u).card at hp
      omega

/-- In the bounded regime, with strict tip classes on diagonal cuts,
a tight two-tip cut always permits a removable triangle. -/
theorem exists_removable_diamond_triangle_of_tight_two_tip_cut
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (hArms : ∀ u h : Bool, (diamondBundle ends F (some (u,h))).Nonempty)
    (hStrict : ∀ u s t : Bool, ∀ r,
      2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) r).card <
        (crossingCopies ends F (diamondShore s t)).card)
    (v : Fin 4) (l : L)
    (hTight : 2 * (classCutCopies ends label F {1,3} v l).card = (crossingCopies ends F {1,3}).card)
    (u : Bool) :
    ∃ d ∈ diamondBundle ends F none, ∃ x ∈ diamondBundle ends F (some (u,false)),
      ∃ y ∈ diamondBundle ends F (some (u,true)), label 0 d ≠ label 0 x ∧
        label 2 d ≠ label 2 y ∧ label (diamondTip u) x ≠ label (diamondTip u) y ∧
        CutAdmissible ends label (F \ {d,x,y}) := by
  obtain ⟨h,rfl⟩ := diamond_tight_two_tip_cut_is_at_hub ends label F hS hAdm hArms v l hTight
  let q := !h
  let A (w : Bool) := diamondBundle ends F (some (w,h))
  let J (w : Bool) := diamondBundle ends F (some (w,q))
  let B := diamondBundle ends F none
  let selected (w k : Bool) := diamondBundle ends F (some (w,k))
  have hq : q ≠ h := by cases h <;> decide
  have hChoose (k : Bool) : k = h ∨ k = q := by cases h <;> cases k <;> simp [q]
  obtain ⟨hAt,hMaj,hSize,hZero⟩ := diamond_tight_hub_profile ends label F hS hAdm hBound h l hTight
  change B.card = (J false).card+(J true).card at hSize
  change ∀ w, 2 * ((A w).filter (fun e => label (diamondHub h) e = l)).card =
    (A w).card + (J w).card at hAt
  change ∀ w, (J w).card ≤ (A w).card at hMaj
  obtain ⟨y,hy⟩ := hArms u q
  obtain ⟨d,hd,hDiffQ,hCoverQ⟩ :=
    exists_diamond_tight_hub_opposite_pair ends label F hS hAdm hBound h l hTight u y hy
  obtain ⟨x,hx,hxl,hDiffTip,hCoverTip⟩ :=
    exists_diamond_tight_hub_tip_partner ends label F hS hAdm hBound h l hTight u y hy
  have hNoL : label (diamondHub h) d ≠ l := by
    intro hl
    have hp : 0 < (B.filter (fun e => label (diamondHub h) e = l)).card :=
      card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,hl⟩⟩
    exact hp.ne' hZero
  have hAllD (r : L) (hc : B.card ≤ (diamondFiber ends label F none (diamondHub h) r).card) :
      label (diamondHub h) d = r := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)] at hc
    have hEq : B.filter (fun e => label (diamondHub h) e = r) = B :=
      eq_of_subset_of_card_le (filter_subset _ _) hc
    exact (mem_filter.mp (show d ∈ B.filter (fun e => label (diamondHub h) e = r) from hEq.symm ▸ hd)).2
  let fiber (w k : Bool) (z : Fin 4) (r : L) := (diamondFiber ends label F (some (w,k)) z r).card
  have hComp (w k : Bool) (r : L) (hr : r ≠ l) :
      2 * fiber w k (diamondHub h) r + (J w).card ≤ (selected w k).card := by
    rcases hChoose k with hk | hk
    · rw [hk]
      have hPart := card_label_pair_partition (A w) (label (diamondHub h)) r l hr
      have hL := hAt w
      dsimp only [fiber,selected]
      rw [hub_arm_fiber_eq]
      change 2 * ((A w).filter (fun e => label (diamondHub h) e = r)).card + (J w).card ≤ (A w).card
      omega
    · rw [hk]
      dsimp only [fiber]
      rw [diamond_arm_fiber_empty_at_other_hub ends label F w q h hq,card_empty]
      change 2 * 0 + (J w).card ≤ (J w).card
      simp
  have hMark (w k : Bool) :
      2 * fiber w k (diamondHub h) l ≤ (selected w k).card + (J w).card := by
    rcases hChoose k with hk | hk
    · rw [hk]
      dsimp only [fiber]
      rw [hub_arm_fiber_eq]
      exact (hAt w).le
    · rw [hk]
      dsimp only [fiber]
      rw [diamond_arm_fiber_empty_at_other_hub ends label F w q h hq,card_empty]
      simp
  have hMarkStrict (w k : Bool) (hk : k ≠ h) :
      2 * fiber w k (diamondHub h) l < (selected w k).card + (J w).card := by
    have he := (hChoose k).resolve_left hk
    subst k
    dsimp only [fiber]
    rw [diamond_arm_fiber_empty_at_other_hub ends label F w q h hq,card_empty]
    have hp : 0 < (J w).card := card_pos.mpr (hArms w q)
    change 2 * 0 < (J w).card + (J w).card
    omega
  apply diamond_triangle_of_balanced_opposite_hub ends label F hS hAdm hEven hStrict
    h u hSize hMaj d x y hd hx hy (fun he => hNoL (he.trans hxl)) hDiffQ hDiffTip hCoverQ hCoverTip
  · intro s t r ht
    have hCut := diamond_crossingCopies_card ends F hS s t
    change _ = B.card + (selected false s).card + (selected true t).card at hCut
    rw [hCut,diamond_classCutCopies_card ends label F hS] at ht
    change 2 * (_ + fiber false s (diamondHub h) r + fiber true t (diamondHub h) r) = _ at ht
    by_cases he : r = l
    · subst r
      have hZero' : (diamondFiber ends label F none (diamondHub h) l).card = 0 := by
        rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)]
        exact hZero
      have hm₀ := hMark false s
      have hm₁ := hMark true t
      have hs : s = h := by
        by_contra hs
        have := hMarkStrict false s hs
        omega
      have ht' : t = h := by
        by_contra ht'
        have := hMarkStrict true t ht'
        omega
      exact Or.inr ⟨by simp [hs,ht'],hxl⟩
    · have hc₀ := hComp false s r he
      have hc₁ := hComp true t r he
      exact Or.inl (hAllD r (by omega))
  · intro r ht
    have heq := diamond_tip_at_hub_class_count ends label F hS u h r
    have hc := (diamond_tipCut_counts ends label F hS u (diamondHub h) r).1
    have hCut : (crossingCopies ends F {diamondTip u}).card = (A u).card + (J u).card := by
      cases h
      · exact hc
      · exact hc.trans (Nat.add_comm _ _)
    rw [heq,hCut] at ht
    change 2 * ((A u).filter (fun e => label (diamondHub h) e = r)).card =
      (A u).card + (J u).card at ht
    have he : r = l := by
      by_contra! hne
      have hPart := card_label_pair_partition (A u) (label (diamondHub h)) r l hne
      have hL := hAt u
      have hp : 0 < (J u).card := card_pos.mpr (hArms u q)
      omega
    exact hxl.trans he.symm

/-- A tight class on a cut where neither arm crosses at its hub
forces a monochromatic diagonal at the exact arm-minimum threshold. -/
theorem diamond_tight_diagonal_only_profile
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (l : L)
    (hT : 2 * (classCutCopies ends label F (diamondShore (!h) (!h)) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore (!h) (!h))).card) :
    let J (u : Bool) := diamondBundle ends F (some (u,!h))
    let A (u : Bool) := diamondBundle ends F (some (u,h))
    (diamondBundle ends F none).card = diamondArmMinTotal ends F ∧
    (diamondBundle ends F none).card = (J false).card + (J true).card ∧
    (∀ u, (J u).card ≤ (A u).card) ∧
    ∀ e ∈ diamondBundle ends F none, label (diamondHub h) e = l := by
  intro J A
  let B := diamondBundle ends F none
  let P := B.filter (fun e => label (diamondHub h) e = l)
  let n := diamondArmMinTotal ends F
  have hn : (!h) ≠ h := by cases h <;> decide
  rw [diamond_classCutCopies_card ends label F hS,diamond_crossingCopies_card ends F hS,
    diamond_arm_fiber_empty_at_other_hub ends label F false (!h) h hn,
    diamond_arm_fiber_empty_at_other_hub ends label F true (!h) h hn,card_empty,add_zero,add_zero,
    diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)] at hT
  change 2*P.card = B.card+(J false).card+(J true).card at hT
  have hP : P.card ≤ B.card := card_le_card (filter_subset _ _)
  have hnEq : n = min (J false).card (A false).card + min (J true).card (A true).card := by
    cases h
    · unfold n diamondArmMinTotal J A
      simp only [Bool.not_false, min_comm]
    · rfl
  have hL := min_le_left (J false).card (A false).card
  have hR := min_le_left (J true).card (A true).card
  change B.card ≤ n at hBound
  have hSizes : B.card = n ∧ B.card = (J false).card+(J true).card := by omega
  refine ⟨hSizes.1,hSizes.2,?_,?_⟩
  · intro u
    cases u
    · omega
    · omega
  · intro e he
    have hAll : P = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have he' : e ∈ P := hAll.symm ▸ he
    exact (mem_filter.mp he').2

/-- A tight diagonal-only class rules out removing a square of
the four arms. -/
theorem diamond_square_blocked_by_tight_diagonal_only_class
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F C : Finset E)
    (hS : IsDiamondSupport ends F) (hSub : C ⊆ F)
    (hDiagonal : diamondBundle ends C none = ∅)
    (hArms : ∀ u h : Bool, (diamondBundle ends C (some (u,h))).card = 1)
    (h : Bool) (l : L)
    (hT : 2 * (classCutCopies ends label F (diamondShore (!h) (!h)) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore (!h) (!h))).card) :
    ¬ CutAdmissible ends label (F \ C) := by
  intro hRest
  have hSC : IsDiamondSupport ends C := fun e he => hS e (hSub he)
  have hn : (!h) ≠ h := by cases h <;> decide
  let X := diamondShore (!h) (!h)
  have hCutC := diamond_crossingCopies_card ends C hSC (!h) (!h)
  rw [hDiagonal,card_empty,hArms,hArms] at hCutC
  have hClassC := diamond_classCutCopies_card ends label C hSC (!h) (!h) (diamondHub h) l
  rw [diamondFiber_eq_filter_of_endpoint ends label C _ _ _ (diamond_hub_endpoint h),
    hDiagonal,filter_empty,diamond_arm_fiber_empty_at_other_hub ends label C false (!h) h hn,
    diamond_arm_fiber_empty_at_other_hub ends label C true (!h) h hn,card_empty] at hClassC
  obtain ⟨hCut,hClass⟩ := cut_copy_counts_sdiff ends label F C hSub X (diamondHub h) l
  have hBound := hRest X (diamondHub h) l
  change (crossingCopies ends C X).card = 0+1+1 at hCutC
  change (classCutCopies ends label C X (diamondHub h) l).card = 0+0+0 at hClassC
  change 2 * (classCutCopies ends label F X (diamondHub h) l).card = (crossingCopies ends F X).card at hT
  omega

/-- A tight diagonal-only class can be met by a removable triangle
through either tip if the tips and the two-tip cut are strict. -/
theorem exists_removable_diamond_triangle_of_tight_diagonal_only_class
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (hArms : ∀ u h : Bool, (diamondBundle ends F (some (u,h))).Nonempty)
    (hStrict : ∀ u s t : Bool, ∀ r,
      2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) r).card <
        (crossingCopies ends F (diamondShore s t)).card)
    (hTwoTipStrict : ∀ v r, 2 * (classCutCopies ends label F {1,3} v r).card <
      (crossingCopies ends F {1,3}).card)
    (h u : Bool) (l : L)
    (hTight : 2 * (classCutCopies ends label F (diamondShore (!h) (!h)) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore (!h) (!h))).card) :
    ∃ d ∈ diamondBundle ends F none, ∃ x ∈ diamondBundle ends F (some (u,false)),
      ∃ y ∈ diamondBundle ends F (some (u,true)), label 0 d ≠ label 0 x ∧
        label 2 d ≠ label 2 y ∧ label (diamondTip u) x ≠ label (diamondTip u) y ∧
        CutAdmissible ends label (F \ {d,x,y}) := by
  let q := !h
  let B := diamondBundle ends F none
  let A (w : Bool) := diamondBundle ends F (some (w,h))
  let J (w : Bool) := diamondBundle ends F (some (w,q))
  let f := label (diamondHub h)
  let fiber (w k : Bool) (r : L) := (diamondFiber ends label F (some (w,k)) (diamondHub h) r).card
  let size (w k : Bool) := (diamondBundle ends F (some (w,k))).card
  have hq : q ≠ h := by cases h <;> decide
  have hChoose (k : Bool) : k = h ∨ k = q := by cases h <;> cases k <;> simp [q]
  obtain ⟨_,hSize,hMaj,hMono⟩ := diamond_tight_diagonal_only_profile ends label F hS hBound h l hTight
  change B.card = (J false).card + (J true).card at hSize
  change ∀ w, (J w).card ≤ (A w).card at hMaj
  have hJpos (w : Bool) : 0 < (J w).card := card_pos.mpr (hArms w q)
  have hDiagL : diamondFiber ends label F none (diamondHub h) l = B := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)]
    exact filter_eq_self.mpr hMono
  have hArmCap (w : Bool) :
      2 * ((A w).filter (fun e => f e = l)).card + (J w).card ≤ (A w).card := by
    cases w
    · have hc := hAdm (diamondShore h q) (diamondHub h) l
      rw [diamond_crossingCopies_card ends F hS,diamond_classCutCopies_card ends label F hS,
        hDiagL,hub_arm_fiber_eq,diamond_arm_fiber_empty_at_other_hub ends label F true q h hq,
        card_empty,add_zero] at hc
      change 2 * (B.card + ((A false).filter (fun e => f e = l)).card) ≤
        B.card + (A false).card + (J true).card at hc
      omega
    · have hc := hAdm (diamondShore q h) (diamondHub h) l
      rw [diamond_crossingCopies_card ends F hS,diamond_classCutCopies_card ends label F hS,
        hDiagL,hub_arm_fiber_eq,diamond_arm_fiber_empty_at_other_hub ends label F false q h hq,
        card_empty,add_zero] at hc
      change 2 * (B.card + ((A true).filter (fun e => f e = l)).card) ≤
        B.card + (J false).card + (A true).card at hc
      omega
  let X := crossingCopies ends F {diamondTip u}
  have hX : X.card = (A u).card + (J u).card := by
    have hC := (diamond_tipCut_counts ends label F hS u (diamondHub h) l).1
    cases h
    · exact hC
    · exact hC.trans (Nat.add_comm _ _)
  let T (r : L) := 2 * (classCutCopies ends label F {diamondTip u} (diamondHub h) r).card = X.card
  have hClass (r : L) : (classCutCopies ends label F {diamondTip u} (diamondHub h) r).card =
      ((A u).filter (fun e => f e = r)).card := diamond_tip_at_hub_class_count ends label F hS u h r
  have hAllowed :
      ∃ P ⊆ A u, X.card ≤ 2*P.card ∧
        ∀ x ∈ P, f x ≠ l ∧ ∀ r, T r → f x = r := by
    by_cases hex : ∃ r, T r
    · obtain ⟨r,hr⟩ := hex
      have hR : 2 * ((A u).filter (fun e => f e = r)).card = X.card := by
        change 2 * (classCutCopies ends label F {diamondTip u} (diamondHub h) r).card = _ at hr
        rwa [hClass] at hr
      have hNe : r ≠ l := by
        intro he
        rw [he] at hR
        have ha := hArmCap u
        have hp := hJpos u
        omega
      refine ⟨(A u).filter (fun e => f e = r),filter_subset _ _,hR.ge,?_⟩
      intro x hx
      have hx' := (mem_filter.mp hx).2
      refine ⟨hx'.trans_ne hNe,fun w hw => hx'.trans ?_⟩
      by_contra! hn
      have hp := card_label_pair_partition (A u) f r w hn
      have hPos := hJpos u
      change 2 * (classCutCopies ends label F {diamondTip u} (diamondHub h) w).card = _ at hw
      rw [hClass] at hw
      omega
    · refine ⟨(A u).filter (fun e => f e ≠ l),filter_subset _ _,?_,?_⟩
      · have hParts : ((A u).filter (fun e => f e = l)).card +
            ((A u).filter (fun e => f e ≠ l)).card = (A u).card := by
          rw [card_filter_add_card_filter_not]
        have ha := hArmCap u
        omega
      · exact fun x hx => ⟨(mem_filter.mp hx).2,fun r hr => (hex ⟨r,hr⟩).elim⟩
  obtain ⟨P,hP,hPSize,hPLabels⟩ := hAllowed
  obtain ⟨y,hy⟩ := hArms u q
  obtain ⟨d,hd,hnQ,hCoverQ⟩ := exists_balanced_opposite_hub_partner ends label F hS hAdm h hSize u y hy
  obtain ⟨x,hx,hnTip,hCoverTip⟩ := exists_tip_partner_in_arm_majority ends label F hS hAdm h u
    P hP hPSize (even_crossingCopies ends F {diamondTip u} (diamond_no_loops ends F hS) hEven) y hy
  apply diamond_triangle_of_balanced_opposite_hub ends label F hS hAdm hEven hStrict h u hSize hMaj
    d x y hd (hP hx) hy (fun he => (hPLabels x hx).1 (he.symm.trans (hMono d hd))) hnQ hnTip hCoverQ hCoverTip
  · intro s t r ht
    by_cases hr : r = l
    · exact Or.inl ((hMono d hd).trans hr.symm)
    have hdZero : diamondFiber ends label F none (diamondHub h) r = ∅ := by
      rw [diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)]
      exact filter_eq_empty_iff.mpr (fun e he he' => hr (he'.symm.trans (hMono e he)))
    have hSide (w k : Bool) : 2 * fiber w k r ≤ size w k + (J w).card := by
      rcases hChoose k with hk | hk
      · rw [hk]
        exact (diamond_arm_fiber_bound ends label F hS hAdm w h (diamondHub h) r).trans_eq
          (by cases h <;> simp [size,J,q,Nat.add_comm])
      · rw [hk]
        dsimp only [fiber]
        rw [diamond_arm_fiber_empty_at_other_hub ends label F w q h hq,card_empty]
        simp
    have hSideStrict (w k : Bool) (hk : k ≠ h) : 2 * fiber w k r < size w k + (J w).card := by
      rw [(hChoose k).resolve_left hk]
      dsimp only [fiber]
      rw [diamond_arm_fiber_empty_at_other_hub ends label F w q h hq,card_empty]
      have hp := hJpos w
      change 2*0 < (J w).card + (J w).card
      omega
    rw [diamond_crossingCopies_card ends F hS,diamond_classCutCopies_card ends label F hS,hdZero,
      card_empty,zero_add] at ht
    change 2 * (fiber false s r + fiber true t r) = B.card + size false s + size true t at ht
    have h0 := hSide false s
    have h1 := hSide true t
    have hs : s = h := by by_contra hn; have := hSideStrict false s hn; omega
    have hs' : t = h := by by_contra hn; have := hSideStrict true t hn; omega
    rw [hs,hs'] at ht
    rw [hs] at h0
    rw [hs'] at h1
    have hEq (w : Bool) :
        2 * (classCutCopies ends label F {diamondTip w} (diamondHub h) r).card =
          (crossingCopies ends F {diamondTip w}).card := by
      rw [diamond_tip_at_hub_class_count ends label F hS,
        (diamond_tipCut_counts ends label F hS w (diamondHub h) r).1,
        ← hub_arm_fiber_eq]
      cases w
      · change 2 * fiber false h r = _
        have he : (diamondBundle ends F (some (false,false))).card +
            (diamondBundle ends F (some (false,true))).card = size false h + (J false).card := by
          cases h <;> simp [size,J,q,Nat.add_comm]
        rw [he]
        omega
      · change 2 * fiber true h r = _
        have he : (diamondBundle ends F (some (true,false))).card +
            (diamondBundle ends F (some (true,true))).card = size true h + (J true).card := by
          cases h <;> simp [size,J,q,Nat.add_comm]
        rw [he]
        omega
    obtain ⟨hCross,hDis⟩ := diamond_tips_cut_eq_disjoint_union ends F hS
    have hClassPair : classCutCopies ends label F {1,3} (diamondHub h) r =
        classCutCopies ends label F {1} (diamondHub h) r ∪ classCutCopies ends label F {3} (diamondHub h) r := by
      unfold classCutCopies quotientIncidences
      rw [hCross,filter_union,filter_union]
    have hDisClass : Disjoint (classCutCopies ends label F {1} (diamondHub h) r)
        (classCutCopies ends label F {3} (diamondHub h) r) :=
      hDis.mono ((filter_subset _ _).trans (filter_subset _ _))
        ((filter_subset _ _).trans (filter_subset _ _))
    have hn := hTwoTipStrict (diamondHub h) r
    rw [hClassPair,hCross,card_union_of_disjoint hDis,card_union_of_disjoint hDisClass] at hn
    have hA := hEq false
    have hB := hEq true
    change 2 * (classCutCopies ends label F {1} (diamondHub h) r).card =
        (crossingCopies ends F {1}).card at hA
    change 2 * (classCutCopies ends label F {3} (diamondHub h) r).card =
        (crossingCopies ends F {3}).card at hB
    omega
  · exact fun r hr => (hPLabels x hx).2 r hr

/-- The diamond case reduces to strict classes at the tips on diagonal cuts,
at both hubs on their diagonal-only shores, and on the two-tip cut. -/
theorem exists_compatible_decomposition_of_diamond_strict_cuts_reduction [Fintype L]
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
      (∀ v l, 2 * (classCutCopies ends label A {1,3} v l).card < (crossingCopies ends A {1,3}).card) →
      (∀ h : Bool, ∀ l,
        2 * (classCutCopies ends label A (diamondShore (!h) (!h)) (diamondHub h) l).card <
          (crossingCopies ends A (diamondShore (!h) (!h))).card) →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ A, ∃! j, e ∈ C j)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  apply exists_compatible_decomposition_of_diamond_strict_tip_reduction ends label F hS hAdm hEven
  intro A hA hAS hAdmA hEvenA hPos hBound hStrictA hArms hDeg
  let tip := diamondTip false
  let TwoTipStrict := ∀ v l,
    2 * (classCutCopies ends label A {1,3} v l).card < (crossingCopies ends A {1,3}).card
  let HubStrict := ∀ h : Bool, ∀ l,
    2 * (classCutCopies ends label A (diamondShore (!h) (!h)) (diamondHub h) l).card <
      (crossingCopies ends A (diamondShore (!h) (!h))).card
  by_cases hStrict : TwoTipStrict ∧ HubStrict
  · exact hBase A hA hAS hAdmA hEvenA hPos hBound hStrictA hArms hDeg hStrict.1 hStrict.2
  have hTriangle : ∃ d ∈ diamondBundle ends A none,
      ∃ x ∈ diamondBundle ends A (some (false,false)),
      ∃ y ∈ diamondBundle ends A (some (false,true)),
        label 0 d ≠ label 0 x ∧ label 2 d ≠ label 2 y ∧ label tip x ≠ label tip y ∧
        CutAdmissible ends label (A \ {d,x,y}) := by
    by_cases hTwo : TwoTipStrict
    · have hHub : ¬ HubStrict := fun hs => hStrict ⟨hTwo, hs⟩
      dsimp only [HubStrict] at hHub
      push Not at hHub
      obtain ⟨h,l,hl⟩ := hHub
      exact exists_removable_diamond_triangle_of_tight_diagonal_only_class ends label A hAS hAdmA
        hEvenA hBound hArms hStrictA hTwo h false l
        (le_antisymm (hAdmA (diamondShore (!h) (!h)) (diamondHub h) l) hl)
    · dsimp only [TwoTipStrict] at hTwo
      push Not at hTwo
      obtain ⟨v,l,hv⟩ := hTwo
      exact exists_removable_diamond_triangle_of_tight_two_tip_cut ends label A hAS hAdmA
        hEvenA hBound hArms hStrictA v l (le_antisymm (hAdmA {1,3} v l) hv) false
  obtain ⟨d,hd,x,hx,y,hy,hL,hR,hTip,hRem⟩ := hTriangle
  obtain ⟨hc,hCompat⟩ := triangle_is_compatible_circuit ends label A 0 2 (diamondTip false)
    (by decide) (by decide) (by decide) d x y hd hx hy hL hR hTip
  let D : Finset E := {d,x,y}
  have hSub : D ⊆ A := by
    intro e he
    simp only [D,mem_insert,mem_singleton] at he
    rcases he with h | h | h
    · exact h.symm ▸ ((mem_parallelBundle ends A 0 2 d).mp hd).1
    · exact h.symm ▸ ((mem_parallelBundle ends A 0 (diamondTip false) x).mp hx).1
    · exact h.symm ▸ ((mem_parallelBundle ends A 2 (diamondTip false) y).mp hy).1
  have hSmall : A \ D ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro h
    have hdD : d ∈ D := mem_insert_self _ _
    exact (mem_sdiff.mp (h.symm ▸ hSub hdD)).2 hdD
  obtain ⟨k,C,hC,hCover⟩ := ih (A \ D) (hSmall.trans_subset hA)
    (fun e he => hAS e (mem_sdiff.mp he).1) hRem
    (even_sdiff_compatible_circuit ends A D hSub hEvenA hc)
    (fun B hB => hBase B (hB.trans (sdiff_subset.trans hA)))
  exact prepend_compatible_circuit ends label A D hSub hc hCompat k C hC hCover

end OverfullWork.ChenShan
