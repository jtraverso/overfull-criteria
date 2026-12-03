module

public import OverfullWork.ChenShanDiamondCuts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- Both hubs are endpoints of the diagonal. -/
theorem diamond_hub_endpoint (h : Bool) :
    (diamondBundleEnds none).1 = diamondHub h ∨ (diamondBundleEnds none).2 = diamondHub h := by
  cases h <;> simp [diamondBundleEnds,diamondHub]

private theorem diamond_every_vertex (v : Fin 4) :
    v = diamondHub false ∨ v = diamondHub true ∨ v = diamondTip false ∨ v = diamondTip true := by
  fin_cases v <;> decide

/-- There are no diagonal incidences at a tip. -/
theorem diamond_diag_fiber_empty_at_tip
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E) (u : Bool) (l : L) :
    diamondFiber ends label F none (diamondTip u) l = ∅ := by
  apply diamondFiber_eq_empty_of_not_endpoint
  cases u <;> simp [diamondBundleEnds,diamondTip]

/-- An arm has no incidence at the other tip. -/
theorem diamond_arm_fiber_empty_at_other_tip
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (u t c : Bool) (hu : u ≠ t) (l : L) :
    diamondFiber ends label F (some (u,c)) (diamondTip t) l = ∅ := by
  apply diamondFiber_eq_empty_of_not_endpoint
  cases u <;> cases t <;> cases c <;> simp_all [diamondBundleEnds,diamondHub,diamondTip]

/-- An arm has no incidence at the other hub. -/
theorem diamond_arm_fiber_empty_at_other_hub
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (u c h : Bool) (hc : c ≠ h) (l : L) :
    diamondFiber ends label F (some (u,c)) (diamondHub h) l = ∅ := by
  apply diamondFiber_eq_empty_of_not_endpoint
  cases u <;> cases c <;> cases h <;> simp_all [diamondBundleEnds,diamondHub,diamondTip]

/-- Two different labels at a hub share the combined allowance of
the two arms chosen at a tip, even when the cuts choose different arms. -/
theorem diamond_arm_class_pair_bound
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (u c d h : Bool) (l r : L) (hne : l ≠ r) :
    2 * ((diamondFiber ends label F (some (u,c)) (diamondHub h) l).card +
        (diamondFiber ends label F (some (u,d)) (diamondHub h) r).card) ≤
      (diamondBundle ends F (some (u,c))).card + (diamondBundle ends F (some (u,d))).card := by
  by_cases hcd : c = d
  · subst d
    have hd : Disjoint (diamondFiber ends label F (some (u,c)) (diamondHub h) l)
        (diamondFiber ends label F (some (u,c)) (diamondHub h) r) := by
      rw [Finset.disjoint_left]
      intro e hel her
      exact hne ((mem_filter.mp hel).2.2.symm.trans (mem_filter.mp her).2.2)
    have hs : diamondFiber ends label F (some (u,c)) (diamondHub h) l ∪
        diamondFiber ends label F (some (u,c)) (diamondHub h) r ⊆ diamondBundle ends F (some (u,c)) :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hBound := card_le_card hs
    rw [card_union_of_disjoint hd] at hBound
    omega
  · by_cases hc : c = h
    · have hd : d ≠ h := fun he => hcd (hc.trans he.symm)
      rw [diamond_arm_fiber_empty_at_other_hub ends label F u d h hd,card_empty,add_zero]
      have hCap := diamond_arm_fiber_bound ends label F hSupport hAdm u c (diamondHub h) l
      cases c <;> cases d <;> simp_all [Nat.add_comm]
    · rw [diamond_arm_fiber_empty_at_other_hub ends label F u c h hc,card_empty,zero_add]
      have hCap := diamond_arm_fiber_bound ends label F hSupport hAdm u d (diamondHub h) r
      cases c <;> cases d <;> simp_all [Nat.add_comm]

/-- A tight class at a hub requires its label to occur on the diagonal
if the diagonal is larger than the sum of the two minimum arm sizes. -/
theorem diamond_tight_hub_fiber_pos
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card)
    (s t h : Bool) (l : L)
    (hTight : 2 * (classCutCopies ends label F (diamondShore s t) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore s t)).card) :
    0 < (diamondFiber ends label F none (diamondHub h) l).card := by
  rw [diamond_classCutCopies_card ends label F hSupport,diamond_crossingCopies_card ends F hSupport] at hTight
  have hL := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm false s (diamondHub h) l
  have hR := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm true t (diamondHub h) l
  unfold diamondArmMinTotal at hLarge
  omega

/-- Under the same strict threshold, no tip class can be tight on a
cut crossing the diagonal. -/
theorem diamond_tip_class_strict_on_diagonal_cut
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card)
    (s t u : Bool) (l : L) :
    2 * (classCutCopies ends label F (diamondShore s t) (diamondTip u) l).card <
      (crossingCopies ends F (diamondShore s t)).card := by
  rw [diamond_classCutCopies_card ends label F hSupport,diamond_crossingCopies_card ends F hSupport,
    diamond_diag_fiber_empty_at_tip ends label F u l,card_empty,zero_add]
  unfold diamondArmMinTotal at hLarge
  cases u
  · rw [diamond_arm_fiber_empty_at_other_tip ends label F true false t (by decide),card_empty,add_zero]
    have h := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm false s (diamondTip false) l
    omega
  · rw [diamond_arm_fiber_empty_at_other_tip ends label F false true s (by decide),card_empty,zero_add]
    have h := diamond_arm_fiber_le_size_add_min ends label F hSupport hAdm true t (diamondTip true) l
    omega

/-- If two distinct labels are tight on diagonal cuts at a hub, they
exhaust the diagonal, including when they are tight on different cuts. -/
theorem diamond_two_tight_hub_labels_exhaust_diagonal
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (s t s' t' h : Bool) (l r : L) (hne : l ≠ r)
    (hL : 2 * (classCutCopies ends label F (diamondShore s t) (diamondHub h) l).card =
      (crossingCopies ends F (diamondShore s t)).card)
    (hR : 2 * (classCutCopies ends label F (diamondShore s' t') (diamondHub h) r).card =
      (crossingCopies ends F (diamondShore s' t')).card) :
    ∀ e ∈ diamondBundle ends F none, label (diamondHub h) e = l ∨ label (diamondHub h) e = r := by
  rw [diamond_classCutCopies_card ends label F hSupport,
    diamond_crossingCopies_card ends F hSupport] at hL hR
  have hLeft := diamond_arm_class_pair_bound ends label F hSupport hAdm false s s' h l r hne
  have hRight := diamond_arm_class_pair_bound ends label F hSupport hAdm true t t' h l r hne
  rw [diamondFiber_eq_filter_of_endpoint ends label F none _ _ (diamond_hub_endpoint h)] at hL hR
  have hPart := card_label_pair_partition (diamondBundle ends F none) (label (diamondHub h)) l r hne
  intro e he
  by_contra! hn
  have hPos : 0 < ((diamondBundle ends F none).filter
      (fun f => label (diamondHub h) f ≠ l ∧ label (diamondHub h) f ≠ r)).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩
  omega

def DiamondDiagonalMark
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E) (v : Fin 4) (l : L) : Prop :=
  ∃ s t : Bool, 2 * (classCutCopies ends label F (diamondShore s t) v l).card =
    (crossingCopies ends F (diamondShore s t)).card

private theorem diamond_diag_labels_vary
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card) (h : Bool) :
    ∃ e ∈ diamondBundle ends F none, ∃ f ∈ diamondBundle ends F none,
      label (diamondHub h) e ≠ label (diamondHub h) f := by
  let B := diamondBundle ends F
  have hMin (u : Bool) : ∃ c : Bool,
      (B (some (u,c))).card = min (B (some (u,false))).card (B (some (u,true))).card := by
    by_cases he : (B (some (u,false))).card ≤ (B (some (u,true))).card
    · exact ⟨false,(min_eq_left he).symm⟩
    · exact ⟨true,(min_eq_right (le_of_not_ge he)).symm⟩
  obtain ⟨s,hs⟩ := hMin false
  obtain ⟨t,ht⟩ := hMin true
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (B none).card from Nat.zero_lt_of_lt hLarge)
  by_contra! hAll
  have hClass : diamondFiber ends label F none (diamondHub h) (label (diamondHub h) e) = B none := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F none _ _ (diamond_hub_endpoint h)]
    exact filter_eq_self.mpr (fun f hf => hAll f hf e he)
  have hLe := hAdm (diamondShore s t) (diamondHub h) (label (diamondHub h) e)
  rw [diamond_classCutCopies_card ends label F hSupport,diamond_crossingCopies_card ends F hSupport,hClass] at hLe
  change 2 * ((B none).card + _ + _) ≤ (B none).card + (B (some (false,s))).card +
    (B (some (true,t))).card at hLe
  change min (B (some (false,false))).card (B (some (false,true))).card +
    min (B (some (true,false))).card (B (some (true,true))).card < (B none).card at hLarge
  omega

/-- Under the strict diagonal threshold the marks can be realized
by a compatible pair, independently at the two hubs. -/
theorem diamond_diagonal_marks_supported
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card) (h : Bool) :
    SupportedBundleMarks (diamondBundle ends F none) (label (diamondHub h))
      (DiamondDiagonalMark ends label F (diamondHub h)) := by
  apply supportedBundleMarks_of_exhaustion
    _ _ _ (card_pos.mp (Nat.zero_lt_of_lt hLarge))
  · rintro l ⟨s,t,ht⟩
    obtain ⟨e,he⟩ := card_pos.mp (diamond_tight_hub_fiber_pos ends label F hSupport hAdm hLarge s t h l ht)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2.2⟩
  · rintro l r ⟨s,t,ht⟩ ⟨s',t',ht'⟩ hn
    exact diamond_two_tight_hub_labels_exhaust_diagonal ends label F hSupport hAdm
      s t s' t' h l r hn ht ht'

/-- A diagonal larger than the sum of the minima of the arm sizes
contains a compatible digon whose deletion preserves cut admissibility. -/
theorem exists_removable_digon_of_large_diamond_diagonal
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card) :
    ∃ D ⊆ diamondBundle ends F none, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  let B := diamondBundle ends F none
  obtain ⟨e,he,f,hf,hDiff0,hDiff2,hCov0,hCov2⟩ := exists_pair_covering_supported_bundle_marks B
    (label (diamondHub false)) (label (diamondHub true)) _ _
    (diamond_diag_labels_vary ends label F hSupport hAdm hLarge false)
    (diamond_diag_labels_vary ends label F hSupport hAdm hLarge true)
    (diamond_diagonal_marks_supported ends label F hSupport hAdm hLarge false)
    (diamond_diagonal_marks_supported ends label F hSupport hAdm hLarge true)
  have hNe : (0 : Fin 4) ≠ 2 := by decide
  have hCircuit := parallel_pair_is_compatible_circuit ends label F 0 2 e f hNe he hf hDiff0 hDiff2
  let D : Finset E := {e,f}
  have hD : D ⊆ B := by
    intro d hd
    simp only [D,mem_insert,mem_singleton] at hd
    exact hd.elim (fun h => h.symm ▸ he) (fun h => h.symm ▸ hf)
  have hSub : D ⊆ F := fun d hd => ((mem_parallelBundle ends F 0 2 d).mp (hD hd)).1
  have hTwo : D.card = 2 := card_pair (fun h => hDiff0 (congrArg (label 0) h))
  refine ⟨D,hD,hTwo,hCircuit.1,hCircuit.2,?_⟩
  apply (cutAdmissible_sdiff_circuit_iff_of_order_le_four ends label F D (by simp)
    (diamond_no_loops ends F hSupport) hSub hCircuit.1 hCircuit.2 hEven hAdm).mpr
  intro X _ v l
  have hBound : (crossingCopies ends D X).card ≤ D.card := card_le_card (filter_subset _ _)
  constructor
  · intro hNE hTight
    have hNorm : ∀ d ∈ D, CopyCrosses X (ends d) ↔ CopyCrosses X ((0 : Fin 4),2) := by
      intro d hd
      rcases ((mem_parallelBundle ends F 0 2 d).mp (hD hd)).2 with h | h
      · simp only [h]
      · simp only [h,CopyCrosses,or_comm]
    obtain ⟨d,hd⟩ := hNE
    obtain ⟨hdD,hdX⟩ := mem_filter.mp hd
    have hCross := (hNorm d hdD).mp hdX
    have hAll : crossingCopies ends D X = D := filter_eq_self.mpr
      (fun d hd => (hNorm d hd).mpr hCross)
    obtain ⟨s,t,hShore | hShore⟩ := diamondShore_of_separating_hubs X hCross
    all_goals
      have hTS : 2 * (classCutCopies ends label F (diamondShore s t) v l).card =
          (crossingCopies ends F (diamondShore s t)).card := by
        first
        | simpa only [← hShore] using hTight
        | simpa only [← hShore,classCutCopies,crossingCopies_compl ends F X] using hTight
      have hCover (h : Bool) (hv : v = diamondHub h) :
          (classCutCopies ends label D X v l).Nonempty := by
        subst v
        have hMark : DiamondDiagonalMark ends label F (diamondHub h) l := ⟨s,t,hTS⟩
        have hHit : label (diamondHub h) e = l ∨ label (diamondHub h) f = l := by
          cases h
          · exact hCov0 l hMark
          · exact hCov2 l hMark
        have hMember (g : E) (hg : g ∈ D) (hLabel : label (diamondHub h) g = l) :
            g ∈ classCutCopies ends label D X (diamondHub h) l := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,hLabel⟩
          · rw [hAll]
            exact hg
          · exact (bundle_incident ends F 0 2 g (hD hg) _).mpr (diamond_hub_endpoint h)
        exact hHit.elim (fun hl => ⟨e,hMember e (mem_insert_self _ _) hl⟩)
          (fun hl => ⟨f,hMember f (mem_insert_of_mem (mem_singleton_self _)) hl⟩)
      refine ⟨by rw [hAll]; exact hTwo,?_⟩
      rcases diamond_every_vertex v with hv | hv | hv | hv
      · exact hCover false hv
      · exact hCover true hv
      · rw [hv] at hTS
        exact ((diamond_tip_class_strict_on_diagonal_cut ends label F hSupport hAdm hLarge s t false l).ne hTS).elim
      · rw [hv] at hTS
        exact ((diamond_tip_class_strict_on_diagonal_cut ends label F hSupport hAdm hLarge s t true l).ne hTS).elim
  · intro hFour _
    omega

/-- The excess of the diagonal over the minimum crossed arm total
has even parity in an even diamond. -/
theorem diamond_diagonal_parity
    (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (hSupport : IsDiamondSupport ends F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) :
    Even ((diamondBundle ends F none).card + diamondArmMinTotal ends F) := by
  let B := diamondBundle ends F
  have hMin (u : Bool) : ∃ c : Bool,
      (B (some (u,c))).card = min (B (some (u,false))).card (B (some (u,true))).card := by
    by_cases he : (B (some (u,false))).card ≤ (B (some (u,true))).card
    · exact ⟨false,(min_eq_left he).symm⟩
    · exact ⟨true,(min_eq_right (le_of_not_ge he)).symm⟩
  obtain ⟨s,hs⟩ := hMin false
  obtain ⟨t,ht⟩ := hMin true
  have h := even_crossingCopies ends F (diamondShore s t) (diamond_no_loops ends F hSupport) hEven
  rw [diamond_crossingCopies_card ends F hSupport] at h
  change Even ((B none).card + (B (some (false,s))).card + (B (some (true,t))).card) at h
  rw [hs,ht,add_assoc] at h
  exact h

/-- An even admissible diamond with diagonal size at least the threshold
can be trimmed to equality, preserving every arm copy and partitioning
the removed copies into compatible circuits. -/
theorem exists_diamond_diagonal_trim
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hSize : diamondArmMinTotal ends F ≤ (diamondBundle ends F none).card) :
    ∃ A ⊆ F, IsDiamondSupport ends A ∧ CutAdmissible ends label A ∧
      (∀ q, Even (quotientIncidences ends A q).card) ∧
      (∀ a ≠ none, diamondBundle ends A a = diamondBundle ends F a) ∧
      (diamondBundle ends A none).card = diamondArmMinTotal ends F ∧
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ F \ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ F \ A, ∃! j, e ∈ C j) := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hEq : (diamondBundle ends F none).card = diamondArmMinTotal ends F
  · refine ⟨F,Subset.rfl,hSupport,hAdm,hEven,fun _ _ => rfl,hEq,0,Fin.elim0,fun j => j.elim0,?_⟩
    intro e he
    exact ((mem_sdiff.mp he).2 (mem_sdiff.mp he).1).elim
  have hLarge : diamondArmMinTotal ends F < (diamondBundle ends F none).card :=
    lt_of_le_of_ne hSize (fun h => hEq h.symm)
  obtain ⟨D,hD,hTwo,hCirc,hCompat,hAdm'⟩ :=
    exists_removable_digon_of_large_diamond_diagonal ends label F hSupport hAdm hEven hLarge
  let S := F \ D
  have hSub : D ⊆ F := fun e he => ((mem_parallelBundle ends F 0 2 e).mp (hD he)).1
  have hSmall : S ⊂ F := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    obtain ⟨e,he⟩ := hCirc.1
    intro h
    exact (mem_sdiff.mp (h.symm ▸ hSub he)).2 he
  have hBundle (a : DiamondBundleIndex) : diamondBundle ends S a = diamondBundle ends F a \ D := by
    ext e
    unfold diamondBundle
    simp only [mem_parallelBundle,mem_sdiff,S]
    tauto
  have hArms (a : DiamondBundleIndex) (ha : a ≠ none) : diamondBundle ends S a = diamondBundle ends F a := by
    rw [hBundle,sdiff_eq_self_of_disjoint
      ((diamondBundle_disjoint ends F a none ha).mono_right hD)]
  have hMin : diamondArmMinTotal ends S = diamondArmMinTotal ends F := by
    unfold diamondArmMinTotal
    rw [hArms (some (false,false)) (by simp),hArms (some (false,true)) (by simp),
      hArms (some (true,false)) (by simp),hArms (some (true,true)) (by simp)]
  have hSize' : diamondArmMinTotal ends S ≤ (diamondBundle ends S none).card := by
    have hp := Nat.even_iff.mp (diamond_diagonal_parity ends F hSupport hEven)
    rw [hMin,hBundle,card_sdiff_of_subset hD,hTwo]
    omega
  obtain ⟨A,hAS,hSA,hAA,hEA,hFixed,hDiag,k,C,hC,hCovers⟩ :=
    ih S hSmall (fun e he => hSupport e (mem_sdiff.mp he).1) hAdm'
      (even_sdiff_compatible_circuit ends F D hSub hEven hCirc) hSize'
  have hDTrim : D ⊆ F \ A := fun e he =>
    mem_sdiff.mpr ⟨hSub he,fun hA => (mem_sdiff.mp (hAS hA)).2 he⟩
  have hDiff : (F \ A) \ D = S \ A := by
    ext e
    simp only [mem_sdiff,S]
    tauto
  rw [← hDiff] at hC hCovers
  exact ⟨A,hAS.trans sdiff_subset,hSA,hAA,hEA,
    fun a ha => (hFixed a ha).trans (hArms a ha),hDiag.trans hMin,
    prepend_compatible_circuit ends label (F \ A) D hDTrim hCirc hCompat k C hC hCovers⟩

/-- The diamond decomposition reduces to residuals whose diagonal size
is at most the sum of the two minimum arm sizes. -/
theorem exists_compatible_decomposition_of_diamond_bounded_diagonal
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hBase : ∀ A ⊆ F, IsDiamondSupport ends A → CutAdmissible ends label A →
      (∀ q, Even (quotientIncidences ends A q).card) →
      (diamondBundle ends A none).card ≤ diamondArmMinTotal ends A →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ j, C j ⊆ A ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
        (∀ e ∈ A, ∃! j, e ∈ C j)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  by_cases hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F
  · exact hBase F Subset.rfl hSupport hAdm hEven hBound
  obtain ⟨A,hA,hSA,hAA,hEA,hArms,hDiag,k,C,hC,hCoverC⟩ :=
    exists_diamond_diagonal_trim ends label F hSupport hAdm hEven (le_of_not_ge hBound)
  have hMin : diamondArmMinTotal ends A = diamondArmMinTotal ends F := by
    unfold diamondArmMinTotal
    rw [hArms (some (false,false)) (by simp),hArms (some (false,true)) (by simp),
      hArms (some (true,false)) (by simp),hArms (some (true,true)) (by simp)]
  obtain ⟨n,G,hG,hCoverG⟩ := hBase A hA hSA hAA hEA (hDiag.trans hMin.symm).le
  simpa only [union_sdiff_of_subset hA] using combine_disjoint_compatible_decompositions
    ends label A (F \ A) disjoint_sdiff n k G C hG hC hCoverG hCoverC

/-- A diamond with an empty diagonal has square support. -/
theorem diamond_support_is_square_of_empty_diagonal
    (ends : E → Fin 4 × Fin 4) (F : Finset E) (hSupport : IsDiamondSupport ends F)
    (hEmpty : diamondBundle ends F none = ∅) :
    IsCycleFourSupport ends F := by
  intro e he
  obtain ⟨a,ha⟩ := hSupport e he
  cases a with
  | none =>
    have h : e ∈ diamondBundle ends F none := (mem_parallelBundle ends F 0 2 e).mpr ⟨he,ha⟩
    simp [hEmpty] at h
  | some p =>
    rcases p with ⟨t,u⟩
    cases t <;> cases u
    · exact ⟨0,ha⟩
    · exact ⟨1,ha.symm⟩
    · exact ⟨3,ha.symm⟩
    · exact ⟨2,ha⟩

/-- If at least one arm is empty at each tip, the diagonal trim
reaches an empty diagonal and the square theorem completes the proof. -/
theorem exists_compatible_decomposition_of_diamond_zero_arm_min
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hZero : diamondArmMinTotal ends F = 0) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  obtain ⟨A,hA,hSA,hAA,hEA,_,hDiag,k,C,hC,hCoverC⟩ :=
    exists_diamond_diagonal_trim ends label F hSupport hAdm hEven (by simp [hZero])
  have hEmpty : diamondBundle ends A none = ∅ := card_eq_zero.mp (hDiag.trans hZero)
  obtain ⟨n,G,hG,hCoverG⟩ := exists_compatible_decomposition_of_cycleFour ends label A
    (diamond_support_is_square_of_empty_diagonal ends A hSA hEmpty) hAA hEA
  simpa only [union_sdiff_of_subset hA] using combine_disjoint_compatible_decompositions
    ends label A (F \ A) disjoint_sdiff n k G C hG hC hCoverG hCoverC

end OverfullWork.ChenShan
