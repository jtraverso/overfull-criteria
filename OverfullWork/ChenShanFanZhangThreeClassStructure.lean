module

public import OverfullWork.ChenShanFanZhangFourClassClosure
public import OverfullWork.ChenShanQuotientDegreeFour

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {Q E : Type*} [Fintype Q]

private theorem circuit_card_eq_active (ends : E → Q × Q) (C : Finset E)
    (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2)
    (hCirc : IsQuotientCircuit ends C) :
    C.card = (circuitVertices ends C).card := by
  have hAll := shore_incidence_count_eq ends C (univ : Finset Q) hLoop
  have hCut : crossingCopies ends C (univ : Finset Q) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e _ he
    simp [CopyCrosses] at he
  rw [hCut] at hAll
  simp only [mem_univ,true_and,filter_true,card_empty,add_zero] at hAll
  have hSum : (∑ w : Q, (quotientIncidences ends C w).card) =
      2 * (circuitVertices ends C).card := by
    calc
      _ = ∑ w : Q, if (quotientIncidences ends C w).Nonempty then 2 else 0 := by
        apply sum_congr rfl
        intro w _
        split
        · exact hCirc.2.1 w ‹_›
        · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ‹_›)
      _ = 2 * (circuitVertices ends C).card := by
        rw [← sum_filter]
        simp [circuitVertices,Nat.mul_comm]
  omega

/-- The partition seen after discharging a class of size three when
a second vertex has degree six. Two blocks are digons, and the
distinguished circuit and starting digon meet only at the root. -/
structure ThreeClassCircuitShape {L : Type*} (ends : E → Q × Q) (label : Q → E → L)
    (F marked : Finset E) (v : Q) where
  count : ℕ
  count_eq : count = 4
  blocks : Fin count → Finset E
  distinguished : Fin count
  start : Fin count
  bad : Fin count
  start_ne_distinguished : start ≠ distinguished
  bad_ne_distinguished : bad ≠ distinguished
  bad_ne_start : bad ≠ start
  circuit : ∀ a, blocks a ⊆ F ∧ IsQuotientCircuit ends (blocks a)
  cover : ∀ e ∈ F, ∃! a, e ∈ blocks a
  marked_distinguished : (marked ∩ blocks distinguished).card = 2
  marked_bad : (marked ∩ blocks bad).card = 1
  ordinary_compatible : ∀ a, a ≠ distinguished → RespectsIncidenceClasses ends label (blocks a)
  distinguished_compatible_away : ∀ w ≠ v, ∀ e f,
    e ∈ quotientIncidences ends (blocks distinguished) w →
    f ∈ quotientIncidences ends (blocks distinguished) w → label w e = label w f → e = f
  digons : ∀ a, a ≠ distinguished → a ≠ bad → (blocks a).card = 2
  start_incident : (quotientIncidences ends (blocks start) v).Nonempty
  start_intersection : circuitVertices ends (blocks distinguished) ∩
    circuitVertices ends (blocks start) ⊆ {v}

/-- With classes of size three, the distinguished circuit and the good start
have no common nonroot vertex. In a four-block partition, the remaining
good block is a digon. With another vertex of degree six, or with
more than nine copies, the first good block is also a digon. -/
theorem IsMinimalIncidenceCounterexample.three_class_copy_bound_and_digon
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hOrder : Fintype.card Q ≤ 4) (v : Q) (l : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = l)).card = 3) :
    F.card ≤ 11 ∧
      ((9 < F.card ∨ ∃ w ≠ v, 6 ≤ (quotientIncidences ends F w).card) →
      8 ≤ F.card ∧
      Nonempty (ThreeClassCircuitShape ends label F
        ((quotientIncidences ends F v).filter (fun e => label v e = l)) v) ∧
      ∃ D ⊆ F, D.card = 2 ∧ IsQuotientCircuit ends D ∧ (quotientIncidences ends D v).Nonempty ∧
      RespectsIncidenceClasses ends label D ∧
      Disjoint D ((quotientIncidences ends F v).filter (fun e => label v e = l))) := by
  let T := (quotientIncidences ends F v).filter (fun e => label v e = l)
  have hT3 : T.card = 3 := hr
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨hxI,hxl⟩ := mem_filter.mp hx
  obtain ⟨hyI,hyl⟩ := mem_filter.mp hy
  obtain ⟨k,C,i,hC,hCover,hX,hTwo,hOrd,hCount,j,hji,hjVertex,hjEmpty⟩ :=
    h.discharge_circuit_counts hLoop v x y hxI hyI hne (hxl.trans hyl.symm)
  have hT : (quotientIncidences ends F v).filter (fun e => label v e = label v x) = T := by
    rw [hxl]
  rw [hT] at hX hTwo hCount hjEmpty
  have hSub (a : Fin k) : T ∩ C a ⊆ quotientIncidences ends (C a) v := by
    intro z hz
    obtain ⟨hzT,hzC⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzC,(mem_filter.mp (mem_filter.mp hzT).1).2⟩
  have hFull : T ∩ C i = quotientIncidences ends (C i) v := by
    have hNon : (quotientIncidences ends (C i) v).Nonempty := ⟨x,hSub i hX⟩
    apply eq_of_subset_of_card_le (hSub i)
    rw [(hC i).2.1.2.1 v hNon,hTwo]
  have hMark (z : E) (hz : z ∈ quotientIncidences ends (C i) v) : label v z = label v x :=
    (mem_filter.mp (mem_inter.mp (show z ∈ T ∩ C i from hFull.symm ▸ hz)).1).2.trans hxl.symm
  have hSubF (a : Fin k) : C a ⊆ F := (hC a).1
  have hLoopC (a : Fin k) (z : E) (hz : z ∈ C a) := hLoop z (hSubF a hz)
  have hCircuit (a : Fin k) (_ : a = i ∨ meetsRestoredClass ends label v x (C a)) :
      IsQuotientCircuit ends (C a) := (hC a).2.1
  have hEven (a : Fin k) := (hC a).2.1.evenIncidences
  have hConn (a : Fin k) := (hC a).2.1.2.2
  have hComp (a : Fin k) := (hC a).2.2
  obtain ⟨R⟩ := exists_ordered_discharge hCircuit hLoopC (hSub i hX) hMark hOrd
  have hChain := (R.antiChain_iff_admissible F hLoop hSubF hEven hConn hComp hCover hCircuit).mpr h.2.1
  obtain ⟨p,hShortest⟩ := R.exists_shortest_chain hChain
  letI := R.chainQuiver
  have hUse (a : Fin k) (ha : a ≠ i) : a ∈ R.tags p :=
    R.mem_tags_of_minimal_counterexample p h hLoop hSubF hEven hConn hComp hCover hCircuit
      a ha.symm (hC a).2.1.1 (hOrd a ha)
  have hk := h.chain_block_count_le_length R p hLoop hSubF hEven hConn hComp hCover hCircuit
    (fun a _ => (hC a).2.1.1) hOrd
  simp only [Fintype.card_fin] at hk
  have hLength := R.shortest_chain_length_le_vertices p hShortest
  let B := (univ : Finset (Fin k)).filter (fun a => (T ∩ C a).card = 1)
  have hB : B.card = 1 := by
    change B.card + 2 = T.card at hCount
    omega
  have hBi : i ∉ B := fun hi => by
    have hh := (mem_filter.mp hi).2
    rw [hTwo] at hh
    omega
  have hBj : j ∉ B := fun hj => by
    have hh := (mem_filter.mp hj).2
    rw [hjEmpty,card_empty] at hh
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have hbi : b ≠ i := fun hh => hBi (hh ▸ hb)
  have hbj : b ≠ j := fun hh => hBj (hh ▸ hb)
  have hk3 : 3 ≤ k := by
    have hBound := card_le_card (subset_univ ({i,j,b} : Finset (Fin k)))
    rw [card_insert_of_notMem (by simp [hji.symm,hbi.symm]),
      card_pair hbj.symm,card_univ,Fintype.card_fin] at hBound
    exact hBound
  have hGood (a : Fin k) (ha : a ≠ i) (haB : a ∉ B) : R.ordinaryGood a := by
    refine ⟨ha,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨hzI,hzL⟩ := mem_filter.mp hz
    obtain ⟨hzC,hzV⟩ := mem_filter.mp hzI
    have hzT : z ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨hSubF a hzC,hzV⟩,hzL.trans hxl⟩
    have hPos := card_pos.mpr (show (T ∩ C a).Nonempty from ⟨z,mem_inter.mpr ⟨hzT,hzC⟩⟩)
    have hCap : (T ∩ C a).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu w hw
      have huL := (mem_filter.mp (mem_inter.mp hu).1).2
      have hwL := (mem_filter.mp (mem_inter.mp hw).1).2
      exact hOrd a ha v u w (hSub a hu) (hSub a hw) (huL.trans hwL.symm)
    exact haB (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hjGood := hGood j hji hBj
  obtain ⟨t,ht,hTag⟩ := List.mem_iff_getElem.mp (hUse j hji)
  have ht' := ht.trans_eq (R.tags_length p)
  have hStep := R.taggedStep_at p t ht'
  rw [hTag] at hStep
  have hz := R.shortest_good_step_through_root_is_first p hShortest t ht' j hjGood hStep
    (mem_filter.mpr ⟨mem_univ _,hjVertex⟩)
  have hInter : circuitVertices ends (C i) ∩ circuitVertices ends (C j) ⊆ {v} := by
    intro w hw
    apply mem_singleton.mpr
    by_contra hn
    obtain ⟨hi,hj⟩ := mem_inter.mp hw
    have hf := R.shortest_good_step_meeting_finish_is_penultimate p hShortest t ht' j w hjGood
      hStep ⟨hn,hj⟩ ⟨hn,hi⟩
    omega
  have hPair : (C i).card + (C j).card ≤ 5 := by
    rw [circuit_card_eq_active ends _ (hLoopC i) (hC i).2.1,
      circuit_card_eq_active ends _ (hLoopC j) (hC j).2.1, ← card_union_add_card_inter]
    have hUnion := card_le_card (subset_univ (circuitVertices ends (C i) ∪ circuitVertices ends (C j)))
    rw [card_univ] at hUnion
    have hIn := card_le_card hInter
    rw [card_singleton] at hIn
    omega
  let K := ((univ : Finset (Fin k)).erase i).erase j
  have hK : K.card = k - 2 := by
    simp [K,card_erase_of_mem (mem_erase.mpr ⟨hji,mem_univ _⟩),card_erase_of_mem (mem_univ i)]
    omega
  have hTotal := card_eq_sum_circuit_parts F C hCover
  simp only [inter_eq_right.mpr (hSubF _)] at hTotal
  have hSum₁ := sum_erase_add (univ : Finset (Fin k)) (fun a => (C a).card) (mem_univ i)
  have hSum₂ := sum_erase_add ((univ : Finset (Fin k)).erase i) (fun a => (C a).card)
    (mem_erase.mpr ⟨hji,mem_univ _⟩)
  change (∑ a ∈ K, (C a).card) + (C j).card = _ at hSum₂
  have hUpper (a : Fin k) : (C a).card ≤ 4 :=
    (quotient_circuit_card_le_order ends _ (hLoopC a) (hC a).2.1).trans hOrder
  by_cases hk4 : k = 4
  · have hFullLength : p.length = Fintype.card Q := by omega
    have hbK : b ∈ K := by simp [K,hbi,hbj]
    let J := K.erase b
    have hJ : J.card = 1 := by
      rw [show J = K.erase b from rfl,card_erase_of_mem hbK,hK,hk4]
    have hCap (a : Fin k) (ha : a ∈ J) : (C a).card ≤ 2 := by
      have haK := (mem_erase.mp ha).2
      have hai := (mem_erase.mp (mem_erase.mp haK).2).1
      have haB : a ∉ B := fun haB =>
        (mem_erase.mp ha).1 (card_le_one.mp hB.le a haB b hb)
      rw [circuit_card_eq_active ends _ (hLoopC a) (hC a).2.1]
      exact R.good_block_card_le_two_of_chain_length_eq_order p hShortest hFullLength a (hGood a hai haB) (hUse a hai)
    have hBound : (∑ a ∈ J, (C a).card) ≤ 2 := by
      calc
        _ ≤ ∑ _a ∈ J, 2 := sum_le_sum hCap
        _ = 2 := by simp [hJ]
    have hSum₃ := sum_erase_add K (fun a => (C a).card) hbK
    change (∑ a ∈ J, (C a).card) + (C b).card = _ at hSum₃
    have := hUpper b
    have hLower (a : Fin k) : 2 ≤ (C a).card := by
      obtain ⟨e,he⟩ := (hC a).2.1.1
      let w := (ends e).1
      have hNon : (quotientIncidences ends (C a) w).Nonempty :=
        ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
      have hLe := card_le_card (filter_subset (fun z => ShannonColouring.Incident ends z w) (C a))
      change (quotientIncidences ends (C a) w).card ≤ _ at hLe
      rwa [(hC a).2.1.2.1 w hNon] at hLe
    have hEight : 8 ≤ F.card := by
      rw [hTotal]
      calc
        _ = ∑ _a : Fin k, 2 := by simp [hk4]
        _ ≤ _ := sum_le_sum (fun a _ => hLower a)
    have hStartCard : (C j).card = 2 := by
      have hJ2 := R.good_block_card_le_two_of_chain_length_eq_order p hShortest hFullLength j
        hjGood (hUse j hji)
      have hJc := circuit_card_eq_active ends _ (hLoopC j) (hC j).2.1
      exact Nat.le_antisymm (hJc.trans_le hJ2) (hLower j)
    have hShape : ThreeClassCircuitShape ends label F T v := by
      refine ⟨k,hk4,C,i,j,b,hji,hbi,hbj,fun a => ⟨hSubF a,(hC a).2.1⟩,
        hCover,hTwo,(mem_filter.mp hb).2,hOrd,?_,?_,hjVertex,hInter⟩
      · intro w hw e f he hf hEq
        exact hComp i w e f he hf (by simp [dischargeIncidence,hw,hEq])
      · intro a hai hab
        by_cases haj : a = j
        · rwa [haj]
        · have haJ : a ∈ J := by simp [J,K,hai,haj,hab]
          exact Nat.le_antisymm (hCap a haJ) (hLower a)
    exact ⟨by omega,fun _ => ⟨hEight,⟨hShape⟩,C j,hSubF j,hStartCard,(hC j).2.1,hjVertex,
      hOrd j hji,disjoint_iff_inter_eq_empty.mpr (by simpa only [inter_comm] using hjEmpty)⟩⟩
  · have hBound : (∑ a ∈ K, (C a).card) ≤ 4 := by
      calc
        _ ≤ ∑ _a ∈ K, 4 := sum_le_sum (fun a _ => hUpper a)
        _ ≤ 4 := by
          have hOne : K.card ≤ 1 := by omega
          simp [hOne]
    refine ⟨by omega,?_⟩
    rintro (hgt | ⟨w,hw,hDeg⟩)
    · omega
    · have hZero (a : Fin k) (ha : w ∉ circuitVertices ends (C a)) :
          (quotientIncidences ends (C a) w).card = 0 := by
        apply card_eq_zero.mpr
        exact not_nonempty_iff_eq_empty.mp (fun hn => ha (mem_filter.mpr ⟨mem_univ _,hn⟩))
      have hMiss : ∃ a, (quotientIncidences ends (C a) w).card = 0 := by
        by_cases hi : w ∈ circuitVertices ends (C i)
        · exact ⟨j,hZero j fun hj => hw (mem_singleton.mp (hInter (mem_inter.mpr ⟨hi,hj⟩)))⟩
        · exact ⟨i,hZero i hi⟩
      obtain ⟨a,ha⟩ := hMiss
      have hCount := (circuit_partition_cut_counts ends F label C hSubF hCover {w} w l).1
      have hCross (d : Fin k) : crossingCopies ends (C d) {w} = quotientIncidences ends (C d) w :=
        crossingCopies_singleton_eq_incident ends (C d) w (hLoopC d)
      rw [crossingCopies_singleton_eq_incident ends F w hLoop] at hCount
      simp only [hCross] at hCount
      let U := (univ : Finset (Fin k)).erase a
      have hU : U.card = k-1 := by
        rw [show U = _ from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      have hSum := sum_erase_add (univ : Finset (Fin k))
        (fun d => (quotientIncidences ends (C d) w).card) (mem_univ a)
      change (∑ d ∈ U, (quotientIncidences ends (C d) w).card) +
        (quotientIncidences ends (C a) w).card = _ at hSum
      have hCap : (∑ d ∈ U, (quotientIncidences ends (C d) w).card) ≤ 2*U.card := by
        calc
          _ ≤ ∑ _d ∈ U, 2 := sum_le_sum (fun d _ => by
            by_cases hd : w ∈ circuitVertices ends (C d)
            · rw [(hC d).2.1.2.1 w (mem_filter.mp hd).2]
            · rw [hZero d hd]; decide)
          _ = _ := by simp [Nat.mul_comm]
      omega

theorem IsMinimalIncidenceCounterexample.three_class_copy_count_le_eleven
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hOrder : Fintype.card Q ≤ 4) (v : Q) (l : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = l)).card = 3) :
    F.card ≤ 11 :=
  (h.three_class_copy_bound_and_digon hLoop hOrder v l hr).1

/-- A size-three minimal counterexample on at most four vertices must have
a second vertex with a repeated label. The one-vertex case uses the
same profile certificate as the size-four case. -/
theorem IsMinimalIncidenceCounterexample.exists_other_three_class
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hOrder : Fintype.card Q ≤ 4) (v : Q) (l : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = l)).card = 3) :
    ∃ w ≠ v, ∃ r, ((quotientIncidences ends F w).filter (fun e => label w e = r)).card = 3 := by
  have hFour : Fintype.card Q = 4 := by
    by_contra hn
    exact h.2.2.1 (compatible_decomposition_of_order_le_three ends label F (by omega) hLoop h.1 h.2.1)
  by_contra hNone
  have hUpper (w : Q) : (quotientIncidences ends F w).card ≤ 6 := by
    simpa only [hr] using h.degree_le_twice_nontrivial_class hLoop v l (by omega) w
  have hRoot : (quotientIncidences ends F v).card = 6 := by
    simpa only [hr] using h.degree_eq_twice_nontrivial_class hLoop v l (by omega)
  have hOther (w : Q) (hw : w ≠ v) (e f : E)
      (he : e ∈ quotientIncidences ends F w) (hf : f ∈ quotientIncidences ends F w)
      (hEq : label w e = label w f) : e = f := by
    by_contra hne
    have hLarge : 2 ≤ ((quotientIncidences ends F w).filter (fun t => label w t = label w e)).card :=
      one_lt_card.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,f,mem_filter.mpr ⟨hf,hEq.symm⟩,hne⟩
    have hEqCard := h.nontrivial_class_sizes_equal hLoop w v (label w e) l hLarge (by omega)
    exact hNone ⟨w,hw,label w e,hEqCard.trans hr⟩
  exact h.2.2.1 (FourClassProfiles.decompose_with_single_center ends label v l F hFour hLoop
    h.2.1 h.1 (fun w _ => hUpper w) hOther 3 (Or.inl rfl) hRoot hr
    (h.three_class_copy_count_le_eleven hLoop hOrder v l hr))

/-- For every marked vertex of a size-three obstruction, a compatible digon
avoids its marked class. In particular, the copy count lies in `[8,11]`. -/
theorem IsMinimalIncidenceCounterexample.three_class_bounds_and_unmarked_digon
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hOrder : Fintype.card Q ≤ 4) (v : Q) (l : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = l)).card = 3) :
    8 ≤ F.card ∧ F.card ≤ 11 ∧
      Nonempty (ThreeClassCircuitShape ends label F
        ((quotientIncidences ends F v).filter (fun e => label v e = l)) v) ∧
      ∃ D ⊆ F, D.card = 2 ∧ IsQuotientCircuit ends D ∧ (quotientIncidences ends D v).Nonempty ∧
      RespectsIncidenceClasses ends label D ∧
      Disjoint D ((quotientIncidences ends F v).filter (fun e => label v e = l)) := by
  obtain ⟨w,hw,r,hOther⟩ := h.exists_other_three_class hLoop hOrder v l hr
  have hDeg : 6 ≤ (quotientIncidences ends F w).card := by
    rw [h.degree_eq_twice_nontrivial_class hLoop w r (by omega),hOther]
  obtain ⟨hUpper,h⟩ := h.three_class_copy_bound_and_digon hLoop hOrder v l hr
  obtain ⟨hLower,hShape,hDigon⟩ := h (Or.inr ⟨w,hw,hDeg⟩)
  exact ⟨hLower,hUpper,hShape,hDigon⟩

/-- In the size-three case, a single set of marked copies records the
only possible repeated label at each vertex. There are two or three
marked vertices, and the discharge partition exists for each of them. -/
theorem IsMinimalIncidenceCounterexample.three_class_incidence_marks
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hOrder : Fintype.card Q ≤ 4) (v : Q) (l : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = l)).card = 3) :
    ∃ M : Q → Finset E,
      (∀ w, M w ⊆ quotientIncidences ends F w ∧ ((M w).card = 0 ∨ (M w).card = 3)) ∧
      (∀ w e f, e ∈ quotientIncidences ends F w → f ∈ quotientIncidences ends F w →
        (label w e = label w f ↔ e = f ∨ (e ∈ M w ∧ f ∈ M w))) ∧
      (∀ S w, 2 * ((crossingCopies ends F S) ∩ M w).card ≤ (crossingCopies ends F S).card) ∧
      2 ≤ ((univ : Finset Q).filter (fun w => (M w).Nonempty)).card ∧
      ((univ : Finset Q).filter (fun w => (M w).Nonempty)).card ≤ 3 ∧
      (∀ w, (M w).Nonempty → Nonempty (ThreeClassCircuitShape ends label F (M w) w)) := by
  let classCopies (w : Q) (r : E) := (quotientIncidences ends F w).filter (fun e => label w e = r)
  let selected (w : Q) : Prop := ∃ r, 2 ≤ (classCopies w r).card
  let M (w : Q) : Finset E := if hSelect : selected w then classCopies w hSelect.choose else ∅
  have hClass (w : Q) (r : E) (hNon : 2 ≤ (classCopies w r).card) :
      (classCopies w r).card = 3 :=
    (h.nontrivial_class_sizes_equal hLoop w v r l hNon (by omega)).trans hr
  have hSizes (w : Q) : M w ⊆ quotientIncidences ends F w ∧
      ((M w).card = 0 ∨ (M w).card = 3) := by
    by_cases hSelect : selected w
    · simp only [M,dite_eq_left hSelect]
      exact ⟨filter_subset _ _,Or.inr (hClass w _ hSelect.choose_spec)⟩
    · simp [M,hSelect]
  have hCutAll (S : Finset Q) (w : Q) :
      2 * ((crossingCopies ends F S) ∩ M w).card ≤ (crossingCopies ends F S).card := by
    by_cases hSelect : selected w
    · simp only [M,dite_eq_left hSelect]
      have hCut : crossingCopies ends F S ∩ classCopies w hSelect.choose =
          classCutCopies ends label F S w hSelect.choose := by
        ext e
        constructor
        · intro he
          obtain ⟨hc,hm⟩ := mem_inter.mp he
          obtain ⟨hi,hl⟩ := mem_filter.mp hm
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,(mem_filter.mp hi).2⟩,hl⟩
        · intro he
          obtain ⟨hi,hl⟩ := mem_filter.mp he
          obtain ⟨hc,hv⟩ := mem_filter.mp hi
          exact mem_inter.mpr ⟨hc,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hc).1,hv⟩,hl⟩⟩
      rw [hCut]
      exact h.2.1 S w hSelect.choose
    · simp [M,hSelect]
  refine ⟨M,hSizes,?_,hCutAll,?_,?_,?_⟩
  · intro w e f he hf
    constructor
    · intro hEq
      by_cases hSame : e = f
      · exact Or.inl hSame
      · have he' : e ∈ classCopies w (label w e) := mem_filter.mpr ⟨he,rfl⟩
        have hf' : f ∈ classCopies w (label w e) := mem_filter.mpr ⟨hf,hEq.symm⟩
        have hNon : 2 ≤ (classCopies w (label w e)).card :=
          one_lt_card.mpr ⟨e,he',f,hf',hSame⟩
        have hSelect : selected w := ⟨label w e,hNon⟩
        have hEqLabel := h.nontrivial_class_unique_at_vertex hLoop w (label w e) hSelect.choose
          hNon hSelect.choose_spec
        simp only [M,dite_eq_left hSelect,← hEqLabel]
        exact Or.inr ⟨he',hf'⟩
    · rintro (rfl | ⟨he',hf'⟩)
      · rfl
      · by_cases hSelect : selected w
        · simp only [M,dite_eq_left hSelect] at he' hf'
          exact (mem_filter.mp he').2.trans (mem_filter.mp hf').2.symm
        · simp [M,hSelect] at he'
  · obtain ⟨w,hw,r,hr'⟩ := h.exists_other_three_class hLoop hOrder v l hr
    change (classCopies v l).card = 3 at hr
    change (classCopies w r).card = 3 at hr'
    have hNon (u : Q) (hu : selected u) : (M u).Nonempty := by
      apply card_pos.mp
      simp only [M,dite_eq_left hu,hClass u _ hu.choose_spec]
      decide
    apply one_lt_card.mpr
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hNon v ⟨l,by omega⟩⟩,
      w,mem_filter.mpr ⟨mem_univ _,hNon w ⟨r,by omega⟩⟩,hw.symm⟩
  · let A := (univ : Finset Q).filter (fun w => (M w).Nonempty)
    have hEach (w : Q) (hw : w ∈ A) : 6 ≤ (quotientIncidences ends F w).card := by
      have hCut := hCutAll {w} w
      have hN := card_pos.mpr (mem_filter.mp hw).2
      have hM3 : (M w).card = 3 := (hSizes w).2.resolve_left (by omega)
      rw [crossingCopies_singleton_eq_incident ends F w hLoop,
        inter_eq_right.mpr (hSizes w).1, hM3] at hCut
      exact hCut
    have hTotals := shore_incidence_count_eq ends F (univ : Finset Q) hLoop
    have hNoCut : crossingCopies ends F (univ : Finset Q) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e _ he
      simp [CopyCrosses] at he
    rw [hNoCut] at hTotals
    simp only [mem_univ,true_and,filter_true,card_empty,add_zero] at hTotals
    have hMinSum : 6 * A.card ≤ ∑ w ∈ A, (quotientIncidences ends F w).card := by
      calc
        _ = ∑ _w ∈ A, 6 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum hEach
    have hSum := sum_le_sum_of_subset (subset_univ A)
      (f := fun w => (quotientIncidences ends F w).card)
    have hBound := h.three_class_copy_count_le_eleven hLoop hOrder v l hr
    change A.card ≤ 3
    omega

  · intro w hw
    have hs : selected w := by
      by_contra hn
      simp [M,hn] at hw
    have hCard : (classCopies w hs.choose).card = 3 := hClass w _ hs.choose_spec
    simpa only [M,dite_eq_left hs] using
      (h.three_class_bounds_and_unmarked_digon hLoop hOrder w hs.choose hCard).2.2.1

/-- After the single marked-vertex cases, the remaining obstruction
has degree at most four or classes of size three at two distinct vertices. -/
theorem exists_minimal_degree_four_or_two_marked_vertices {L : Type*}
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card) (hAdm : CutAdmissible ends label F)
    (hBad : ¬ HasCompatibleCircuitDecomposition ends label F) :
    ∃ A ⊆ F, ∃ c : Q → E → E, IncidenceRefines ends A c label ∧
      IsMinimalIncidenceCounterexample ends A c ∧
      ((∀ u, (quotientIncidences ends A u).card ≤ 4) ∨
       (A.card ≤ 11 ∧ (∀ u, (quotientIncidences ends A u).card ≤ 6) ∧
         ∃ (v w : Q) (l r : E), v ≠ w ∧
           ((quotientIncidences ends A v).filter (fun e => c v e = l)).card = 3 ∧
           ((quotientIncidences ends A w).filter (fun e => c w e = r)).card = 3)) := by
  obtain ⟨A,hAF,c,hRef,hMin,hCases⟩ :=
    FourClassProfiles.exists_minimal_two_or_three_class_obstruction ends F label hOrder hLoop hEven hAdm hBad
  refine ⟨A,hAF,c,hRef,hMin,?_⟩
  rcases hCases with hFour | ⟨_,hDegree,v,l,hSize⟩
  · exact Or.inl hFour
  · have hLoopA (e : E) (he : e ∈ A) := hLoop e (hAF he)
    obtain ⟨w,hw,r,hr⟩ := hMin.exists_other_three_class hLoopA hOrder v l hSize
    exact Or.inr ⟨hMin.three_class_copy_count_le_eleven hLoopA hOrder v l hSize,
      hDegree,v,w,l,r,hw.symm,hSize,hr⟩

/-- Degree four is fully covered. Any obstruction on at most four
vertices reduces to the size-three case at two distinct vertices. -/
theorem exists_minimal_two_marked_vertices_obstruction {L : Type*}
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card) (hAdm : CutAdmissible ends label F)
    (hBad : ¬ HasCompatibleCircuitDecomposition ends label F) :
    ∃ A ⊆ F, ∃ c : Q → E → E, IncidenceRefines ends A c label ∧
      IsMinimalIncidenceCounterexample ends A c ∧
      8 ≤ A.card ∧ A.card ≤ 11 ∧ (∀ u, (quotientIncidences ends A u).card ≤ 6) ∧
      ∃ (v w : Q) (l r : E), v ≠ w ∧
        ((quotientIncidences ends A v).filter (fun e => c v e = l)).card = 3 ∧
        ((quotientIncidences ends A w).filter (fun e => c w e = r)).card = 3 := by
  obtain ⟨A,hAF,c,hRef,hMin,hCases⟩ :=
    exists_minimal_degree_four_or_two_marked_vertices ends F label hOrder hLoop hEven hAdm hBad
  refine ⟨A,hAF,c,hRef,hMin,?_⟩
  rcases hCases with hFour | hMarked
  · exact (hMin.2.2.1 (compatible_decomposition_of_order_le_four_of_degree_le_four
      ends c A hOrder (fun e he => hLoop e (hAF he)) hMin.1 hMin.2.1 hFour)).elim
  · obtain ⟨hUpper,hDegree,v,w,l,r,hNe,hv,hw⟩ := hMarked
    have hLower := (hMin.three_class_bounds_and_unmarked_digon
      (fun e he => hLoop e (hAF he)) hOrder v l hv).1
    exact ⟨hLower,hUpper,hDegree,v,w,l,r,hNe,hv,hw⟩

end OverfullWork.ChenShan
