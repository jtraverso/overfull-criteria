module

public import OverfullWork.ChenShanFanZhangShortestChain

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

section ChainBound

variable {Q E I L : Type*} [Fintype Q]
variable {ends : E → Q × Q} {label : Q → E → L}
variable {v : Q} {e : E} {C : I → Finset E} {special : I}

private theorem interior_root_notMem_in_chain_prefix
    (R : OrderedDischarge ends label v e C special) {t : AntiChainNode Q}
    (p : R.Path .source t) :
    letI := R.chainQuiver
    AntiChainNode.interior v ∉ p.vertices := by
  letI := R.chainQuiver
  induction p with
  | nil => simp
  | @cons a b p arrow ih =>
    rw [Quiver.Path.mem_vertices_cons]
    intro hh
    rcases hh with hp | he
    · exact ih hp
    · subst b
      have hStep : R.taggedStep arrow.val a (.interior v) := arrow.property
      cases a with
      | source => exact hStep.1 rfl
      | interior w => exact hStep.2.1 rfl
      | sink => exact hStep

private theorem special_mem_chain_tags (R : OrderedDischarge ends label v e C special) (p : R.Chain) :
    special ∈ R.tags p := by
  letI := R.chainQuiver
  cases p with
  | @cons a b q arrow =>
    have hStep : R.taggedStep arrow.val a .sink := arrow.property
    cases a with
    | source => exact hStep.elim
    | sink => exact hStep.elim
    | interior w =>
      change special ∈ R.tags q ++ [arrow.val]
      exact List.mem_append_right _ (List.mem_singleton.mpr hStep.1.symm)

private noncomputable def chainNodes (v : Q) : Finset (AntiChainNode Q) :=
  ((univ.erase v).image AntiChainNode.interior) ∪ {AntiChainNode.source,AntiChainNode.sink}

private theorem card_chainNodes_le (v : Q) :
    (chainNodes v).card ≤ Fintype.card Q - 1 + 2 := by
  unfold chainNodes
  refine (card_union_le _ _).trans_eq ?_
  rw [card_image_of_injective _ (@AntiChainNode.interior.inj Q),
    card_erase_of_mem (mem_univ v),card_univ,card_pair (by intro h; cases h)]

private theorem chain_vertices_subset (R : OrderedDischarge ends label v e C special) (p : R.Chain) :
    letI := R.chainQuiver
    p.vertices.toFinset ⊆ chainNodes v := by
  letI := R.chainQuiver
  have hNone := interior_root_notMem_in_chain_prefix R p
  intro t ht
  have ht' := List.mem_toFinset.mp ht
  cases t with
  | source => exact mem_union_right _ (mem_insert_self _ _)
  | sink => exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  | interior x =>
    have hne : x ≠ v := fun h => hNone (h ▸ ht')
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨hne,mem_univ _⟩,rfl⟩)

/-- A shortest chain has at most as many steps as the quotient has
vertices. Its interior excludes the root and has no repeated vertex. -/
theorem OrderedDischarge.shortest_chain_length_le_vertices
    (R : OrderedDischarge ends label v e C special) (p : R.Chain) :
    letI := R.chainQuiver
    (∀ q : R.Chain, p.length ≤ q.length) → p.length ≤ Fintype.card Q := by
  letI := R.chainQuiver
  intro hShortest
  have hp := (card_le_card (chain_vertices_subset R p)).trans (card_chainNodes_le v)
  rw [List.toFinset_card_of_nodup (R.shortest_chain_vertices_nodup p hShortest),Quiver.Path.vertices_length] at hp
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- A shortest chain attaining the order bound visits every nonroot vertex. -/
theorem OrderedDischarge.interior_mem_of_chain_length_eq_order
    (R : OrderedDischarge ends label v e C special) (p : R.Chain) :
    letI := R.chainQuiver
    (∀ q : R.Chain, p.length ≤ q.length) → p.length = Fintype.card Q →
      ∀ x ≠ v, AntiChainNode.interior x ∈ p.vertices := by
  letI := R.chainQuiver
  intro hShortest hLength x hx
  have hLe := card_chainNodes_le v
  have hPos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨v⟩
  have hCard := List.toFinset_card_of_nodup (R.shortest_chain_vertices_nodup p hShortest)
  rw [Quiver.Path.vertices_length,hLength] at hCard
  have hEq : p.vertices.toFinset = chainNodes v := by
    apply eq_of_subset_of_card_le (chain_vertices_subset R p)
    rw [hCard]
    omega
  apply List.mem_toFinset.mp
  rw [hEq]
  exact mem_union_left _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩,rfl⟩)

/-- A good block on a shortest chain of maximum possible length has only
the two ends of its step as active vertices. -/
theorem OrderedDischarge.good_block_card_le_two_of_chain_length_eq_order
    (R : OrderedDischarge ends label v e C special) (p : R.Chain) :
    letI := R.chainQuiver
    (∀ q : R.Chain, p.length ≤ q.length) → p.length = Fintype.card Q →
      ∀ i, R.ordinaryGood i → i ∈ R.tags p → (circuitVertices ends (C i)).card ≤ 2 := by
  letI := R.chainQuiver
  intro hShortest hLength i hi hTag
  obtain ⟨j,hj,hLookup⟩ := List.mem_iff_getElem.mp hTag
  have hj' := hj.trans_eq (R.tags_length p)
  have hStep := R.taggedStep_at p j hj'
  rw [hLookup] at hStep
  let node (x : Q) := if x = v then AntiChainNode.source else AntiChainNode.interior x
  have hInj : Function.Injective node := by
    intro a b he
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [node,ha,hb] at he
    · exact ha.trans hb.symm
    · exact he
  let S : Finset (AntiChainNode Q) := {p.vertices[j]'(by simp; omega),p.vertices[j+1]'(by simp; omega)}
  have hSub : (circuitVertices ends (C i)).image node ⊆ S := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    by_cases he : x = v
    · subst x
      have hz := R.shortest_good_step_through_root_is_first p hShortest j hj' i hi hStep hx
      simp [node,S,hz,Quiver.Path.getElem_vertices_zero]
    · obtain ⟨t,ht,hAt⟩ := List.mem_iff_getElem.mp
        (R.interior_mem_of_chain_length_eq_order p hShortest hLength x he)
      have ht' : t ≤ p.length := by rw [Quiver.Path.vertices_length] at ht; omega
      have htEnd := R.shortest_good_step_contains_only_ends p hShortest j hj' t ht' i x hi hStep hAt ⟨he,hx⟩
      rcases htEnd with rfl | rfl <;> simp [node,he,S,hAt]
  have hb := card_le_card hSub
  rw [card_image_of_injective _ hInj] at hb
  exact hb.trans card_le_two

/-- If all nondistinguished blocks are nonempty and compatible
before the discharge, a shortest chain uses every partition index.
This bounds the number of blocks by the length of the chain. -/
theorem IsMinimalIncidenceCounterexample.chain_block_count_le_length [Fintype I]
    {F : Finset E} {label' : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label')
    (R : OrderedDischarge ends label' v e C special) (p : R.Chain)
    (hLoop : ∀ x ∈ F, (ends x).1 ≠ (ends x).2)
    (hC : ∀ i, C i ⊆ F)
    (hEven : ∀ i w, Even (quotientIncidences ends (C i) w).card)
    (hConnected : ∀ i a b, (quotientIncidences ends (C i) a).Nonempty →
      (quotientIncidences ends (C i) b).Nonempty → (quotientCopySupport ends (C i)).Reachable a b)
    (hComp : ∀ i, RespectsIncidenceClasses ends (dischargeIncidence label' v e) (C i))
    (hCover : ∀ x ∈ F, ∃! i, x ∈ C i)
    (hCircuits : ∀ i, i = special ∨ meetsRestoredClass ends label' v e (C i) → IsQuotientCircuit ends (C i))
    (hNon : ∀ i, i ≠ special → (C i).Nonempty)
    (hOrdinary : ∀ i, i ≠ special → RespectsIncidenceClasses ends label' (C i)) :
    letI := R.chainQuiver
    Fintype.card I ≤ p.length := by
  letI := R.chainQuiver
  have hAll : (univ : Finset I) ⊆ (R.tags p).toFinset := by
    intro j _
    apply List.mem_toFinset.mpr
    by_cases he : j = special
    · subst j
      exact special_mem_chain_tags R p
    · exact R.mem_tags_of_minimal_counterexample p h hLoop hC hEven hConnected hComp hCover
        hCircuits j (fun hr => he hr.symm) (hNon j he) (hOrdinary j he)
  have hSize := (card_le_card hAll).trans (List.toFinset_card_le (R.tags p))
  rw [card_univ,R.tags_length] at hSize
  exact hSize

end ChainBound

/-- On a quotient of order m, a nontrivial class in a minimal
counterexample has size at most m. The r - 2 singly marked blocks,
the distinguished block and a good starting block are distinct. -/
theorem IsMinimalIncidenceCounterexample.restored_class_bound_and_saturation
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (x y : E) (hx : x ∈ quotientIncidences ends F v)
    (hy : y ∈ quotientIncidences ends F v) (hne : x ≠ y) (hEq : label v x = label v y) :
    let r := ((quotientIncidences ends F v).filter (fun e => label v e = label v x)).card
    r ≤ Fintype.card Q ∧
      (r = Fintype.card Q → 2 < r → ∀ w, (quotientIncidences ends F w).card = 2*r → w = v) := by
  intro r
  let T := (quotientIncidences ends F v).filter (fun e => label v e = label v x)
  obtain ⟨k,C,i,hC,hCover,hX,hTwo,hOrd,hCount,j,hji,hjVertex,hjEmpty⟩ :=
    h.discharge_circuit_counts hLoop v x y hx hy hne hEq
  have hSub (j : Fin k) : T ∩ C j ⊆ quotientIncidences ends (C j) v := by
    intro z hz
    obtain ⟨hzT,hzC⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨hzC,(mem_filter.mp (mem_filter.mp hzT).1).2⟩
  have hFull : T ∩ C i = quotientIncidences ends (C i) v := by
    have hNon : (quotientIncidences ends (C i) v).Nonempty := ⟨x,hSub i hX⟩
    apply eq_of_subset_of_card_le (hSub i)
    rw [(hC i).2.1.2.1 v hNon,hTwo]
  have hMarked (z : E) (hz : z ∈ quotientIncidences ends (C i) v) : label v z = label v x :=
    (mem_filter.mp (mem_inter.mp (show z ∈ T ∩ C i from hFull.symm ▸ hz)).1).2
  have hMarkedCircuit (j : Fin k)
      (_ : j = i ∨ meetsRestoredClass ends label v x (C j)) : IsQuotientCircuit ends (C j) :=
    (hC j).2.1
  have hSubF (j : Fin k) : C j ⊆ F := (hC j).1
  have hEven (j : Fin k) := (hC j).2.1.evenIncidences
  have hConn (j : Fin k) := (hC j).2.1.2.2
  have hComp (j : Fin k) := (hC j).2.2
  obtain ⟨R⟩ := exists_ordered_discharge hMarkedCircuit (fun j z hz => hLoop z (hSubF j hz))
    (hSub i hX) hMarked hOrd
  have hChain := (R.antiChain_iff_admissible F hLoop hSubF hEven hConn hComp hCover hMarkedCircuit).mpr h.2.1
  obtain ⟨p,hShortest⟩ := R.exists_shortest_chain hChain
  letI := R.chainQuiver
  have hkLength := h.chain_block_count_le_length R p hLoop hSubF hEven hConn hComp hCover hMarkedCircuit
    (fun a _ => (hC a).2.1.1) hOrd
  have hLength := R.shortest_chain_length_le_vertices p hShortest
  let B := (univ : Finset (Fin k)).filter (fun a => (T ∩ C a).card = 1)
  have hBi : i ∉ B := by
    intro hb
    have hOne : (T ∩ C i).card = 1 := (mem_filter.mp hb).2
    have hBoth : (T ∩ C i).card = 2 := hTwo
    omega
  have hBj : j ∉ B := by
    intro hb
    have hOne := (mem_filter.mp hb).2
    change (T ∩ C j).card = 1 at hOne
    rw [hjEmpty,card_empty] at hOne
    omega
  have hBi' : i ∉ insert j B := by simp [hji.symm,hBi]
  have hCard := card_le_card (subset_univ (insert i (insert j B)))
  rw [card_insert_of_notMem hBi',card_insert_of_notMem hBj,card_univ] at hCard
  simp only [Fintype.card_fin] at hCard
  have hCount' : B.card + 2 = T.card := hCount
  have hk' : k ≤ p.length := by simpa only [Fintype.card_fin] using hkLength
  change T.card ≤ Fintype.card Q ∧
    (T.card = Fintype.card Q → 2 < T.card → ∀ w, (quotientIncidences ends F w).card = 2*T.card → w = v)
  refine ⟨by omega,?_⟩
  intro hSize hSize₃ w hDeg
  change (quotientIncidences ends F w).card = 2*T.card at hDeg
  have hCardQ := hLength
  have hSize' : T.card = Fintype.card Q := hSize
  have hkEq : k = T.card := by omega
  have hSh (a : Fin k) : crossingCopies ends (C a) {w} = quotientIncidences ends (C a) w :=
    crossingCopies_singleton_eq_incident ends (C a) w (fun e he => hLoop e (hSubF a he))
  have hD := (circuit_partition_cut_counts ends F label C hSubF hCover {w} w (label v x)).1
  rw [crossingCopies_singleton_eq_incident ends F w hLoop] at hD
  simp only [hSh] at hD
  have hAll (a : Fin k) : w ∈ circuitVertices ends (C a) := by
    by_contra ha
    have hN : ¬ (quotientIncidences ends (C a) w).Nonempty :=
      fun he => ha (mem_filter.mpr ⟨mem_univ _,he⟩)
    have hz : (quotientIncidences ends (C a) w).card = 0 := by
      rw [not_nonempty_iff_eq_empty.mp hN,card_empty]
    let S := (univ : Finset (Fin k)).erase a
    have hS : S.card = k-1 := by simp [S,card_erase_of_mem (mem_univ a)]
    have hSum := sum_erase_add (univ : Finset (Fin k))
      (fun b => (quotientIncidences ends (C b) w).card) (mem_univ a)
    change (∑ b ∈ S, (quotientIncidences ends (C b) w).card) +
      (quotientIncidences ends (C a) w).card = _ at hSum
    have hBound : (∑ b ∈ S, (quotientIncidences ends (C b) w).card) ≤ S.card * 2 := by
      calc
        _ ≤ ∑ _b ∈ S, 2 := by
          apply sum_le_sum
          intro b _
          by_cases hb : (quotientIncidences ends (C b) w).Nonempty
          · rw [(hC b).2.1.2.1 w hb]
          · rw [not_nonempty_iff_eq_empty.mp hb,card_empty]
            decide
        _ = _ := by simp
    omega
  by_contra hNe
  have hGood : R.ordinaryGood j := by
    refine ⟨hji,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨hzI,hzL⟩ := mem_filter.mp hz
    obtain ⟨hzC,hzV⟩ := mem_filter.mp hzI
    have hzT : z ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨hSubF _ hzC,hzV⟩,hzL⟩
    have hMem : z ∈ T ∩ C j := mem_inter.mpr ⟨hzT,hzC⟩
    rw [hjEmpty] at hMem
    exact notMem_empty _ hMem
  have hJ := R.mem_tags_of_minimal_counterexample p h hLoop hSubF hEven hConn hComp hCover
    hMarkedCircuit j hji.symm (hC j).2.1.1 (hOrd j hji)
  obtain ⟨n,hn,hTag⟩ := List.mem_iff_getElem.mp hJ
  have hn' : n < p.length := hn.trans_eq (R.tags_length p)
  have hStep := R.taggedStep_at p n hn'
  rw [hTag] at hStep
  have hRoot : R.blockNode j .source := mem_filter.mpr ⟨mem_univ _,hjVertex⟩
  have hZero := R.shortest_good_step_through_root_is_first p hShortest n hn' j hGood hStep hRoot
  have hLast := R.shortest_good_step_meeting_finish_is_penultimate p hShortest n hn' j w hGood hStep
    ⟨hNe,hAll j⟩ ⟨hNe,hAll i⟩
  omega

theorem IsMinimalIncidenceCounterexample.nontrivial_class_le_vertices
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (r : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = r)).card) :
    ((quotientIncidences ends F v).filter (fun e => label v e = r)).card ≤ Fintype.card Q := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < _ from hr)
  obtain ⟨hxi,hxr⟩ := mem_filter.mp hx
  obtain ⟨hyi,hyr⟩ := mem_filter.mp hy
  simpa only [hxr] using (h.restored_class_bound_and_saturation hLoop v x y hxi hyi hne (hxr.trans hyr.symm)).1

/-- The small-quotient bound combines the general degree bound with
the maximum length of the shortest chain. -/
theorem IsMinimalIncidenceCounterexample.copy_count_le_order_mul_class
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (l : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = l)).card) :
    F.card ≤ Fintype.card Q * ((quotientIncidences ends F v).filter (fun e => label v e = l)).card := by
  let r := ((quotientIncidences ends F v).filter (fun e => label v e = l)).card
  have hAll := shore_incidence_count_eq ends F (univ : Finset Q) hLoop
  have hCut : crossingCopies ends F (univ : Finset Q) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e _ he
    simp [CopyCrosses] at he
  rw [hCut] at hAll
  simp only [mem_univ,true_and,filter_true,card_empty,add_zero] at hAll
  have hBound : (∑ q, (quotientIncidences ends F q).card) ≤ ∑ _q : Q, 2*r :=
    sum_le_sum (fun q _ => h.degree_le_twice_nontrivial_class hLoop v l hr q)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hBound
  have hForm : (∑ q, (quotientIncidences ends F q).card) ≤ 2 * (Fintype.card Q * r) := by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hBound
  change F.card ≤ Fintype.card Q * r
  omega

/-- The remaining nontrivial classes on a four-vertex quotient have
sizes two, three, or four, and at most sixteen original copies occur. -/
theorem IsMinimalIncidenceCounterexample.four_vertex_size_bounds
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (hOrder : Fintype.card Q ≤ 4)
    (v : Q) (l : E)
    (hr : 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = l)).card) :
    let r := ((quotientIncidences ends F v).filter (fun e => label v e = l)).card
    (r = 2 ∨ r = 3 ∨ r = 4) ∧ F.card ≤ 4*r ∧ (∀ w, (quotientIncidences ends F w).card ≤ 2*r) := by
  intro r
  have hSize : r ≤ 4 := (h.nontrivial_class_le_vertices hLoop v l hr).trans hOrder
  have hCopies : F.card ≤ Fintype.card Q * r := h.copy_count_le_order_mul_class hLoop v l hr
  have hLow : 2 ≤ r := hr
  exact ⟨by omega,hCopies.trans (Nat.mul_le_mul_right r hOrder),h.degree_le_twice_nontrivial_class hLoop v l hr⟩

/-- Any even loopless copy family with singleton incidence classes
partitions into compatible circuits. -/
theorem has_compatible_decomposition_of_singleton_classes
    {Q E L : Type*} [Fintype Q] (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hSingle : RespectsIncidenceClasses ends label F) :
    HasCompatibleCircuitDecomposition ends label F := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hNon : F.Nonempty
  · obtain ⟨C,hSub,hCircuit⟩ := exists_quotient_circuit_of_even ends F hNon hLoop hEven
    have hProper : F \ C ⊂ F := by
      obtain ⟨e,he⟩ := hCircuit.1
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun heq =>
        (mem_sdiff.mp (heq.symm ▸ hSub he)).2 he⟩
    have hMono (A : Finset E) (hAF : A ⊆ F) : RespectsIncidenceClasses ends label A := by
      intro v e f he hf hEq
      have hi : quotientIncidences ends A v ⊆ quotientIncidences ends F v := filter_subset_filter _ hAF
      exact hSingle v e f (hi he) (hi hf) hEq
    obtain ⟨k,D,hD,hCover⟩ := ih (F \ C) hProper
      (fun e he => hLoop e (mem_sdiff.mp he).1)
      (even_sdiff_compatible_circuit ends F C hSub hEven hCircuit) (hMono _ sdiff_subset)
    exact prepend_compatible_circuit ends label F C hSub hCircuit (hMono _ hSub) k D hD hCover
  · have hEmpty : F = ∅ := not_nonempty_iff_eq_empty.mp hNon
    exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun e he => (notMem_empty _ (hEmpty ▸ he)).elim⟩

/-- The nontrivial class needed to start Fan–Zhang's discharge exists
in every loopless minimal counterexample. -/
theorem IsMinimalIncidenceCounterexample.exists_nontrivial_class
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    ∃ v r, 2 ≤ ((quotientIncidences ends F v).filter (fun e => label v e = r)).card := by
  have hn : ¬ RespectsIncidenceClasses ends label F :=
    fun hc => h.2.2.1 (has_compatible_decomposition_of_singleton_classes ends label F hLoop h.1 hc)
  unfold RespectsIncidenceClasses at hn
  push Not at hn
  obtain ⟨v,x,y,hx,hy,hEq,hne⟩ := hn
  refine ⟨v,label v x,?_⟩
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,y,mem_filter.mpr ⟨hy,hEq.symm⟩,hne⟩

/-- A size-four class on a quotient of order at most four can occur
at only one vertex of a minimal counterexample. There are at most
thirteen original copies in this case. -/
theorem IsMinimalIncidenceCounterexample.four_class_copy_count_le_thirteen
    {Q E : Type*} [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) (hOrder : Fintype.card Q ≤ 4)
    (v : Q) (r : E)
    (hr : ((quotientIncidences ends F v).filter (fun e => label v e = r)).card = 4) :
    F.card ≤ 13 ∧ ∀ w s, 2 ≤ ((quotientIncidences ends F w).filter (fun e => label w e = s)).card → w = v := by
  let P := (quotientIncidences ends F v).filter (fun e => label v e = r)
  have hP : P.card = 4 := hr
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨hxi,hxr⟩ := mem_filter.mp hx
  obtain ⟨hyi,hyr⟩ := mem_filter.mp hy
  have hSat := h.restored_class_bound_and_saturation hLoop v x y hxi hyi hne (hxr.trans hyr.symm)
  simp only [hxr,hr] at hSat
  have hOrderEq : Fintype.card Q = 4 := by omega
  have hUnique (w : Q) (hw : (quotientIncidences ends F w).card = 8) : w = v :=
    hSat.2 hOrderEq.symm (by decide) w hw
  have hUpper (w : Q) : (quotientIncidences ends F w).card ≤ 8 := by
    simpa only [hr] using h.degree_le_twice_nontrivial_class hLoop v r (by omega) w
  have hLower (w : Q) (s : E) :
      2 * ((quotientIncidences ends F w).filter (fun e => label w e = s)).card ≤
        (quotientIncidences ends F w).card := by
    have hh := h.2.1 {w} w s
    unfold classCutCopies at hh
    rw [crossingCopies_singleton_eq_incident ends F w hLoop] at hh
    have he : quotientIncidences ends (quotientIncidences ends F w) w = quotientIncidences ends F w :=
      filter_eq_self.mpr (fun _ he => (mem_filter.mp he).2)
    simpa only [he] using hh
  have hNontrivial (w : Q) (s : E)
      (hs : 2 ≤ ((quotientIncidences ends F w).filter (fun e => label w e = s)).card) : w = v := by
    have heq := h.nontrivial_class_sizes_equal hLoop v w r s (by omega) hs
    have hlo := hLower w s
    have hhi := hUpper w
    apply hUnique
    omega
  have hOther (w : Q) (hw : w ≠ v) : (quotientIncidences ends F w).card ≤ 6 := by
    have hl := hUpper w
    have he := Nat.even_iff.mp (h.1 w)
    by_contra hn
    exact hw (hUnique w (by omega))
  let S := (univ : Finset Q).erase v
  have hS : S.card = 3 := by
    rw [show S = (univ : Finset Q).erase v from rfl,card_erase_of_mem (mem_univ _),card_univ,hOrderEq]
  have hBound : (∑ w ∈ S, (quotientIncidences ends F w).card) ≤ 18 := by
    calc
      _ ≤ ∑ _w ∈ S, 6 := sum_le_sum (fun w hw => hOther w (mem_erase.mp hw).1)
      _ = 18 := by simp [hS]
  have hAll := shore_incidence_count_eq ends F (univ : Finset Q) hLoop
  have hCut : crossingCopies ends F (univ : Finset Q) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e _ he
    simp [CopyCrosses] at he
  rw [hCut] at hAll
  simp only [mem_univ,true_and,filter_true,card_empty,add_zero] at hAll
  have hSum := sum_erase_add (univ : Finset Q)
    (fun w => (quotientIncidences ends F w).card) (mem_univ v)
  change (∑ w ∈ S, (quotientIncidences ends F w).card) + (quotientIncidences ends F v).card = _ at hSum
  have hV := hUpper v
  exact ⟨by omega,hNontrivial⟩

/-- Reduction to bounded minimal obstructions for the quotient of
order at most four. The two cases beyond degree four have at most
twelve and thirteen copies, respectively. -/
theorem exists_bounded_minimal_four_quotient_obstruction
    {Q E L : Type*} [Fintype Q] (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card) (hAdm : CutAdmissible ends label F)
    (hBad : ¬ HasCompatibleCircuitDecomposition ends label F) :
    ∃ A ⊆ F, ∃ c : Q → E → E, IncidenceRefines ends A c label ∧
      IsMinimalIncidenceCounterexample ends A c ∧
      ((∀ w, (quotientIncidences ends A w).card ≤ 4) ∨
       (A.card ≤ 12 ∧ ∀ w, (quotientIncidences ends A w).card ≤ 6) ∨
       (A.card ≤ 13 ∧ ∃ v, ∀ w l, 2 ≤ ((quotientIncidences ends A w).filter (fun e => c w e = l)).card →
          w = v)) := by
  obtain ⟨A,hAF,c,hRef,hMin⟩ := exists_minimal_incidence_counterexample ends F label hEven hAdm hBad
  have hLoopA (e : E) (he : e ∈ A) := hLoop e (hAF he)
  obtain ⟨v,l,hr⟩ := hMin.exists_nontrivial_class hLoopA
  obtain ⟨hSize,hCopies,hDegree⟩ := hMin.four_vertex_size_bounds hLoopA hOrder v l hr
  refine ⟨A,hAF,c,hRef,hMin,?_⟩
  rcases hSize with h₂ | h₃ | h₄
  · exact Or.inl (hMin.degree_le_four_of_class_size_two hLoopA v l h₂)
  · right
    left
    rw [h₃] at hCopies hDegree
    exact ⟨hCopies,hDegree⟩
  · obtain ⟨hC,hV⟩ := hMin.four_class_copy_count_le_thirteen hLoopA hOrder v l h₄
    exact Or.inr (Or.inr ⟨hC,v,hV⟩)

end OverfullWork.ChenShan
