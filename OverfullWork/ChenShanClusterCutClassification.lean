module

public import OverfullWork.ChenShanMatchingCutFailure
public import OverfullWork.ChenShanBoundaryCutGeometry

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical symmDiff

variable {V : Type*} [Fintype V]

private theorem crossing_incidence_le_add_flips (G : MultiGraph V)
    (hSimple : ∀ e, G.mult e ≤ 1) (S W : Finset V) (v : V) (hv : v ∉ W) :
    crossingIncidence G (S ∆ W) v ≤ crossingIncidence G S v + W.card := by
  let A : Finset V := if v ∈ S then Sᶜ else S
  let B : Finset V := if v ∈ S ∆ W then (S ∆ W)ᶜ else S ∆ W
  have hvS : v ∈ S ∆ W ↔ v ∈ S := by simp [mem_symmDiff,hv]
  have hBA : B \ W ⊆ A := by
    intro y hy
    obtain ⟨hyB,hyW⟩ := mem_sdiff.mp hy
    have hyS : y ∈ S ∆ W ↔ y ∈ S := by simp [mem_symmDiff,hyW]
    by_cases h : v ∈ S
    · simpa only [A,B,hvS,h,ite_true,mem_compl,hyS] using hyB
    · simpa only [A,B,hvS,h,ite_false,hyS] using hyB
  have hJoin : B ⊆ A ∪ W := by
    intro y hy
    by_cases hyW : y ∈ W
    · exact mem_union_right _ hyW
    · exact mem_union_left _ (hBA (mem_sdiff.mpr ⟨hy,hyW⟩))
  let f (y : V) := G.mult s(v,y)
  change ∑ y ∈ B, f y ≤ (∑ y ∈ A, f y) + W.card
  calc
    _ ≤ ∑ y ∈ A ∪ W, f y := sum_le_sum_of_subset_of_nonneg hJoin (fun _ _ _ => Nat.zero_le _)
    _ = (∑ y ∈ A, f y) + ∑ y ∈ W \ A, f y := by
      calc
        _ = ∑ y ∈ (W \ A) ∪ A, f y := by rw [sdiff_union_self_eq_union,union_comm]
        _ = _ := by rw [sum_union disjoint_sdiff_self_left,add_comm]
    _ ≤ (∑ y ∈ A, f y) + W.card := by
      apply Nat.add_le_add_left
      exact (sum_le_sum (g := fun _ => 1) (fun y _ => hSimple s(v,y))).trans
        (by simpa using card_le_card (sdiff_subset : W \ A ⊆ W))

omit [Fintype V] in
private theorem toggle_symmDiff_insert (S W : Finset V) (v : V) (hv : v ∉ W) :
    toggleCutVertex (S ∆ W) v = S ∆ insert v W := by
  ext x
  by_cases hx : x = v
  · subst x
    by_cases h : v ∈ S <;> simp [toggleCutVertex,mem_symmDiff,h,hv]
  · by_cases h : v ∈ S ∆ W <;> simp [toggleCutVertex,h,mem_symmDiff,hx]

omit [Fintype V] in
private theorem symmDiff_empty_finset (S : Finset V) : S ∆ (∅ : Finset V) = S := by
  ext v
  simp [mem_symmDiff]

/-- A lower bound for changing several vertices of a cut in a
simple regular graph, as used in the classification in Lemma 5.23. -/
theorem cut_after_small_vertex_changes (G : MultiGraph V) (h : ℕ)
    (hReg : G.IsRegularOfDegree h) (hSimple : ∀ e, G.mult e ≤ 1)
    (S W : Finset V) :
    G.cutSize S + W.card * h ≤ G.cutSize (S ∆ W) +
      2 * (∑ v ∈ W, crossingIncidence G S v) + W.card * (W.card - 1) := by
  induction W using Finset.induction_on with
  | empty => simp [symmDiff]
  | @insert v W hv ih =>
    have hInc := crossing_incidence_le_add_flips G hSimple S W v hv
    have hRegToggle := toggle_cut_identity G hReg (S ∆ W) v
    rw [toggle_symmDiff_insert S W v hv] at hRegToggle
    rw [card_insert_of_notMem hv,sum_insert hv,Nat.add_mul,one_mul]
    have hTri : (W.card + 1) * (W.card + 1 - 1) = W.card * (W.card - 1) + 2 * W.card := by
      generalize W.card = m
      cases m with
      | zero => decide
      | succ n =>
        rw [Nat.add_sub_cancel,Nat.succ_sub_one]
        ring
    rw [hTri]
    omega

/-- If all moved vertices have small incidence across the original
cut, a cut of order at most `h+b` can have moved at most one of them. -/
theorem small_cut_at_most_one_vertex_change (G : MultiGraph V) (h b t : ℕ)
    (hReg : G.IsRegularOfDegree h) (hSimple : ∀ e, G.mult e ≤ 1) (hh : 0 < h)
    (hb : 10 * b ≤ h) (ht : 10 * t ≤ h) (S W : Finset V)
    (hW : W.card ≤ t + 1) (hCross : ∀ v ∈ W, 20 * crossingIncidence G S v ≤ h)
    (hCut : G.cutSize (S ∆ W) ≤ h + b) : W.card ≤ 1 := by
  have hMove := cut_after_small_vertex_changes G h hReg hSimple S W
  have hS : 20 * (∑ v ∈ W, crossingIncidence G S v) ≤ W.card * h := by
    rw [mul_sum]
    exact (sum_le_sum hCross).trans (by simp)
  have hM : 10 * (W.card * (W.card - 1)) ≤ W.card * h := by
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_left 10 (by omega : W.card - 1 ≤ t)).trans ht
  have hPos : 1 ≤ h := hh
  by_contra! hn
  have hTwo := Nat.mul_le_mul_right h (show 2 ≤ W.card by omega)
  omega

/-- A cut formed from whole clusters and an arbitrary selection of
the marked vertices. A vertex is marked when its group is `none`. -/
noncomputable def clusterCutUnion {J : Type*} (group : V → Option J)
    (A : Finset J) (B : Finset V) : Finset V :=
  (univ.filter fun v => ∃ j ∈ A, group v = some j) ∪ B

/-- The finite family tested when sampling the perfect matching. -/
noncomputable def clusterCutTests {J : Type*} [Fintype J] (group : V → Option J) :
    Finset (Finset V) :=
  ((univ : Finset J).powerset ×ˢ (univ.filter (fun v => group v = none)).powerset).image
    (fun p => clusterCutUnion group p.1 p.2)

theorem cluster_cut_tests_card {J : Type*} [Fintype J] (group : V → Option J) :
    (clusterCutTests group).card ≤ 2 ^ (Fintype.card J + (univ.filter fun v => group v = none).card) := by
  unfold clusterCutTests
  exact card_image_le.trans_eq (by rw [card_product,card_powerset,card_powerset,card_univ,pow_add])

/-- The larger shore of a core, with ties assigned to the given cut. -/
def coreMajorityIn (U X : Finset V) : Prop := (U \ X).card ≤ (U ∩ X).card

/-- Vertices on the smaller shore, according to the same tie rule. -/
noncomputable def coreMinority (U X : Finset V) : Finset V :=
  if coreMajorityIn U X then U \ X else U ∩ X

theorem core_minority_card (U X : Finset V) :
    (coreMinority U X).card =
      min (ordinaryCoreShore U X).card (ordinaryCoreShore U X)ᶜ.card := by
  rw [ordinary_core_shore_card,ordinary_core_shore_compl_card]
  by_cases hm : coreMajorityIn U X
  · have hLe : (U \ X).card ≤ (U ∩ X).card := hm
    rw [min_eq_right hLe]
    simp [coreMinority,hm]
  · have hLe : (U ∩ X).card ≤ (U \ X).card := le_of_not_ge hm
    rw [min_eq_left hLe]
    simp [coreMinority,hm]

set_option maxHeartbeats 750000 in
/-- If a small cut does not separate the larger shores of two
cores in a group, it is a whole-cluster cut or one vertex away
from a whole-cluster cut. The single-core-shore input is Lemma 3.17. -/
theorem small_odd_cut_mem_cluster_tests {I J : Type*} [Fintype J]
    (G : MultiGraph V) (h b t : ℕ) (hReg : G.IsRegularOfDegree h)
    (hSimple : ∀ e, G.mult e ≤ 1) (hh : 0 < h) (hb : 10 * b ≤ h) (ht : 10 * t ≤ h)
    (group : V → Option J) (cores : Finset I) (U : I → Finset V) (index : I → J)
    (hGroup : ∀ i ∈ cores, ∀ v ∈ U i, group v = some (index i))
    (hExc : (cores.biUnion U)ᶜ.card ≤ t)
    (hCross : ∀ Y ∈ clusterCutTests group, ∀ v, group v ≠ none →
      20 * crossingIncidence G Y v ≤ h)
    (X : Finset V) (hOdd : Odd X.card) (hCut : G.cutSize X ≤ h + b)
    (hNear : (∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hAgree : ∀ i ∈ cores, ∀ j ∈ cores, index i = index j →
      (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X)) :
    X ∈ clusterCutTests group ∨
      ∃ Y ∈ clusterCutTests group, Even Y.card ∧ ∃ v, X = toggleCutVertex Y v := by
  let A : Finset J := univ.filter (fun j => ∃ i ∈ cores, index i = j ∧ coreMajorityIn (U i) X)
  let B := X.filter (fun v => group v = none)
  let Y := clusterCutUnion group A B
  have hY : Y ∈ clusterCutTests group := by
    apply mem_image.mpr
    exact ⟨(A,B),mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_powerset.mpr (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)⟩,rfl⟩
  have hMarked (v : V) (hv : group v = none) : v ∈ Y ↔ v ∈ X := by
    simp [Y,clusterCutUnion,B,hv]
  have hCore (i : I) (hi : i ∈ cores) (v : V) (hv : v ∈ U i) :
      v ∈ Y ↔ coreMajorityIn (U i) X := by
    have hg := hGroup i hi v hv
    simp only [Y,clusterCutUnion,A,B,mem_union,mem_filter,mem_univ,true_and,hg,Option.some.injEq,
      reduceCtorEq,and_false,or_false]
    constructor
    · rintro ⟨j,⟨k,hk,hkj,hChoice⟩,hij⟩
      exact (hAgree k hk i hi (hkj.trans hij.symm)).mp hChoice
    · intro hm
      exact ⟨index i,⟨i,hi,rfl,hm⟩,rfl⟩
  let W := X ∆ Y
  let small (i : I) := coreMinority (U i) X
  have hSub : W ⊆ cores.biUnion small ∪ (cores.biUnion U)ᶜ := by
    intro v hv
    by_cases hV : v ∈ cores.biUnion U
    · obtain ⟨i,hi,hvU⟩ := mem_biUnion.mp hV
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨i,hi,?_⟩
      have hf := (hCore i hi v hvU)
      change v ∈ X ∆ Y at hv
      by_cases hm : coreMajorityIn (U i) X
      · have hvY := hf.mpr hm
        simp [mem_symmDiff,hvY] at hv
        simp [small,coreMinority,hm,hvU,hv]
      · have hvY : v ∉ Y := fun h => hm (hf.mp h)
        simp [mem_symmDiff,hvY] at hv
        simp [small,coreMinority,hm,hvU,hv]
    · exact mem_union_right _ (mem_compl.mpr hV)
  have hSmall : (cores.biUnion small).card ≤ 1 := by
    apply card_biUnion_le.trans
    simpa only [small,core_minority_card] using hNear
  have hCount : W.card ≤ t + 1 := by
    have hh := (card_le_card hSub).trans (card_union_le _ _)
    omega
  have hUnmarked (v : V) (hv : v ∈ W) : group v ≠ none := by
    intro hg
    have hf := hMarked v hg
    change v ∈ X ∆ Y at hv
    rw [mem_symmDiff] at hv
    tauto
  have hXY : Y ∆ W = X := by
    ext v
    simp only [W,mem_symmDiff]
    tauto
  have hOne := small_cut_at_most_one_vertex_change G h b t hReg hSimple hh hb ht Y W hCount
    (fun v hv => hCross Y hY v (hUnmarked v hv)) (hXY.symm ▸ hCut)
  by_cases hEmpty : W.card = 0
  · have hh := card_eq_zero.mp hEmpty
    rw [hh,symmDiff_empty_finset] at hXY
    exact Or.inl (hXY ▸ hY)
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show W.card = 1 by omega)
    have hFlip := toggle_symmDiff_insert Y ∅ v (by simp)
    rw [symmDiff_empty_finset] at hFlip
    change toggleCutVertex Y v = Y ∆ ({v} : Finset V) at hFlip
    have hEq : X = toggleCutVertex Y v := by
      rw [hFlip,← hv,hXY]
    have hEven : Even Y.card := by
      by_contra! hNot
      have ho := Nat.not_even_iff_odd.mp hNot
      rw [hEq,toggleCutVertex] at hOdd
      by_cases hvY : v ∈ Y
      · rw [ite_eq_left hvY,card_erase_of_mem hvY,Nat.odd_iff] at hOdd
        rw [Nat.odd_iff] at ho
        omega
      · rw [ite_eq_right hvY,card_insert_of_notMem hvY,Nat.odd_iff] at hOdd
        rw [Nat.odd_iff] at ho
        omega
    exact Or.inr ⟨Y,hY,hEven,v,hEq⟩

/-- Apply Lemma 3.17 directly to the ordinary spanning graphs
before testing the resulting whole-cluster cuts. -/
theorem small_odd_cut_mem_cluster_tests_of_robust_cores {I J : Type*} [Fintype J]
    (G : MultiGraph V) (h a b t : ℕ) (hReg : G.IsRegularOfDegree h)
    (hSimple : ∀ e, G.mult e ≤ 1) (hh : 0 < h) (ha : 10 * a ≤ h)
    (hb : 10 * b ≤ h) (ht : 10 * t ≤ h)
    (group : V → Option J) (cores : Finset I) (U : I → Finset V) (index : I → J)
    (hGroup : ∀ i ∈ cores, ∀ v ∈ U i, group v = some (index i))
    (hExc : (cores.biUnion U)ᶜ.card ≤ t)
    (hCross : ∀ Y ∈ clusterCutTests group, ∀ v, group v ≠ none →
      20 * crossingIncidence G Y v ≤ h)
    (Q : ∀ i, SimpleGraph ↥(U i))
    (hDis : ∀ i ∈ cores, ∀ j ∈ cores, i ≠ j → Disjoint (U i) (U j))
    (hQ : ∀ i ∈ cores, Q i ≤ G.supportGraph.induce (U i : Set V))
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1 / 2)
    (hMin : ∀ i ∈ cores, ∀ v, h - a ≤ (Q i).degree v)
    (hExp : ∀ i ∈ cores, KLOS.ExpandsInside (Q i) ν τ univ)
    (hRange : ∀ i ∈ cores, τ * (U i).card ≤ (h : ℝ) / 10)
    (hScale : ∀ i ∈ cores, (h : ℝ) + b < (ν * (U i).card)^2)
    (X : Finset V) (hOdd : Odd X.card) (hCut : G.cutSize X ≤ h + b)
    (hAgree : ∀ i ∈ cores, ∀ j ∈ cores, index i = index j →
      (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X)) :
    X ∈ clusterCutTests group ∨
      ∃ Y ∈ clusterCutTests group, Even Y.card ∧ ∃ v, X = toggleCutVertex Y v :=
  small_odd_cut_mem_cluster_tests G h b t hReg hSimple hh hb ht group cores U index hGroup
    hExc hCross X hOdd hCut
    (ordinary_core_cut_localization G cores U Q hDis hQ h a b hh ha hb ν τ hν hτ
      hMin hExp hRange hScale X hCut) hAgree

/-- The exterior edges of a matching are those that do not lie
entirely in one of the specified ordinary cores. -/
noncomputable def matchingExteriorEdges {I : Type*} (M : SimpleGraph V) (cores : Finset I)
    (U : I → Finset V) : Finset (Sym2 V) :=
  M.edgeFinset.filter (fun e => ¬ ∃ i ∈ cores, ∀ v ∈ e, v ∈ U i)

/-- A matching can cross through an ordinary core only by meeting
its smaller shore. If the smaller shores contain at most one
vertex altogether, there is at most one internal crossing edge. -/
theorem matching_cut_le_exterior_add_small_shores {I : Type*} (M : SimpleGraph V)
    (hM : ∀ v, M.degree v ≤ 1) (cores : Finset I) (U : I → Finset V) (X : Finset V) :
    (ofSimpleGraph M).cutSize X ≤ (matchingExteriorEdges M cores U).card +
      ∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card := by
  let W := cores.biUnion (fun i => coreMinority (U i) X)
  let Z := matchingExteriorEdges M cores U
  let E := W.biUnion (fun v => M.incidenceFinset v)
  have hSub : M.edgeFinset.filter (boundaryCrosses X) ⊆ Z ∪ E := by
    intro e he
    obtain ⟨hEdge,⟨⟨x,hxe,hx⟩,⟨y,hye,hy⟩⟩⟩ := mem_filter.mp he
    by_cases h : ∃ i ∈ cores, ∀ v ∈ e, v ∈ U i
    · obtain ⟨i,hi,hU⟩ := h
      have hFrom (v : V) (hv : v ∈ e) (hvW : v ∈ coreMinority (U i) X) : e ∈ E := by
        refine mem_biUnion.mpr ⟨v,mem_biUnion.mpr ⟨i,hi,hvW⟩,?_⟩
        exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp hEdge,hv⟩
      apply mem_union_right
      by_cases hm : coreMajorityIn (U i) X
      · exact hFrom y hye (by simp [coreMinority,hm,hU y hye,hy])
      · exact hFrom x hxe (by simp [coreMinority,hm,hU x hxe,hx])
    · exact mem_union_left _ (mem_filter.mpr ⟨hEdge,h⟩)
  have hE : E.card ≤ W.card := calc
    _ ≤ ∑ v ∈ W, (M.incidenceFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ W, 1 := sum_le_sum (fun v _ => (card_incidenceFinset_eq_degree M v).trans_le (hM v))
    _ = _ := by simp
  have hW : W.card ≤ ∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card
      (ordinaryCoreShore (U i) X)ᶜ.card := by
    apply card_biUnion_le.trans
    simp only [core_minority_card,le_refl]
  rw [← boundary_matching_cut_eq]
  exact (card_le_card hSub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (hE.trans hW) _))

/-- A tested cut puts every unmarked vertex of a group on the
same side. Its crossing incidence is bounded by the incidence to
other groups and marked vertices together. -/
theorem cluster_cut_incidence_le_group_boundary {J : Type*} [Fintype J]
    (G : MultiGraph V) (group : V → Option J) (S : Finset V) (hS : S ∈ clusterCutTests group)
    (v : V) (hv : group v ≠ none) :
    crossingIncidence G S v ≤
      ∑ w ∈ univ.filter (fun w => group w ≠ group v), G.mult s(v,w) := by
  obtain ⟨⟨A,B⟩,hAB,rfl⟩ := mem_image.mp hS
  obtain ⟨_,hB⟩ := mem_product.mp hAB
  have hMark : B ⊆ univ.filter (fun w => group w = none) := mem_powerset.mp hB
  have hSame (w : V) (hw : group w = group v) : w ∈ clusterCutUnion group A B ↔ v ∈ clusterCutUnion group A B := by
    have hNotBv : v ∉ B := fun h => hv (mem_filter.mp (hMark h)).2
    have hNotBw : w ∉ B := fun h => hv (hw ▸ (mem_filter.mp (hMark h)).2)
    simp [clusterCutUnion,hNotBv,hNotBw,hw]
  unfold crossingIncidence
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro w hw
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun he => ?_⟩
  by_cases h : v ∈ clusterCutUnion group A B
  · rw [ite_eq_left h] at hw
    exact (mem_compl.mp hw) ((hSame w he).mpr h)
  · rw [ite_eq_right h] at hw
    exact h ((hSame w he).mp hw)

set_option maxHeartbeats 800000 in
/-- The original-cut classification and the residual crossing
bound together turn the sampled cut tests into all odd-cut
inequalities after a matching replacement. -/
theorem cluster_cut_replacement_preserves_odd_cuts {I J : Type*} [Fintype J]
    (G : MultiGraph V) (M N : SimpleGraph V) (h b t : ℕ) (hh : 0 < h)
    (hReg : G.IsRegularOfDegree h) (hSimple : ∀ e, G.mult e ≤ 1) (hb : 10 * b ≤ h) (ht : 10 * t ≤ h)
    (group : V → Option J) (cores : Finset I) (U : I → Finset V) (index : I → J)
    (hGroup : ∀ i ∈ cores, ∀ v ∈ U i, group v = some (index i))
    (hExc : (cores.biUnion U)ᶜ.card ≤ t)
    (hBoundary : ∀ v, group v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => group w ≠ group v), G.mult s(v,w)) ≤ h)
    (hLocal : ∀ X : Finset V, Odd X.card → G.cutSize X ≤ h + b →
      (∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hAgree : ∀ X : Finset V, Odd X.card → G.cutSize X ≤ h + b →
      ∀ i ∈ cores, ∀ j ∈ cores, index i = index j →
        (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X))
    (hLocalResidual : ∀ X : Finset V, Odd X.card →
      (G.subtractCopies (ofSimpleGraph N)).cutSize X < h - 1 →
      (∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hExterior : (matchingExteriorEdges N cores U).card + 1 ≤ b)
    (hM : (ofSimpleGraph M).IsRegularOfDegree 1) (hN : (ofSimpleGraph N).IsRegularOfDegree 1)
    (hSubM : ∀ e, (ofSimpleGraph M).mult e ≤ G.mult e)
    (hSubN : ∀ e, (ofSimpleGraph N).mult e ≤ G.mult e)
    (hKeep : ∀ S ∈ clusterCutTests group, ∀ x ∈ S, ∀ y ∉ S,
      (ofSimpleGraph M).mult s(x,y) = (ofSimpleGraph N).mult s(x,y))
    (hSafe : ∀ S ∈ clusterCutTests group,
      (Odd S.card → h - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize S) ∧
      (Even S.card → ∀ v, h - 1 ≤ (G.subtractCopies (ofSimpleGraph M)).cutSize (toggleCutVertex S v))) :
    ∀ X : Finset V, Odd X.card → h - 1 ≤ (G.subtractCopies (ofSimpleGraph N)).cutSize X := by
  apply matching_replacement_preserves_odd_cuts_of_small_cut_tests G M N h b hh
    (clusterCutTests group) hM hN hSubM hSubN hKeep hSafe
  · intro X hOdd hCut
    refine small_odd_cut_mem_cluster_tests G h b t hReg hSimple hh hb ht group cores U index
      hGroup hExc ?_ X hOdd hCut (hLocal X hOdd hCut) (hAgree X hOdd hCut)
    intro S hS v hv
    exact (Nat.mul_le_mul_left 20 (cluster_cut_incidence_le_group_boundary G group S hS v hv)).trans
      (hBoundary v hv)
  · intro X hOdd hCut
    have hOne (v : V) : N.degree v ≤ 1 := by
      rw [← degree_ofSimpleGraph N]
      exact (hN v).le
    exact (matching_cut_le_exterior_add_small_shores N hOne cores U X).trans
      ((Nat.add_le_add_left (hLocalResidual X hOdd hCut) _).trans hExterior)

end OverfullWork.ChenShan
