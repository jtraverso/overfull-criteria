module

public import OverfullWork.ChenShanOrdinaryBoundaryPacking
public import OverfullWork.ChenShanBoundaryResidualCoreDegree
public import OverfullWork.ChenShanOrdinaryPatternResidual
public import OverfullWork.ChenShanOrdinaryCoreCutLocalization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

variable {V I C : Type*} [Fintype V] [Fintype I]

noncomputable local instance (priority := high) ordinaryCompletionCopyDecidableEq (g : MultiGraph V) :
    DecidableEq (Copies g) := Classical.decEq _

omit [Fintype V] in
/-- Completion inside pairwise disjoint cores extends the exterior colors
to edge-disjoint perfect matchings. The core edges never cross a whole cut. -/
theorem ordinary_boundary_glue (g : MultiGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (F : C → Finset (Copies g)) (J : I → C → Finset (Copies g))
    (hExterior : ∀ c e, e ∈ F c → ∀ i, ¬ ((ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i))
    (hMatch : ∀ c v, (quotientIncidences (ends g) (F c) v).card ≤ 1)
    (hExceptional : ∀ c v, v ∉ univ.biUnion U → (quotientIncidences (ends g) (F c) v).Nonempty)
    (hFDis : Pairwise fun c c' => Disjoint (F c) (F c'))
    (hWithin : ∀ i c e, e ∈ J i c → (ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i)
    (hDegree : ∀ i c (v : ↥(U i)), (quotientIncidences (ends g) (J i c) v.val).card =
      if ∃ e ∈ F c, Incident (ends g) e v.val then 0 else 1)
    (hJDis : ∀ i, Pairwise fun c c' => Disjoint (J i c) (J i c')) :
    let complete (c : C) := F c ∪ univ.biUnion (fun i => J i c)
    (∀ c v, (quotientIncidences (ends g) (complete c) v).card = 1) ∧
    (Pairwise fun c c' => Disjoint (complete c) (complete c')) ∧
    ∀ (c : C) (S : Finset V), (∀ i v w, v ∈ U i → w ∈ U i → (v ∈ S ↔ w ∈ S)) →
      crossingCopies (ends g) (complete c) S = crossingCopies (ends g) (F c) S := by
  intro complete
  let inner (c : C) := univ.biUnion (fun i => J i c)
  have hFJ (c c' : C) : Disjoint (F c) (inner c') := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact hExterior c e he i (hWithin i c' e hi)
  have hJJ (i j : I) (c c' : C) (hne : i ≠ j) : Disjoint (J i c) (J j c') := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact Finset.disjoint_left.mp (hDis hne) (hWithin i c e he).1 (hWithin j c' e hf).1
  have hInc (c : C) (v : V) :
      quotientIncidences (ends g) (complete c) v =
        quotientIncidences (ends g) (F c) v ∪ quotientIncidences (ends g) (inner c) v := by
    ext e
    simp only [complete,inner,quotientIncidences,mem_filter,mem_union]
    tauto
  have hIncDis (c : C) (v : V) :
      Disjoint (quotientIncidences (ends g) (F c) v) (quotientIncidences (ends g) (inner c) v) :=
    (hFJ c c).mono (filter_subset _ _) (filter_subset _ _)
  have hIncInner (i : I) (c : C) (v : V) (hv : v ∈ U i) :
      quotientIncidences (ends g) (inner c) v = quotientIncidences (ends g) (J i c) v := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      have hvj : v ∈ U j :=
        hi.elim (fun h => h ▸ (hWithin j c e hj).1) (fun h => h ▸ (hWithin j c e hj).2)
      have heq : j = i := by
        by_contra hn
        exact Finset.disjoint_left.mp (hDis hn) hvj hv
      exact mem_filter.mpr ⟨heq ▸ hj,hi⟩
    · intro he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,he⟩,hi⟩
  have hIncEmpty (c : C) (v : V) (hv : v ∉ univ.biUnion U) :
      quotientIncidences (ends g) (inner c) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,hi⟩ := mem_filter.mp he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    have hvj : v ∈ U j :=
      hi.elim (fun h => h ▸ (hWithin j c e hj).1) (fun h => h ▸ (hWithin j c e hj).2)
    exact hv (mem_biUnion.mpr ⟨j,mem_univ _,hvj⟩)
  refine ⟨?_,?_,?_⟩
  · intro c v
    rw [hInc,card_union_of_disjoint (hIncDis c v)]
    by_cases hv : v ∈ univ.biUnion U
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      rw [hIncInner i c v hi,hDegree i c ⟨v,hi⟩]
      have hn : (quotientIncidences (ends g) (F c) v).Nonempty ↔
          ∃ e ∈ F c, Incident (ends g) e v := by simp [Finset.Nonempty,quotientIncidences]
      by_cases he : ∃ e ∈ F c, Incident (ends g) e v
      · rw [ite_eq_left he]
        have hpos := card_pos.mpr (hn.mpr he)
        have hmax := hMatch c v
        omega
      · rw [ite_eq_right he]
        have hzero := Nat.eq_zero_of_not_pos (fun h => he (hn.mp (card_pos.mp h)))
        omega
    · rw [hIncEmpty c v hv,card_empty,add_zero]
      exact le_antisymm (hMatch c v) (card_pos.mpr (hExceptional c v hv))
  · intro c c' hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact Finset.disjoint_left.mp (hFDis hne) he hf
    · exact Finset.disjoint_left.mp (hFJ c c') he hf
    · exact Finset.disjoint_left.mp (hFJ c' c) hf he
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
      by_cases h : i = j
      · subst j
        exact Finset.disjoint_left.mp (hJDis i hne) hi hj
      · exact Finset.disjoint_left.mp (hJJ i j c c' h) hi hj
  · intro c S hWhole
    ext e
    simp only [crossingCopies,mem_filter]
    constructor
    · rintro ⟨he,hCross⟩
      rcases mem_union.mp he with he | he
      · exact ⟨he,hCross⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
        obtain ⟨h₁,h₂⟩ := hWithin i c e hi
        have h := hWhole i _ _ h₁ h₂
        exact (hCross.elim (fun hn => hn.2 (h.mp hn.1)) (fun hn => hn.2 (h.mpr hn.1))).elim
    · rintro ⟨he,hCross⟩
      exact ⟨mem_union_left _ he,hCross⟩

/-- The exterior patterns keep their exact cut statistics after the
internal packings complete the selected colors. -/
theorem ordinary_boundary_glue_for_simple_graph [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (patterns : C → OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V))
    (A : C → Finset (Sym2 V))
    (hA : ∀ c, A c ⊆ univ.biUnion (ordinaryPatternBundleEdges G U))
    (hMatch : ∀ c v, (quotientIncidences endpoints (A c) v).card ≤ 1)
    (hExc : ∀ c (z : ↥((univ.biUnion U)ᶜ : Finset V)), (quotientIncidences endpoints (A c) z.val).Nonempty)
    (hDisjoint : Pairwise fun c c' => Disjoint (A c) (A c'))
    (hCross : ∀ c S, (crossingCopies endpoints (A c) (ordinaryPatternWholeCut U S)).card =
      (patterns c).cutCrossings S)
    (J : I → C → Finset (Copies (ofSimpleGraph G)))
    (hWithin : ∀ i c e, e ∈ J i c →
      (ends (ofSimpleGraph G) e).1 ∈ U i ∧ (ends (ofSimpleGraph G) e).2 ∈ U i)
    (hDegree : ∀ i c (v : ↥(U i)), (quotientIncidences (ends (ofSimpleGraph G)) (J i c) v.val).card =
      if ∃ e ∈ ordinaryBoundaryCopies G (A c), Incident (ends (ofSimpleGraph G)) e v.val then 0 else 1)
    (hJDis : ∀ i, Pairwise fun c c' => Disjoint (J i c) (J i c')) :
    let g := ofSimpleGraph G
    let complete (c : C) := ordinaryBoundaryCopies G (A c) ∪ univ.biUnion (fun i => J i c)
    (∀ c v, (quotientIncidences (ends g) (complete c) v).card = 1) ∧
    (Pairwise fun c c' => Disjoint (complete c) (complete c')) ∧
    ∀ c S, (crossingCopies (ends g) (complete c) (ordinaryPatternWholeCut U S)).card =
      (patterns c).cutCrossings S := by
  intro g complete
  let F (c : C) := ordinaryBoundaryCopies G (A c)
  have hEdge (c : C) : A c ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp (hA c he)
    exact ordinary_pattern_bundle_edges_subset G U b hb
  have hExt (c : C) (e : Copies g) (he : e ∈ F c) (i : I) :
      ¬ ((ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i) :=
    ordinary_boundary_edge_no_core_internal G U hDis i
      (hA c ((mem_ordinary_boundary_copies G (A c) e).mp he))
  have hInc (c : C) (v : V) := ordinary_boundary_copy_incidence_card G (A c) (hEdge c) v
  have hException (c : C) (v : V) (hv : v ∉ univ.biUnion U) :
      (quotientIncidences (ends g) (F c) v).Nonempty := by
    rw [← card_pos,hInc]
    exact card_pos.mpr (hExc c ⟨v,mem_compl.mpr hv⟩)
  have hFDis : Pairwise fun c c' => Disjoint (F c) (F c') := by
    intro c c' hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp (hDisjoint hne)
      ((mem_ordinary_boundary_copies G (A c) e).mp he)
      ((mem_ordinary_boundary_copies G (A c') e).mp he')
  obtain ⟨hPerfect,hPair,hSame⟩ := ordinary_boundary_glue g U hDis F J hExt
    (fun c v => (hInc c v).trans_le (hMatch c v)) hException hFDis hWithin hDegree hJDis
  refine ⟨hPerfect,hPair,?_⟩
  intro c S
  rw [hSame c (ordinaryPatternWholeCut U S),ordinary_boundary_copy_crossing_card G (A c) (hEdge c)]
  · exact hCross c S
  · intro i v w hv hw
    simp [ordinaryPatternWholeCut,ordinary_cut_label_of_core U hDis i hv,
      ordinary_cut_label_of_core U hDis i hw]

set_option maxHeartbeats 500000 in
/-- Removing the completed colors gives exactly the numerical cut
sizes computed during ordinary boundary-pattern selection. -/
theorem ordinary_boundary_residual_whole_cuts [Nonempty I] (g : MultiGraph V) (U : I → Finset V)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (H : OrdinaryPatternColor count → Finset (Copies g))
    (hDis : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hCross : ∀ c S, (crossingCopies (ends g) (H c) (ordinaryPatternWholeCut U S)).card =
      c.1.cutCrossings S) :
    let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
    ∀ S, R.cutSize (ordinaryPatternWholeCut U S) +
      ∑ p, count p * p.cutCrossings S = g.cutSize (ordinaryPatternWholeCut U S) := by
  intro R S
  let X := ordinaryPatternWholeCut U S
  let gone : Finset (Copies g) := univ.biUnion H
  have hGone : (crossingCopies (ends g) gone X).card = ∑ p, count p * p.cutCrossings S := by
    dsimp only [gone]
    rw [boundary_removal_cut_count univ H (ends g) X (fun c _ c' _ hn => hDis hn)]
    simp only [X,hCross,Fintype.sum_sigma,sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hDiff : crossingCopies (ends g) (univ \ gone) X =
      crossingCopies (ends g) univ X \ crossingCopies (ends g) gone X := by
    ext e
    simp only [crossingCopies,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨hAll,hNot⟩,hX⟩
      exact ⟨⟨hAll,hX⟩,fun h => hNot h.1⟩
    · rintro ⟨⟨hAll,hX⟩,hNot⟩
      exact ⟨⟨hAll,fun h => hNot ⟨h,hX⟩⟩,hX⟩
  have hSub : crossingCopies (ends g) gone X ⊆ crossingCopies (ends g) univ X :=
    filter_subset_filter _ (subset_univ _)
  change (boundaryGraphOfCopies g (univ \ gone)).cutSize X + _ = g.cutSize X
  rw [boundary_graph_of_copies_cut,hDiff,← hGone,card_sdiff_add_card_eq_card hSub,original_cut_copy_card]

/-- The robust subgraphs retained by Lemma 3.22 survive the full
deletion, since every other core and the exterior avoid their copies. -/
theorem ordinary_boundary_unused_core [Fintype C]
    (g : MultiGraph V) (U : I → Finset V) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (F : C → Finset (Copies g)) (J : I → C → Finset (Copies g))
    (hExt : ∀ c e, e ∈ F c → ∀ i, ¬ ((ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i))
    (hWithin : ∀ i c e, e ∈ J i c → (ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i)
    (Q : ∀ i, SimpleGraph ↥(U i)) (hQ : ∀ i, Q i ≤ g.supportGraph.induce (U i : Set V))
    (hReserve : ∀ i c, Disjoint (J i c) (ordinaryCoreCopies g (U i) (Q i) (hQ i))) :
    let H (c : C) := F c ∪ univ.biUnion (fun i => J i c)
    let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
    ∀ i, Q i ≤ R.supportGraph.induce (U i : Set V) := by
  intro H R i
  apply boundary_residual_support_contains_unused_core g (U i) (Q i) (hQ i) H
  intro c
  apply Finset.disjoint_left.mpr
  intro e he hq
  have hIn := ordinary_core_copy_endpoints g (U i) (Q i) (hQ i) e hq
  rcases mem_union.mp he with hf | hj
  · exact hExt c e hf i hIn
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hj
    by_cases heq : j = i
    · subst j
      exact Finset.disjoint_left.mp (hReserve i c) hj hq
    · exact Finset.disjoint_left.mp (hDis heq) (hWithin j c e hj).1 hIn.1

set_option maxHeartbeats 800000 in
/-- The actual residual satisfies all odd-cut inequalities of Lemma 5.27.
The uniform numerical hypotheses are those used to apply Lemma 3.17. -/
theorem ordinary_boundary_residual_verified [Nonempty I]
    (g : MultiGraph V) (U : I → Finset V) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (k a : ℕ) (hg : g.IsRegularOfDegree k) (hNo : g.NoOddOverfull k)
    (hMin : ∀ i (v : ↥(U i)), k - a ≤ (g.supportGraph.induce (U i : Set V)).degree v)
    (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
    (H : OrdinaryPatternColor count → Finset (Copies g))
    (hPerfect : ∀ c v, (quotientIncidences (ends g) (H c) v).card = 1)
    (hDisjoint : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hCross : ∀ c S, (crossingCopies (ends g) (H c) (ordinaryPatternWholeCut U S)).card =
      c.1.cutCrossings S)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (p₀ : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (r₀ : ℕ) :
    let h := k - ∑ p, count p
    let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
    let bound := patternResidualCut (fun S p => p.cutCrossings S)
      (fun S => (g.cutSize (ordinaryPatternWholeCut U S) : ℝ)) count
    (∑ p, count p) ≤ k →
    0 < h → 10 * a ≤ h →
    (∀ i, ExpandsInside (R.supportGraph.induce (U i : Set V)) ν τ univ) →
    (∀ i, τ * (U i).card ≤ (h : ℝ) / 10) →
    (∀ i, (h : ℝ) < (ν * (U i).card)^2) →
    (∀ S, Odd (ordinaryPatternWholeCut U S).card → (k : ℝ) - ∑ p, (count p : ℝ) ≤ bound S) →
    (∀ S, Even (ordinaryPatternWholeCut U S).card →
      (2 : ℝ)*a ≤ bound S ∨ ∀ p, 0 < count p → p.cutCrossings S = 0) →
    (∀ S, (r₀ : ℝ) * p₀.cutCrossings S ≤ bound S) →
    R.IsRegularOfDegree h ∧ R.NoOddOverfull h ∧
      (∀ i (v : ↥(U i)), h - a ≤ (R.supportGraph.induce (U i : Set V)).degree v) ∧
      ∀ S, r₀ * p₀.cutCrossings S ≤ R.cutSize (ordinaryPatternWholeCut U S) := by
  intro h R bound hCount hPos ha hExp hRange hScale hOdd hEven hReserve
  have hCard : Fintype.card (OrdinaryPatternColor count) = ∑ p, count p := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
  have hReg := boundary_residual_regular g k hg H hPerfect hDisjoint
  rw [hCard] at hReg
  have hSub : ∀ e, R.mult e ≤ g.mult e := boundary_graph_of_copies_mult_le g _
  have hMinR (i : I) (v : ↥(U i)) : h - a ≤ (R.supportGraph.induce (U i : Set V)).degree v := by
    have hLoss := boundary_residual_core_support_degree g (U i) H hPerfect hDisjoint v
    rw [hCard] at hLoss
    change (g.supportGraph.induce (U i : Set V)).degree v ≤
      (R.supportGraph.induce (U i : Set V)).degree v + ∑ p, count p at hLoss
    have hon := hMin i v
    dsimp only [h]
    omega
  have hTogether := ordinary_boundary_residual_whole_cuts g U count H hDisjoint hCross
  have hd : h + ∑ p, count p = k := Nat.sub_add_cancel hCount
  obtain ⟨hOddR,hEvenR,hTrees⟩ :=
    ordinary_pattern_residual_cut_bounds g R U count k h a p₀ r₀ hd hTogether hOdd hEven hReserve
  have hLocal (X : Finset V) (_ : Odd X.card) (hX : R.cutSize X < h) :
      (∑ i, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1 := by
    apply ordinary_core_cut_localization R univ U (fun i => R.supportGraph.induce (U i : Set V))
      (fun i _ j _ hne => hDis hne) (fun _ _ => le_rfl) h a 0 hPos ha (by simp) ν τ hν hτ
      (fun i _ => hMinR i) (fun i _ => hExp i) (fun i _ => hRange i)
      (fun i _ => by simpa using hScale i) X
    simpa using hX.le
  have hExterior (S) (v : V) (hv : v ∈ univ.biUnion U) :
      crossingIncidence R (ordinaryPatternWholeCut U S) v ≤ a := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    have hOld := (boundary_core_support_degree_and_exterior g (U i) k a hg _ le_rfl
      (hMin i) ⟨v,hi⟩).2
    let X := ordinaryPatternWholeCut U S
    have hSame (w : V) (hw : w ∈ U i) : w ∈ X ↔ v ∈ X := by
      simp [X,ordinaryPatternWholeCut,ordinary_cut_label_of_core U hDis i hw,
        ordinary_cut_label_of_core U hDis i hi]
    have hShore : (if v ∈ X then Xᶜ else X) ⊆ (U i)ᶜ := by
      intro w hw
      apply mem_compl.mpr
      intro hwi
      by_cases hvX : v ∈ X
      · rw [ite_eq_left hvX] at hw
        exact (mem_compl.mp hw) ((hSame w hwi).mpr hvX)
      · rw [ite_eq_right hvX] at hw
        exact hvX ((hSame w hwi).mp hw)
    apply le_trans _ hOld
    rw [crossingIncidence,crossingIncidence,ite_eq_left hi]
    exact (sum_le_sum (fun w _ => hSub s(v,w))).trans
      (sum_le_sum_of_subset_of_nonneg hShore (fun _ _ _ => Nat.zero_le _))
  exact ⟨hReg,ordinary_pattern_residual_no_odd_overfull g R U hDis k h a hg hReg hNo hSub
    hLocal hOddR hEvenR hExterior,hMinR,hTrees⟩

/-- The edges reserved in an exterior bundle survive all the internal
packings as edges of the corresponding bundle in the residual. -/
theorem ordinary_boundary_reserved_bundles_survive [Nonempty I] [Fintype C]
    (G : SimpleGraph V) (U : I → Finset V) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (A : C → Finset (Sym2 V)) (J : I → C → Finset (Copies (ofSimpleGraph G)))
    (hWithin : ∀ i c e, e ∈ J i c →
      (ends (ofSimpleGraph G) e).1 ∈ U i ∧ (ends (ofSimpleGraph G) e).2 ∈ U i)
    (b : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)) :
    let g := ofSimpleGraph G
    let H (c : C) := ordinaryBoundaryCopies G (A c) ∪ univ.biUnion (fun i => J i c)
    let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
    ordinaryPatternBundleEdges G U b \ univ.biUnion A ⊆ ordinaryPatternBundleEdges R.supportGraph U b := by
  intro g H R e he
  obtain ⟨heB,hAvoid⟩ := mem_sdiff.mp he
  have hEdge := ordinary_pattern_bundle_edges_subset G U b heB
  let copy : Copies g := ⟨e,⟨0,by simp [g,ofSimpleGraph,mem_edgeFinset.mp hEdge]⟩⟩
  have hNot : copy ∉ univ.biUnion H := by
    intro hc
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hc
    rcases mem_union.mp hc with hf | hj
    · exact hAvoid (mem_biUnion.mpr ⟨c,mem_univ _,(mem_ordinary_boundary_copies G (A c) copy).mp hf⟩)
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      exact ordinary_boundary_edge_no_core_internal G U hDis i
        (mem_biUnion.mpr ⟨b,mem_univ _,heB⟩) (hWithin i c copy hi)
  have hPos : 0 < R.mult e := by
    change 0 < ((univ \ univ.biUnion H).filter (fun f : Copies g => f.1 = e)).card
    exact card_pos.mpr ⟨copy,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hNot⟩,rfl⟩⟩
  have hRes : e ∈ R.supportGraph.edgeFinset := by
    apply mem_edgeFinset.mpr
    rw [← endpoints_eq e,mem_edgeSet]
    change 0 < R.mult s((endpoints e).1,(endpoints e).2)
    rwa [endpoints_eq]
  rcases b with ⟨z,i⟩ | b
  · obtain ⟨w,hw,rfl⟩ := mem_map.mp heB
    exact mem_map.mpr ⟨w,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_edgeFinset.mp hRes),
      (mem_inter.mp hw).2⟩,rfl⟩
  · exact mem_filter.mpr ⟨hRes,(mem_filter.mp heB).2⟩

/-- One application of the packing theorem in each core completes all
selected colors and leaves robust subgraphs in the actual residual. -/
theorem exists_ordinary_completed_boundary_colors (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V I C : Type*} [Fintype V] [Fintype I] [Nonempty I] [Fintype C]
        (G : SimpleGraph V) (U : I → Finset V) (Δ : ℝ) (A : C → Finset (Sym2 V))
        (patterns : C → OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V))
        (t a : ℕ),
      let g := ofSimpleGraph G
      let P (i : I) := g.supportGraph.induce (U i : Set V)
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ c, A c ⊆ univ.biUnion (ordinaryPatternBundleEdges G U)) →
      (∀ c v, (quotientIncidences endpoints (A c) v).card ≤ 1) →
      (∀ c (z : ↥((univ.biUnion U)ᶜ : Finset V)), (quotientIncidences endpoints (A c) z.val).Nonempty) →
      (Pairwise fun c c' => Disjoint (A c) (A c')) →
      (∀ c S, (crossingCopies endpoints (A c) (ordinaryPatternWholeCut U S)).card = (patterns c).cutCrossings S) →
      (∀ i, N ≤ (U i).card) →
      (∀ i, α * ((U i).card : ℝ) ≤ Δ) →
      (∀ i, (Fintype.card C : ℝ) ≤ Δ - γ * (U i).card) →
      (∀ i (v : ↥(U i)), |((P i).degree v : ℝ) - Δ| ≤ ε * (U i).card) →
      (∀ i, ExpandsInside (P i) ν τ univ) →
      (∀ c i, Even (U i \ ordinaryBoundaryCovered (A c) (U i)).card ∧
        (ordinaryBoundaryCovered (A c) (U i)).card ≤ t + 3) →
      (∀ i v, v ∈ U i →
        (univ.filter (fun c => v ∈ ordinaryBoundaryCovered (A c) (U i))).card ≤ a) →
      (∀ i, (t + 3 : ℝ) ≤ ε * (U i).card) →
      (∀ i, (a : ℝ) ≤ ε * (U i).card) →
      ∃ H : C → Finset (Copies g),
        (∀ c v, (quotientIncidences (ends g) (H c) v).card = 1) ∧
        (Pairwise fun c c' => Disjoint (H c) (H c')) ∧
        (∀ c S, (crossingCopies (ends g) (H c) (ordinaryPatternWholeCut U S)).card = (patterns c).cutCrossings S) ∧
        (∀ i, ExpandsInside
          ((boundaryGraphOfCopies g (univ \ univ.biUnion H)).supportGraph.induce (U i : Set V)) ν' σ₀ univ) ∧
        (∀ b, ordinaryPatternBundleEdges G U b \ univ.biUnion A ⊆
          ordinaryPatternBundleEdges (boundaryGraphOfCopies g (univ \ univ.biUnion H)).supportGraph U b) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_ordinary_boundary_core_packings α γ ν τ σ₀
    hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V I C _ _ _ _ G U Δ A patterns t a g P hDis hA hMatch hExc hPair hCross
    hN hDens hPalette hDegree hExp hCovered hLoad hSize hBudget
  have hEdge (c : C) : A c ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp (hA c he)
    exact ordinary_pattern_bundle_edges_subset G U b hb
  obtain ⟨J,Q,hQ,hRobust,hWithin,hInc,hJDis,hReserve⟩ :=
    hPack G U Δ A t a hEdge hN hDens hPalette hDegree hExp hCovered hLoad hSize hBudget
  let F (c : C) := ordinaryBoundaryCopies G (A c)
  let H (c : C) := F c ∪ univ.biUnion (fun i => J i c)
  have hExt (c : C) (e : Copies g) (he : e ∈ F c) (i : I) :
      ¬ ((ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i) :=
    ordinary_boundary_edge_no_core_internal G U hDis i
      (hA c ((mem_ordinary_boundary_copies G (A c) e).mp he))
  obtain ⟨hPerfect,hDisjoint,hCuts⟩ := ordinary_boundary_glue_for_simple_graph G U hDis
    patterns A hA hMatch hExc hPair hCross J hWithin hInc hJDis
  have hLeft := ordinary_boundary_unused_core g U hDis F J hExt hWithin Q hQ hReserve
  exact ⟨H,hPerfect,hDisjoint,hCuts,fun i => boundary_core_expands_of_le _ _ (hLeft i) (hRobust i),
    ordinary_boundary_reserved_bundles_survive G U hDis A J hWithin⟩

end OverfullWork.ChenShan
