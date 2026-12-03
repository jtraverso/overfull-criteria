module

public import OverfullWork.ChenShanOrdinaryBoundaryPattern
public import OverfullWork.ChenShanClusterReplacement

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

/-- The copies incident to an exceptional vertex are fixed in compression. -/
noncomputable def ordinaryBoundaryFixedCopies (M : SimpleGraph V) (U : I → Finset V) :
    Finset (Copies (ofSimpleGraph M)) :=
  univ.filter (fun e => (ends (ofSimpleGraph M) e).1 ∈ (univ.biUnion U)ᶜ ∨
    (ends (ofSimpleGraph M) e).2 ∈ (univ.biUnion U)ᶜ)

noncomputable def ordinaryBoundaryQuotientEnds (M : SimpleGraph V) (U : I → Finset V)
    (e : Copies (ofSimpleGraph M)) : I × I :=
  ((ordinaryQuotient U).part (ends (ofSimpleGraph M) e).1,
    (ordinaryQuotient U).part (ends (ofSimpleGraph M) e).2)

/-- A compressed perfect matching keeps the exceptional boundary and
a forest of joining edges with distinct unordered core pairs. -/
structure CompressedOrdinaryMatching (M : SimpleGraph V) (U : I → Finset V) where
  copies : Finset (Copies (ofSimpleGraph M))
  fixed : ordinaryBoundaryFixedCopies M U ⊆ copies
  card_le : copies.card ≤ ((univ.biUnion U)ᶜ : Finset V).card + (Fintype.card I - 1)
  exterior : ∀ e ∈ copies, ∀ i, ¬ ((ends (ofSimpleGraph M) e).1 ∈ U i ∧
    (ends (ofSimpleGraph M) e).2 ∈ U i)
  incidence_le_one : ∀ v, (quotientIncidences (ends (ofSimpleGraph M)) copies v).card ≤ 1
  covers_exceptional : ∀ v ∈ ((univ.biUnion U)ᶜ : Finset V),
    v ∈ boundaryColorVertices (ofSimpleGraph M) copies
  even_uncovered : ∀ i, Even ((U i) \ boundaryColorVertices (ofSimpleGraph M) copies).card
  joining_loopless : ∀ e ∈ copies \ ordinaryBoundaryFixedCopies M U,
    (ordinaryBoundaryQuotientEnds M U e).1 ≠ (ordinaryBoundaryQuotientEnds M U e).2
  joining_card_le : (copies \ ordinaryBoundaryFixedCopies M U).card ≤ Fintype.card I - 1
  joining_acyclic : (quotientCopySupport (ordinaryBoundaryQuotientEnds M U)
    (copies \ ordinaryBoundaryFixedCopies M U)).IsAcyclic
  joining_injective : Set.InjOn
    (fun e => s((ordinaryBoundaryQuotientEnds M U e).1,(ordinaryBoundaryQuotientEnds M U e).2))
    ↑(copies \ ordinaryBoundaryFixedCopies M U)

set_option maxHeartbeats 1300000 in
/-- Compress a perfect matching with three or four cores as in
Section 5.4.1, retaining the actual copies of the matching. -/
theorem exists_compressed_ordinary_matching (M : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ v, ∃! w, M.Adj v w) :
    Nonempty (CompressedOrdinaryMatching M U) := by
  let g := ofSimpleGraph M
  let Z : Finset V := (univ.biUnion U)ᶜ
  let K := ordinaryBoundaryFixedCopies M U
  let H : Finset (Copies g) := univ
  let P := ordinaryQuotient U
  have hH (v : V) : (quotientIncidences (ends g) H v).card = 1 := by
    have hAll : boundaryGraphOfCopies g H = g :=
      MultiGraph.ext_mult (fun e => edge_fibre_card g e)
    rw [← boundary_graph_of_copies_degree,hAll,degree_ofSimpleGraph]
    exact degree_one_of_unique_adjacency M hM v
  have hFixed (v : V) (hv : v ∈ Z) : v ∈ boundaryColorVertices g K := by
    have hPos : 0 < (quotientIncidences (ends g) H v).card := by rw [hH]; decide
    obtain ⟨e,he⟩ := card_pos.mp hPos
    have he' := (mem_filter.mp he).2
    refine (mem_boundaryColorVertices g K v).mpr ⟨e,mem_filter.mpr ⟨?_,he'⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,he'.elim (fun hx => Or.inl (hx ▸ hv)) (fun hy => Or.inr (hy ▸ hv))⟩
  have hSize : K.card ≤ Z.card := by
    have hSub : K ⊆ Z.biUnion (fun v => quotientIncidences (ends g) H v) := by
      intro e he
      obtain ⟨_,he⟩ := mem_filter.mp he
      exact he.elim
        (fun hx => mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩)
        (fun hy => mem_biUnion.mpr ⟨_,hy,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩⟩)
    exact (card_le_card hSub).trans (card_biUnion_le.trans (by simp [hH]))
  have hCore (i : I) : U i ⊆ P.shore {i} := by
    intro v hv
    simp only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton]
    exact ordinaryQuotient_part U hDis i hv
  have hAdded (i : I) (v : V) (hv : v ∈ P.shore {i}) (hn : v ∉ U i) :
      v ∈ boundaryColorVertices g K := by
    apply hFixed
    apply mem_compl.mpr
    intro hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    have hp : P.part v = i := by simpa [QuotientParts.shore] using hv
    exact hn (((ordinaryQuotient_part U hDis j hj).symm.trans hp) ▸ hj)
  obtain ⟨F,hKF,hFH,hNew,hReal,hEven,hForest,hInj⟩ :=
    compress_matching_with_fixed_boundary g P U H K hH (subset_univ _) hCore hAdded
  have hFsize : F.card ≤ Z.card + (Fintype.card I - 1) := by
    have he := card_sdiff_add_card_eq_card hKF
    omega
  refine ⟨⟨F,hKF,hFsize,?_,?_,?_,hEven,?_,hNew,hForest,hInj⟩⟩
  · intro e he i hx
    by_cases hk : e ∈ K
    · obtain ⟨_,hk⟩ := mem_filter.mp hk
      exact hk.elim
        (fun hl => (mem_compl.mp hl) (mem_biUnion.mpr ⟨i,mem_univ _,hx.1⟩))
        (fun hr => (mem_compl.mp hr) (mem_biUnion.mpr ⟨i,mem_univ _,hx.2⟩))
    · exact (P.mem_real_iff g e).mp (hReal e he hk)
        ((ordinaryQuotient_part U hDis i hx.1).trans (ordinaryQuotient_part U hDis i hx.2).symm)
  · intro v
    exact (card_le_card (filter_subset_filter _ hFH)).trans_eq (hH v)
  · intro v hv
    obtain ⟨e,he⟩ := (mem_boundaryColorVertices g K v).mp (hFixed v hv)
    obtain ⟨heK,heInc⟩ := mem_filter.mp he
    exact (mem_boundaryColorVertices g F v).mpr ⟨e,mem_filter.mpr ⟨hKF heK,heInc⟩⟩
  · intro e he
    exact (P.mem_real_iff g e).mp (hReal e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)

namespace CompressedOrdinaryMatching

/-- Extract the pattern from the actual compressed copies, using
the original perfect matching on exceptional vertices. -/
noncomputable def pattern {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) :
    OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) where
  internalPairs := univ.filter (fun e => e.val ∈
    (M.induce (((univ.biUnion U)ᶜ : Finset V) : Set V)).edgeSet)
  assignedCore v :=
    if h : ∃ i, ∃ w ∈ U i, M.Adj v.val w then h.choose else Classical.choice inferInstance
  joiningPairs := univ.filter (fun p =>
    ∃ e ∈ C.copies \ ordinaryBoundaryFixedCopies M U,
      s((ordinaryBoundaryQuotientEnds M U e).1,(ordinaryBoundaryQuotientEnds M U e).2) = p.val)

theorem internal_pair_in_matching {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U)
    (e : {p : Sym2 ↥((univ.biUnion U)ᶜ : Finset V) // ¬p.IsDiag})
    (he : e ∈ C.pattern.internalPairs) :
    Sym2.map Subtype.val e.val ∈ M.edgeFinset := by
  obtain ⟨p,hn⟩ := e
  induction p using Sym2.inductionOn with
  | hf x y =>
    have h := (mem_filter.mp he).2
    exact mem_edgeFinset.mpr (show s(x.val,y.val) ∈ M.edgeSet from h)

theorem exception_in_assigned_core {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) (hMatch : ∀ x, ∃! y, M.Adj x y)
    (v : ↥((univ.biUnion U)ᶜ : Finset V))
    (hOutside : ∀ w ∈ ((univ.biUnion U)ᶜ : Finset V), ¬ M.Adj v.val w) :
    ∃ w ∈ U (C.pattern.assignedCore v), M.Adj v.val w := by
  obtain ⟨w,hw,_⟩ := hMatch v.val
  have hu : w ∈ univ.biUnion U := by
    by_contra hn
    exact hOutside w (mem_compl.mpr hn) hw
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  have he : ∃ i, ∃ w ∈ U i, M.Adj v.val w := ⟨i,w,hi,hw⟩
  change ∃ w ∈ U (if h : ∃ i, ∃ w ∈ U i, M.Adj v.val w then h.choose else _), M.Adj v.val w
  rw [dite_eq_left he]
  exact he.choose_spec

theorem internal_pairs_empty_implies_exception_outside {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) (hEmpty : C.pattern.internalPairs = ∅)
    (v : ↥((univ.biUnion U)ᶜ : Finset V)) (w : V) (hw : w ∈ ((univ.biUnion U)ᶜ : Finset V)) :
    ¬ M.Adj v.val w := by
  intro hAdj
  let w' : ↥((univ.biUnion U)ᶜ : Finset V) := ⟨w,hw⟩
  have hne : v ≠ w' := fun h => hAdj.ne (congrArg Subtype.val h)
  let pair : {p : Sym2 ↥((univ.biUnion U)ᶜ : Finset V) // ¬p.IsDiag} :=
    ⟨s(v,w'),by simpa using hne⟩
  have he : pair ∈ C.pattern.internalPairs :=
    mem_filter.mpr ⟨mem_univ _,show (M.induce _).Adj v w' from hAdj⟩
  rw [hEmpty] at he
  exact notMem_empty pair he

theorem joining_pair_unique_copy {M : SimpleGraph V} {U : I → Finset V}
    (C : CompressedOrdinaryMatching M U) (p : {e : Sym2 I // ¬e.IsDiag})
    (hp : p ∈ C.pattern.joiningPairs) :
    ∃! e : Copies (ofSimpleGraph M), e ∈ C.copies \ ordinaryBoundaryFixedCopies M U ∧
      s((ordinaryBoundaryQuotientEnds M U e).1,(ordinaryBoundaryQuotientEnds M U e).2) = p.val := by
  obtain ⟨e,he,hEq⟩ := (mem_filter.mp hp).2
  exact ⟨e,⟨he,hEq⟩,fun f hf => C.joining_injective hf.1 he (hf.2.trans hEq.symm)⟩

end CompressedOrdinaryMatching

set_option maxHeartbeats 1600000 in
/-- The pattern of largest weight is realized by the compressed
perfect-matching law of the original graph. The witnesses include
the sampled matchings and the retained integer mass. -/
theorem exists_frequent_pattern_of_regular_graph (G : SimpleGraph V) (U : I → Finset V)
    (k t : ℕ) (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hI : Fintype.card I ≤ 4) (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hLarge : 6 * ordinaryBoundaryPatternBound t ≤ k)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree k) (hNo : (ofSimpleGraph G).NoOddOverfull k) :
    let Z : Finset V := (univ.biUnion U)ᶜ
    ∃ (L : Finset (SimpleGraph V)) (w : ↥L → ℝ)
      (C : ∀ j : ↥L, CompressedOrdinaryMatching j.val U)
      (p : OrdinaryBoundaryPattern I ↥Z) (r₀ : ℕ),
      (∀ j, 0 < w j) ∧ (∀ j : ↥L, ∀ v, ∃! x, j.val.Adj v x) ∧ (∑ j, w j) = k ∧
      (∀ e : Sym2 V, (∑ j : ↥L, if e ∈ j.val.edgeFinset then w j else 0) = (ofSimpleGraph G).mult e) ∧
      (∃ j, (C j).pattern = p) ∧ p.internalPairs = ∅ ∧
      (∀ p', ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p' ≤
        ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p) ∧
      (k : ℝ) / (3 * ordinaryBoundaryPatternBound t) ≤ r₀ ∧
      (r₀ : ℝ) ≤ ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p := by
  intro Z
  have hk : 0 < k := (show 0 < 6 * ordinaryBoundaryPatternBound t by
    unfold ordinaryBoundaryPatternBound
    positivity).trans_le hLarge
  have hOdd (S : Finset V) (hS : Odd S.card) : k ≤ (ofSimpleGraph G).cutSize S :=
    le_of_not_gt (fun hlt => (not_lt_of_ge (hNo S hS))
      (((ofSimpleGraph G).odd_overfull_iff_small_cut hReg S hS).mpr hlt))
  obtain ⟨L,w,hPos,hPerf,hSum,hMarg⟩ := regular_multigraph_scaled_perfect_matching_law
    (ofSimpleGraph G) k hk hReg hOdd
  let C (j : ↥L) := Classical.choice (exists_compressed_ordinary_matching j.val U hDis (hPerf j))
  let pat (j : ↥L) := (C j).pattern
  have hInternal := ordinary_boundary_pattern_internal_pair_weight_le_one pat w Subtype.val G
    (Function.Embedding.subtype fun v => v ∈ Z) (fun j => (hPos j).le) hMarg
    (fun j e he => (C j).internal_pair_in_matching e he)
  have hZ : Fintype.card ↥Z ≤ t := by rw [Fintype.card_coe]; exact hExc
  obtain ⟨p,r₀,hMax,hEmpty,hAvg,_,hReserve,hUpper⟩ :=
    exists_frequent_ordinary_boundary_pattern pat w k t hI hZ hLarge hSum hInternal
  have hRealized : ∃ j, (C j).pattern = p := by
    by_contra! h
    have hz : ordinaryBoundaryPatternWeight pat w p = 0 := by
      simp [ordinaryBoundaryPatternWeight,pat,h]
    have hPos : 0 < (k : ℝ) / ordinaryBoundaryPatternBound t := div_pos (by exact_mod_cast hk) (by
      unfold ordinaryBoundaryPatternBound
      positivity)
    exact (not_lt_of_ge (hz ▸ hAvg)) hPos
  exact ⟨L,w,C,p,r₀,hPos,hPerf,hSum,hMarg,hRealized,hEmpty,hMax,hReserve,hUpper⟩

end OverfullWork.ChenShan
