module

public import OverfullWork.ChenShanBoundaryResidualCoreDegree
public import OverfullWork.ChenShanBoundaryFewExceptions
public import OverfullWork.ChenShanOrdinaryCoreCutLocalization
public import OverfullWork.ChenShanOrdinaryCoreReduction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u w

noncomputable local instance (priority := high) lemma528CopyDecidableEq {V : Type*} (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

noncomputable def tripleBoundaryColors {C E : Type*} [Fintype C]
    (F : C → Finset E) : Finset C := univ.filter (fun c => (F c).card = 3)

noncomputable def singletonBoundaryColors {C E : Type*} [Fintype C]
    (F : C → Finset E) : Finset C := univ.filter (fun c => (F c).card = 1)

theorem triple_and_singleton_palette_card {C E : Type*} [Fintype C] (F : C → Finset E)
    (hSize : ∀ c, (F c).card = 1 ∨ (F c).card = 3) :
    (tripleBoundaryColors F).card + (singletonBoundaryColors F).card = Fintype.card C := by
  have hUnion : tripleBoundaryColors F ∪ singletonBoundaryColors F = univ := by
    ext c
    have h := hSize c
    simp only [tripleBoundaryColors,singletonBoundaryColors,mem_union,mem_filter,mem_univ,true_and,iff_true]
    exact h.symm
  have hDis : Disjoint (tripleBoundaryColors F) (singletonBoundaryColors F) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    have h := (mem_filter.mp hc).2
    have h' := (mem_filter.mp hc').2
    omega
  rw [← card_union_of_disjoint hDis,hUnion,card_univ]

variable {V : Type u} [Fintype V]

/-- On an odd core the three boundary copies of a proper color leave
an even set of available vertices for Lemma 3.22. -/
theorem triple_boundary_covered_card_and_parity (G : MultiGraph V) (S : Finset V)
    (F : Finset (Copies G))
    (hF : F ⊆ crossingCopies (ends G) univ S) (hSize : F.card = 3)
    (hMatch : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1)
    (hOdd : Odd S.card) :
    (concreteBoundaryCoreCovered G S F).card = 3 ∧
      Even (Fintype.card ↥((concreteBoundaryCoreCovered G S F : Set ↥S)ᶜ)) := by
  have hCut : crossingCopies (ends G) F S = F := by
    apply filter_eq_self.mpr
    intro e he
    exact (mem_filter.mp (hF he)).2
  have hNo (e : Copies G) (he : e ∈ F) :
      ¬ ((ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) := by
    have hx := (mem_filter.mp (hF he)).2
    intro h
    exact hx.elim (fun hx => hx.2 h.2) (fun hx => hx.2 h.1)
  have hCard := boundary_matching_core_card_eq_crossing F (ends G) S hMatch hNo
  rw [hCut,hSize] at hCard
  have h : (concreteBoundaryCoreCovered G S F).card = 3 :=
    (concrete_boundary_core_covered_card G S F).trans hCard
  have hp := Nat.odd_iff.mp hOdd
  refine ⟨h,boundary_even_card_transport (even_uncovered_of_covered_parity _ ?_)⟩
  rw [h,Fintype.card_coe,hp]

set_option maxHeartbeats 800000 in
/-- The completed three-copy colors from the first step of Lemma 5.28.
The one-copy colors are kept intact, and the unused internal reserve
still has uniform robust parameters. -/
theorem exists_lemma528_triple_core_packing (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] (G : MultiGraph V) (S : Finset V) (d a : ℕ)
        (F : Fin d → Finset (Copies G)),
      let T := tripleBoundaryColors F
      let P := G.supportGraph.induce (S : Set V)
      N ≤ S.card → α * (S.card : ℝ) ≤ d → Odd S.card →
      (∀ v ∈ S, G.degree v = d) → (∀ v : ↥S, d-a ≤ P.degree v) →
      ExpandsInside P ν τ univ →
      (3 : ℝ) ≤ ε * S.card → (a : ℝ) ≤ ε * S.card →
      (∀ c, F c ⊆ crossingCopies (ends G) univ S) →
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
      (Pairwise fun c c' => Disjoint (F c) (F c')) →
      (∀ c, (F c).card = 1 ∨ (F c).card = 3) →
      γ * (S.card : ℝ) ≤ (singletonBoundaryColors F).card →
      ∃ (J : ↥T → Finset (Copies G)) (Q : SimpleGraph ↥S) (hQ : Q ≤ P),
        let H (c : ↥T) := F c.val ∪ J c
        ExpandsInside Q ν' σ₀ univ ∧
        (∀ c v, v ∈ S → (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (Pairwise fun c c' => Disjoint (H c) (H c')) ∧
        (∀ c, crossingCopies (ends G) (H c) S = F c.val) ∧
        (∀ c, Disjoint (H c) (ordinaryCoreCopies G S Q hQ)) ∧
        ∀ c, H c ⊆ boundaryShoreCopies G univ S := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ :=
    exists_boundary_core_packing_of_covered.{u,0} α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ G S d a F T P hN hDense hOdd hReg hMin hExp h3 ha hF hMatch hDis hSize hSingle
  let exterior (c : ↥T) := F c.val
  have hPalette : (Fintype.card ↥T : ℝ) ≤ (d : ℝ) - γ*S.card := by
    have h := triple_and_singleton_palette_card F hSize
    rw [Fintype.card_fin] at h
    have h' : ((T.card : ℕ) : ℝ) + (singletonBoundaryColors F).card = d := by exact_mod_cast h
    rw [Fintype.card_coe]
    linarith only [h',hSingle]
  have hBounds (v : ↥S) : |(P.degree v : ℝ) - d| ≤ a ∧ crossingIncidence G S v.val ≤ a := by
    have hLo := hMin v
    have hInto := boundary_core_support_degree_le_degreeInto G S v
    change P.degree v ≤ G.degreeInto S v.val at hInto
    have hD : G.degreeInto S v.val + crossingIncidence G S v.val = d := by
      rw [crossingIncidence,ite_eq_left v.property,← MultiGraph.degreeInto,
        MultiGraph.degreeInto_add_compl,hReg _ v.property]
    have hHi : P.degree v ≤ d := by change P.degree v ≤ G.degreeInto S v.val at hInto; omega
    have hErr : d ≤ P.degree v + a := by omega
    refine ⟨?_,by omega⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hHi))]
    have h : (d : ℝ) ≤ (P.degree v : ℝ) + a := by exact_mod_cast hErr
    linarith
  have hDegree (v : ↥S) : |(P.degree v : ℝ) - d| ≤ ε * S.card := (hBounds v).1.trans ha
  have hCP (c : ↥T) :=
    triple_boundary_covered_card_and_parity G S (exterior c) (hF c.val)
      (mem_filter.mp c.property).2 (hMatch c.val) hOdd
  have hLoad (v : ↥S) :
      ((univ.filter (fun c => v ∈ concreteBoundaryCoreCovered G S (exterior c))).card : ℝ) ≤ ε*S.card := by
    have he : (univ.filter (fun c => v ∈ concreteBoundaryCoreCovered G S (exterior c))) =
        univ.filter (fun c => (quotientIncidences (ends G) (exterior c) v.val).Nonempty) := by
      ext c
      simp [concreteBoundaryCoreCovered,quotientIncidences,Finset.Nonempty]
    rw [he]
    have hn := boundary_matching_vertex_load univ exterior (crossingCopies (ends G) univ S)
      (ends G) v.val (fun c _ => hF c.val)
      (fun c _ c' _ hn => hDis (fun h => hn (Subtype.ext h)))
    rw [original_cut_incidence_copy_card] at hn
    exact (by exact_mod_cast hn.trans (hBounds v).2 :
      ((univ.filter (fun c => (quotientIncidences (ends G) (exterior c) v.val).Nonempty)).card : ℝ) ≤ a).trans ha
  obtain ⟨J,Q,hQ,hRobust,hEnds,hInc,hJDis,hJReserve⟩ := hPack G S d exterior hN hDense hPalette
    hDegree hExp (fun c => by rw [(hCP c).1]; exact h3)
    (fun c => boundary_even_card_transport (hCP c).2) hLoad
  let H (c : ↥T) := exterior c ∪ J c
  have hExtInt (c c' : ↥T) : Disjoint (exterior c) (J c') := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    have hx := (mem_filter.mp (hF c.val he)).2
    have hy := hEnds c' e he'
    exact hx.elim (fun h => h.2 hy.2) (fun h => h.2 hy.1)
  refine ⟨J,Q,hQ,hRobust,?_,?_,?_,?_,?_⟩
  · intro c v hv
    have hUnion : quotientIncidences (ends G) (H c) v =
        quotientIncidences (ends G) (exterior c) v ∪ quotientIncidences (ends G) (J c) v := by
      ext e
      simp only [H,quotientIncidences,mem_union,mem_filter]
      tauto
    change (quotientIncidences (ends G) (H c) v).card = 1
    have hDI : Disjoint (quotientIncidences (ends G) (exterior c) v)
        (quotientIncidences (ends G) (J c) v) :=
      (hExtInt c c).mono (filter_subset _ _) (filter_subset _ _)
    rw [hUnion,card_union_of_disjoint hDI,hInc c ⟨v,hv⟩]
    have hMax := hMatch c.val v
    by_cases he : ∃ e ∈ exterior c, Incident (ends G) e v
    · rw [ite_eq_left he]
      have hp : 0 < (quotientIncidences (ends G) (exterior c) v).card := by
        obtain ⟨e,hE,hV⟩ := he
        exact card_pos.mpr ⟨e,mem_filter.mpr ⟨hE,hV⟩⟩
      change (quotientIncidences (ends G) (exterior c) v).card ≤ 1 at hMax
      omega
    · rw [ite_eq_right he]
      have hz : (quotientIncidences (ends G) (exterior c) v).card = 0 := by
        apply card_eq_zero.mpr
        exact filter_eq_empty_iff.mpr (fun e he' hi => he ⟨e,he',hi⟩)
      rw [hz]
  · intro c c' hn
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨hDis (fun he => hn (Subtype.ext he)),hExtInt c c'⟩,
      disjoint_union_right.mpr ⟨(hExtInt c' c).symm,hJDis c c' hn⟩⟩
  · intro c
    ext e
    simp only [crossingCopies,mem_filter]
    constructor
    · rintro ⟨he,hc⟩
      rcases mem_union.mp he with he | he
      · exact he
      · have hi := hEnds c e he
        exact (hc.elim (fun hh => hh.2 hi.2) (fun hh => hh.2 hi.1)).elim
    · intro he
      exact ⟨mem_union_left _ he,(mem_filter.mp (hF c.val he)).2⟩
  · intro c
    apply disjoint_union_left.mpr
    refine ⟨?_,hJReserve c⟩
    apply Finset.disjoint_left.mpr
    intro e he hq
    have hi := ordinary_core_copy_endpoints G S Q hQ e hq
    exact ((mem_filter.mp (hF c.val he)).2).elim (fun hh => hh.2 hi.2) (fun hh => hh.2 hi.1)
  · intro c e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp he with he | he
    · exact ((mem_filter.mp (hF c.val he)).2).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · exact Or.inl (hEnds c e he).1

/-- Deleting exactly the triple colors leaves one boundary copy for
each singleton color and the same residual degree at every core vertex. -/
theorem lemma528_residual_degree_and_boundary (G : MultiGraph V) (S : Finset V) (d : ℕ)
    (F : Fin d → Finset (Copies G))
    (hReg : ∀ v ∈ S, G.degree v = d)
    (hSize : ∀ c, (F c).card = 1 ∨ (F c).card = 3)
    (hF : ∀ c, F c ⊆ crossingCopies (ends G) univ S)
    (hFDis : Pairwise fun c c' => Disjoint (F c) (F c'))
    (hCover : univ.biUnion F = crossingCopies (ends G) univ S)
    (H : ↥(tripleBoundaryColors F) → Finset (Copies G))
    (hPerfect : ∀ c v, v ∈ S → (quotientIncidences (ends G) (H c) v).card = 1)
    (hDis : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hCut : ∀ c, crossingCopies (ends G) (H c) S = F c.val) :
    let left := univ \ univ.biUnion H
    let r := (singletonBoundaryColors F).card
    (∀ v ∈ S, (boundaryGraphOfCopies G left).degree v = r) ∧
    crossingCopies (ends G) left S = (singletonBoundaryColors F).biUnion F ∧
    (crossingCopies (ends G) left S).card = r ∧
    (boundaryContractedPiece G left S).IsRegularOfDegree r ∧
    (∀ v ∈ S, (quotientIncidences (ends G) (univ.biUnion H) v).card =
      (tripleBoundaryColors F).card) := by
  intro left r
  let T := tripleBoundaryColors F
  let D := singletonBoundaryColors F
  let gone := univ.biUnion H
  have hCnt : T.card + D.card = d := by
    simpa only [Fintype.card_fin] using triple_and_singleton_palette_card F hSize
  have hGoneInc (v : V) (hv : v ∈ S) :
      (quotientIncidences (ends G) (univ.biUnion H) v).card = T.card := by
    let inc (K : Finset (Copies G)) := quotientIncidences (ends G) K v
    have hGone : inc gone = univ.biUnion (fun c => inc (H c)) := by
      ext e
      simp only [inc,gone,quotientIncidences,mem_filter,mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨⟨c,hc⟩,he⟩
        exact ⟨c,hc,he⟩
      · rintro ⟨c,hc,he⟩
        exact ⟨⟨c,hc⟩,he⟩
    have hd : ((univ : Finset ↥T) : Set ↥T).PairwiseDisjoint (fun c => inc (H c)) := by
      intro c _ c' _ hn
      exact (hDis hn).mono (filter_subset _ _) (filter_subset _ _)
    change (inc gone).card = T.card
    rw [hGone,card_biUnion hd]
    change (∑ c : ↥T, (quotientIncidences (ends G) (H c) v).card) = _
    simp [hPerfect,hv]
  have hDeg (v : V) (hv : v ∈ S) : (boundaryGraphOfCopies G left).degree v = r := by
    let inc (K : Finset (Copies G)) := quotientIncidences (ends G) K v
    have hGoneCard : (inc gone).card = T.card := hGoneInc v hv
    have hAll : (inc univ).card = d := by
      rw [← boundary_graph_of_copies_degree]
      have he : boundaryGraphOfCopies G univ = G :=
        MultiGraph.ext_mult (fun e => edge_fibre_card G e)
      rw [he]
      exact hReg v hv
    have hDiff : inc left = inc univ \ inc gone := by
      ext e
      simp only [left,inc,gone,quotientIncidences,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨hAll,hNot⟩,hI⟩
        exact ⟨⟨hAll,hI⟩,fun hh => hNot hh.1⟩
      · rintro ⟨⟨hAll,hI⟩,hNot⟩
        exact ⟨⟨hAll,fun hh => hNot ⟨hh,hI⟩⟩,hI⟩
    rw [boundary_graph_of_copies_degree]
    change (inc left).card = D.card
    have hLe : inc gone ⊆ inc univ := filter_subset_filter _ (subset_univ _)
    rw [hDiff,card_sdiff_of_subset hLe,hAll,hGoneCard]
    omega
  have hCross : crossingCopies (ends G) left S = D.biUnion F := by
    ext e
    constructor
    · intro he
      obtain ⟨hL,hE⟩ := mem_filter.mp he
      have heU : e ∈ univ.biUnion F := hCover.symm ▸ mem_filter.mpr ⟨mem_univ _,hE⟩
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp heU
      rcases hSize c with hOne | hThree
      · exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hOne⟩,hc⟩
      · let c' : ↥T := ⟨c,mem_filter.mpr ⟨mem_univ _,hThree⟩⟩
        have hH : e ∈ H c' := (mem_filter.mp ((hCut c').symm ▸ hc)).1
        exact ((mem_sdiff.mp hL).2 (mem_biUnion.mpr ⟨c',mem_univ _,hH⟩)).elim
    · intro he
      obtain ⟨c,hcD,hc⟩ := mem_biUnion.mp he
      have hE := (mem_filter.mp (hF c hc)).2
      have hNot : e ∉ gone := by
        intro heH
        obtain ⟨c',_,hH⟩ := mem_biUnion.mp heH
        have hc' : e ∈ F c'.val := hCut c' ▸ mem_filter.mpr ⟨hH,hE⟩
        have hn : c ≠ c'.val := by
          intro eq
          have hOne := (mem_filter.mp hcD).2
          have hThree := (mem_filter.mp c'.property).2
          rw [eq] at hOne
          omega
        exact Finset.disjoint_left.mp (hFDis hn) hc hc'
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hNot⟩,hE⟩
  have hCard : (crossingCopies (ends G) left S).card = r := by
    rw [hCross,card_biUnion (fun c _ c' _ hn => hFDis hn)]
    calc
      _ = ∑ _c ∈ D, 1 := sum_congr rfl (fun c hc => (mem_filter.mp hc).2)
      _ = r := by simp only [sum_const,nsmul_eq_mul,mul_one]; rfl
  refine ⟨hDeg,hCross,hCard,?_,hGoneInc⟩
  intro v
  cases v with
  | none => exact (boundary_contracted_degree_none G left S).trans hCard
  | some v => exact (boundary_contracted_degree_some G left S v).trans (hDeg v.val v.property)

private theorem ordinary_core_shore_inter_card (S X : Finset V) :
    (ordinaryCoreShore S X).card = (X ∩ S).card := by
  apply card_bij (fun v _ => v.val)
  · intro v hv
    exact mem_inter.mpr ⟨(mem_filter.mp hv).2,v.property⟩
  · intro v _ w _ he
    exact Subtype.ext he
  · intro v hv
    obtain ⟨hX,hS⟩ := mem_inter.mp hv
    exact ⟨⟨v,hS⟩,mem_filter.mpr ⟨mem_univ _,hX⟩,rfl⟩

/-- In the regular contracted graph a localized odd cut must have a
singleton shore, because there is just one vertex outside the core. -/
theorem lemma528_one_core_odd_cuts (G : MultiGraph V) (S : Finset V) (h a : ℕ)
    (hReg : G.IsRegularOfDegree h) (hEven : Even (Fintype.card V)) (hExc : Sᶜ.card ≤ 1)
    (hPos : 0 < h) (ha : 10*a ≤ h)
    (Q : SimpleGraph ↥S) (hQ : Q ≤ G.supportGraph.induce (S : Set V))
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hMin : ∀ v, h-a ≤ Q.degree v) (hExp : ExpandsInside Q ν τ univ)
    (hRange : τ * S.card ≤ (h : ℝ)/10) (hScale : (h : ℝ) < (ν*S.card)^2) :
    ∀ X : Finset V, Odd X.card → h ≤ G.cutSize X := by
  intro X hOdd
  by_contra! hSmall
  have hNear := ordinary_core_cut_localization G ({()} : Finset Unit) (fun _ => S) (fun _ => Q)
    (fun i _ j _ hn => (hn (Subsingleton.elim i j)).elim) (fun _ _ => hQ)
    h a 0 hPos ha (by simp) ν τ hν hτ (fun _ _ => hMin) (fun _ _ => hExp)
    (fun _ _ => hRange) (fun _ _ => by simpa using hScale) X (by simpa using hSmall.le)
  have hNear' : min (ordinaryCoreShore S X).card (ordinaryCoreShore S X)ᶜ.card ≤ 1 := by
    simpa only [sum_singleton] using hNear
  have hCompl : (ordinaryCoreShore S X)ᶜ = ordinaryCoreShore S Xᶜ := by
    ext v
    simp [ordinaryCoreShore]
  rw [hCompl,ordinary_core_shore_inter_card,ordinary_core_shore_inter_card] at hNear'
  have hSingleton (Y : Finset V) (hY : Odd Y.card) (hInt : (Y ∩ S).card ≤ 1) :
      G.cutSize Y = h := by
    have hDiff : (Y \ S).card ≤ 1 :=
      (card_le_card (fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2)).trans hExc
    have hSum := card_sdiff_add_card_inter Y S
    have hp := Nat.odd_iff.mp hY
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show Y.card = 1 by omega)
    rw [CanonicalAdmissibility.cut_singleton,hReg]
  rcases min_le_iff.mp hNear' with hLeft | hRight
  · exact (not_lt_of_ge (hSingleton X hOdd hLeft).ge) hSmall
  · have hOther := hSingleton Xᶜ (odd_card_compl hEven hOdd) hRight
    rw [G.cutSize_compl] at hOther
    exact (not_lt_of_ge hOther.ge) hSmall

set_option maxHeartbeats 650000 in
/-- Relabel a factorization of the contracted graph by the prescribed
singleton colors, using its incidences at the hub. -/
theorem lemma528_relabel_contracted_singletons (G : MultiGraph V) (S : Finset V)
    (left : Finset (Copies G)) (d : ℕ) (F : Fin d → Finset (Copies G))
    (hDis : Pairwise fun c c' => Disjoint (F c) (F c'))
    (hCross : crossingCopies (ends G) left S = (singletonBoundaryColors F).biUnion F)
    (hReg : (boundaryContractedPiece G left S).IsRegularOfDegree (singletonBoundaryColors F).card)
    (hFactor : Nonempty ((boundaryContractedPiece G left S).EdgeColoring (singletonBoundaryColors F).card)) :
    let D := singletonBoundaryColors F
    ∃ J : ↥D → Finset (Copies G),
      (∀ c, J c ⊆ boundaryShoreCopies G left S) ∧
      (∀ c v, v ∈ S → (quotientIncidences (ends G) (J c) v).card = 1) ∧
      (Pairwise fun c c' => Disjoint (J c) (J c')) ∧
      ∀ c, crossingCopies (ends G) (J c) S = F c.val := by
  intro D
  let E := ↥(boundaryShoreCopies G left S)
  obtain ⟨col,hPalette⟩ := boundary_labelled_perfect_palette
    (fun e : E => boundaryContractEnds G S e.val) (boundaryShoreCopies_no_loop G left S) D.card hReg hFactor
  have hCrossShore {e : Copies G} (he : e ∈ crossingCopies (ends G) left S) :
      e ∈ boundaryShoreCopies G left S := by
    obtain ⟨heF,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heF,h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  have hCrossHub (e : E) : Incident (boundaryContractEnds G S) e.val none ↔
      e.val ∈ crossingCopies (ends G) left S := by
    obtain ⟨he,hs⟩ := mem_filter.mp e.property
    have hx : Incident (boundaryContractEnds G S) e.val none ↔ CopyCrosses S (ends G e.val) := by
      simp only [Incident,boundaryContractEnds,boundaryContractVertex_none,CopyCrosses]
      tauto
    exact ⟨fun h => mem_filter.mpr ⟨he,hx.mp h⟩,fun h => hx.mpr (mem_filter.mp h).2⟩
  have hOne (c : ↥D) : ∃ e, F c.val = {e} := card_eq_one.mp (mem_filter.mp c.property).2
  choose edge hEdge using hOne
  have hMem (c : ↥D) : edge c ∈ F c.val := by rw [hEdge]; exact mem_singleton_self _
  have hCrossEdge (c : ↥D) : edge c ∈ crossingCopies (ends G) left S := by
    rw [hCross]
    exact mem_biUnion.mpr ⟨c.val,c.property,hMem c⟩
  let label (c : ↥D) : E := ⟨edge c,hCrossShore (hCrossEdge c)⟩
  let color (c : ↥D) := col (label c)
  have hAtHub (c : ↥D) : Incident (boundaryContractEnds G S) (label c).val none :=
    (hCrossHub (label c)).mpr (hCrossEdge c)
  have hInj : Function.Injective color := by
    intro c c' he
    obtain ⟨e,_,hUnique⟩ := hPalette none (color c)
    have h₁ := hUnique (label c) ⟨hAtHub c,rfl⟩
    have h₂ := hUnique (label c') ⟨hAtHub c',he.symm⟩
    have hh : edge c = edge c' := congrArg Subtype.val (h₁.trans h₂.symm)
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (hDis hn) (hMem c) (hh.symm ▸ hMem c')
  let J (c : ↥D) := (boundaryShoreCopies G left S).attach.biUnion (fun e =>
    if col e = color c then {e.val} else ∅)
  have hJ (c : ↥D) (e : Copies G) : e ∈ J c ↔ ∃ (he : e ∈ boundaryShoreCopies G left S),
      col ⟨e,he⟩ = color c := by
    constructor
    · intro he
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp he
      by_cases hc : col u = color c
      · have heq : e = u.val := by simpa [hc] using hu
        subst e
        exact ⟨u.property,hc⟩
      · simp [hc] at hu
    · rintro ⟨he,hc⟩
      exact mem_biUnion.mpr ⟨⟨e,he⟩,mem_attach _ _,by simp [hc]⟩
  refine ⟨J,fun c e he => ((hJ c e).mp he).choose,?_,?_,?_⟩
  · intro c v hv
    let x : ↥S := ⟨v,hv⟩
    obtain ⟨e,⟨hInc,hCol⟩,hUnique⟩ := hPalette (some x) (color c)
    have heJ : e.val ∈ J c := (hJ c e.val).mpr ⟨e.property,hCol⟩
    have heI : Incident (ends G) e.val v := (boundaryContractEnds_some G S e.val x).mp hInc
    have heq : quotientIncidences (ends G) (J c) v = {e.val} := by
      ext f
      simp only [quotientIncidences,mem_filter,mem_singleton]
      constructor
      · rintro ⟨hfJ,hfI⟩
        obtain ⟨hf,hfCol⟩ := (hJ c f).mp hfJ
        exact congrArg Subtype.val (hUnique ⟨f,hf⟩
          ⟨(boundaryContractEnds_some G S f x).mpr hfI,hfCol⟩)
      · rintro rfl
        exact ⟨heJ,heI⟩
    rw [heq,card_singleton]
  · intro c c' hn
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨he,h₁⟩ := (hJ c e).mp he
    obtain ⟨he',h₂⟩ := (hJ c' e).mp he'
    exact hn (hInj (h₁.symm.trans h₂))
  · intro c
    rw [hEdge]
    ext e
    simp only [crossingCopies,mem_filter,mem_singleton]
    constructor
    · rintro ⟨he,hE⟩
      obtain ⟨he,hc⟩ := (hJ c e).mp he
      obtain ⟨u,_,hu⟩ := hPalette none (color c)
      have hx : e ∈ crossingCopies (ends G) left S := mem_filter.mpr ⟨(mem_filter.mp he).1,hE⟩
      have h₁ := hu ⟨e,he⟩ ⟨(hCrossHub ⟨e,he⟩).mpr hx,hc⟩
      have h₂ := hu (label c) ⟨hAtHub c,rfl⟩
      exact congrArg Subtype.val (h₁.trans h₂.symm)
    · rintro rfl
      exact ⟨(hJ c _).mpr ⟨(label c).property,rfl⟩,(mem_filter.mp (hCrossEdge c)).2⟩

/-- Restore the triple colors after relabeling the factorization of the
contracted residual, keeping the prescribed boundary copies per color. -/
theorem lemma528_restore_boundary_coloring (G : MultiGraph V) (S : Finset V) (d : ℕ)
    (F : Fin d → Finset (Copies G))
    (hReg : ∀ v ∈ S, G.degree v = d)
    (hSize : ∀ c, (F c).card = 1 ∨ (F c).card = 3)
    (hF : ∀ c, F c ⊆ crossingCopies (ends G) univ S)
    (hFDis : Pairwise fun c c' => Disjoint (F c) (F c'))
    (hCover : univ.biUnion F = crossingCopies (ends G) univ S)
    (H : ↥(tripleBoundaryColors F) → Finset (Copies G))
    (hPerfect : ∀ c v, v ∈ S → (quotientIncidences (ends G) (H c) v).card = 1)
    (hDis : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hCut : ∀ c, crossingCopies (ends G) (H c) S = F c.val)
    (hShore : ∀ c, H c ⊆ boundaryShoreCopies G univ S)
    (hFactor : Nonempty ((boundaryContractedPiece G (univ \ univ.biUnion H) S).EdgeColoring
      (singletonBoundaryColors F).card)) :
    ∃ P : Fin d → Finset (Copies G),
      (∀ c, P c ⊆ boundaryShoreCopies G univ S) ∧
      (∀ c v, v ∈ S → (quotientIncidences (ends G) (P c) v).card = 1) ∧
      (Pairwise fun c c' => Disjoint (P c) (P c')) ∧
      (∀ c, crossingCopies (ends G) (P c) S = F c) := by
  let T := tripleBoundaryColors F
  let D := singletonBoundaryColors F
  let left := univ \ univ.biUnion H
  obtain ⟨_,hCross,_,hReg',_⟩ :=
    lemma528_residual_degree_and_boundary G S d F hReg hSize hF hFDis hCover H hPerfect hDis hCut
  obtain ⟨J,hJ,hJP,hJD,hJC⟩ := lemma528_relabel_contracted_singletons G S left d F hFDis hCross hReg' hFactor
  have hOne (c : Fin d) (hn : c ∉ T) : c ∈ D := by
    rcases hSize c with h | h
    · exact mem_filter.mpr ⟨mem_univ _,h⟩
    · exact (hn (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
  let P (c : Fin d) := if hc : c ∈ T then H ⟨c,hc⟩ else J ⟨c,hOne c hc⟩
  have hJH (c : ↥D) (c' : ↥T) : Disjoint (J c) (H c') := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    have hl : e ∈ left := (mem_filter.mp (hJ c he)).1
    exact (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨c',mem_univ _,he'⟩)
  have hJn (c : ↥D) : J c ⊆ boundaryShoreCopies G univ S := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hJ c he)).2⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro c
    by_cases hc : c ∈ T
    · simpa only [P,dite_eq_left hc] using hShore ⟨c,hc⟩
    · simpa only [P,dite_eq_right hc] using hJn ⟨c,hOne c hc⟩
  · intro c v hv
    by_cases hc : c ∈ T
    · simpa only [P,dite_eq_left hc] using hPerfect ⟨c,hc⟩ v hv
    · simpa only [P,dite_eq_right hc] using hJP ⟨c,hOne c hc⟩ v hv
  · intro c c' hn
    by_cases hc : c ∈ T <;> by_cases hc' : c' ∈ T
    · simpa only [P,dite_eq_left hc,dite_eq_left hc'] using
        hDis (show (⟨c,hc⟩ : ↥T) ≠ ⟨c',hc'⟩ from fun h => hn (congrArg Subtype.val h))
    · simpa only [P,dite_eq_left hc,dite_eq_right hc'] using (hJH ⟨c',hOne c' hc'⟩ ⟨c,hc⟩).symm
    · simpa only [P,dite_eq_right hc,dite_eq_left hc'] using hJH ⟨c,hOne c hc⟩ ⟨c',hc'⟩
    · simpa only [P,dite_eq_right hc,dite_eq_right hc'] using
        hJD (show (⟨c,hOne c hc⟩ : ↥D) ≠ ⟨c',hOne c' hc'⟩ from fun h => hn (congrArg Subtype.val h))
  · intro c
    by_cases hc : c ∈ T
    · simpa only [P,dite_eq_left hc] using hCut ⟨c,hc⟩
    · simpa only [P,dite_eq_right hc] using hJC ⟨c,hOne c hc⟩

private theorem lemma528_transport_expansion {W : Type*}
    {f₁ f₂ : Fintype W} {e₁ e₂ : DecidableEq W}
    {P : SimpleGraph W} {d₁ d₂ : DecidableRel P.Adj}
    {ν τ : ℝ} {U : Finset W}
    (h : @ExpandsInside W f₁ e₁ P d₁ ν τ U) : @ExpandsInside W f₂ e₂ P d₂ ν τ U := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim e₁ e₂
  cases Subsingleton.elim d₁ d₂
  exact h

set_option maxHeartbeats 800000 in
/-- The original core is the entire contracted graph except the hub.
The induced support on it has exactly the residual core adjacencies. -/
theorem lemma528_contracted_core_ready (G : MultiGraph V) (left : Finset (Copies G)) (S : Finset V)
    (h a : ℕ) (ν τ : ℝ) (hOdd : Odd S.card)
    (hReg : (boundaryContractedPiece G left S).IsRegularOfDegree h)
    (hMin : ∀ v : ↥S, h-a ≤ ((boundaryGraphOfCopies G left).supportGraph.induce (S : Set V)).degree v)
    (hExp : ExpandsInside ((boundaryGraphOfCopies G left).supportGraph.induce (S : Set V)) ν τ univ)
    (hPos : 0 < h) (ha : 10*a ≤ h) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hRange : τ * S.card ≤ (h : ℝ) / 10) (hScale : (h : ℝ) < (ν*S.card)^2) :
    let G' := boundaryContractedPiece G left S
    let A : Finset (Option ↥S) := univ.erase none
    A.card = S.card ∧ Aᶜ.card = 1 ∧
    (∀ v : ↥A, h-a ≤ (G'.supportGraph.induce (A : Set (Option ↥S))).degree v) ∧
    ExpandsInside (G'.supportGraph.induce (A : Set (Option ↥S))) ν τ univ ∧
    ∀ X, Odd X.card → h ≤ G'.cutSize X := by
  intro G' A
  have hEven : Even (Fintype.card (Option ↥S)) := by
    rw [Fintype.card_option,Fintype.card_coe]
    exact hOdd.add_odd (by decide)
  have hCard : A.card = S.card := by
    dsimp [A]
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_coe]
    omega
  have hComp : Aᶜ.card = 1 := by
    rw [card_compl,Fintype.card_option,Fintype.card_coe,hCard]
    omega
  let e : ↥S ≃ ↥A := Equiv.ofBijective (fun v => ⟨some v,mem_erase.mpr ⟨by simp,mem_univ _⟩⟩) (by
    constructor
    · intro x y he
      exact Option.some.inj (congrArg Subtype.val he)
    · rintro ⟨v,hv⟩
      cases v with
      | none => exact ((mem_erase.mp hv).1 rfl).elim
      | some v => exact ⟨v,rfl⟩)
  let P := (boundaryGraphOfCopies G left).supportGraph.induce (S : Set V)
  let Q := G'.supportGraph.induce (A : Set (Option ↥S))
  have hAdj (v w : ↥S) : Q.Adj (e v) (e w) ↔ P.Adj v w := by
    change 0 < G'.mult s(some v,some w) ↔ 0 < (boundaryGraphOfCopies G left).mult s(v.val,w.val)
    rw [boundary_contracted_mult_some]
  have hDeg (v : ↥S) : Q.degree (e v) = P.degree v := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_bij (fun w _ => e.symm w)
    · intro w hw
      have h := (mem_neighborFinset Q _ _).mp hw
      rw [← e.apply_symm_apply w] at h
      exact (mem_neighborFinset P _ _).mpr ((hAdj _ _).mp h)
    · intro w _ w' _ he
      exact e.symm.injective he
    · intro w hw
      exact ⟨e w,(mem_neighborFinset Q _ _).mpr ((hAdj _ _).mpr ((mem_neighborFinset P _ _).mp hw)),
        e.symm_apply_apply w⟩
  have hMin' (v : ↥A) : h-a ≤ Q.degree v := by
    rw [← e.apply_symm_apply v,hDeg]
    exact hMin (e.symm v)
  have hExp' : ExpandsInside Q ν τ univ := by
    have he : (univ : Finset ↥S).map e.toEmbedding = univ := by
      exact map_univ_equiv e
    have h := expandsInside_induced_image P Q e.toEmbedding hAdj hExp
    rw [he] at h
    exact h
  refine ⟨hCard,hComp,hMin',hExp',?_⟩
  have heq : (inferInstance : DecidableEq (Option ↥S)) = Classical.decEq _ := Subsingleton.elim _ _
  have hReg₀ : @MultiGraph.IsRegularOfDegree (Option ↥S) _ (Classical.decEq _) G' h := by
    rw [← heq]
    exact hReg
  have hComp₀ : (@compl (Finset (Option ↥S)) (@BooleanAlgebra.toCompl _
      (@Finset.booleanAlgebra (Option ↥S) _ (Classical.decEq _))) A).card ≤ 1 := by
    rw [← heq]
    exact hComp.le
  have hOddCuts := lemma528_one_core_odd_cuts G' A h a hReg₀ hEven hComp₀ hPos ha Q le_rfl ν τ hν hτ
    hMin' (lemma528_transport_expansion hExp') (by rwa [hCard]) (by rwa [hCard])
  intro X hX
  have hCutEq : @MultiGraph.cutSize (Option ↥S) _ (Classical.decEq _) G' X = G'.cutSize X := by
    rw [← heq]
  rw [← hCutEq]
  exact hOddCuts X hX

/-- With one incidence per color at each core vertex, an edge-disjoint
palette using all colors covers every original copy incident to the core. -/
theorem lemma528_palette_covers_shore (G : MultiGraph V) (S : Finset V) (d : ℕ)
    (hReg : ∀ v ∈ S, G.degree v = d) (P : Fin d → Finset (Copies G))
    (hSub : ∀ c, P c ⊆ boundaryShoreCopies G univ S)
    (hPerfect : ∀ c v, v ∈ S → (quotientIncidences (ends G) (P c) v).card = 1)
    (hDis : Pairwise fun c c' => Disjoint (P c) (P c')) :
    univ.biUnion P = boundaryShoreCopies G univ S := by
  have hLocal (v : V) (hv : v ∈ S) :
      quotientIncidences (ends G) (univ.biUnion P) v = quotientIncidences (ends G) univ v := by
    let inc (F : Finset (Copies G)) := quotientIncidences (ends G) F v
    apply eq_of_subset_of_card_le (show inc (univ.biUnion P) ⊆ inc univ from
      filter_subset_filter _ (subset_univ _))
    have hEq : inc (univ.biUnion P) = univ.biUnion (fun c => inc (P c)) := by
      ext e
      simp only [inc,quotientIncidences,mem_filter,mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨⟨c,hc⟩,he⟩
        exact ⟨c,hc,he⟩
      · rintro ⟨c,hc,he⟩
        exact ⟨⟨c,hc⟩,he⟩
    have hPair : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (fun c => inc (P c)) :=
      fun c _ c' _ hn => (hDis hn).mono (filter_subset _ _) (filter_subset _ _)
    have hAll : (inc univ).card = d := by
      rw [← boundary_graph_of_copies_degree]
      have he : boundaryGraphOfCopies G univ = G :=
        MultiGraph.ext_mult (fun e => edge_fibre_card G e)
      rw [he]
      exact hReg v hv
    change (inc univ).card ≤ (inc (univ.biUnion P)).card
    rw [hAll,hEq,card_biUnion hPair]
    simp [inc,hPerfect,hv]
  apply subset_antisymm
  · intro e he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact hSub c hc
  · intro e he
    have hAt (w : V) (hw : w ∈ S) (hi : Incident (ends G) e w) : e ∈ univ.biUnion P := by
      have heI : e ∈ quotientIncidences (ends G) univ w := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [← hLocal w hw] at heI
      exact (mem_filter.mp heI).1
    rcases (mem_filter.mp he).2 with hx | hx
    · exact hAt _ hx (Or.inl rfl)
    · exact hAt _ hx (Or.inr rfl)

set_option maxHeartbeats 2400000 in
/-- Lemma 5.28. A linear palette of singleton boundary colors pays for
the internal completion and the factorization of the contracted residual. -/
theorem chen_shan_lemma528 (γ ν σ : ℝ)
    (hγ : 0 < γ) (hν : 0 < ν) (hνσ : ν ≤ σ) (hσ : σ ≤ min (γ/2) (1/2) / 8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} [Fintype V] (G : MultiGraph V) (S : Finset V) (d a : ℕ)
        (F : Fin d → Finset (Copies G)),
      N ≤ S.card → Odd S.card → (∀ v ∈ S, G.degree v = d) →
      (a : ℝ) ≤ δ*S.card →
      (∀ v : ↥S, d-a ≤ (G.supportGraph.induce (S : Set V)).degree v) →
      ExpandsInside (G.supportGraph.induce (S : Set V)) ν σ univ →
      (∀ c, F c ⊆ crossingCopies (ends G) univ S) →
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
      (Pairwise fun c c' => Disjoint (F c) (F c')) →
      (∀ c, (F c).card = 1 ∨ (F c).card = 3) →
      univ.biUnion F = crossingCopies (ends G) univ S →
      γ * (S.card : ℝ) ≤ (singletonBoundaryColors F).card →
      ∃ P : Fin d → Finset (Copies G),
        (∀ c, P c ⊆ boundaryShoreCopies G univ S) ∧
        (∀ c v, v ∈ S → (quotientIncidences (ends G) (P c) v).card = 1) ∧
        (Pairwise fun c c' => Disjoint (P c) (P c')) ∧
        (∀ c, crossingCopies (ends G) (P c) S = F c) ∧
        univ.biUnion P = boundaryShoreCopies G univ S := by
  let β := min (γ/2) (1/2)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hβγ : β ≤ γ/2 := min_le_left _ _
  have hβHalf : β ≤ 1/2 := min_le_right _ _
  have hβ₁ : β ≤ 1 := hβHalf.trans (by norm_num)
  let τ₀ := β/16
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτa : τ₀ ≤ β/8 := by dsimp [τ₀]; linarith
  have hτHalf : τ₀ ≤ 1/2 := by dsimp [τ₀]; linarith
  obtain ⟨εP,νP,NP,hεP,hνP,hPack⟩ := exists_lemma528_triple_core_packing.{u} β γ ν σ τ₀
    hβ hβ₁ hγ hν hνσ hσ hτ₀
  let ν₀ := min νP τ₀
  have hν₀ : 0 < ν₀ := lt_min hνP hτ₀
  obtain ⟨εF,NF,hεF,hFactor⟩ := corollary520_factorization_few_exceptions.{u} β ν₀ τ₀
    hβ hβ₁ hν₀ (min_le_right _ _) hτa
  let δ := min εP (min (εF/2) (min (γ/10) 1))
  have hδ : 0 < δ := lt_min hεP (lt_min (by positivity) (lt_min (by positivity) zero_lt_one))
  let K := max (max (NP : ℝ) NF) (max (3/εP) (max (2/εF) (max (2/ν₀^2) 1)))
  obtain ⟨N,hN⟩ := exists_nat_gt K
  refine ⟨δ,N,hδ,?_⟩
  intro V _ G S d a F hn hOdd hReg ha hMin hExp hF hMatch hFDis hSize hCover hSingle
  have hK : K < (S.card : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hNP : NP ≤ S.card := by
    exact_mod_cast ((le_max_left (NP : ℝ) NF).trans ((le_max_left _ _).trans hK.le))
  have hNF : NF ≤ S.card := by
    exact_mod_cast ((le_max_right (NP : ℝ) NF).trans ((le_max_left _ _).trans hK.le))
  have h3 : (3 : ℝ) ≤ εP*S.card := by
    rw [mul_comm εP]
    exact (div_le_iff₀ hεP).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hK.le))
  have h2 : (2 : ℝ) ≤ εF*S.card := by
    rw [mul_comm εF]
    exact (div_le_iff₀ hεF).mp ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hK.le)))
  have hL : 2/ν₀^2 < (S.card : ℝ) :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hK)))
  have hm : (1 : ℝ) ≤ S.card :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hK.le)))
  have hδPack : δ ≤ εP := min_le_left _ _
  have hδFactor : δ ≤ εF/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδSmall : δ ≤ γ/10 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδOne : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSmallP : (a : ℝ) ≤ εP*S.card :=
    ha.trans (mul_le_mul_of_nonneg_right hδPack (Nat.cast_nonneg _))
  have hPalette := triple_and_singleton_palette_card F hSize
  rw [Fintype.card_fin] at hPalette
  have hD : ((singletonBoundaryColors F).card : ℝ) ≤ d := by exact_mod_cast (show
    (singletonBoundaryColors F).card ≤ d by omega)
  have hDensity : β * (S.card : ℝ) ≤ d :=
    (mul_le_mul_of_nonneg_right (by linarith only [hβγ,hγ]) (Nat.cast_nonneg _)).trans (hSingle.trans hD)
  obtain ⟨J,Q,hQ,hRobust,hPerfect,hDis,hCut,hSaved,hShore⟩ :=
    hPack G S d a F hNP hDensity hOdd hReg hMin hExp h3 hSmallP hF hMatch hFDis hSize hSingle
  let T := tripleBoundaryColors F
  let H (c : ↥T) := F c.val ∪ J c
  let left := univ \ univ.biUnion H
  let R := boundaryGraphOfCopies G left
  let h := (singletonBoundaryColors F).card
  obtain ⟨_,hCross,_,hReg',hGoneInc⟩ :=
    lemma528_residual_degree_and_boundary G S d F hReg hSize hF hFDis hCover H hPerfect hDis hCut
  have hSupport (v : ↥S) : h-a ≤ (R.supportGraph.induce (S : Set V)).degree v := by
    have hl := boundary_residual_core_support_degree_le_removed G S (univ.biUnion H) v
    rw [hGoneInc v.val v.property] at hl
    have hOrig := hMin v
    change (G.supportGraph.induce (S : Set V)).degree v ≤
      (R.supportGraph.induce (S : Set V)).degree v + T.card at hl
    change T.card + h = d at hPalette
    omega
  have hQ' : Q ≤ R.supportGraph.induce (S : Set V) :=
    boundary_residual_support_contains_unused_core G S Q hQ H hSaved
  have hExpand : ExpandsInside (R.supportGraph.induce (S : Set V)) ν₀ τ₀ univ :=
    expandsInside_mono_margin _ (min_le_left _ _) (boundary_core_expands_of_le _ _ hQ' hRobust)
  have hPositive : 0 < h := by
    have hp : 0 < γ*(S.card : ℝ) := mul_pos hγ (by linarith only [hm])
    exact_mod_cast hp.trans_le hSingle
  have hSmall : 10*a ≤ h := by
    have hh := ha.trans (mul_le_mul_of_nonneg_right hδSmall (Nat.cast_nonneg _))
    exact_mod_cast (show (10 : ℝ)*a ≤ h by linarith only [hh,hSingle])
  have hRange : τ₀ * S.card ≤ (h : ℝ)/10 := by
    dsimp [τ₀]
    have hl := mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg (α := ℝ) S.card)
    have hγm : 0 ≤ γ*(S.card : ℝ) := by positivity
    linarith only [hl,hSingle,hγm]
  have hScale : (h : ℝ) < (ν₀*S.card)^2 := by
    have hmPos : 0 < S.card := by exact_mod_cast (show (0 : ℝ) < S.card by linarith only [hm])
    let v : ↥S := ⟨(card_pos.mp hmPos).choose,(card_pos.mp hmPos).choose_spec⟩
    have hInt : (G.supportGraph.induce (S : Set V)).degree v ≤ S.card := by
      rw [← card_neighborFinset_eq_degree,← Fintype.card_coe S]
      exact card_le_univ _
    have hDm : d ≤ S.card + a := by have hp := hMin v; omega
    have haOne := ha.trans (mul_le_mul_of_nonneg_right hδOne (Nat.cast_nonneg (α := ℝ) S.card))
    have hd : (d : ℝ) ≤ (S.card : ℝ) + a := by exact_mod_cast hDm
    have hs := (div_lt_iff₀ (by positivity : 0 < ν₀^2)).mp hL
    have hh := mul_lt_mul_of_pos_left hs (by exact_mod_cast hmPos : 0 < (S.card : ℝ))
    change (h : ℝ) ≤ d at hD
    nlinarith only [hD,hd,haOne,hh]
  let G' := boundaryContractedPiece G left S
  let A : Finset (Option ↥S) := univ.erase none
  obtain ⟨hA,hExc,hMinA,hExpA,hOddCuts⟩ :=
    lemma528_contracted_core_ready G left S h a ν₀ τ₀ hOdd hReg' hSupport hExpand
      hPositive hSmall hν₀.le hτHalf hRange hScale
  have hOrder : Fintype.card (Option ↥S) = S.card + 1 := by
    rw [Fintype.card_option,Fintype.card_coe]
  have hAN : A.Nonempty := by
    apply card_pos.mp
    rw [hA]
    exact_mod_cast (show (0 : ℝ) < S.card by linarith only [hm])
  have hGrowth : β * (Fintype.card (Option ↥S) : ℝ) ≤ γ*S.card := by
    rw [hOrder,Nat.cast_add,Nat.cast_one]
    have hk := mul_le_mul_of_nonneg_right hβγ (show 0 ≤ (S.card : ℝ)+1 by positivity)
    have hl := mul_le_mul_of_nonneg_left hm hγ.le
    linarith only [hk,hl]
  have hSizeA : β * (Fintype.card (Option ↥S) : ℝ) ≤ A.card := by
    rw [hOrder,Nat.cast_add,Nat.cast_one,hA]
    have hh := mul_le_mul_of_nonneg_right hβHalf (show 0 ≤ (S.card : ℝ)+1 by positivity)
    linarith only [hh,hm]
  have hErr : (a : ℝ)+1 ≤ εF*Fintype.card (Option ↥S) := by
    rw [hOrder,Nat.cast_add,Nat.cast_one]
    have hh := ha.trans (mul_le_mul_of_nonneg_right hδFactor (Nat.cast_nonneg (α := ℝ) S.card))
    linarith only [hh,h2,hεF]
  have heq : (inferInstance : DecidableEq (Option ↥S)) = Classical.decEq _ := Subsingleton.elim _ _
  have hFactor' : Nonempty (@MultiGraph.EdgeColoring (Option ↥S) _ (Classical.decEq _) G' h) := by
    have hReg₀ : @MultiGraph.IsRegularOfDegree (Option ↥S) _ (Classical.decEq _) G' h := by
      rw [← heq]
      exact hReg'
    have hOdd₀ (X : Finset (Option ↥S)) (hx : Odd X.card) :
        h ≤ @MultiGraph.cutSize (Option ↥S) _ (Classical.decEq _) G' X := by
      rw [← heq]
      exact hOddCuts X hx
    have hExc₀ : (@compl (Finset (Option ↥S)) (@BooleanAlgebra.toCompl _
        (@Finset.booleanAlgebra (Option ↥S) _ (Classical.decEq _))) A).card = 1 := by
      rw [← heq]
      exact hExc
    obtain ⟨D,_⟩ := hFactor G' h a A ∅ (by simp) hAN
      (Or.inl ⟨rfl,by simpa only [union_empty,hExc₀] using (show 1 ≤ 3 by decide)⟩)
      (by rw [hOrder]; omega) (hGrowth.trans hSingle) hReg₀ hOdd₀ hErr (by
        intro b
        cases b
        · dsimp only
          intro _
          exact ⟨hSizeA,_,le_rfl,hMinA,lemma528_transport_expansion hExpA⟩
        · simp)
    exact ⟨D⟩
  rw [← heq] at hFactor'
  obtain ⟨P,hP,hPD,hPDis,hPC⟩ := lemma528_restore_boundary_coloring G S d F hReg hSize hF hFDis hCover H
    hPerfect hDis hCut hShore hFactor'
  exact ⟨P,hP,hPD,hPDis,hPC,lemma528_palette_covers_shore G S d hReg P hP hPD hPDis⟩

end OverfullWork.ChenShan
