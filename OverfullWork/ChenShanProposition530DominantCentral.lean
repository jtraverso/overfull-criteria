module

public import OverfullWork.ChenShanProposition530Dominant

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l
variable {V : Type u} {Q : Type l} [Fintype V]

abbrev Lemma530DominantVertex (P : QuotientParts V Q) (q : Q) :=
  ↥(P.shore {q}) ⊕ {i : Q // i ≠ q}

theorem lemma530_dominant_mem_shore (P : QuotientParts V Q) (q : Q) (v : V) :
    v ∈ P.shore {q} ↔ P.part v = q := by
  simp [QuotientParts.shore]

/-- Leave the center vertices in place and contract every other part
to its own labelled hub. -/
noncomputable def lemma530DominantPoint (P : QuotientParts V Q) (q : Q) (v : V) :
    Lemma530DominantVertex P q :=
  if h : v ∈ P.shore {q} then .inl ⟨v,h⟩
  else .inr ⟨P.part v,fun he => h ((lemma530_dominant_mem_shore P q v).mpr he)⟩

theorem lemma530_dominant_point_core (P : QuotientParts V Q) (q : Q)
    (v : V) (w : ↥(P.shore {q})) :
    lemma530DominantPoint P q v = .inl w ↔ v = w.val := by
  by_cases h : v ∈ P.shore {q}
  · simp [lemma530DominantPoint,h,Subtype.ext_iff]
  · exact ⟨by simp [lemma530DominantPoint,h],fun he => (h (he.symm ▸ w.property)).elim⟩

theorem lemma530_dominant_point_hub (P : QuotientParts V Q) (q : Q)
    (v : V) (i : {i : Q // i ≠ q}) :
    lemma530DominantPoint P q v = .inr i ↔ v ∈ P.shore {i.val} := by
  by_cases h : v ∈ P.shore {q}
  · have hNe : P.part v ≠ i.val :=
      fun he => i.property (he.symm.trans ((lemma530_dominant_mem_shore P q v).mp h))
    simp [lemma530DominantPoint,h,hNe,lemma530_dominant_mem_shore]
  · simp [lemma530DominantPoint,h,Subtype.ext_iff,lemma530_dominant_mem_shore]

noncomputable def lemma530DominantEnds (P : QuotientParts V Q) (q : Q)
    (G : MultiGraph V) (F : Finset (Copies G)) (e : ↥(boundaryShoreCopies G F (P.shore {q}))) :
    Lemma530DominantVertex P q × Lemma530DominantVertex P q :=
  (lemma530DominantPoint P q (ends G e.val).1, lemma530DominantPoint P q (ends G e.val).2)

theorem lemma530_dominant_ends_ne (P : QuotientParts V Q) (q : Q)
    (G : MultiGraph V) (F : Finset (Copies G)) (e : ↥(boundaryShoreCopies G F (P.shore {q}))) :
    (lemma530DominantEnds P q G F e).1 ≠ (lemma530DominantEnds P q G F e).2 := by
  intro he
  have hAt (v : V) (hv : v ∈ P.shore {q}) : lemma530DominantPoint P q v = .inl ⟨v,hv⟩ :=
    (lemma530_dominant_point_core P q v _).mpr rfl
  rcases (mem_filter.mp e.property).2 with h | h
  · exact MultiGraph.GeneralCopies.loopless G e.val
      (((lemma530_dominant_point_core P q _ ⟨_,h⟩).mp (he.symm.trans (hAt _ h))).symm)
  · exact MultiGraph.GeneralCopies.loopless G e.val
      ((lemma530_dominant_point_core P q _ ⟨_,h⟩).mp (he.trans (hAt _ h)))

/-- The central graph of the dominant-star case, using exactly the
original labelled copies incident to the center. -/
noncomputable def lemma530DominantGraph (P : QuotientParts V Q) (q : Q)
    (G : MultiGraph V) (F : Finset (Copies G)) : MultiGraph (Lemma530DominantVertex P q) :=
  boundaryLabelledGraph (lemma530DominantEnds P q G F) (lemma530_dominant_ends_ne P q G F)

theorem lemma530_dominant_incident_core (P : QuotientParts V Q) (q : Q)
    (G : MultiGraph V) (F : Finset (Copies G))
    (e : ↥(boundaryShoreCopies G F (P.shore {q}))) (v : ↥(P.shore {q})) :
    Incident (lemma530DominantEnds P q G F) e (.inl v) ↔ Incident (ends G) e.val v.val := by
  simp [Incident,lemma530DominantEnds,lemma530_dominant_point_core]

theorem lemma530_dominant_incident_hub (P : QuotientParts V Q) (q : Q)
    (G : MultiGraph V) (F : Finset (Copies G))
    (e : ↥(boundaryShoreCopies G F (P.shore {q}))) (i : {i : Q // i ≠ q}) :
    Incident (lemma530DominantEnds P q G F) e (.inr i) ↔
      e.val ∈ crossingCopies (ends G) F (P.shore {i.val}) := by
  have hSep (v : V) (hv : v ∈ P.shore {q}) : v ∉ P.shore {i.val} := by
    intro hi
    exact i.property (((lemma530_dominant_mem_shore P i.val v).mp hi).symm.trans
      ((lemma530_dominant_mem_shore P q v).mp hv))
  have hT := (mem_filter.mp e.property).2
  have hF := (mem_filter.mp e.property).1
  simp only [Incident,lemma530DominantEnds,lemma530_dominant_point_hub]
  constructor
  · intro h
    refine mem_filter.mpr ⟨hF,?_⟩
    rcases hT with h₀ | h₁
    · exact Or.inr ⟨h.resolve_left (hSep _ h₀),hSep _ h₀⟩
    · exact Or.inl ⟨h.resolve_right (hSep _ h₁),hSep _ h₁⟩
  · exact fun h => (mem_filter.mp h).2.imp And.left And.left

/-- Every copy crossing a noncenter part is retained in the central
graph as soon as all joining copies touch the center. -/
theorem lemma530_dominant_crossing_retained
    (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G))
    (hCenter : ∀ e ∈ F, e ∈ P.real G → (ends G e).1 ∈ P.shore {q} ∨ (ends G e).2 ∈ P.shore {q})
    (i : Q) : crossingCopies (ends G) F (P.shore {i}) ⊆ boundaryShoreCopies G F (P.shore {q}) := by
  intro e he
  obtain ⟨heF,heC⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨heF,hCenter e heF ((P.mem_real_iff G e).mpr ?_)⟩
  intro h
  simp [CopyCrosses,QuotientParts.shore,h] at heC

set_option maxHeartbeats 500000 in
/-- Center degrees are unchanged, and each hub inherits the size
of the tight cut of its original part. -/
theorem lemma530_dominant_regular [Fintype Q]
    (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G)) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hCenter : ∀ e ∈ F, e ∈ P.real G → (ends G e).1 ∈ P.shore {q} ∨ (ends G e).2 ∈ P.shore {q})
    (hCut : ∀ i, i ≠ q → (crossingCopies (ends G) F (P.shore {i})).card = k) :
    (lemma530DominantGraph P q G F).IsRegularOfDegree k := by
  let E := ↥(boundaryShoreCopies G F (P.shore {q}))
  intro w
  refine (show (lemma530DominantGraph P q G F).degree w =
      (quotientIncidences (lemma530DominantEnds P q G F) (univ : Finset E) w).card from
    boundary_labelled_graph_degree (lemma530DominantEnds P q G F) _ w).trans ?_
  cases w with
  | inl v =>
    have hc : (quotientIncidences (lemma530DominantEnds P q G F) (univ : Finset E) (.inl v)).card =
        (quotientIncidences (ends G) F v.val).card := by
      apply card_bij (fun e _ => e.val)
      · intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp e.property).1,
          (lemma530_dominant_incident_core P q G F e v).mp (mem_filter.mp he).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro e he
        obtain ⟨heF,heI⟩ := mem_filter.mp he
        have hT : (ends G e).1 ∈ P.shore {q} ∨ (ends G e).2 ∈ P.shore {q} := by
          rcases heI with h | h
          · exact Or.inl (h.symm ▸ v.property)
          · exact Or.inr (h.symm ▸ v.property)
        let x : E := ⟨e,mem_filter.mpr ⟨heF,hT⟩⟩
        exact ⟨x,mem_filter.mpr ⟨mem_univ _,(lemma530_dominant_incident_core P q G F x v).mpr heI⟩,rfl⟩
    rw [hc,← boundary_graph_of_copies_degree,hReg]
  | inr i =>
    have hc : (quotientIncidences (lemma530DominantEnds P q G F) (univ : Finset E) (.inr i)).card =
        (crossingCopies (ends G) F (P.shore {i.val})).card := by
      apply card_bij (fun e _ => e.val)
      · exact fun e he => (lemma530_dominant_incident_hub P q G F e i).mp (mem_filter.mp he).2
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro e he
        let x : E := ⟨e,lemma530_dominant_crossing_retained P q G F hCenter i.val he⟩
        exact ⟨x,mem_filter.mpr ⟨mem_univ _,(lemma530_dominant_incident_hub P q G F x i).mpr he⟩,rfl⟩
    exact hc.trans (hCut i.val i.property)

/-- The ordinary core of the dominant central graph consists of the
uncontracted center vertices. -/
noncomputable def lemma530DominantCore [Fintype Q] (P : QuotientParts V Q) (q : Q) :
    Finset (Lemma530DominantVertex P q) :=
  univ.filter (fun x => ∃ v : ↥(P.shore {q}), x = Sum.inl v)

noncomputable def lemma530DominantCoreEquiv [Fintype Q] (P : QuotientParts V Q) (q : Q) :
    ↥(P.shore {q}) ≃ ↥(lemma530DominantCore P q) :=
  Equiv.ofBijective (fun v => ⟨Sum.inl v,mem_filter.mpr ⟨mem_univ _,v,rfl⟩⟩) (by
    constructor
    · intro v w he
      exact Sum.inl.inj (congrArg Subtype.val he)
    · intro w
      obtain ⟨v,hv⟩ := (mem_filter.mp w.property).2
      exact ⟨v,Subtype.ext hv.symm⟩)

theorem lemma530_dominant_hub_count [Fintype Q] (P : QuotientParts V Q) (q : Q)
    (hOrder : Fintype.card Q = 4) :
    (lemma530DominantCore P q)ᶜ.card = 3 := by
  have hA : (lemma530DominantCore P q).card = (P.shore {q}).card := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (lemma530DominantCoreEquiv P q)).symm
  have hQ : Fintype.card {i : Q // i ≠ q} = 3 := by
    rw [Fintype.card_subtype_compl (fun i : Q => i = q),Fintype.card_subtype_eq,hOrder]
  rw [card_compl,hA,Fintype.card_sum,Fintype.card_coe,hQ]
  omega

/-- Because every retained label touches the center, the hubs are
independent. -/
theorem lemma530_dominant_hubs_independent [Fintype Q]
    (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G))
    (x : Lemma530DominantVertex P q) (hx : x ∉ lemma530DominantCore P q)
    (y : Lemma530DominantVertex P q) (hy : y ∉ lemma530DominantCore P q) :
    (lemma530DominantGraph P q G F).mult s(x,y) = 0 := by
  cases x with
  | inl v => exact (hx (mem_filter.mpr ⟨mem_univ _,v,rfl⟩)).elim
  | inr i =>
    cases y with
    | inl v => exact (hy (mem_filter.mpr ⟨mem_univ _,v,rfl⟩)).elim
    | inr j =>
      let E := ↥(boundaryShoreCopies G F (P.shore {q}))
      let ep := lemma530DominantEnds P q G F
      change ((univ : Finset E).filter (fun e =>
        s((ep e).1,(ep e).2) = s(Sum.inr i,Sum.inr j))).card = 0
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e _ he
      have hBoth : (ends G e.val).1 ∈ P.shore {i.val} ∨ (ends G e.val).1 ∈ P.shore {j.val} := by
        rcases (@Sym2.mk_eq_mk_iff _ (ep e) (Sum.inr i,Sum.inr j)).mp he with h | h
        · exact Or.inl ((lemma530_dominant_point_hub P q _ i).mp (congrArg Prod.fst h))
        · exact Or.inr ((lemma530_dominant_point_hub P q _ j).mp (congrArg Prod.fst h))
      have hBoth' : (ends G e.val).2 ∈ P.shore {i.val} ∨ (ends G e.val).2 ∈ P.shore {j.val} := by
        rcases (@Sym2.mk_eq_mk_iff _ (ep e) (Sum.inr i,Sum.inr j)).mp he with h | h
        · exact Or.inr ((lemma530_dominant_point_hub P q _ j).mp (congrArg Prod.snd h))
        · exact Or.inl ((lemma530_dominant_point_hub P q _ i).mp (congrArg Prod.snd h))
      have hOutside (v : V) (hv : v ∈ P.shore {i.val} ∨ v ∈ P.shore {j.val}) :
          v ∉ P.shore {q} := by
        simp only [lemma530_dominant_mem_shore] at hv ⊢
        intro h
        exact hv.elim (fun he => i.property (he.symm.trans h)) (fun he => j.property (he.symm.trans h))
      exact ((mem_filter.mp e.property).2).elim (hOutside _ hBoth) (hOutside _ hBoth')

/-- The multiplicity between two surviving vertices is unchanged. -/
theorem lemma530_dominant_mult_core (P : QuotientParts V Q) (q : Q)
    (G : MultiGraph V) (F : Finset (Copies G)) (v w : ↥(P.shore {q})) :
    (lemma530DominantGraph P q G F).mult s(Sum.inl v,Sum.inl w) =
      (boundaryGraphOfCopies G F).mult s(v.val,w.val) := by
  let E := ↥(boundaryShoreCopies G F (P.shore {q}))
  let ep := lemma530DominantEnds P q G F
  have hEnds (e : E) : s((ep e).1,(ep e).2) = s(Sum.inl v,Sum.inl w) ↔ e.val.1 = s(v.val,w.val) := by
    rw [show e.val.1 = s((ends G e.val).1,(ends G e.val).2) from (endpoints_eq e.val.1).symm,
      @Sym2.mk_eq_mk_iff _ (ep e) (Sum.inl v,Sum.inl w),
      @Sym2.mk_eq_mk_iff _ (ends G e.val) (v.val,w.val)]
    simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,ep,lemma530DominantEnds,lemma530_dominant_point_core]
  change ((univ : Finset E).filter (fun e => s((ep e).1,(ep e).2) = s(Sum.inl v,Sum.inl w))).card =
    (F.filter (fun e => e.1 = s(v.val,w.val))).card
  apply card_bij (fun e _ => e.val)
  · exact fun e he => mem_filter.mpr ⟨(mem_filter.mp e.property).1,(hEnds e).mp (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨hF,hE⟩ := mem_filter.mp he
    have hM : v.val ∈ e.1 := hE.symm ▸ Sym2.mem_mk_left v.val w.val
    have hI := (incident_iff G e v.val).mpr hM
    have hT : (ends G e).1 ∈ P.shore {q} ∨ (ends G e).2 ∈ P.shore {q} := by
      rcases hI with h | h
      · exact Or.inl (h.symm ▸ v.property)
      · exact Or.inr (h.symm ▸ v.property)
    let x : E := ⟨e,mem_filter.mpr ⟨hF,hT⟩⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(hEnds x).mpr hE⟩,rfl⟩

/-- The central contraction preserves the entire induced support of
the center. -/
noncomputable def lemma530DominantCoreIso [Fintype Q]
    (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G)) :
    (boundaryGraphOfCopies G F).supportGraph.induce (P.shore {q} : Set V) ≃g
      (lemma530DominantGraph P q G F).supportGraph.induce
        (lemma530DominantCore P q : Set (Lemma530DominantVertex P q)) where
  toEquiv := lemma530DominantCoreEquiv P q
  map_rel_iff' := by
    intro v w
    change 0 < (lemma530DominantGraph P q G F).mult s(Sum.inl v,Sum.inl w) ↔
      0 < (boundaryGraphOfCopies G F).mult s(v.val,w.val)
    rw [lemma530_dominant_mult_core]

set_option maxHeartbeats 650000 in
set_option linter.style.haveILetI false in
/-- Apply the one-core form of Corollary 5.20 to the central graph after
the three independent outside parts have been contracted. -/
theorem lemma530_dominant_central_factorization (α ν τ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
    ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
      (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G)) (k a : ℕ),
      let S := P.shore {q}
      let W := Lemma530DominantVertex P q
      let R := boundaryGraphOfCopies G F
      let M := lemma530DominantGraph P q G F
      let K := R.supportGraph.induce (S : Set V)
      Fintype.card Q = 4 → Odd S.card → R.IsRegularOfDegree k →
      (∀ e ∈ F, e ∈ P.real G → (ends G e).1 ∈ S ∨ (ends G e).2 ∈ S) →
      (∀ i, i ≠ q → (crossingCopies (ends G) F (P.shore {i})).card = k) →
      0 < k → 10*a ≤ k →
      N ≤ Fintype.card W → α * (Fintype.card W : ℝ) ≤ k →
      α * (Fintype.card W : ℝ) ≤ S.card → (a : ℝ) + 1 ≤ ε * Fintype.card W →
      (∀ v, k-a ≤ K.degree v) → ExpandsInside K ν τ univ →
      τ * S.card ≤ (k : ℝ)/10 → (k : ℝ) < (ν*S.card)^2 →
      ∃ C : M.EdgeColoring k, C.IsFactorization := by
  obtain ⟨ε,N,hε,hFactor⟩ := corollary520_factorization_few_exceptions.{max u l} α ν τ hα hαOne hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro V Q _ _ P q G F k a S W R M K hOrder hOdd hReg hCenter hCut hk ha hN hDensity hSize hError
    hMin hExp hRange hScale
  let A := lemma530DominantCore P q
  let C := M.supportGraph.induce (A : Set W)
  let e := (lemma530DominantCoreIso P q G F).toEquiv
  have hAdj (v w : ↥S) : C.Adj (e v) (e w) ↔ K.Adj v w :=
    (lemma530DominantCoreIso P q G F).map_adj_iff
  have hRegM := lemma530_dominant_regular P q G F k hReg hCenter hCut
  have hCard : A.card = S.card := by
    simpa only [A,S,Fintype.card_coe] using (Fintype.card_congr (lemma530DominantCoreEquiv P q)).symm
  have hA : A.Nonempty := card_pos.mp (by rw [hCard]; exact hOdd.pos)
  have hOddW : Even (Fintype.card W) := by
    have hx : Fintype.card {i : Q // i ≠ q} = 3 := by
      rw [Fintype.card_subtype_compl (fun i : Q => i = q),Fintype.card_subtype_eq,hOrder]
    change Even (Fintype.card (↥S ⊕ {i : Q // i ≠ q}))
    rw [Fintype.card_sum,Fintype.card_coe,hx]
    exact hOdd.add_odd (by decide)
  have hDeg (v : ↥S) : C.degree (e v) = K.degree v := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_bij (fun w _ => e.symm w)
    · intro w hw
      have h := (mem_neighborFinset C _ _).mp hw
      rw [← e.apply_symm_apply w] at h
      exact (mem_neighborFinset K _ _).mpr ((hAdj _ _).mp h)
    · exact fun _ _ _ _ h => e.symm.injective h
    · intro w hw
      exact ⟨e w,(mem_neighborFinset C _ _).mpr ((hAdj _ _).mpr
        ((mem_neighborFinset K _ _).mp hw)),e.symm_apply_apply w⟩
  have hMinC (v : ↥A) : k-a ≤ C.degree v := by
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [hDeg]
    exact hMin w
  have hExpC : ExpandsInside C ν τ univ := by
    have he := expandsInside_induced_image K C e.toEmbedding hAdj hExp
    rw [map_univ_equiv e] at he
    exact he
  have hD : (inferInstance : DecidableEq W) = Classical.decEq W := Subsingleton.elim _ _
  have hExc : Aᶜ.card = 3 := lemma530_dominant_hub_count P q hOrder
  have hτ₀ : τ ≤ 1 / 2 := by linarith only [hτ,hαOne]
  have hFac : Nonempty (@MultiGraph.EdgeColoring W _ (Classical.decEq W) M k) := by
    letI : DecidableEq W := Classical.decEq W
    have hReg' : @MultiGraph.IsRegularOfDegree W _ (Classical.decEq W) M k := by
      rw [← hD]
      exact hRegM
    have hExc' : ((@compl (Finset W) (@BooleanAlgebra.toCompl _
        (@Finset.booleanAlgebra W _ (Classical.decEq W))) A)).card = 3 := by
      rw [← hD]
      exact hExc
    have hMin' : ∀ v, k-a ≤ (M.supportGraph.induce (A : Set W)).degree v := by
      intro v
      convert hMinC v using 2
    have hSize' : α * (Fintype.card W : ℝ) ≤ A.card := by rwa [hCard]
    have hOddCuts (X : Finset W) (hX : Odd X.card) :
        k ≤ @MultiGraph.cutSize W _ (Classical.decEq W) M X := by
      apply lemma530_three_independent_exceptions_odd_cuts M A k a hReg' hOddW hExc'.le
        (lemma530_dominant_hubs_independent P q G F) hk ha
        (M.supportGraph.induce (A : Set W)) le_rfl ν τ hν.le hτ₀ hMin'
        (lemma530_expansion_instances hExpC) (by rwa [hCard]) (by rwa [hCard]) X hX
    obtain ⟨D,_⟩ := hFactor M k a A ∅ (by simp) hA
      (Or.inl ⟨rfl,by simpa only [union_empty] using hExc'.le⟩)
      hN hDensity hReg' hOddCuts hError (by
        intro b
        cases b
        · dsimp only
          intro _
          exact ⟨hSize',_,le_rfl,hMin',lemma530_expansion_instances hExpC⟩
        · simp)
    exact ⟨D⟩
  rw [← hD] at hFac
  obtain ⟨D⟩ := hFac
  exact ⟨D,D.isFactorization_of_regular hRegM⟩

/-- Recover the central palette and the singleton boundary color
classes at the three outside parts. -/
theorem lemma530_extract_dominant_palette
    [Fintype Q] (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G)) (k : ℕ)
    (hReg : (lemma530DominantGraph P q G F).IsRegularOfDegree k)
    (hColor : Nonempty ((lemma530DominantGraph P q G F).EdgeColoring k)) :
    ∃ D : Fin k → Finset (Copies G),
      (∀ c, D c ⊆ boundaryShoreCopies G F (P.shore {q})) ∧
      (Pairwise fun c d => Disjoint (D c) (D d)) ∧
      (∀ c (v : ↥(P.shore {q})),
        (quotientIncidences (ends G) (D c) v.val).card = 1) ∧
      ∀ (i : {i : Q // i ≠ q}) c,
        (crossingCopies (ends G) (D c) (P.shore {i.val})).card = 1 := by
  let E := ↥(boundaryShoreCopies G F (P.shore {q}))
  let ep := lemma530DominantEnds P q G F
  have hn (e : E) : (ep e).1 ≠ (ep e).2 := lemma530_dominant_ends_ne P q G F e
  obtain ⟨col,hCol⟩ := boundary_labelled_perfect_palette ep hn k hReg hColor
  let D := fun c => (univ.filter (fun e : E => col e = c)).image Subtype.val
  have hMem (c : Fin k) (e : Copies G) : e ∈ D c ↔ ∃ he, col ⟨e,he⟩ = c := by
    simp only [D,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,ha⟩,hc,rfl⟩
      exact ⟨ha,hc⟩
    · rintro ⟨he,h⟩
      exact ⟨⟨e,he⟩,h,rfl⟩
  refine ⟨D,fun c e he => ((hMem c e).mp he).choose,?_,?_,?_⟩
  · intro c d h
    apply Finset.disjoint_left.mpr
    intro e hc hd
    obtain ⟨_,hc⟩ := (hMem c e).mp hc
    obtain ⟨_,hd⟩ := (hMem d e).mp hd
    exact h (hc.symm.trans hd)
  · intro c v
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hCol (.inl v) c
    have hi (t : E) : Incident ep t (.inl v) ↔ Incident (ends G) t.val v.val := by
      exact lemma530_dominant_incident_core P q G F t v
    apply card_eq_one.mpr
    refine ⟨e.val,?_⟩
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hxD,hxI⟩ := mem_filter.mp hx
      obtain ⟨hxc,hxC⟩ := (hMem c x).mp hxD
      exact congrArg Subtype.val (hu ⟨x,hxc⟩ ⟨(hi _).mpr hxI,hxC⟩)
    · rintro rfl
      exact mem_filter.mpr ⟨(hMem c _).mpr ⟨e.property,heC⟩,(hi e).mp heI⟩
  · intro i c
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hCol (.inr i) c
    have hi (x : E) : Incident ep x (.inr i) ↔
        CopyCrosses (P.shore {i.val}) (ends G x.val) := by
      rw [lemma530_dominant_incident_hub P q G F]
      exact ⟨fun hx => (mem_filter.mp hx).2,
        fun hx => mem_filter.mpr ⟨(mem_filter.mp x.property).1,hx⟩⟩
    apply card_eq_one.mpr
    refine ⟨e.val,?_⟩
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hxD,hxI⟩ := mem_filter.mp hx
      obtain ⟨hxc,hxC⟩ := (hMem c x).mp hxD
      exact congrArg Subtype.val (hu ⟨x,hxc⟩ ⟨(hi _).mpr hxI,hxC⟩)
    · rintro rfl
      exact mem_filter.mpr ⟨(hMem c _).mpr ⟨e.property,heC⟩,(hi e).mp heI⟩

noncomputable local instance (priority := high) dominantCentralCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 550000 in
/-- A central factorization prescribes the boundary colors of all
three leaves. Align and join the four local factorizations. -/
theorem lemma530_glue_dominant_pieces [Fintype Q]
    (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G)) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hCenter : ∀ e ∈ F, e ∈ P.real G → (ends G e).1 ∈ P.shore {q} ∨ (ends G e).2 ∈ P.shore {q})
    (hCut : ∀ i, i ≠ q → (crossingCopies (ends G) F (P.shore {i})).card = k)
    (hColor : Nonempty ((lemma530DominantGraph P q G F).EdgeColoring k))
    (hLeaf : ∀ i, i ≠ q → Nonempty ((boundaryContractedPiece G F (P.shore {i})).EdgeColoring k)) :
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  have hRegM := lemma530_dominant_regular P q G F k hReg hCenter hCut
  obtain ⟨D,hD,hDis,hPerfect,hSingle⟩ := lemma530_extract_dominant_palette P q G F k hRegM hColor
  have hLocal (i : Q) : ∃ J : Fin k → Finset (Copies G),
      (∀ c, J c ⊆ boundaryShoreCopies G F (P.shore {i})) ∧
      (∀ c v, v ∈ P.shore {i} → (quotientIncidences (ends G) (J c) v).card = 1) ∧
      (Pairwise fun c d => Disjoint (J c) (J d)) ∧
      (∀ c, crossingCopies (ends G) (J c) (P.shore {i}) =
        crossingCopies (ends G) (D c) (P.shore {i})) := by
    by_cases hi : i = q
    · subst i
      exact ⟨D,hD,fun c v hv => hPerfect c ⟨v,hv⟩,hDis,fun _ => rfl⟩
    · let S := P.shore {i}
      let B (c : Fin k) := crossingCopies (ends G) (D c) S
      have hEach (c : Fin k) : (B c).card = 1 := hSingle ⟨i,hi⟩ c
      have hBSub (c : Fin k) : B c ⊆ crossingCopies (ends G) F S := by
        intro e he
        obtain ⟨hDC,hC⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_filter.mp (hD c hDC)).1,hC⟩
      have hBDis : Pairwise fun c d => Disjoint (B c) (B d) :=
        fun _ _ h => (hDis h).mono (filter_subset _ _) (filter_subset _ _)
      have hCross : crossingCopies (ends G) F S = univ.biUnion B := by
        symm
        apply eq_of_subset_of_card_le (biUnion_subset.mpr (fun c _ => hBSub c))
        rw [hCut i hi,card_biUnion (fun _ _ _ _ hn => hBDis hn)]
        simp [hEach]
      exact lemma530_align_odd_leaf_palette G F S k B hEach hBDis hCross
        (boundary_contracted_regular G F S k hReg (hCut i hi)) (hLeaf i hi)
  choose J hJSub hJDeg hJDis hJAgree using hLocal
  exact lemma530_glue_four_odd_palettes P G F k D hReg J hJSub hJDeg hJDis hJAgree

set_option maxHeartbeats 650000 in
/-- Factor the residual whose joining copies consist entirely of stars
at one common center. The size and error hypotheses use the orders
of the contracted pieces. -/
theorem lemma530_dominant_residual_factorization (α ν τ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
    ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
      (P : QuotientParts V Q) (q : Q) (G : MultiGraph V) (F : Finset (Copies G))
      (k a : ℕ) (L : Fin k → Finset (Copies G)),
      let R := boundaryGraphOfCopies G F
      let S (i : Q) := P.shore {i}
      let size (i : Q) := (S i).card + if i = q then 3 else 1
      Fintype.card Q = 4 → R.IsRegularOfDegree k →
      (∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L) →
      (Pairwise fun c d => Disjoint (L c) (L d)) →
      (∀ c i, (quotientIncidences
        (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) i).card = if i = q then 3 else 1) →
      0 < k → 10*a ≤ k →
      (∀ i, Odd (S i).card ∧ N ≤ size i ∧ α * (size i : ℝ) ≤ k ∧
        α * (size i : ℝ) ≤ (S i).card ∧ (a : ℝ) + 1 ≤ ε * size i) →
      (∀ i v, k-a ≤ (R.supportGraph.induce (S i : Set V)).degree v) →
      (∀ i, ExpandsInside (R.supportGraph.induce (S i : Set V)) ν τ univ) →
      (∀ i, τ * (S i).card ≤ (k : ℝ)/10 ∧ (k : ℝ) < (ν * (S i).card)^2) →
      ∃ C : R.EdgeColoring k, C.IsFactorization := by
  obtain ⟨ε₀,N₀,hε₀,hFac₀⟩ :=
    lemma530_dominant_central_factorization.{u,l} α ν τ hα hαOne hν hντ hτ
  obtain ⟨ε₁,N₁,hε₁,hFac₁⟩ := lemma530_odd_leaf_factorization.{u} α ν τ hα hαOne hν hντ hτ
  refine ⟨min ε₀ ε₁,max N₀ N₁,lt_min hε₀ hε₁,?_⟩
  intro V Q _ _ P q G F k a L R S size hOrder hReg hCover hDis hStar hk ha hSize hMin hExp hMargins
  have hCenter (e : Copies G) (he : e ∈ F) (hR : e ∈ P.real G) :
      (ends G e).1 ∈ S q ∨ (ends G e).2 ∈ S q := by
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp ((hCover e).mp ⟨he,hR⟩)
    have he' := lemma530_star_copies_touch_center
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q hOrder
      (fun x hx => (P.mem_real_iff G x).mp
        (((hCover x).mpr (mem_biUnion.mpr ⟨c,mem_univ _,hx⟩)).2)) (hStar c) e hc
    exact he'.imp (fun h => (lemma530_dominant_mem_shore P q _).mpr h)
      (fun h => (lemma530_dominant_mem_shore P q _).mpr h)
  have hCut (i : Q) (hi : i ≠ q) : (crossingCopies (ends G) F (S i)).card = k :=
    lemma530_dominant_leaf_boundary_card P G F k L q i hi hCover hDis hStar
  have hOrder₀ : Fintype.card (Lemma530DominantVertex P q) = size q := by
    have hQ : Fintype.card {i : Q // i ≠ q} = 3 := by
      rw [Fintype.card_subtype_compl (fun i : Q => i = q),Fintype.card_subtype_eq,hOrder]
    change Fintype.card (↥(S q) ⊕ {i : Q // i ≠ q}) = (S q).card + if q = q then 3 else 1
    rw [Fintype.card_sum,Fintype.card_coe,hQ,ite_eq_left rfl]
  have hErr (i : Q) (e : ℝ) (he : min ε₀ ε₁ ≤ e) : (a : ℝ) + 1 ≤ e * size i :=
    (hSize i).2.2.2.2.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  obtain ⟨C,_⟩ := hFac₀ P q G F k a hOrder (hSize q).1 hReg hCenter hCut hk ha
    (by rw [hOrder₀]; exact (le_max_left _ _).trans (hSize q).2.1)
    (by rw [hOrder₀]; exact (hSize q).2.2.1)
    (by rw [hOrder₀]; exact (hSize q).2.2.2.1)
    (by rw [hOrder₀]; exact hErr q ε₀ (min_le_left _ _))
    (hMin q) (hExp q) (hMargins q).1 (hMargins q).2
  have hLeaf (i : Q) (hi : i ≠ q) :
      Nonempty ((boundaryContractedPiece G F (S i)).EdgeColoring k) := by
    have hOrder₁ : Fintype.card (Option ↥(S i)) = size i := by
      change Fintype.card (Option ↥(S i)) = (S i).card + if i = q then 3 else 1
      rw [Fintype.card_option,Fintype.card_coe,ite_eq_right hi]
    obtain ⟨D,_⟩ := hFac₁ G F (S i) k a (hSize i).1 hReg (hCut i hi) hk ha
      (by rw [hOrder₁]; exact (le_max_right _ _).trans (hSize i).2.1)
      (by rw [hOrder₁]; exact (hSize i).2.2.1)
      (by rw [hOrder₁]; exact (hSize i).2.2.2.1)
      (by rw [hOrder₁]; exact hErr i ε₁ (min_le_right _ _))
      (hMin i) (hExp i) (hMargins i).1 (hMargins i).2
    exact ⟨D⟩
  exact lemma530_glue_dominant_pieces P q G F k hReg hCenter hCut ⟨C⟩ hLeaf

end OverfullWork.ChenShan
