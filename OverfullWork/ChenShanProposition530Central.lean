module

public import OverfullWork.ChenShanProposition530TwoOdd
public import OverfullWork.ChenShanBoundaryCutGeometry

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

variable {V Q : Type*} [Fintype V]

noncomputable local instance (priority := high) centralCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

theorem lemma530_expansion_instances {W : Type*}
    {f₁ f₂ : Fintype W} {e₁ e₂ : DecidableEq W}
    {C : SimpleGraph W} {d₁ d₂ : DecidableRel C.Adj}
    {ν τ : ℝ} {U : Finset W}
    (h : @ExpandsInside W f₁ e₁ C d₁ ν τ U) : @ExpandsInside W f₂ e₂ C d₂ ν τ U := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim e₁ e₂
  cases Subsingleton.elim d₁ d₂
  exact h

/-- The surviving vertices in one central core. -/
noncomputable def lemma530CentralCore (P : QuotientParts V Q) (q : Q) :
    Finset (Lemma530CentralVertex P) :=
  univ.filter (fun w => ∃ v : ↥(lemma530CentralOrdinary P), w = .inl v ∧ P.part v.val = q)

private theorem lemma530_mem_central_core (P : QuotientParts V Q)
    (v : ↥(lemma530CentralOrdinary P)) (q : Q) :
    (Sum.inl v : Lemma530CentralVertex P) ∈ lemma530CentralCore P q ↔ P.part v.val = q := by
  simp only [lemma530CentralCore,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨u,he,hu⟩ => (Sum.inl.inj he).symm ▸ hu,fun h => ⟨v,rfl,h⟩⟩

private theorem lemma530_hub_not_mem_central_core (P : QuotientParts V Q) (b : Bool) (q : Q) :
    (Sum.inr b : Lemma530CentralVertex P) ∉ lemma530CentralCore P q := by
  simp [lemma530CentralCore]

private theorem lemma530_central_cores_disjoint (P : QuotientParts V Q) (b₀ b₁ : Q)
    (hb : b₀ ≠ b₁) : Disjoint (lemma530CentralCore P b₀) (lemma530CentralCore P b₁) := by
  apply Finset.disjoint_left.mpr
  intro w hA hB
  cases w with
  | inl v => exact hb (((lemma530_mem_central_core P v _).mp hA).symm.trans
      ((lemma530_mem_central_core P v _).mp hB))
  | inr b => exact lemma530_hub_not_mem_central_core P b b₀ hA

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
/-- The complete odd-cut test for the central graph, given the degree
and expansion margins on its two surviving cores. -/
theorem lemma530_two_odd_central_no_odd_overfull
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k a : ℕ) (L : Fin k → Finset (Copies G)) (hJoin : P.join.1 ≠ P.join.2)
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hMatch : ∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1)
    (hParity : ∀ c q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card % 2 =
        if q = P.join.1 ∨ q = P.join.2 then 1 else 0)
    (hReg : (lemma530CentralGraph P G F).IsRegularOfDegree k)
    (b₀ b₁ : Q) (hb : b₀ ≠ b₁)
    (hLabels : ∀ (v : ↥(lemma530CentralOrdinary P)), P.part v.val = b₀ ∨ P.part v.val = b₁)
    (hEven : ∀ q, q ≠ P.join.1 → q ≠ P.join.2 →
      Even ((univ : Finset V).filter (fun v => P.part v = q)).card)
    (hk : 0 < k) (ha : 10 * a ≤ k) (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hCore : ∀ d : Bool,
      let S := if d then lemma530CentralCore P b₁ else lemma530CentralCore P b₀
      let C := (lemma530CentralGraph P G F).supportGraph.induce (S : Set _)
      S.Nonempty → (∀ v, k - a ≤ C.degree v) ∧ ExpandsInside C ν τ univ ∧
        τ * S.card ≤ (k : ℝ) / 10 ∧ (k : ℝ) < (ν * S.card)^2) :
    (lemma530CentralGraph P G F).NoOddOverfull k := by
  let W := Lemma530CentralVertex P
  let M := lemma530CentralGraph P G F
  let core := lemma530CentralCore P
  let A := core b₀
  let B := core b₁
  have hMem := lemma530_mem_central_core P
  have hHub := lemma530_hub_not_mem_central_core P
  have hAB : Disjoint A B := lemma530_central_cores_disjoint P b₀ b₁ hb
  have hD : (inferInstance : DecidableEq W) = Classical.decEq W := Subsingleton.elim _ _
  have hReg' : @MultiGraph.IsRegularOfDegree W _ (Classical.decEq W) M k := by
    rw [← hD]
    exact hReg
  refine boundary_no_odd_overfull_of_standard_cuts M A B hAB k a hk ha hReg' ν τ hν hτ ?_ ?_
  · intro d S C hs
    obtain ⟨hMin,hExp,hRange,hScale⟩ := hCore d hs
    refine ⟨?_,lemma530_expansion_instances hExp,hRange,hScale⟩
    intro v
    have hv := hMin v
    convert hv using 2
  · intro x
    letI : DecidableEq W := Classical.decEq W
    let T := boundaryWholeShore A B x
    let g := lemma530CentralPart P
    let S := T.image g
    obtain ⟨hA,hB,_⟩ := boundary_whole_shore_membership A B hAB x
    have hg (w z : W) (he : g w = g z) : w ∈ T ↔ z ∈ T := by
      cases w with
      | inl v =>
        cases z with
        | inl u =>
          change P.part v.val = P.part u.val at he
          rcases hLabels v with hv | hv
          · exact (hA _ ((hMem _ _).mpr hv)).trans
              (hA _ ((hMem _ _).mpr (he.symm.trans hv))).symm
          · exact (hB _ ((hMem _ _).mpr hv)).trans
              (hB _ ((hMem _ _).mpr (he.symm.trans hv))).symm
        | inr b =>
          have hv := (mem_filter.mp v.property).2
          cases b
          · exact (hv.1 he).elim
          · exact (hv.2 he).elim
      | inr b =>
        cases z with
        | inl u =>
          have hu := (mem_filter.mp u.property).2
          cases b
          · exact (hu.1 he.symm).elim
          · exact (hu.2 he.symm).elim
        | inr d =>
          cases b <;> cases d
          · rfl
          · exact (hJoin he).elim
          · exact (hJoin he.symm).elim
          · rfl
    have hT : T = lemma530CentralShore P S := by
      ext w
      simp only [lemma530CentralShore,S,mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun hw => ⟨w,hw,rfl⟩,fun ⟨z,hz,he⟩ => (hg z w he).mp hz⟩
    have hP := lemma530_two_odd_central_shore_parity P hJoin hEven S
    change (Odd T.card → k ≤ M.cutSize T) ∧
      (Even T.card → ∀ v ∈ A ∪ B,
        k ≤ M.cutSize (if v ∈ T then T.erase v else insert v T))
    rw [hT]
    constructor
    · intro hOdd
      have hs : CopyCrosses S P.join := by
        rw [Nat.odd_iff] at hOdd
        by_contra h
        simp [h,hOdd] at hP
      change k ≤ @MultiGraph.cutSize W _ (Classical.decEq W) M (lemma530CentralShore P S)
      rw [← hD]
      exact lemma530_two_odd_central_separating_cut P G F k L hJoin hCover hDis hMatch hParity S hs
    · intro hEvenS w hw
      have hs : ¬ CopyCrosses S P.join := by
        rw [Nat.even_iff] at hEvenS
        intro h
        simp [h,hEvenS] at hP
      cases w with
      | inl v =>
        let X := lemma530CentralShore P S
        let w : W := .inl v
        let test (d : DecidableEq W) := @MultiGraph.cutSize W _ d M
          (if w ∈ X then @Finset.erase W d X w else @insert W (Finset W) (@Finset.instInsert W d) w X)
        change k ≤ test (Classical.decEq W)
        rw [← hD]
        exact lemma530_two_odd_central_toggled_cut P G F k L hJoin hCover hDis hMatch hParity hReg S hs v
      | inr b => exact ((mem_union.mp hw).elim (hHub b b₀) (hHub b b₁)).elim

/-- Edges with two surviving endpoints retain their multiplicities. -/
theorem lemma530_central_mult_inl
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (v w : ↥(lemma530CentralOrdinary P)) :
    (lemma530CentralGraph P G F).mult s(Sum.inl v,Sum.inl w) =
      (boundaryGraphOfCopies G F).mult s(v.val,w.val) := by
  let E := ↥(lemma530CentralCopies P G F)
  let f := lemma530CentralPoint P
  have hEndpoints (e : Copies G) :
      s(f (ends G e).1,f (ends G e).2) =
          (s(Sum.inl v,Sum.inl w) : Sym2 (Lemma530CentralVertex P)) ↔
        e.1 = s(v.val,w.val) := by
    rw [show e.1 = s((ends G e).1,(ends G e).2) from (endpoints_eq e.1).symm,
      @Sym2.mk_eq_mk_iff _ (f (ends G e).1,f (ends G e).2) (.inl v,.inl w),
      @Sym2.mk_eq_mk_iff _ (ends G e) (v.val,w.val)]
    simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,f,lemma530_central_point_ordinary]
  change ((univ : Finset E).filter (fun e =>
    s((lemma530CentralEnds P G F e).1,(lemma530CentralEnds P G F e).2) =
      s(Sum.inl v,Sum.inl w))).card = (F.filter (fun e => e.1 = s(v.val,w.val))).card
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp e.property).1,(hEndpoints e.val).mp (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨heF,heEq⟩ := mem_filter.mp he
    have hNe : (ends G e).1 ≠ (ends G e).2 := MultiGraph.GeneralCopies.loopless G e
    have hKeep : f (ends G e).1 ≠ f (ends G e).2 := by
      have hE : s((ends G e).1,(ends G e).2) = s(v.val,w.val) := (endpoints_eq e.1).trans heEq
      obtain h | h := (@Sym2.mk_eq_mk_iff _ (ends G e) (v.val,w.val)).mp hE
      · have hFirst : f (ends G e).1 = .inl v :=
          (lemma530_central_point_ordinary P _ v).mpr (congrArg Prod.fst h)
        exact fun hh => hNe (((lemma530_central_point_ordinary P _ v).mp hFirst).trans
          ((lemma530_central_point_ordinary P _ v).mp (hh.symm.trans hFirst)).symm)
      · have hFirst : f (ends G e).1 = .inl w :=
          (lemma530_central_point_ordinary P _ w).mpr (congrArg Prod.fst h)
        exact fun hh => hNe (((lemma530_central_point_ordinary P _ w).mp hFirst).trans
          ((lemma530_central_point_ordinary P _ w).mp (hh.symm.trans hFirst)).symm)
    let e' : E := ⟨e,mem_filter.mpr ⟨heF,hKeep⟩⟩
    exact ⟨e',mem_filter.mpr ⟨mem_univ _,(hEndpoints e).mpr heEq⟩,rfl⟩

noncomputable def lemma530CentralCoreLift (P : QuotientParts V Q) (q : Q)
    (hq₀ : q ≠ P.join.1) (hq₁ : q ≠ P.join.2) (v : ↥(P.shore {q})) :
    ↥(lemma530CentralOrdinary P) := by
  have hv : P.part v.val = q := by
    simpa only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton] using v.property
  exact ⟨v.val,mem_filter.mpr ⟨mem_univ _,by rw [hv]; exact ⟨hq₀,hq₁⟩⟩⟩

/-- Each surviving part has the same vertices before and after contracting
the two other parts. -/
noncomputable def lemma530CentralCoreEquiv (P : QuotientParts V Q) (q : Q)
    (hq₀ : q ≠ P.join.1) (hq₁ : q ≠ P.join.2) :
    ↥(P.shore {q}) ≃ ↥(lemma530CentralCore P q) := by
  let lift := lemma530CentralCoreLift P q hq₀ hq₁
  let f (v : ↥(P.shore {q})) : ↥(lemma530CentralCore P q) :=
    ⟨.inl (lift v),mem_filter.mpr ⟨mem_univ _,⟨lift v,rfl,by
      change P.part v.val = q
      simpa only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton] using v.property⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    have hh : (Sum.inl (lift v) : Lemma530CentralVertex P) = Sum.inl (lift w) :=
      congrArg Subtype.val h
    have he := congrArg (fun a : ↥(lemma530CentralOrdinary P) => a.val) (Sum.inl.inj hh)
    exact Subtype.ext he
  · intro w
    obtain ⟨v,hv,hq⟩ := (mem_filter.mp w.property).2
    refine ⟨⟨v.val,mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr hq⟩⟩,?_⟩
    apply Subtype.ext
    exact hv.symm

/-- The contraction preserves the induced support graph on a surviving
part, and thus all degrees and robust expansion on that part. -/
noncomputable def lemma530CentralCoreIso
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (q : Q) (hq₀ : q ≠ P.join.1) (hq₁ : q ≠ P.join.2) :
    (boundaryGraphOfCopies G F).supportGraph.induce (P.shore {q} : Set V) ≃g
      (lemma530CentralGraph P G F).supportGraph.induce
        (lemma530CentralCore P q : Set (Lemma530CentralVertex P)) where
  toEquiv := lemma530CentralCoreEquiv P q hq₀ hq₁
  map_rel_iff' := by
    intro x y
    let lift := lemma530CentralCoreLift P q hq₀ hq₁
    change 0 < (lemma530CentralGraph P G F).mult s(Sum.inl (lift x),Sum.inl (lift y)) ↔
      0 < (boundaryGraphOfCopies G F).mult s(x.val,y.val)
    rw [lemma530_central_mult_inl]
    rfl

/-- The two induced support graphs have the same core order, minimum
degree bound and robust expansion parameters. -/
theorem lemma530_central_core_bounds
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (q : Q) (hq₀ : q ≠ P.join.1) (hq₁ : q ≠ P.join.2)
    (m : ℕ) (ν τ : ℝ)
    (hMin : ∀ v, m ≤ ((boundaryGraphOfCopies G F).supportGraph.induce
      (P.shore {q} : Set V)).degree v)
    (hExp : ExpandsInside ((boundaryGraphOfCopies G F).supportGraph.induce
      (P.shore {q} : Set V)) ν τ univ) :
    let A := lemma530CentralCore P q
    let C := (lemma530CentralGraph P G F).supportGraph.induce (A : Set _)
    A.card = (P.shore {q}).card ∧ (∀ v, m ≤ C.degree v) ∧ ExpandsInside C ν τ univ := by
  intro A C
  let S := P.shore {q}
  let R := (boundaryGraphOfCopies G F).supportGraph.induce (S : Set V)
  let i := lemma530CentralCoreIso P G F q hq₀ hq₁
  let e := i.toEquiv
  have hAdj (v w : ↥S) : C.Adj (e v) (e w) ↔ R.Adj v w := i.map_adj_iff
  have hCard : A.card = S.card := by
    change (lemma530CentralCore P q).card = (P.shore {q}).card
    simpa only [Fintype.card_coe] using
      (Fintype.card_congr (lemma530CentralCoreEquiv P q hq₀ hq₁)).symm
  have hDeg (v : ↥S) : C.degree (e v) = R.degree v := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_bij (fun w _ => e.symm w)
    · intro w hw
      have h := (mem_neighborFinset C _ _).mp hw
      rw [← e.apply_symm_apply w] at h
      exact (mem_neighborFinset R _ _).mpr ((hAdj _ _).mp h)
    · exact fun _ _ _ _ he => e.symm.injective he
    · intro w hw
      exact ⟨e w,(mem_neighborFinset C _ _).mpr ((hAdj _ _).mpr
        ((mem_neighborFinset R _ _).mp hw)),e.symm_apply_apply w⟩
  refine ⟨hCard,?_,?_⟩
  · intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [hDeg]
    exact hMin w
  · have he := expandsInside_induced_image R C e.toEmbedding hAdj hExp
    rw [map_univ_equiv e] at he
    exact he

/-- Only the two contraction vertices lie outside the surviving cores. -/
theorem lemma530_central_core_complement (P : QuotientParts V Q) (b₀ b₁ : Q)
    (hLabels : ∀ (v : ↥(lemma530CentralOrdinary P)), P.part v.val = b₀ ∨ P.part v.val = b₁) :
    ((lemma530CentralCore P b₀ ∪ lemma530CentralCore P b₁)ᶜ :
      Finset (Lemma530CentralVertex P)).card = 2 := by
  have he : ((lemma530CentralCore P b₀ ∪ lemma530CentralCore P b₁)ᶜ :
      Finset (Lemma530CentralVertex P)) =
        {Sum.inr false,Sum.inr true} := by
    ext w
    cases w with
    | inl v => simp only [mem_compl,mem_union,lemma530_mem_central_core,hLabels v,not_true_eq_false,mem_insert,
        mem_singleton,reduceCtorEq,or_self]
    | inr b => cases b <;> simp [lemma530CentralCore]
  rw [he,card_pair]
  exact fun h => Bool.noConfusion (Sum.inr.inj h)

set_option maxHeartbeats 650000 in
set_option linter.style.haveILetI false in
/-- The surviving central pieces satisfy Corollary 5.20 given the
numerical margins on their original residual supports. -/
theorem lemma530_two_odd_central_factorization
    (α ν τ : ℝ) (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ)
    (hτ : τ ≤ α/8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
    ∀ {V Q : Type*} [Fintype V] (P : QuotientParts V Q) (G : MultiGraph V)
      (F : Finset (Copies G)) (k a : ℕ) (L : Fin k → Finset (Copies G)),
      let W := Lemma530CentralVertex P
      let M := lemma530CentralGraph P G F
      let R := boundaryGraphOfCopies G F
      P.join.1 ≠ P.join.2 →
      R.IsRegularOfDegree k →
      (∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L) →
      (Pairwise fun c d => Disjoint (L c) (L d)) →
      (∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1) →
      (∀ c q, let deg := (quotientIncidences
        (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card
        deg ≤ 2 ∧ deg % 2 = if q = P.join.1 ∨ q = P.join.2 then 1 else 0) →
      ∀ (b₀ b₁ : Q), b₀ ≠ b₁ → (lemma530CentralCore P b₀).Nonempty →
      (∀ (v : ↥(lemma530CentralOrdinary P)), P.part v.val = b₀ ∨ P.part v.val = b₁) →
      (∀ q, q ≠ P.join.1 → q ≠ P.join.2 →
        Even ((univ : Finset V).filter (fun v => P.part v = q)).card) →
      0 < k → 10 * a ≤ k → N ≤ Fintype.card W →
      α * (Fintype.card W : ℝ) ≤ k → (a : ℝ) + 1 ≤ ε * Fintype.card W →
      (∀ d : Bool, let q := if d then b₁ else b₀
        let S := P.shore {q}
        let K := R.supportGraph.induce (S : Set V)
        (lemma530CentralCore P q).Nonempty → q ≠ P.join.1 ∧ q ≠ P.join.2 ∧
          α * (Fintype.card W : ℝ) ≤ S.card ∧ (∀ v, k - a ≤ K.degree v) ∧
          ExpandsInside K ν τ univ ∧ τ * S.card ≤ (k : ℝ) / 10 ∧
          (k : ℝ) < (ν * S.card)^2) →
      ∃ C : M.EdgeColoring k, C.IsFactorization := by
  obtain ⟨ε,N,hε,hFactor⟩ := corollary520_factorization_few_exceptions α ν τ hα hαOne hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro V Q _ P G F k a L W M R hJoin hReg hCover hDis hMatch hInc b₀ b₁ hb hAN hLabels hEven
    hk ha hN hDensity hError hCore
  let A := lemma530CentralCore P b₀
  let B := lemma530CentralCore P b₁
  have hBounds (d : Bool) :
      let S := if d then B else A
      let K := M.supportGraph.induce (S : Set W)
      S.Nonempty → α * (Fintype.card W : ℝ) ≤ S.card ∧ (∀ v, k - a ≤ K.degree v) ∧
        ExpandsInside K ν τ univ ∧ τ * S.card ≤ (k : ℝ) / 10 ∧ (k : ℝ) < (ν * S.card)^2 := by
    let q := if d then b₁ else b₀
    let S := lemma530CentralCore P q
    have hEq : (if d then B else A) = S := by cases d <;> rfl
    dsimp only
    rw [hEq]
    intro hNon
    obtain ⟨hq₀,hq₁,hSize,hMin,hExp,hRange,hScale⟩ := hCore d hNon
    obtain ⟨hCard,hMin',hExp'⟩ := lemma530_central_core_bounds P G F q hq₀ hq₁ (k-a) ν τ hMin hExp
    have hSize' : α * (Fintype.card W : ℝ) ≤ S.card := by rw [hCard]; exact hSize
    have hRange' : τ * S.card ≤ (k : ℝ)/10 := by rw [hCard]; exact hRange
    have hScale' : (k : ℝ) < (ν * S.card)^2 := by rw [hCard]; exact hScale
    exact ⟨hSize',hMin',hExp',hRange',hScale'⟩
  have hRegM := lemma530_two_odd_central_regular P G F k L hJoin hReg hCover hDis hInc
  have hτ₀ : τ ≤ 1 / 2 := by linarith only [hτ,hαOne]
  have hNo := lemma530_two_odd_central_no_odd_overfull P G F k a L hJoin hCover hDis hMatch
    (fun c q => (hInc c q).2) hRegM b₀ b₁ hb hLabels hEven hk ha ν τ hν.le hτ₀
    (fun d h => (hBounds d h).2)
  have hAB : Disjoint A B := lemma530_central_cores_disjoint P b₀ b₁ hb
  have hD : (inferInstance : DecidableEq W) = Classical.decEq W := Subsingleton.elim _ _
  have hComp : @Finset.card W ((A ∪ B)ᶜ) = 2 := lemma530_central_core_complement P b₀ b₁ hLabels
  have hFactorM : Nonempty (@MultiGraph.EdgeColoring W _ (Classical.decEq W) M k) := by
    letI : DecidableEq W := Classical.decEq W
    have hReg' : @MultiGraph.IsRegularOfDegree W _ (Classical.decEq W) M k := by
      rw [← hD]
      exact hRegM
    have hOdd (X : Finset W) (hX : Odd X.card) :
        k ≤ @MultiGraph.cutSize W _ (Classical.decEq W) M X :=
      le_of_not_gt (fun he => (not_lt_of_ge (hNo X hX)) ((M.odd_overfull_iff_small_cut hReg' X hX).mpr he))
    have hComp' : ((A ∪ B)ᶜ : Finset W).card ≤ 2 := by
      change ((@compl (Finset W) (@BooleanAlgebra.toCompl _
        (@Finset.booleanAlgebra W _ (Classical.decEq W)))
        (@Union.union (Finset W) (@Finset.instUnion W (Classical.decEq W)) A B))).card ≤ 2
      rw [← hD]
      exact hComp.le
    have hReady (d : Bool) : let S := if d then B else A
        S.Nonempty → α * (Fintype.card W : ℝ) ≤ S.card ∧
          ∃ Q' : SimpleGraph ↥S, Q' ≤ M.supportGraph.induce (S : Set W) ∧
            (∀ v, k - a ≤ Q'.degree v) ∧ ExpandsInside Q' ν τ univ := by
      intro S hNon
      obtain ⟨hSize,hMin,hExp,_,_⟩ := hBounds d hNon
      refine ⟨hSize,_,le_rfl,?_,lemma530_expansion_instances hExp⟩
      intro v
      convert hMin v using 2
    have hCase : (B = ∅ ∧ ((A ∪ B)ᶜ : Finset W).card ≤ 3) ∨
        (B.Nonempty ∧ ((A ∪ B)ᶜ : Finset W).card ≤ 2) := by
      by_cases h : B.Nonempty
      · exact Or.inr ⟨h,hComp'⟩
      · exact Or.inl ⟨not_nonempty_iff_eq_empty.mp h,hComp'.trans (by decide)⟩
    obtain ⟨C,_⟩ := hFactor M k a A B hAB hAN hCase
      hN hDensity hReg' hOdd hError hReady
    exact ⟨C⟩
  rw [← hD] at hFactorM
  obtain ⟨C⟩ := hFactorM
  exact ⟨C,C.isFactorization_of_regular hRegM⟩

end OverfullWork.ChenShan
