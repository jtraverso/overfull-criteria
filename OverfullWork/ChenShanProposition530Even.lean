module

public import OverfullWork.ChenShanProposition530Boundary
public import OverfullWork.ChenShanOrdinaryBoundaryCompletion
public import OverfullWork.ChenShanLemma528
public import OverfullWork.ChenShanBoundaryResidualFactorization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l
variable {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]

noncomputable local instance (priority := high) lemma530CopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _


private theorem lemma530_degree_transport {W : Type*} (G : SimpleGraph W) (v : W)
    {A B : Fintype (G.neighborSet v)} : @SimpleGraph.degree W G v A = @SimpleGraph.degree W G v B := by
  cases Subsingleton.elim A B
  rfl

private theorem lemma530_degree_congr {W : Type*} {J K : SimpleGraph W} (v : W)
    {A : Fintype (J.neighborSet v)} {B : Fintype (K.neighborSet v)} (h : J = K) :
    @SimpleGraph.degree W J v A = @SimpleGraph.degree W K v B := by
  subst K
  exact lemma530_degree_transport J v

private theorem lemma530_expand_transport {W : Type*} {A B : Fintype W} {d e : DecidableEq W}
    {J K : SimpleGraph W} {dJ : DecidableRel J.Adj} {dK : DecidableRel K.Adj}
    {ν τ : ℝ} {U : Finset W} (hJK : J = K)
    (h : @ExpandsInside W A d J dJ ν τ U) : @ExpandsInside W B e K dK ν τ U := by
  subst K
  cases Subsingleton.elim A B
  cases Subsingleton.elim d e
  cases Subsingleton.elim dJ dK
  exact h

private theorem lemma530_regular_transport {W : Type*} {A B : Fintype W} {d e : DecidableEq W}
    {G : MultiGraph W} {k : ℕ} (h : @MultiGraph.IsRegularOfDegree W A d G k) :
    @MultiGraph.IsRegularOfDegree W B e G k := by
  cases Subsingleton.elim A B
  cases Subsingleton.elim d e
  exact h

private theorem lemma530_factorization_transport {W : Type*} {F : Fintype W}
    {d e : DecidableEq W} {G : MultiGraph W} {k : ℕ}
    (h : ∃ C : @MultiGraph.EdgeColoring W F d G k,
      @MultiGraph.EdgeColoring.IsFactorization W F d G k C) :
    ∃ C : @MultiGraph.EdgeColoring W F e G k,
      @MultiGraph.EdgeColoring.IsFactorization W F e G k C := by
  cases Subsingleton.elim d e
  exact h

omit [Fintype Q] in
private theorem lemma530_shore_mem (P : QuotientParts V Q) (q : Q) (v : V) :
    v ∈ P.shore {q} ↔ P.part v = q := by simp [QuotientParts.shore]

omit [Fintype Q] in
private theorem lemma530_shore_disjoint (P : QuotientParts V Q) :
    Pairwise fun p q => Disjoint (P.shore {p}) (P.shore {q}) := by
  intro p q hp
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact hp (((lemma530_shore_mem P p v).mp hv).symm.trans ((lemma530_shore_mem P q v).mp hw))

private theorem lemma530_shore_cover (P : QuotientParts V Q) :
    univ.biUnion (fun q => P.shore {q}) = univ := by
  apply eq_univ_iff_forall.mpr
  intro v
  exact mem_biUnion.mpr ⟨P.part v,mem_univ _,(lemma530_shore_mem P _ _).mpr rfl⟩

omit [Fintype Q] in
/-- A boundary palette with the correct parity on each part gives the
actual omission requests to Lemma 3.22. -/
theorem lemma530_covered_requests_of_parity (P : QuotientParts V Q) (G : MultiGraph V) {r : ℕ}
    (F : Fin r → Finset (Copies G)) (a b : ℕ)
    (hSub : ∀ c, F c ⊆ P.real G)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hParity : ∀ c q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q).card % 2 = (P.shore {q}).card % 2)
    (hLoad : ∀ v, (univ.filter (fun c => v ∈ boundaryColorVertices G (F c))).card ≤ a)
    (hSize : ∀ c, (boundaryColorVertices G (F c)).card ≤ b) :
    ∀ q, let S := P.shore {q}
      let covered (c : Fin r) := concreteBoundaryCoreCovered G S (F c)
      (∀ c, (covered c).card ≤ b) ∧
      (∀ c, Even (Fintype.card ↥((covered c : Set ↥S)ᶜ))) ∧
      ∀ v : ↥S, (univ.filter (fun c => v ∈ covered c)).card ≤ a := by
  intro q S covered
  have hCard (c : Fin r) :
      (covered c).card = (S ∩ boundaryColorVertices G (F c)).card := by
    rw [concrete_boundary_core_covered_card]
    apply congrArg Finset.card
    ext v
    rw [mem_filter,mem_inter,mem_boundaryColorVertices]
    simp [Finset.Nonempty,quotientIncidences]
  refine ⟨fun c => (hCard c).trans_le ((card_le_card inter_subset_right).trans (hSize c)),?_,?_⟩
  · intro c
    apply boundary_even_card_transport
    apply even_uncovered_of_covered_parity
    rw [hCard,Fintype.card_coe,boundary_color_shore_parity G (F c) S (hMatch c),
      boundary_crossing_copies_of_quotient_shore]
    have hI : @Inter.inter _ (@Finset.instInter (Copies G) (fun a b => Sigma.instDecidableEqSigma a b))
        (F c) (P.real G) = F c :=
      (@Finset.inter_eq_left _ (fun a b => Sigma.instDecidableEqSigma a b) _ _).mpr (hSub c)
    rw [hI]
    exact hParity c q
  · intro v
    refine (card_le_card ?_).trans (hLoad v.val)
    intro c hc
    obtain ⟨e,he,hi⟩ := (mem_filter.mp (mem_filter.mp hc).2).2
    exact mem_filter.mpr ⟨mem_univ _,(mem_boundaryColorVertices G (F c) v.val).mpr
      ⟨e,mem_filter.mpr ⟨he,hi⟩⟩⟩

omit [Fintype Q] in
/-- The even boundary palette gives the size, parity and load of the
actual omission requests to Lemma 3.22. -/
theorem lemma530_covered_requests (P : QuotientParts V Q) (G : MultiGraph V) {r : ℕ}
    (F : Fin r → Finset (Copies G)) (a b : ℕ)
    (hEven : ∀ q, Even (P.shore {q}).card)
    (hSub : ∀ c, F c ⊆ P.real G)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hParity : ∀ c q, Even (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q).card)
    (hLoad : ∀ v, (univ.filter (fun c => v ∈ boundaryColorVertices G (F c))).card ≤ a)
    (hSize : ∀ c, (boundaryColorVertices G (F c)).card ≤ b) :
    ∀ q, let S := P.shore {q}
      let covered (c : Fin r) := concreteBoundaryCoreCovered G S (F c)
      (∀ c, (covered c).card ≤ b) ∧
      (∀ c, Even (Fintype.card ↥((covered c : Set ↥S)ᶜ))) ∧
      ∀ v : ↥S, (univ.filter (fun c => v ∈ covered c)).card ≤ a :=
  lemma530_covered_requests_of_parity P G F a b hSub hMatch
    (fun c q => (Nat.even_iff.mp (hParity c q)).trans (Nat.even_iff.mp (hEven q)).symm)
    hLoad hSize

set_option maxHeartbeats 650000 in
/-- Complete a boundary palette inside the parts. The residual has
exactly the unselected joining edges, remains regular, and retains
robust expansion on each part. -/
theorem exists_lemma530_completed_boundary_palette (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (h a r b : ℕ) (F : Fin r → Finset (Copies G)),
      let S (q : Q) := P.shore {q}
      let K (q : Q) := G.supportGraph.induce (S q : Set V)
      G.IsRegularOfDegree h → (∀ c, F c ⊆ P.real G) →
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
      (Pairwise fun c d => Disjoint (F c) (F d)) →
      (∀ c q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F c) q).card % 2 = (S q).card % 2) →
      (∀ v, (univ.filter (fun c => v ∈ boundaryColorVertices G (F c))).card ≤ a) →
      (∀ c, (boundaryColorVertices G (F c)).card ≤ b) →
      (∀ q, N ≤ (S q).card) → (∀ q, α * (S q).card ≤ (h : ℝ)) →
      (∀ q, (r : ℝ) ≤ h - γ * (S q).card) →
      (∀ q v, |((K q).degree v : ℝ) - h| ≤ ε * (S q).card) →
      (∀ q, ExpandsInside (K q) ν τ univ) →
      (∀ q, (b : ℝ) ≤ ε * (S q).card) →
      (∀ q, (a : ℝ) ≤ ε * (S q).card) →
      ∃ H : Fin r → Finset (Copies G),
        let left := univ \ univ.biUnion H
        let R := boundaryGraphOfCopies G left
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (Pairwise fun c d => Disjoint (H c) (H d)) ∧
        R.IsRegularOfDegree (h-r) ∧
        (∀ x, x ∈ left ∧ x ∈ P.real G ↔ x ∈ P.real G \ univ.biUnion F) ∧
        (∀ q, ExpandsInside (R.supportGraph.induce (S q : Set V)) ν' σ₀ univ) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_boundary_core_packing_of_covered.{u,0} α γ ν τ σ₀
    hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V Q _ _ P G h a r b F S K hReg hF hMatch hFDis hParity hLoad hFoot
    hSize hDensity hReserve hDegree hExpand hBound hBudget
  have hRequests := lemma530_covered_requests_of_parity P G F a b hF hMatch hParity hLoad hFoot
  have hRequestSize (q : Q) (c : Fin r) :
      ((concreteBoundaryCoreCovered G (S q) (F c)).card : ℝ) ≤ ε * (S q).card := by
    apply le_trans _ (hBound q)
    exact_mod_cast (hRequests q).1 c
  have hRequestLoad (q : Q) (v : ↥(S q)) :
      ((univ.filter (fun c => v ∈ concreteBoundaryCoreCovered G (S q) (F c))).card : ℝ) ≤
        ε * (S q).card := by
    apply le_trans _ (hBudget q)
    exact_mod_cast (hRequests q).2.2 v
  have hLocal (q : Q) :=
    hPack G (S q) (h : ℝ) F (hSize q) (hDensity q)
      (by rw [Fintype.card_fin]; exact hReserve q) (hDegree q) (hExpand q)
      (hRequestSize q) (hRequests q).2.1 (hRequestLoad q)
  choose J T hT hCore hWithin hInc hJDis hKept using hLocal
  have hOut (c : Fin r) (x : Copies G) (hx : x ∈ F c) (q : Q) :
      ¬ ((ends G x).1 ∈ S q ∧ (ends G x).2 ∈ S q) :=
    fun hh => (P.mem_real_iff G x).mp (hF c hx)
      (((lemma530_shore_mem P q _).mp hh.1).trans ((lemma530_shore_mem P q _).mp hh.2).symm)
  have hExc (c : Fin r) (v : V) (hv : v ∉ univ.biUnion S) :
      (quotientIncidences (ends G) (F c) v).Nonempty :=
    (hv (lemma530_shore_cover P ▸ mem_univ v)).elim
  let H (c : Fin r) := F c ∪ univ.biUnion (fun q => J q c)
  obtain ⟨hPerfect,hDis,_⟩ := ordinary_boundary_glue G S (lemma530_shore_disjoint P)
    F J hOut hMatch hExc hFDis hWithin hInc hJDis
  let left : Finset (Copies G) := univ \ univ.biUnion H
  let R := boundaryGraphOfCopies G left
  have hRemain (x : Copies G) : x ∈ left ∧ x ∈ P.real G ↔ x ∈ P.real G \ univ.biUnion F := by
    constructor
    · rintro ⟨hxL,hx⟩
      refine mem_sdiff.mpr ⟨hx,?_⟩
      intro hxF
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hxF
      exact (mem_sdiff.mp hxL).2 (mem_biUnion.mpr ⟨c,mem_univ _,mem_union_left _ hc⟩)
    · intro hx
      obtain ⟨hxR,hxF⟩ := mem_sdiff.mp hx
      refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,hxR⟩
      intro hxH
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hxH
      rcases mem_union.mp hc with hc | hc
      · exact hxF (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩)
      · obtain ⟨q,_,hq⟩ := mem_biUnion.mp hc
        obtain ⟨hu,hv⟩ := hWithin q c x hq
        exact (P.mem_real_iff G x).mp hxR
          (((lemma530_shore_mem P q _).mp hu).trans ((lemma530_shore_mem P q _).mp hv).symm)
  refine ⟨H,hPerfect,hDis,?_,hRemain,?_⟩
  · simpa only [Fintype.card_fin] using boundary_residual_regular G h hReg H hPerfect hDis
  · intro q
    have hRetained (c : Fin r) : Disjoint (H c) (ordinaryCoreCopies G (S q) (T q) (hT q)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxt
      obtain ⟨hu,hv⟩ := ordinary_core_copy_endpoints G (S q) (T q) (hT q) x hxt
      rcases mem_union.mp hx with hx | hx
      · exact hOut c x hx q ⟨hu,hv⟩
      · obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx
        by_cases he : p = q
        · subst p
          exact Finset.disjoint_left.mp (hKept q c) hp hxt
        · exact Finset.disjoint_left.mp (lemma530_shore_disjoint P he) (hWithin p c x hp).1 hu
    exact boundary_core_expands_of_le _ _
      (boundary_residual_support_contains_unused_core G (S q) (T q) (hT q) H hRetained) (hCore q)


set_option maxHeartbeats 650000 in
/-- Complete the even boundary palette inside the parts. The remaining
copies have no joining edges, form a regular graph, and retain robust
expansion in every part. -/
theorem exists_lemma530_even_completed_palette (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (h a r : ℕ),
      let S (q : Q) := P.shore {q}
      let K (q : Q) := G.supportGraph.induce (S q : Set V)
      G.IsRegularOfDegree h → (∀ X : Finset V, Odd X.card → h ≤ G.cutSize X) →
      (∀ q, Even (S q).card) → P.oddCase = false → Fintype.card Q ≤ 4 → 16*a < r →
      (∀ q v, v ∈ S q → crossingIncidence G (S q) v ≤ a) →
      (∀ q, N ≤ (S q).card) → (∀ q, α * (S q).card ≤ (h : ℝ)) →
      (∀ q, (r : ℝ) ≤ h - γ * (S q).card) →
      (∀ q v, |((K q).degree v : ℝ) - h| ≤ ε * (S q).card) →
      (∀ q, ExpandsInside (K q) ν τ univ) →
      (∀ q, ((16 * (Fintype.card V * a / r + 1) : ℕ) : ℝ) ≤ ε * (S q).card) →
      (∀ q, (a : ℝ) ≤ ε * (S q).card) →
      ∃ H : Fin r → Finset (Copies G),
        let left := univ \ univ.biUnion H
        let R := boundaryGraphOfCopies G left
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (Pairwise fun c d => Disjoint (H c) (H d)) ∧
        R.IsRegularOfDegree (h-r) ∧
        (∀ x ∈ left, P.part (ends G x).1 = P.part (ends G x).2) ∧
        (∀ q, ExpandsInside (R.supportGraph.induce (S q : Set V)) ν' σ₀ univ) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_lemma530_completed_boundary_palette.{u,l} α γ ν τ σ₀
    hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V Q _ _ P G h a r S K hReg hOdd hEven hNoVirtual hOrder hRoom hExterior
    hSize hDensity hReserve hDegree hExpand hBound hBudget
  obtain ⟨F,hF,hMatch,hFDis,hParity,hLoad,hFoot,hUnion⟩ :=
    exists_lemma530_even_boundary_palette P G h a r hReg hOdd hEven hNoVirtual hOrder hRoom hExterior
  obtain ⟨H,hPerfect,hDis,hRegR,hRemain,hExp⟩ := hPack P G h a r _ F hReg hF hMatch hFDis
    (fun c q => (Nat.even_iff.mp (hParity c q)).trans (Nat.even_iff.mp (hEven q)).symm)
    hLoad hFoot hSize hDensity hReserve hDegree hExpand hBound hBudget
  refine ⟨H,hPerfect,hDis,hRegR,?_,hExp⟩
  intro x hx
  by_contra hne
  have hxR := (P.mem_real_iff G x).mpr hne
  have hh := (hRemain x).mp ⟨hx,hxR⟩
  have hAny : ∃ c, x ∈ F c := by
    rw [← hUnion] at hxR
    simpa only [mem_biUnion,mem_univ,true_and] using hxR
  obtain ⟨c,hc⟩ := hAny
  exact (mem_sdiff.mp hh).2 (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩)

set_option maxHeartbeats 600000 in
/-- The same palette factors a regular graph once it factors the
graphs on the individual shores. -/
theorem lemma530_glue_even_core_factorizations
    (P : QuotientParts V Q) (G : MultiGraph V) (k : ℕ)
    (hReg : G.IsRegularOfDegree k)
    (hLocal : ∀ q, let L := MultiGraph.ofSimpleGraph (G.supportGraph.induce (P.shore {q} : Set V))
      ∃ C : L.EdgeColoring k, C.IsFactorization) :
    ∃ C : G.EdgeColoring k, C.IsFactorization := by
  let S := fun q => P.shore {q}
  let L := fun q => MultiGraph.ofSimpleGraph (G.supportGraph.induce (S q : Set V))
  choose C hC using hLocal
  let D (q : Q) (i : Fin k) := ((C q).colourGraph i).supportGraph
  have hSimple (q : Q) (x : Sym2 ↥(S q)) : (L q).mult x ≤ 1 := by
    change (if x ∈ (G.supportGraph.induce (S q : Set V)).edgeSet then 1 else 0) ≤ 1
    split <;> omega
  have hBelow (q : Q) (i : Fin k) : D q i ≤ G.supportGraph.induce (S q : Set V) := by
    intro u v huv
    have hPos : 0 < (C q).col s(u,v) i := huv
    have hPos' := hPos.trans_le ((C q).col_le_mult s(u,v) i)
    change 0 < (if (G.supportGraph.induce (S q : Set V)).Adj u v then 1 else 0) at hPos'
    by_contra hn
    rw [ite_eq_right hn] at hPos'
    exact (Nat.lt_irrefl _ hPos')
  have hDDis (q : Q) : Pairwise fun i j => Disjoint (D q i) (D q j) := by
    intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro u v hu hv
    have hPos : 0 < (C q).col s(u,v) i := hu
    have hPos' : 0 < (C q).col s(u,v) j := hv
    have hSum := (C q).sum_col s(u,v)
    have hBoth : ∑ t ∈ ({i,j} : Finset (Fin k)), (C q).col s(u,v) t ≤ ∑ t, (C q).col s(u,v) t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hij,hSum] at hBoth
    have hLe := hSimple q s(u,v)
    change (C q).col s(u,v) i + (C q).col s(u,v) j ≤ (L q).mult s(u,v) at hBoth
    omega
  let J (q : Q) (i : Fin k) := ordinaryCoreCopies G (S q) (D q i) (hBelow q i)
  have hWithin (q : Q) (i : Fin k) (e : Copies G) (he : e ∈ J q i) :
      (ends G e).1 ∈ S q ∧ (ends G e).2 ∈ S q :=
    ordinary_core_copy_endpoints G (S q) (D q i) (hBelow q i) e he
  have hDeg (q : Q) (i : Fin k) (v : ↥(S q)) :
      (quotientIncidences (ends G) (J q i) v.val).card = 1 := by
    rw [ordinary_core_copy_incidence_card,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    have hColour : ((C q).colourGraph i).IsRegularOfDegree 1 := (C q).colourGraph_regular (hC q) i
    have hColSimple (x : Sym2 ↥(S q)) : ((C q).colourGraph i).mult x ≤ 1 :=
      ((C q).col_le_mult x i).trans (hSimple q x)
    have hDegree : (D q i).degree v = Fintype.card ((D q i).neighborSet v) := by
      rw [← card_neighborFinset_eq_degree,neighborFinset,Set.toFinset_card]
    rw [← hDegree]
    rw [← MultiGraph.degree_ofSimpleGraph]
    rw [show MultiGraph.ofSimpleGraph (D q i) = (C q).colourGraph i from
      ((C q).colourGraph i).of_supportGraph hColSimple]
    exact hColour v
  have hJDis (q : Q) : Pairwise fun i j => Disjoint (J q i) (J q j) :=
    fun i j hij => ordinary_core_copies_disjoint G (S q) (D q i) (D q j)
      (hBelow q i) (hBelow q j) (hDDis q hij)
  have hExc (i : Fin k) (v : V) (hv : v ∉ univ.biUnion S) :
      (quotientIncidences (ends G) (∅ : Finset (Copies G)) v).Nonempty :=
    (hv (lemma530_shore_cover P ▸ mem_univ v)).elim
  let H (i : Fin k) := (∅ : Finset (Copies G)) ∪ univ.biUnion (fun q => J q i)
  obtain ⟨hPerfect,hPair,_⟩ := ordinary_boundary_glue G S (lemma530_shore_disjoint P)
    (fun _ => ∅) J (by simp) (by simp [quotientIncidences]) hExc (by simp [Pairwise])
    hWithin (fun q i v => by simpa using hDeg q i v) hJDis
  let left : Finset (Copies G) := univ \ univ.biUnion H
  have hZero : (boundaryGraphOfCopies G left).IsRegularOfDegree 0 := by
    simpa [left] using boundary_residual_regular G k hReg H hPerfect hPair
  have hEmpty : left = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hp : 0 < (quotientIncidences (ends G) left (ends G e).1).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
    rw [← boundary_graph_of_copies_degree,hZero] at hp
    exact (Nat.lt_irrefl _ hp)
  have hLeftColor : Nonempty ((boundaryGraphOfCopies G left).EdgeColoring 0) := by
    rw [hEmpty]
    exact ⟨⟨fun _ i => i.elim0, by simp [boundaryGraphOfCopies],fun _ i => i.elim0⟩⟩
  exact boundary_restore_deleted_palette G k hReg (by simp) H hPerfect hPair
    (by simpa [left] using hLeftColor)


/-- A regular graph with one spanning robust core has no odd cut below
its degree when the parameters fit Lemma 3.17. -/
theorem lemma530_odd_cuts_of_spanning_core (G : MultiGraph V) (k : ℕ)
    (hReg : G.IsRegularOfDegree k) (hEven : Even (Fintype.card V))
    (hPos : 0 < k) (hSimple : ∀ x, G.mult x ≤ 1)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hExp : ExpandsInside G.supportGraph ν τ univ)
    (hRange : τ * Fintype.card V ≤ (k : ℝ)/10)
    (hScale : (k : ℝ) < (ν * Fintype.card V)^2) :
    ∀ X : Finset V, Odd X.card → k ≤ G.cutSize X := by
  let S : Finset V := univ
  let J := G.supportGraph.induce (S : Set V)
  let e : ↥S ↪ V := Function.Embedding.subtype _
  have hMap : (univ : Finset ↥S).map e = univ := by
    ext v
    exact ⟨fun _ => mem_univ _,fun _ => mem_map.mpr ⟨⟨v,mem_univ _⟩,mem_univ _,rfl⟩⟩
  have hJ : ExpandsInside J ν τ univ := by
    apply expandsInside_of_induced_map J G.supportGraph e (fun _ _ => Iff.rfl)
    rwa [hMap]
  have hDeg (v : ↥S) : k - 0 ≤ J.degree v := by
    rw [Nat.sub_zero]
    have hh : J.degree v = G.supportGraph.degree v.val :=
      (lemma530_degree_transport _ _).trans
        (G.supportGraph.degree_induce_of_neighborSet_subset (s := (S : Set V)) (v := v)
          (fun _ _ => mem_univ _))
    rw [hh,← MultiGraph.degree_ofSimpleGraph,G.of_supportGraph hSimple,hReg]
  exact lemma528_one_core_odd_cuts G S k 0 hReg hEven (by simp [S]) hPos (by simp)
    J le_rfl ν τ hν hτ hDeg hJ (by simpa [S] using hRange) (by simpa [S] using hScale)


set_option maxHeartbeats 700000 in
/-- Apply Corollary 5.20 on each separated, even residual part and
combine the resulting factorizations on the same palette. -/
theorem exists_lemma530_even_residual_factorization (α ν τ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (k : ℕ),
      let S (q : Q) := P.shore {q}
      G.IsRegularOfDegree k → 0 < k → (∀ x, G.mult x ≤ 1) →
      (∀ u v, G.supportGraph.Adj u v → P.part u = P.part v) →
      (∀ q, Even (S q).card) → (∀ q, N ≤ (S q).card) →
      (∀ q, α * (S q).card ≤ (k : ℝ)) →
      (∀ q, 1 ≤ ε * (S q).card) →
      (∀ q, τ * (S q).card ≤ (k : ℝ)/10) →
      (∀ q, (k : ℝ) < (ν * (S q).card)^2) →
      (∀ q, ExpandsInside (G.supportGraph.induce (S q : Set V)) ν τ univ) →
      ∃ C : G.EdgeColoring k, C.IsFactorization := by
  obtain ⟨ε,N,hε,hFactor⟩ := corollary520_factorization_few_exceptions.{u}
    α ν τ hα hαOne hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro V Q _ _ P G k S hReg hk hSimple hSeparated hEven hN hDensity hBudget hRange hScale hExpand
  have hSmallτ : τ ≤ (1/2 : ℝ) := by linarith
  apply lemma530_glue_even_core_factorizations P G k hReg
  intro q
  let K := G.supportGraph.induce (S q : Set V)
  let L := MultiGraph.ofSimpleGraph K
  have hSupport : L.supportGraph = K := by
    ext u v
    change (0 < (if K.Adj u v then 1 else 0)) ↔ K.Adj u v
    by_cases hv : K.Adj u v <;> simp [hv]
  have hDegree (v : ↥(S q)) : K.degree v = k := by
    have hK : K.degree v = G.supportGraph.degree v.val := by
      refine (lemma530_degree_transport _ _).trans
        (G.supportGraph.degree_induce_of_neighborSet_subset (s := (S q : Set V)) (v := v) ?_)
      intro w hw
      exact (lemma530_shore_mem P q w).mpr
        ((hSeparated v.val w hw).symm.trans ((lemma530_shore_mem P q v.val).mp v.property))
    rw [hK,← MultiGraph.degree_ofSimpleGraph,G.of_supportGraph hSimple,hReg]
  have hLReg : L.IsRegularOfDegree k := by
    intro v
    rw [MultiGraph.degree_ofSimpleGraph]
    exact hDegree v
  have hLSimple (x : Sym2 ↥(S q)) : L.mult x ≤ 1 := by
    change (if x ∈ K.edgeSet then 1 else 0) ≤ 1
    split <;> omega
  have hExp : ExpandsInside L.supportGraph ν τ univ := lemma530_expand_transport hSupport.symm (hExpand q)
  have hSize : Fintype.card ↥(S q) = (S q).card := Fintype.card_coe _
  have hCut := @lemma530_odd_cuts_of_spanning_core ↥(S q) (FinsetCoe.fintype _) L k
    (lemma530_regular_transport hLReg) (by rw [hSize]; exact hEven q) hk hLSimple
    ν τ hν.le hSmallτ (lemma530_expand_transport rfl hExp)
    (by simpa only [hSize] using hRange q) (by simpa only [hSize] using hScale q)
  have hNonempty : (univ : Finset ↥(S q)).Nonempty := by
    apply card_pos.mp
    rw [card_univ,hSize]
    by_contra! hn
    have hz : (S q).card = 0 := by omega
    have he := hBudget q
    rw [hz,Nat.cast_zero,mul_zero] at he
    norm_num at he
  change ∃ C : L.EdgeColoring k, C.IsFactorization
  refine lemma530_factorization_transport (d := Classical.decEq _) ?_
  let _ : DecidableEq ↥(S q) := Classical.decEq _
  refine @hFactor ↥(S q) (FinsetCoe.fintype _) L k 0 univ ∅ (by simp) hNonempty
    (Or.inl ⟨rfl,by rw [union_empty,compl_univ,card_empty]; decide⟩)
    (by simpa only [hSize] using hN q) (by simpa only [hSize] using hDensity q)
    (lemma530_regular_transport hLReg) hCut (by simpa [hSize] using hBudget q) ?_
  intro b
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    intro _
    let J := L.supportGraph.induce ((univ : Finset ↥(S q)) : Set ↥(S q))
    let emb : ↥(univ : Finset ↥(S q)) ↪ ↥(S q) := Function.Embedding.subtype _
    have hMap : (univ : Finset ↥(univ : Finset ↥(S q))).map emb = univ := by
      ext v
      exact ⟨fun _ => mem_univ _,fun _ => mem_map.mpr ⟨⟨v,mem_univ _⟩,mem_univ _,rfl⟩⟩
    refine ⟨?_,J,le_rfl,?_,?_⟩
    · rw [card_univ]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hαOne
    · intro v
      rw [Nat.sub_zero]
      have hDeg : J.degree v = L.supportGraph.degree v.val :=
        (lemma530_degree_transport _ _).trans
          (L.supportGraph.degree_induce_of_neighborSet_subset
            (s := ((univ : Finset ↥(S q)) : Set ↥(S q))) (v := v) (fun _ _ => mem_univ _))
      have hAll := hDeg.trans ((lemma530_degree_congr v.val hSupport).trans (hDegree v.val))
      exact ((lemma530_degree_transport J v).trans hAll).ge
    · apply expandsInside_of_induced_map J L.supportGraph emb (fun _ _ => Iff.rfl)
      rw [hMap]
      exact lemma530_expand_transport rfl hExp
  · simp


set_option maxHeartbeats 900000 in
/-- Case 1 of Proposition 5.30, with uniform thresholds for dense
regular input and ordinary expanding parts of even size. -/
theorem chen_shan_proposition530_all_even (β ν τ : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ β/8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (h a : ℕ),
      let n := Fintype.card V
      let S (q : Q) := P.shore {q}
      N ≤ n → β*n ≤ (h : ℝ) → (a : ℝ) ≤ δ*n →
      G.IsRegularOfDegree h → G.NoOddOverfull h → (∀ x, G.mult x ≤ 1) →
      Fintype.card Q ≤ 4 → P.oddCase = false →
      (∀ q, Even (S q).card ∧ β*n ≤ (S q).card) →
      (∀ q (v : ↥(S q)), h-a ≤ (G.supportGraph.induce (S q : Set V)).degree v) →
      (∀ q, ExpandsInside (G.supportGraph.induce (S q : Set V)) ν τ univ) →
      ∃ C : G.EdgeColoring h, C.IsFactorization := by
  let σ := β/32
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨εP,ν',NP,hεP,hν',hPack⟩ :=
    exists_lemma530_even_completed_palette.{u,l} β (β/4) ν τ σ hβ hβOne
      (by positivity) hν hντ hτ hσ
  let μ := min ν' σ
  have hμ : 0 < μ := lt_min hν' hσ
  obtain ⟨εF,NF,hεF,hFactor⟩ := exists_lemma530_even_residual_factorization.{u,l}
    (β/2) μ σ (by positivity) (by linarith) hμ (min_le_right _ _) (by dsimp [σ]; linarith)
  let δ := min (β/3200) (εP * β^2 / 3200)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let B := max 100 (max (NP : ℝ) NF)
  let T := max B (max (32/εP) (1/εF))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (T/β) (1/(μ*β)^2))
  refine ⟨δ,N,hδ,?_⟩
  intro V Q _ _ P G h a n S hn hd ha hReg hNo hSimple hOrder hNoVirtual hParts hMin hExpand
  have hN' : max (T/β) (1/(μ*β)^2) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hT : T < β*n := by
    have hT' := (le_max_left (T/β) (1/(μ*β)^2)).trans_lt hN'
    linarith [(div_lt_iff₀ hβ).mp hT']
  have hB : B < β*n := (le_max_left _ _).trans_lt hT
  have h100 : 100 < β*(n : ℝ) := (le_max_left _ _).trans_lt hB
  have hnPos : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega,Nat.cast_zero,mul_zero] at h100
    norm_num at h100
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hNPart (q : Q) : NP ≤ (S q).card ∧ NF ≤ (S q).card := by
    have h := (le_max_right (100 : ℝ) (max (NP : ℝ) NF)).trans hB.le
    exact ⟨by exact_mod_cast ((le_max_left (NP : ℝ) NF).trans (h.trans (hParts q).2)),
      by exact_mod_cast ((le_max_right (NP : ℝ) NF).trans (h.trans (hParts q).2))⟩
  have h32 : 32 ≤ εP * (β*n) := by
    exact (div_le_iff₀ hεP).mp ((le_max_left (32/εP) (1/εF)).trans
      ((le_max_right B _).trans hT.le)) |>.trans_eq (mul_comm _ _)
  have h1 : 1 ≤ εF * (β*n) := by
    exact (div_le_iff₀ hεF).mp ((le_max_right (32/εP) (1/εF)).trans
      ((le_max_right B _).trans hT.le)) |>.trans_eq (mul_comm _ _)
  have hh : 100 ≤ h := by exact_mod_cast (h100.le.trans hd)
  have hhN : h ≤ n := by
    obtain ⟨v,_⟩ := card_pos.mp (by simpa [n] using hnPos : 0 < (univ : Finset V).card)
    have hk := G.supportGraph.degree_lt_card_verts v
    rw [← MultiGraph.degree_ofSimpleGraph,G.of_supportGraph hSimple,hReg] at hk
    exact hk.le
  let r := (h+99)/100
  have hrHi : 2*r ≤ h := by dsimp [r]; omega
  have hrLo : h ≤ 100*r := by dsimp [r]; omega
  have hrPos : 0 < r := by omega
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hrPos
  have hRoom : 16*a < r := by
    have ha' := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
    have hLo : (h : ℝ) ≤ 100*r := by exact_mod_cast hrLo
    have hL := hd.trans hLo
    have hlt : 16*(a : ℝ) < r := by linarith
    exact_mod_cast hlt
  have hSmall : (a : ℝ) ≤ εP * β^2 * n / 3200 := by
    have ha' := ha.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnR.le)
    linarith
  have hBudget (q : Q) : (a : ℝ) ≤ εP * (S q).card := by
    have hβ₂ : β^2 ≤ β := by nlinarith
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ₂ hnR.le) hεP.le
    have hn' := mul_le_mul_of_nonneg_left (hParts q).2 hεP.le
    nlinarith only [hSmall,hm,hn',show 0 ≤ εP*β^2*n by positivity]
  have hBound (q : Q) :
      ((16 * (n*a/r + 1) : ℕ) : ℝ) ≤ εP * (S q).card := by
    have hrL : β*n ≤ 100*(r : ℝ) := hd.trans (by exact_mod_cast hrLo)
    have hDiv : ((n*a/r : ℕ) : ℝ) * r ≤ (n : ℝ)*a := by
      exact_mod_cast Nat.div_mul_le_self (n*a) r
    have hL := mul_le_mul_of_nonneg_right hrL (show (0 : ℝ) ≤ (n*a/r : ℕ) by positivity)
    have hD : β * ((n*a/r : ℕ) : ℝ) ≤ 100*a := by
      apply le_of_mul_le_mul_right _ hnR
      nlinarith only [hL,hDiv]
    have hSmall' := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ (1600 : ℝ) by norm_num)
    have hD' : 16 * ((n*a/r : ℕ) : ℝ) ≤ εP * (β*n)/2 := by
      apply le_of_mul_le_mul_left _ hβ
      nlinarith only [hD,hSmall']
    have hq := mul_le_mul_of_nonneg_left (hParts q).2 hεP.le
    push_cast
    linarith
  have hOdd (X : Finset V) (hX : Odd X.card) : h ≤ G.cutSize X :=
    le_of_not_gt fun hc => (not_lt_of_ge (hNo X hX)) ((G.odd_overfull_iff_small_cut hReg X hX).mpr hc)
  have hLocal (q : Q) (v : ↥(S q)) := boundary_core_support_degree_and_exterior G (S q) h a hReg
    _ le_rfl (hMin q) v
  have hReserve (q : Q) : (r : ℝ) ≤ (h : ℝ) - β / 4 * (S q).card := by
    have hM : ((S q).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S q)
    have hM' := mul_le_mul_of_nonneg_left hM hβ.le
    have hR : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    linarith
  obtain ⟨H,hPerfect,hPair,hRReg,hLeft,hRExp⟩ := hPack P G h a r hReg hOdd
    (fun q => (hParts q).1) hNoVirtual hOrder hRoom (fun q v hv => (hLocal q ⟨v,hv⟩).2)
    (fun q => (hNPart q).1) (fun q => ((mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_univ (S q) : ((S q).card : ℝ) ≤ n) hβ.le)).trans hd)
    hReserve (fun q v => (hLocal q v).1.trans (hBudget q)) hExpand hBound hBudget
  let left : Finset (Copies G) := univ \ univ.biUnion H
  let R := boundaryGraphOfCopies G left
  have hRSimple (x : Sym2 V) : R.mult x ≤ 1 :=
    (boundary_graph_of_copies_mult_le G left x).trans (hSimple x)
  have hRSeparated (u v : V) (huv : R.supportGraph.Adj u v) : P.part u = P.part v := by
    change 0 < (left.filter (fun e => e.1 = s(u,v))).card at huv
    obtain ⟨x,hx⟩ := card_pos.mp huv
    obtain ⟨hxL,hxE⟩ := mem_filter.mp hx
    have hxEnds : s((ends G x).1,(ends G x).2) = s(u,v) :=
      (endpoints_eq x.1).trans hxE
    have hp := hLeft x hxL
    rcases (Sym2.mk_eq_mk_iff (p := ends G x) (q := (u,v))).mp hxEnds with he | he
    · simpa only [he] using hp
    · have h1 : (ends G x).1 = v := congrArg Prod.fst he
      have h2 : (ends G x).2 = u := congrArg Prod.snd he
      rwa [h1,h2,eq_comm] at hp
  have hkPos : 0 < h-r := by omega
  have hkR : ((h-r : ℕ) : ℝ) = (h : ℝ) - r := by exact_mod_cast (Nat.cast_sub (show r ≤ h by omega) : _)
  have hRes (q : Q) : β * (S q).card ≤ (h : ℝ) := by
    have hM : ((S q).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S q)
    exact (mul_le_mul_of_nonneg_left hM hβ.le).trans hd
  have hReport (q : Q) : (β/2) * (S q).card ≤ ((h-r : ℕ) : ℝ) := by
    rw [hkR]
    have hR : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    linarith [hRes q]
  have hRange (q : Q) : σ * (S q).card ≤ ((h-r : ℕ) : ℝ)/10 := by
    dsimp [σ]
    linarith [hReport q]
  have hScale (q : Q) : ((h-r : ℕ) : ℝ) < (μ * (S q).card)^2 := by
    have hLarge := (le_max_right (T/β) (1/(μ*β)^2)).trans_lt hN'
    have hL := (div_lt_iff₀ (by positivity : 0 < (μ*β)^2)).mp hLarge
    have hQuad : (n : ℝ) < (μ*(β*n))^2 := by
      have h' := mul_lt_mul_of_pos_left hL hnR
      nlinarith only [h']
    have hp := mul_le_mul_of_nonneg_left (hParts q).2 hμ.le
    have hOrder' : (μ*(β*n))^2 ≤ (μ * (S q).card)^2 := by gcongr
    exact (show ((h-r : ℕ) : ℝ) ≤ n by exact_mod_cast (Nat.sub_le h r).trans hhN).trans_lt
      (hQuad.trans_le hOrder')
  obtain ⟨C,_⟩ := hFactor P R (h-r) hRReg hkPos hRSimple hRSeparated (fun q => (hParts q).1)
    (fun q => (hNPart q).2) hReport
    (fun q => h1.trans (mul_le_mul_of_nonneg_left (hParts q).2 hεF.le))
    hRange hScale (fun q => expandsInside_mono_margin _ (min_le_left _ _) (hRExp q))
  exact boundary_restore_deleted_palette G h hReg (by simp; omega) H hPerfect hPair
    (by simpa only [Fintype.card_fin] using (⟨C⟩ : Nonempty (R.EdgeColoring (h-r))))


/-- For a covering partition, the ordinary quotient has the original
parts as its singleton shores. -/
theorem ordinary_quotient_shore_eq [Nonempty Q] (U : Q → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ) (q : Q) :
    (ordinaryQuotient U).shore {q} = U q := by
  ext v
  rw [lemma530_shore_mem]
  constructor
  · intro hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hCover.symm ▸ mem_univ v)
    have he := (ordinaryQuotient_part U hDis i hi).symm.trans hv
    exact he ▸ hi
  · exact ordinaryQuotient_part U hDis q

/-- Case 1 of Proposition 5.30 in the partition interface of Lemma 5.27. -/
theorem chen_shan_proposition530_all_even_parts (β ν τ : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ β/8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q] [Nonempty Q]
        (G : MultiGraph V) (U : Q → Finset V) (h a : ℕ),
      let n := Fintype.card V
      N ≤ n → β*n ≤ (h : ℝ) → (a : ℝ) ≤ δ*n →
      G.IsRegularOfDegree h → G.NoOddOverfull h → (∀ x, G.mult x ≤ 1) →
      Fintype.card Q ≤ 4 → (Pairwise fun i j => Disjoint (U i) (U j)) →
      univ.biUnion U = univ →
      (∀ q, Even (U q).card ∧ β*n ≤ (U q).card) →
      (∀ q (v : ↥(U q)), h-a ≤ (G.supportGraph.induce (U q : Set V)).degree v) →
      (∀ q, ExpandsInside (G.supportGraph.induce (U q : Set V)) ν τ univ) →
      ∃ C : G.EdgeColoring h, C.IsFactorization := by
  obtain ⟨δ,N,hδ,hFactor⟩ := chen_shan_proposition530_all_even.{u,l} β ν τ hβ hβOne hν hντ hτ
  refine ⟨δ,N,hδ,?_⟩
  intro V Q _ _ _ G U h a n hn hd ha hReg hNo hSimple hOrder hDis hCover hParts hMin hExpand
  let P := ordinaryQuotient U
  have hShore (q : Q) : P.shore {q} = U q := ordinary_quotient_shore_eq U hDis hCover q
  have hAll (q : Q) :
      (∀ v : ↥(P.shore {q}), h-a ≤ (G.supportGraph.induce (P.shore {q} : Set V)).degree v) ∧
      ExpandsInside (G.supportGraph.induce (P.shore {q} : Set V)) ν τ univ := by
    let f (S : Finset V) : Prop :=
      (∀ v : ↥S, h-a ≤ (G.supportGraph.induce (S : Set V)).degree v) ∧
      ExpandsInside (G.supportGraph.induce (S : Set V)) ν τ univ
    have hf : f (U q) := ⟨hMin q,hExpand q⟩
    exact (congrArg f (hShore q)).mpr hf
  exact hFactor P G h a hn hd ha hReg hNo hSimple hOrder rfl
    (fun q => by dsimp only; rw [hShore q]; exact hParts q) (fun q => (hAll q).1) (fun q => (hAll q).2)

end OverfullWork.ChenShan
