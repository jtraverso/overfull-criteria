module

public import OverfullWork.ChenShanOrdinaryReserveDeletion
public import OverfullWork.ChenShanOrdinaryCompletionInput
public import OverfullWork.ChenShanExteriorCopyPartition
public import OverfullWork.ChenShanGreedyExterior
public import OverfullWork.MultigraphCopyCritical

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The fixed cut in Lemma 5.15 remains robust after the loss of
reserve edges used to complete the selected colors. -/
theorem ordinary_completion_preserves_crossing_expansion
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (A B : Finset V) (ν τ : ℝ) (hν : 0 ≤ ν)
    (hLoss : ∀ v ∈ B, ((G \ H).degree v:ℝ) ≤ (ν/2)*((A ∪ B).card:ℝ))
    (hExpand : ExpandsAcross G ν τ A B) :
    ExpandsAcross H (ν/2) τ A B := by
  intro S hS hLo hHi
  let W := A ∪ B
  have hSub : robustNeighbourhoodIn G ν W S ∩ B ⊆ robustNeighbourhoodIn H (ν/2) W S ∩ B := by
    intro v hv
    obtain ⟨hN,hB⟩ := mem_inter.mp hv
    obtain ⟨hW,hCount⟩ := mem_filter.mp hN
    have hD : (neighboursIn G S v:ℝ) ≤ (neighboursIn H S v:ℝ)+(G \ H).degree v := by
      exact_mod_cast ordinary_neighbour_loss_of_sdiff G H S v
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hW,by linarith only [hCount,hD,hLoss v hB]⟩,hB⟩
  have hCard : ((robustNeighbourhoodIn G ν W S ∩ B).card:ℝ) ≤
      (robustNeighbourhoodIn H (ν/2) W S ∩ B).card := by exact_mod_cast card_le_card hSub
  have h := hExpand S hS hLo hHi
  linarith only [h,hCard,mul_nonneg hν (Nat.cast_nonneg (α := ℝ) W.card)]

/-- The effect on the bipartite core and its internal complement of
removing the completed matchings in Lemma 5.15. -/
theorem ordinary_completion_edge_accounting {I : Type*}
    (H R : SimpleGraph V) (A : Finset V) (M P : I → SimpleGraph V)
    (hR : R ≤ H)
    (hM : (⨆ i, M i) = (H \ R) \ (H \ R).between (A : Set V) (Aᶜ : Finset V))
    (hDis : Pairwise fun i j => Disjoint (M i) (M j))
    (hP : ∀ i, P i ≤ M i ⊔ R) :
    let U := ⨆ i, P i
    let K := H.between (A : Set V) (Aᶜ : Finset V)
    let J := K \ U
    K \ J ≤ ⨆ i, R ⊓ P i ∧
      (H \ U) \ J =
        ((R \ U) \ R.between (A : Set V) (Aᶜ : Finset V)) ⊔ (⨆ i, M i \ P i) := by
  intro U K J
  have hMAdj (x y : V) :
      (∃ i, (M i).Adj x y) ↔ H.Adj x y ∧ ¬ R.Adj x y ∧ ¬
        (x ∈ A ∧ y ∈ Aᶜ ∨ x ∈ Aᶜ ∧ y ∈ A) := by
    rw [← iSup_adj,hM]
    simp only [sdiff_adj,between_adj,mem_coe]
    tauto
  have hSep (i : I) (x y : V) (hm : (M i).Adj x y) :
      H.Adj x y ∧ ¬ R.Adj x y ∧ ¬
        (x ∈ A ∧ y ∈ Aᶜ ∨ x ∈ Aᶜ ∧ y ∈ A) :=
    (hMAdj x y).mp ⟨i,hm⟩
  constructor
  · intro x y h
    change K.Adj x y ∧ ¬ (K.Adj x y ∧ ¬ U.Adj x y) at h
    have hUsed : U.Adj x y := by tauto
    obtain ⟨i,hi⟩ := iSup_adj.mp hUsed
    have hSide := (between_adj.mp h.1).2
    have hSource : (M i).Adj x y ∨ R.Adj x y := hP i hi
    have hr : R.Adj x y := hSource.resolve_left (fun hm => (hSep i x y hm).2.2 hSide)
    exact iSup_adj.mpr ⟨i,hr,hi⟩
  · ext x y
    simp only [J,K,U,sdiff_adj,sup_adj,iSup_adj,between_adj,mem_coe]
    constructor
    · rintro ⟨⟨hh,hnp⟩,hnj⟩
      have hnSide : ¬ (x ∈ A ∧ y ∈ Aᶜ ∨ x ∈ Aᶜ ∧ y ∈ A) :=
        fun hs => hnj ⟨⟨hh,hs⟩,hnp⟩
      by_cases hr : R.Adj x y
      · exact Or.inl ⟨⟨hr,hnp⟩,fun h => hnSide h.2⟩
      · obtain ⟨i,hi⟩ := (hMAdj x y).mpr ⟨hh,hr,hnSide⟩
        exact Or.inr ⟨i,hi,fun hp => hnp ⟨i,hp⟩⟩
    · intro h
      obtain ⟨hh,hnp,hnSide⟩ : H.Adj x y ∧ (¬ ∃ i, (P i).Adj x y) ∧ ¬
          (x ∈ A ∧ y ∈ Aᶜ ∨ x ∈ Aᶜ ∧ y ∈ A) := by
        rcases h with ⟨⟨hr,hnp⟩,hSide⟩ | ⟨i,hi,hpi⟩
        · exact ⟨hR hr,hnp,fun hs => hSide ⟨hr,hs⟩⟩
        · obtain ⟨hh,hnr,hnSide⟩ := hSep i x y hi
          refine ⟨hh,?_,hnSide⟩
          rintro ⟨j,hpj⟩
          have hSource : (M j).Adj x y ∨ R.Adj x y := hP j hpj
          have hmj := hSource.resolve_right hnr
          have hUnique : i = j := by
            by_contra hne
            exact SimpleGraph.disjoint_left.mp (hDis hne) x y hi hmj
          exact hpi (hUnique.symm ▸ hpj)
      exact ⟨⟨hh,hnp⟩,fun h => hnSide h.1.2⟩

private theorem ordinary_expandsAcross_between (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B : Finset V) (ν τ : ℝ) (h : ExpandsAcross H ν τ A B) :
    ExpandsAcross (H.between (A : Set V) (B : Set V)) ν τ A B := by
  intro S hS hLo hHi
  have hEq :
      robustNeighbourhoodIn H ν (A ∪ B) S ∩ B =
        robustNeighbourhoodIn (H.between (A : Set V) (B : Set V)) ν (A ∪ B) S ∩ B := by
    ext y
    simp only [mem_inter,robustNeighbourhoodIn,mem_filter]
    by_cases hy : y ∈ B
    · have hDeg : neighboursIn (H.between (A : Set V) (B : Set V)) S y =
          neighboursIn H S y := by
        rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
        congr 1
        ext x
        simp only [mem_filter,between_adj,mem_coe]
        constructor
        · exact fun hx => ⟨hx.1,hx.2.1⟩
        · exact fun hx => ⟨hx.1,hx.2,Or.inr ⟨hy,hS hx.1⟩⟩
      rw [hDeg]
    · simp [hy]
  rw [← hEq]
  exact h S hS hLo hHi

private theorem ordinary_degree_sup_le (R L : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel L.Adj] (v : V) :
    (R ⊔ L).degree v ≤ R.degree v + L.degree v := by
  have hN : (R ⊔ L).neighborFinset v = R.neighborFinset v ∪ L.neighborFinset v := by
    ext w
    simp only [mem_neighborFinset,sup_adj,mem_union]
  rw [← card_neighborFinset_eq_degree,hN,← card_neighborFinset_eq_degree R,
    ← card_neighborFinset_eq_degree L]
  exact card_union_le _ _

set_option maxHeartbeats 700000 in
/-- The surviving crossing graph retains half the robust-expansion
margin, and the surviving internal edges cost at most the internal
reserve degree plus the budget for released edges. -/
theorem ordinary_completion_residual_budgets {I : Type*}
    (H R : SimpleGraph V) [DecidableRel H.Adj]
    (A : Finset V) (M P : I → SimpleGraph V) (ν τ : ℝ) (b d : ℕ)
    (hR : R ≤ H)
    (hM : (⨆ i, M i) = (H \ R) \ (H \ R).between (A : Set V) (Aᶜ : Finset V))
    (hDis : Pairwise fun i j => Disjoint (M i) (M j))
    (hP : ∀ i, P i ≤ M i ⊔ R)
    (hν : 0 ≤ ν) (hb : (b:ℝ) ≤ (ν/2)*(Fintype.card V:ℝ))
    (hAB : ExpandsAcross H ν τ A Aᶜ) (hBA : ExpandsAcross H ν τ Aᶜ A)
    (hUsed : ∀ v, (⨆ i, R ⊓ P i).degree v ≤ b)
    (hRelease : ∀ v, (⨆ i, M i \ P i).degree v ≤ b)
    (hInternalReserve : ∀ v, (R \ R.between (A : Set V) (Aᶜ : Finset V)).degree v ≤ d) :
    let U := ⨆ i, P i
    let J := H.between (A : Set V) (Aᶜ : Finset V) \ U
    let _ : DecidableRel ((H \ U) \ J).Adj := Classical.decRel _
    ExpandsAcross J (ν/2) τ A Aᶜ ∧ ExpandsAcross J (ν/2) τ Aᶜ A ∧
      ∀ v, ((H \ U) \ J).degree v ≤ d+b := by
  intro U J _
  let K := H.between (A : Set V) (Aᶜ : Finset V)
  obtain ⟨hLoss,hRemain⟩ := ordinary_completion_edge_accounting H R A M P hR hM hDis hP
  have hBudget (v : V) : ((K \ J).degree v:ℝ) ≤ (ν/2)*(Fintype.card V:ℝ) :=
    (by exact_mod_cast ((K \ J).degree_le_of_le hLoss).trans (hUsed v) :
      ((K \ J).degree v:ℝ) ≤ b).trans hb
  have hABK := ordinary_expandsAcross_between H A Aᶜ ν τ hAB
  have hBAK : ExpandsAcross K ν τ Aᶜ A := by
    simpa only [K,between_comm] using ordinary_expandsAcross_between H Aᶜ A ν τ hBA
  refine ⟨ordinary_completion_preserves_crossing_expansion K J A Aᶜ ν τ hν
    (fun v _ => by simpa only [union_compl,card_univ] using hBudget v) hABK,
    ordinary_completion_preserves_crossing_expansion K J Aᶜ A ν τ hν
    (fun v _ => by simpa only [union_comm Aᶜ A,union_compl,card_univ] using hBudget v) hBAK,?_⟩
  intro v
  have hLe : (R \ U) \ R.between (A : Set V) (Aᶜ : Finset V) ≤
      R \ R.between (A : Set V) (Aᶜ : Finset V) := fun _ _ h => ⟨h.1.1,h.2⟩
  change (((H \ U) \ J).degree v) ≤ d+b
  refine (((H \ U) \ J).degree_le_of_le hRemain.le).trans ?_
  have hSmall := (((R \ U) \ R.between (A : Set V) (Aᶜ : Finset V)).degree_le_of_le hLe).trans
    (hInternalReserve v)
  have hSum := (ordinary_degree_sup_le ((R \ U) \ R.between (A : Set V) (Aᶜ : Finset V))
    (⨆ i, M i \ P i) v).trans (Nat.add_le_add hSmall (hRelease v))
  convert hSum

omit [Fintype V] [DecidableEq V] in
private theorem ordinary_sum_simple_copies {I : Type*} [Fintype I]
    (P : I → SimpleGraph V) (hDis : Pairwise fun i j => Disjoint (P i) (P j)) (f : Sym2 V) :
    (∑ i, (ofSimpleGraph (P i)).mult f) = (ofSimpleGraph (⨆ i, P i)).mult f := by
  induction f using Sym2.inductionOn with
  | hf x y =>
    simp only [ofSimpleGraph,mem_edgeSet,iSup_adj]
    by_cases h : ∃ i, (P i).Adj x y
    · rw [ite_eq_left h]
      obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i,ite_eq_left hi]
      · intro j _ hji
        exact ite_eq_right (fun hj => SimpleGraph.disjoint_left.mp (hDis hji) x y hj hi)
      · simp
    · rw [ite_eq_right h]
      exact sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ⟨i,hi⟩))

/-- Separate the copies of the residual into the surviving simple
core and the original exterior copies in unselected colors. The latter
have a proper coloring by exactly the complement palette. -/
theorem ordinary_ambient_residual_decomposition {G : MultiGraph V} {k : ℕ}
    (B : G.EdgeColoring k) (H J : SimpleGraph V) (S : Finset (Fin k))
    (e : Fin S.card ≃ ↥S) (P : Fin S.card → SimpleGraph V)
    (hDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hH : ∀ i, P i ≤ H) (hJ : J ≤ H \ (⨆ i, P i)) :
    let U := ⨆ i, P i
    let F := CanonicalPairTriangle.sumCopies univ
      (fun i => (B.colourGraph (e i).val).addCopies (ofSimpleGraph (P i)))
    let e' : Fin (k-S.card) ≃ ↥Sᶜ := (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe,card_compl,Fintype.card_fin])).symm
    ∃ G₀ : MultiGraph V, (∀ f, G₀.mult f ≤ G.mult f) ∧
      (∃ C : G₀.EdgeColoring (k-S.card), ∀ f i, C.col f i = B.col f (e' i).val) ∧
      ((G.addCopies (ofSimpleGraph H)).subtractCopies F) =
        (G₀.addCopies (ofSimpleGraph ((H \ U) \ J))).addCopies (ofSimpleGraph J) := by
  intro U F e'
  let G₀ := CanonicalPairTriangle.sumCopies Sᶜ B.colourGraph
  have hSum (f : Sym2 V) : (∑ i : Fin S.card, B.col f (e i).val) + G₀.mult f = G.mult f := by
    change (∑ i : Fin S.card, B.col f (e i).val) + (∑ i ∈ Sᶜ, B.col f i) = G.mult f
    rw [Fintype.sum_equiv e _ (fun j => B.col f j.val) (fun _ => rfl)]
    rw [← sum_subtype S (fun _ => Iff.rfl), sum_add_sum_compl, B.sum_col]
  let C : G₀.EdgeColoring (k-S.card) :=
    { col := fun f i => B.col f (e' i).val
      sum_col := fun f => by
        rw [Fintype.sum_equiv e' _ (fun j => B.col f j.val) (fun _ => rfl)]
        exact (sum_subtype Sᶜ (fun _ => Iff.rfl) _).symm
      proper := fun v i => B.proper v (e' i).val }
  refine ⟨G₀,fun f => by have h := hSum f; omega,⟨C,fun _ _ => rfl⟩,?_⟩
  apply ext_mult
  intro f
  have hF : F.mult f = (∑ i, B.col f (e i).val) + (ofSimpleGraph U).mult f := by
    change (∑ i, (B.col f (e i).val + (ofSimpleGraph (P i)).mult f)) = _
    rw [sum_add_distrib,ordinary_sum_simple_copies P hDis]
  change G.mult f + (ofSimpleGraph H).mult f - F.mult f =
    G₀.mult f + (ofSimpleGraph ((H \ U) \ J)).mult f + (ofSimpleGraph J).mult f
  have hGraph : (ofSimpleGraph H).mult f =
      (ofSimpleGraph U).mult f + (ofSimpleGraph ((H \ U) \ J)).mult f +
        (ofSimpleGraph J).mult f := by
    induction f using Sym2.inductionOn with
    | hf x y =>
      have hUH : U.Adj x y → H.Adj x y := fun hu => by
        obtain ⟨i,hi⟩ := iSup_adj.mp hu
        exact hH i hi
      have hJH : J.Adj x y → H.Adj x y ∧ ¬ U.Adj x y := fun hj => hJ hj
      simp only [ofSimpleGraph,mem_edgeSet,sdiff_adj]
      by_cases hu : U.Adj x y
      · have hnJ : ¬ J.Adj x y := fun hj => (hJH hj).2 hu
        simp [hu,hUH hu,hnJ]
      · by_cases hj : J.Adj x y
        · simp [hu,hj,(hJH hj).1]
        · simp [hu,hj]
  rw [hF,hGraph,← hSum f]
  omega

/-- Color the additional residual edges while keeping all colors
of the unselected exterior copies. Only endpoints of additional
copies need satisfy the low-degree bound. -/
theorem ordinary_extend_residual_exterior
    (M N : MultiGraph V) {k a : ℕ} (C : M.EdgeColoring k)
    (hDegree : ∀ v w, 0 < N.mult s(v,w) →
      (M.addCopies N).degree v ≤ a ∧ (M.addCopies N).degree w ≤ a)
    (hSlack : 2*(a-1) < k) :
    Nonempty ((M.addCopies N).EdgeColoring k) := by
  let T := M.addCopies N
  let e : Copies T ≃ Copies M ⊕ Copies N :=
    (Equiv.sigmaCongrRight (fun _ => finSumFinEquiv.symm)).trans (Equiv.sigmaSumDistrib _ _)
  let edge : Copies M ⊕ Copies N → Sym2 V := Sum.elim Sigma.fst Sigma.fst
  have hEdge (d : Copies T) : edge (e d) = d.1 := by
    rcases d with ⟨p,j⟩
    change (edge (Equiv.sigmaSumDistrib _ _ ⟨p,finSumFinEquiv.symm j⟩)) = p
    generalize finSumFinEquiv.symm j = z
    cases z <;> rfl
  let S : Finset (Copies T) := univ.filter (fun d => (e d).isLeft)
  let c : Copies T → Fin k := fun d => (e d).elim
    (fun m => (exterior_copies_by_colour C m).1) (fun _ => ⟨0,by omega⟩)
  have hProper : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∃ v, ShannonColouring.Incident (ends T) i v ∧
        ShannonColouring.Incident (ends T) j v) → c i ≠ c j := by
    intro i hi j hj hne hInc hSame
    obtain ⟨v,hvi,hvj⟩ := hInc
    have hI := (incident_iff T i v).mp hvi
    have hJ := (incident_iff T j v).mp hvj
    rw [← hEdge i] at hI
    rw [← hEdge j] at hJ
    apply hne
    apply e.injective
    cases hei : e i with
    | inr x => simp [S,hei] at hi
    | inl x =>
      cases hej : e j with
      | inr y => simp [S,hej] at hj
      | inl y =>
        have hSame' : (exterior_copies_by_colour C x).1 = (exterior_copies_by_colour C y).1 := by
          simpa only [c,hei,hej,Sum.elim_inl] using hSame
        have hx : v ∈ x.1 := by simpa [edge,hei] using hI
        have hy : v ∈ y.1 := by simpa [edge,hej] using hJ
        congr 1
        apply (exterior_copies_by_colour C).injective
        generalize hxe : exterior_copies_by_colour C x = x' at *
        generalize hye : exterior_copies_by_colour C y = y' at *
        rcases x' with ⟨a,x'⟩
        rcases y' with ⟨b,y'⟩
        cases hSame'
        have hx' : v ∈ x'.1 := by simpa using (congrArg (fun d => v ∈ d.2.1) hxe).mp hx
        have hy' : v ∈ y'.1 := by simpa using (congrArg (fun d => v ∈ d.2.1) hye).mp hy
        have hTouch := (exterior_colour_copy_incidence C a v).2 x' y'
          ((incident_iff _ _ _).mpr hx') ((incident_iff _ _ _).mpr hy')
        cases hTouch
        rfl
  have hSmall : ∀ d ∉ S,
      ShannonColouring.degree (ends T) (ends T d).1 ≤ a ∧
      ShannonColouring.degree (ends T) (ends T d).2 ≤ a := by
    intro d hd
    simp only [degree_eq]
    cases he : e d with
    | inl x => simp [S,he] at hd
    | inr x =>
      have hx : x.1 = d.1 := by simpa [edge,he] using hEdge d
      have hp : 0 < N.mult s((ends T d).1,(ends T d).2) := by
        change 0 < N.mult s((endpoints d.1).1,(endpoints d.1).2)
        rw [endpoints_eq,← hx]
        exact Nat.zero_lt_of_lt x.2.isLt
      exact hDegree _ _ hp
  obtain ⟨d,_,hd⟩ := extend_greedy_exterior_colouring (ends T) S a k c hProper hSmall hSlack
  exact ⟨edgeColoring T d hd⟩

/-- The residual exterior is colorable with the remaining palette.
Its degree on the core is bounded by the original exterior degree
plus the degree of the surviving internal simple edges. -/
theorem ordinary_residual_exterior_colourable {G : MultiGraph V} {k : ℕ}
    (B : G.EdgeColoring k) (H J : SimpleGraph V) (S : Finset (Fin k))
    (e : Fin S.card ≃ ↥S) (P : Fin S.card → SimpleGraph V) (W : Finset V)
    (a b : ℕ) (hDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hH : ∀ i, P i ≤ H) (hJ : J ≤ H \ (⨆ i, P i))
    (hSupport : ∀ v w, H.Adj v w → v ∈ W ∧ w ∈ W)
    (hOrig : ∀ v ∈ W, G.degree v ≤ a) (hSlack : 2*(a+b-1) < k-S.card) :
    let U := ⨆ i, P i
    let F := CanonicalPairTriangle.sumCopies univ
      (fun i => (B.colourGraph (e i).val).addCopies (ofSimpleGraph (P i)))
    let Q := (H \ U) \ J
    let _ : DecidableRel Q.Adj := Classical.decRel _
    (∀ v ∈ W, Q.degree v ≤ b) →
    ((G.addCopies (ofSimpleGraph H)).subtractCopies F).IsRegularOfDegree (k-S.card) →
    ∃ E : MultiGraph V, Nonempty (E.EdgeColoring (k-S.card)) ∧
      (∀ v ∈ W, E.degree v ≤ a+b) ∧
      (∀ v ∈ W, (k-S.card)-(a+b) ≤ J.degree v) ∧
      ((G.addCopies (ofSimpleGraph H)).subtractCopies F) = E.addCopies (ofSimpleGraph J) := by
  intro U F Q _ hInternal hRegular
  obtain ⟨G₀,hCopies,⟨C,_⟩,hEq⟩ := ordinary_ambient_residual_decomposition B H J S e P hDis hH hJ
  let E := G₀.addCopies (ofSimpleGraph Q)
  have hBound (v : V) (hv : v ∈ W) : E.degree v ≤ a+b := by
    rw [degree_addCopies,degree_ofSimpleGraph]
    exact Nat.add_le_add ((degree_le_of_mult_le G G₀ hCopies v).trans (hOrig v hv)) (hInternal v hv)
  have hAssemble : ((G.addCopies (ofSimpleGraph H)).subtractCopies F) =
      E.addCopies (ofSimpleGraph J) := by
    convert hEq
  refine ⟨E,ordinary_extend_residual_exterior G₀ (ofSimpleGraph Q) C ?_ hSlack,hBound,?_,hAssemble⟩
  · intro v w h
    have hQ : Q.Adj v w := by
      by_contra hn
      simp [ofSimpleGraph,mem_edgeSet,hn] at h
    obtain ⟨hv,hw⟩ := hSupport v w hQ.1.1
    exact ⟨hBound v hv,hBound w hw⟩
  · intro v hv
    have hs := hRegular v
    rw [hAssemble,degree_addCopies,degree_ofSimpleGraph] at hs
    have ha := hBound v hv
    omega

end OverfullWork.ChenShan
