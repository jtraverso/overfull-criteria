module

public import OverfullWork.ChenShanOrdinaryMatchingPairs
public import OverfullWork.ChenShanReserveAlternatingCycle
public import OverfullWork.ChenShanBipartiteRange

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion BipartiteRobustMargin
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paired cut uses the whole vertex count in its expansion
margin. The integer matching interface uses that same margin. -/
theorem paired_cut_integer_expansion (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (η τ : ℝ) (hη : 0 ≤ η) (hSize : A.card = Aᶜ.card)
    (hCut : ExpandsAcross G η τ A Aᶜ) :
    ExpandsTo G A Aᶜ ⌈η*(Fintype.card V:ℝ)⌉₊ ⌈τ*(A.card:ℝ)⌉₊ := by
  have hN : η*(Fintype.card V:ℝ) = (2*η)*(Aᶜ.card:ℝ) := by
    have h := card_add_card_compl A
    rw [hSize] at h
    have h' : (Aᶜ.card:ℝ)+(Aᶜ.card:ℝ) = Fintype.card V := by exact_mod_cast h
    rw [← h']
    ring
  have hReal : ExpandsToReal G A Aᶜ (2*η) τ := by
    intro S hS hLo hHi
    have h := hCut S hS hLo hHi
    have hFull : A ∪ Aᶜ = univ := by ext v; simp
    have hNB : robustNeighbourhoodIn G η (A ∪ Aᶜ) S ∩ Aᶜ =
        robustNeighbourhoodIn G (2*η) Aᶜ S := by
      ext v
      rw [hFull,mem_inter,robustNeighbourhoodIn,robustNeighbourhoodIn,mem_filter,mem_filter,
        card_univ,hN]
      exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨mem_univ _,x.2⟩,x.1⟩⟩
    rw [hNB,hFull,card_univ,hN] at h
    exact h
  rw [hN]
  exact (expandsToReal_iff_integer G A Aᶜ (2*η) τ (by positivity)).mp hReal

private theorem filter_card_eq_neighboursIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (S : Finset ↥A) (v : V) :
    ((S.filter fun x => G.Adj v x.val).card) =
      neighboursIn G (S.map (Function.Embedding.subtype (· ∈ A))) v := by
  rw [neighboursIn_eq_filter_card,filter_map,card_map]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem map_univ_finset (A : Finset V) :
    (univ : Finset ↥A).map (Function.Embedding.subtype (· ∈ A)) = A := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact x.property
  · intro hv
    exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩

/-- Repair the preliminary matching by short reserve paths on a
paired cut. Each changed row contributes one reserve edge to the
completed matching. -/
theorem repair_ordinary_matching_across_cut
    (G R : SimpleGraph V) [dR : DecidableRel R.Adj] (M : G.Subgraph)
    (A : Finset V) (f : ↥A ≃ ↥Aᶜ) (b r r' t : ℕ)
    (hPairs : ∀ x : ↥A, M.Adj x.val (f x).val ∨ x.val ∉ M.verts)
    (hHoles : M.vertsᶜ.ncard ≤ b)
    (hr' : 0 < r') (hBudget : b*(A.card/r'+4)+r' ≤ r)
    (hIn : ∀ y ∈ Aᶜ, t ≤ neighboursIn R A y)
    (hOut : ∀ x ∈ A, t+b*(A.card/r'+4) ≤ neighboursIn R Aᶜ x)
    (hExpand : ExpandsTo R A Aᶜ r t) :
    ∃ (C : Finset ↥A) (g : ↥A ≃ ↥Aᶜ),
      C.card ≤ b*(A.card/r'+4) ∧
      (∀ x ∈ C, R.Adj x.val (g x).val) ∧
      (∀ x ∉ C, M.Adj x.val (g x).val) := by
  let K : Finset ↥A := univ.filter fun x => x.val ∉ M.verts
  have hK : K.card ≤ b := by
    let e := Function.Embedding.subtype (· ∈ A)
    have hSub : (K.map e : Set V) ⊆ M.vertsᶜ := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hx).2
    have h := Set.ncard_le_ncard hSub
    rw [Set.ncard_coe_finset,card_map] at h
    exact h.trans hHoles
  let E (x : ↥A) (y : ↥Aᶜ) := R.Adj x.val y.val
  let _ : DecidableRel E := fun x y => Classical.propDecidable (E x y)
  have hIn' (y : ↥Aᶜ) : t ≤ (univ.filter (fun x => E x y)).card := by
    have hEq : (univ.filter (fun x => E x y)).card =
        (univ.filter (fun x : ↥A => R.Adj y.val x.val)).card := by
      congr 1
      ext x
      simp only [mem_filter,mem_univ,true_and,E]
      exact ⟨R.adj_symm,R.adj_symm⟩
    rw [hEq,filter_card_eq_neighboursIn,map_univ_finset]
    exact hIn y.val y.property
  have hOut' (x : ↥A) : t+(∅ : Finset ↥A).card+K.card*(Fintype.card ↥A/r'+4) ≤ (univ.filter (E x)).card := by
    have hNative := filter_card_eq_neighboursIn R Aᶜ (univ : Finset ↥Aᶜ) x.val
    rw [map_univ_finset] at hNative
    have hEq : (univ.filter (E x)).card = neighboursIn R Aᶜ x.val := by
      refine Eq.trans ?_ hNative
      apply congrArg Finset.card
      exact @Finset.filter_congr_decidable ↥Aᶜ univ (fun y => R.Adj x.val y.val)
        (fun y => Classical.propDecidable (E x y)) (fun y => dR x.val y.val)
    rw [hEq,Fintype.card_coe,card_empty,add_zero]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK) _).trans (hOut x.val x.property)
  have hGrow (S : Finset ↥A) (hLo : t ≤ S.card) (hHi : S.card+t ≤ Fintype.card ↥A) :
      S.card+r ≤ (univ.filter (fun y : ↥Aᶜ => r ≤ (S.filter (fun x => E x y)).card)).card := by
    let eA := Function.Embedding.subtype (· ∈ A)
    let eB := Function.Embedding.subtype (· ∈ Aᶜ)
    have hSub : S.map eA ⊆ A := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_map.mp hv
      exact x.property
    have hEq : (univ.filter (fun y : ↥Aᶜ => r ≤ (S.filter (fun x => E x y)).card)).map eB =
        neighbours R Aᶜ r (S.map eA) := by
      have hDegree (y : ↥Aᶜ) :
          (S.filter (fun x => E x y)).card = neighboursIn R (S.map eA) y.val := by
        rw [← filter_card_eq_neighboursIn]
        congr 1
        ext x
        rw [mem_filter,mem_filter]
        exact and_congr_right (fun _ => ⟨R.adj_symm,R.adj_symm⟩)
      ext v
      constructor
      · intro hv
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
        exact mem_filter.mpr ⟨x.property,(hDegree x) ▸ (mem_filter.mp hx).2⟩
      · intro hv
        obtain ⟨hx,hDeg⟩ := mem_filter.mp hv
        exact mem_map.mpr ⟨⟨v,hx⟩,mem_filter.mpr ⟨mem_univ _,(hDegree ⟨v,hx⟩).symm ▸ hDeg⟩,rfl⟩
    have h := hExpand (S.map eA) hSub (by simpa only [card_map] using hLo)
      (by simpa only [card_map,Fintype.card_coe] using hHi)
    rwa [← hEq,card_map,card_map] at h
  obtain ⟨C,g,hKC,_,hCard,hNew,hOld⟩ := repair_pairs_in_bipartite_reserve E f K ∅ r r' t hr'
    (disjoint_empty_right _) (by
      rw [Fintype.card_coe,card_empty,zero_add]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _).trans hBudget)
    hIn' hOut' hGrow
  refine ⟨C,g,?_,hNew,fun x hx => ?_⟩
  · rw [Fintype.card_coe] at hCard
    exact hCard.trans (Nat.mul_le_mul_right _ hK)
  · rw [hOld x hx]
    exact (hPairs x).resolve_right (fun hm => hx (hKC (mem_filter.mpr ⟨mem_univ _,hm⟩)))

/-- Realize a repaired shore bijection as a perfect matching. The
number of reserve edges is bounded by the number of changed rows. -/
theorem ordinary_repaired_shores_perfect_matching
    (G R : SimpleGraph V) (M : G.Subgraph) (A : Finset V)
    (C : Finset ↥A) (g : ↥A ≃ ↥Aᶜ)
    (hNew : ∀ x ∈ C, R.Adj x.val (g x).val)
    (hOld : ∀ x ∉ C, M.Adj x.val (g x).val)
    (hSeparate : ∀ v w, M.Adj v w → ¬ R.Adj v w) :
    ∃ N : (G ⊔ R).Subgraph, N.IsPerfectMatching ∧
      (∀ v w, N.Adj v w → M.Adj v w ∨ R.Adj v w) ∧
      Nat.card (R ⊓ N.spanningCoe).edgeSet ≤ C.card := by
  have hPair (x : ↥A) : M.Adj x.val (g x).val ∨ R.Adj x.val (g x).val := by
    by_cases hx : x ∈ C
    · exact Or.inr (hNew x hx)
    · exact Or.inl (hOld x hx)
  let rel (v w : V) := (∃ x : ↥A, x.val = v ∧ (g x).val = w) ∨
    (∃ x : ↥A, x.val = w ∧ (g x).val = v)
  have hRel (v w : V) (h : rel v w) : M.Adj v w ∨ R.Adj v w := by
    rcases h with ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
    · exact hPair x
    · exact (hPair x).elim (fun h => Or.inl (M.adj_symm h)) (fun h => Or.inr (R.adj_symm h))
  let N : (G ⊔ R).Subgraph := {
    verts := Set.univ
    Adj := rel
    adj_sub := fun {v w} h => (show (G ⊔ R).Adj v w ↔ G.Adj v w ∨ R.Adj v w from Iff.rfl).mpr
      ((hRel v w h).imp_left M.adj_sub)
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => h.symm⟩ }
  refine ⟨N,Subgraph.isPerfectMatching_iff.mpr ?_, hRel,?_⟩
  · intro v
    by_cases hv : v ∈ A
    · let x : ↥A := ⟨v,hv⟩
      refine ⟨(g x).val,Or.inl ⟨x,rfl,rfl⟩,?_⟩
      rintro w (⟨y,hy,hw⟩|⟨y,_,hy⟩)
      · have he : y = x := Subtype.ext hy
        exact hw.symm.trans (congrArg (fun z => (g z).val) he)
      · exact ((mem_compl.mp (g y).property) (hy.symm ▸ hv)).elim
    · let y : ↥Aᶜ := ⟨v,mem_compl.mpr hv⟩
      refine ⟨(g.symm y).val,Or.inr ⟨g.symm y,rfl,congrArg Subtype.val (g.apply_symm_apply y)⟩,?_⟩
      rintro w (⟨x,hx,_⟩|⟨x,hx,he⟩)
      · exact (hv (hx ▸ x.property)).elim
      · have h : g x = y := Subtype.ext he
        have hx' := g.injective (h.trans (g.apply_symm_apply y).symm)
        exact hx.symm.trans (congrArg Subtype.val hx')
  · let ends (x : ↥A) := s(x.val,(g x).val)
    have hSub : (R ⊓ N.spanningCoe).edgeFinset ⊆ C.image ends := by
      intro e he
      obtain ⟨v,w⟩ := e
      have hEdge : R.Adj v w ∧ rel v w :=
        ((R ⊓ N.spanningCoe).mem_edgeFinset.mp he)
      rcases hEdge.2 with ⟨x,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
      · have hx : x ∈ C := by
          by_contra hn
          exact hSeparate _ _ (hOld x hn) hEdge.1
        exact mem_image.mpr ⟨x,hx,rfl⟩
      · have hx : x ∈ C := by
          by_contra hn
          exact hSeparate _ _ (hOld x hn) (R.adj_symm hEdge.1)
        exact mem_image.mpr ⟨x,hx,Sym2.eq_swap⟩
    rw [Nat.card_eq_fintype_card,← edgeFinset_card]
    exact (card_le_card hSub).trans card_image_le

universe u

set_option maxHeartbeats 600000 in
/-- Local completion for Step 3 of Lemma 3.22 and the reserve step
of Lemma 5.13. The balanced cut is chosen from the given matching
and the robust reserve. -/
theorem exists_ordinary_reserve_perfect_repair (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/8) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {W : Type u} [Fintype W]
      (G R : SimpleGraph W) [DecidableRel R.Adj] (M : G.Subgraph)
      (m b step : ℕ),
      N ≤ Fintype.card W → Fintype.card W = 2*m → M.IsMatching → M.vertsᶜ.ncard ≤ b →
      (∀ x y, M.Adj x y → ¬ R.Adj x y) →
      ExpandsInside R ν τ univ → (∀ v, α*(Fintype.card W:ℝ) ≤ R.degree v) →
      0 < step → b*(m/step+4)+step ≤ ⌈η*(Fintype.card W:ℝ)⌉₊ →
      ((⌈4*τ*(m:ℝ)⌉₊+b*(m/step+4):ℕ):ℝ) ≤ α*(Fintype.card W:ℝ)/3 →
      ∃ Q : (G ⊔ R).Subgraph, Q.IsPerfectMatching ∧
        (∀ x y, Q.Adj x y → M.Adj x y ∨ R.Adj x y) ∧
        Nat.card (R ⊓ Q.spanningCoe).edgeSet ≤ b*(m/step+4) := by
  obtain ⟨η,hη,N,hCut⟩ := exists_paired_robust_cut.{u,0} ν τ α hν hντ hτ hτCap hα
  refine ⟨η,hη,N,?_⟩
  intro W _ G R _ M m b step hn hm hM hHoles hSeparate hRob hDegree hStep hBudget hCross
  obtain ⟨e,_,hPairs⟩ := exists_pairing_extending_ordinary_matching G M hM m hm
  obtain ⟨A,hA,hB,hPair,hMin,hExpand,_⟩ := hCut R e hn hRob hDegree
  replace hA : A.card = m := hA.trans (Fintype.card_fin m)
  replace hB : Aᶜ.card = m := hB.trans (Fintype.card_fin m)
  obtain ⟨f,hf⟩ := matching_shore_equiv_of_paired_cut G M e A hPair hPairs
  let t := ⌈4*τ*(A.card:ℝ)⌉₊
  let r := ⌈η*(Fintype.card W:ℝ)⌉₊
  have ht : t = ⌈4*τ*(m:ℝ)⌉₊ := by dsimp [t]; rw [hA]
  have hOut (x : W) : t+b*(A.card/step+4) ≤ neighboursIn R Aᶜ x := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [ht,hA]
    exact hCross.trans (hMin x).2
  have hIn (x : W) : t ≤ neighboursIn R A x := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [ht]
    have h : ((⌈4*τ*(m:ℝ)⌉₊:ℕ):ℝ) ≤
        ((⌈4*τ*(m:ℝ)⌉₊+b*(m/step+4):ℕ):ℝ) := by exact_mod_cast Nat.le_add_right ⌈4*τ*(m:ℝ)⌉₊ (b*(m/step+4))
    exact h.trans (hCross.trans (hMin x).1)
  obtain ⟨C,g,hC,hNew,hOld⟩ := repair_ordinary_matching_across_cut G R M A f b r step t
    (fun x => (hf x).imp_right And.left) hHoles hStep (by simpa only [hA] using hBudget)
    (fun x _ => hIn x) (fun x _ => hOut x)
    (paired_cut_integer_expansion R A η (4*τ) hη.le (hA.trans hB.symm) hExpand)
  obtain ⟨Q,hQ,hQAdj,hQSize⟩ :=
    ordinary_repaired_shores_perfect_matching G R M A C g hNew hOld hSeparate
  exact ⟨Q,hQ,hQAdj,hQSize.trans (by simpa only [hA] using hC)⟩

end OverfullWork.ChenShan
