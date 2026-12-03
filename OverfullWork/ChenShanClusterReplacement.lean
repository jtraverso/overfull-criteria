module

public import OverfullWork.ChenShanClusterAuxiliaryMatching
public import OverfullWork.ChenShanClusterMatchingCompression
public import OverfullWork.ChenShanClusterCutClassification

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

universe u v w
variable {V : Type u} [Fintype V]

omit [Fintype V] in
private theorem clusterBoundaryPair_swap {J : Type*} (group : V → Option J) (x y : V) :
    clusterBoundaryPair group x y ↔ clusterBoundaryPair group y x := by
  simp only [clusterBoundaryPair,ne_comm (a := group x)]
  tauto

omit [Fintype V] in
private theorem copy_edge_of_simple (H : SimpleGraph V) (e : Copies (ofSimpleGraph H)) :
    e.1 ∈ H.edgeSet := by
  by_contra hn
  have h : (ofSimpleGraph H).mult e.1 = 0 := by simp [ofSimpleGraph,hn]
  have he := e.2.isLt
  change e.2.val < (ofSimpleGraph H).mult e.1 at he
  omega

omit [Fintype V] in
private theorem simple_copy_fst_injective (H : SimpleGraph V) :
    Function.Injective (fun e : Copies (ofSimpleGraph H) => e.1) := by
  intro e f h
  have hOne (a : Copies (ofSimpleGraph H)) : a.2.val = 0 := by
    have hh := a.2.isLt
    have he := copy_edge_of_simple H a
    simp only [ofSimpleGraph,ite_eq_left he] at hh
    omega
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (ofSimpleGraph H).mult h)).mpr ((hOne e).trans (hOne f).symm))

omit [Fintype V] in
private theorem copy_exists_of_simple_edge (H : SimpleGraph V) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ c : Copies (ofSimpleGraph H), c.1 = e :=
  ⟨⟨e,⟨0,by simp [ofSimpleGraph,he]⟩⟩,rfl⟩

omit [Fintype V] in
private theorem edge_end_adjacency (H : SimpleGraph V) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    H.Adj (endpoints e).1 (endpoints e).2 := by
  rw [← mem_edgeSet,endpoints_eq]
  exact he

private theorem boundary_copy_finset_card {J : Type*} (H : SimpleGraph V) (group : V → Option J) :
    ((univ : Finset (Copies (ofSimpleGraph H))).filter
      (fun e => clusterBoundaryPair group (ends (ofSimpleGraph H) e).1 (ends (ofSimpleGraph H) e).2)).card =
    (sampledClusterBoundary H group).edgeFinset.card := by
  apply card_bij (fun e _ => e.1)
  · intro e he
    rw [mem_edgeFinset,← endpoints_eq e.1,mem_edgeSet]
    exact ⟨edge_end_adjacency H (copy_edge_of_simple H e),(mem_filter.mp he).2⟩
  · intro e _ f _ h
    exact simple_copy_fst_injective H h
  · intro e he
    have hb : (sampledClusterBoundary H group).Adj (endpoints e).1 (endpoints e).2 :=
      edge_end_adjacency _ (mem_edgeFinset.mp he)
    have heH : e ∈ H.edgeSet := (endpoints_eq e) ▸ ((mem_edgeSet (G := H)).mpr hb.1)
    obtain ⟨c,hc⟩ := copy_exists_of_simple_edge H heH
    refine ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,hc⟩
    change clusterBoundaryPair group (endpoints c.1).1 (endpoints c.1).2
    rw [hc]
    exact hb.2

private theorem copy_matching_graph (G : MultiGraph V) (K : Finset (Copies G))
    (hPerfect : ∀ v, (quotientIncidences (ends G) K v).card = 1) :
    ∃ N : SimpleGraph V, (ofSimpleGraph N) = boundaryGraphOfCopies G K ∧
      (∀ v, ∃! u, N.Adj v u) ∧ (∀ e, e ∈ N.edgeSet ↔ ∃ f ∈ K, f.1 = e) := by
  let R := boundaryGraphOfCopies G K
  let N := R.supportGraph
  have hReg (v : V) : R.degree v = 1 :=
    (boundary_graph_of_copies_degree G K v).trans (hPerfect v)
  have hEq : ofSimpleGraph N = R := R.of_supportGraph (R.mult_le_one_of_degrees (fun v => (hReg v).le))
  refine ⟨N,hEq,?_,?_⟩
  · intro v
    have hDeg := hReg v
    rw [← hEq,degree_ofSimpleGraph] at hDeg
    exact degree_eq_one_iff_existsUnique_adj.mp hDeg
  · intro e
    induction e using Sym2.inductionOn with
    | hf x y =>
      change 0 < (K.filter (fun f => f.1 = s(x,y))).card ↔ ∃ f ∈ K, f.1 = s(x,y)
      simp only [card_pos,Finset.Nonempty,mem_filter]

/-- Collapse the exceptional vertices into a default quotient
label. Edges incident to them are fixed before compression. -/
private noncomputable def ordinaryQuotient {I : Type*} [Nonempty I]
    (U : I → Finset V) : QuotientParts V I :=
  let i₀ : I := Classical.choice inferInstance
  { part := fun v => if h : ∃ i, v ∈ U i then h.choose else i₀
    oddCase := false
    join := (i₀,i₀) }

omit [Fintype V] in
private theorem ordinaryQuotient_part {I : Type*} [Nonempty I] (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) {v : V} (hv : v ∈ U i) :
    (ordinaryQuotient U).part v = i := by
  have h : ∃ j, v ∈ U j := ⟨i,hv⟩
  simp only [ordinaryQuotient,dite_eq_left h]
  by_contra hn
  exact Finset.disjoint_left.mp (hDis hn) h.choose_spec hv

set_option maxHeartbeats 1200000 in
/-- Compress the auxiliary matching and transfer only its genuine
exterior edges. The protected boundary and all copies meeting
exceptional vertices survive, while the uncovered sets remain even. -/
theorem compress_auxiliary_cluster_matching {I : Type v} [Fintype I] [Nonempty I]
    {J : Type w} (G H : SimpleGraph V) (group : V → Option J)
    (U : I → Finset V) (index : I → J)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hGroup : ∀ i v, v ∈ U i → group v = some (index i))
    (hH : H ≤ completeOrdinaryCores G (fun i => (U i : Set V)))
    (hPerfect : ∀ v, ∃! w, H.Adj v w) (q₀ t : ℕ)
    (hBoundary : (sampledClusterBoundary H group).edgeFinset.card ≤ q₀)
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t) :
    let g := ofSimpleGraph G
    let Z := (univ.biUnion U)ᶜ
    ∃ F : Finset (Copies g),
      F.card ≤ q₀ + t + (Fintype.card I - 1) ∧
      (∀ v, (quotientIncidences (ends g) F v).card ≤ 1) ∧
      (∀ v ∈ Z, (quotientIncidences (ends g) F v).card = 1) ∧
      (∀ i, Even ((U i) \ boundaryColorVertices g F).card) ∧
      (∀ e ∈ F, ∀ i, ¬ ((ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i)) ∧
      (∀ e ∈ F, e.1 ∈ H.edgeSet) ∧
      ∀ e ∈ H.edgeSet,
        clusterBoundaryPair group (endpoints e).1 (endpoints e).2 ∨
          (endpoints e).1 ∈ Z ∨ (endpoints e).2 ∈ Z →
        ∃ f ∈ F, f.1 = e := by
  intro g Z
  let A := ofSimpleGraph H
  let P := ordinaryQuotient U
  let C : Finset (Copies A) := univ
  let B := C.filter (fun e => clusterBoundaryPair group (ends A e).1 (ends A e).2)
  let K := C.filter (fun e => clusterBoundaryPair group (ends A e).1 (ends A e).2 ∨
    (ends A e).1 ∈ Z ∨ (ends A e).2 ∈ Z)
  have hC (v : V) : (quotientIncidences (ends A) C v).card = 1 := by
    have hDeg := degree_one_of_unique_adjacency H hPerfect v
    have hAll : boundaryGraphOfCopies A C = A :=
      MultiGraph.ext_mult (fun e => edge_fibre_card A e)
    rw [← boundary_graph_of_copies_degree,hAll,degree_ofSimpleGraph]
    exact hDeg
  have hKZ (v : V) (hv : v ∈ Z) : v ∈ boundaryColorVertices A K := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (quotientIncidences (ends A) C v).card by rw [hC]; decide)
    have ⟨heC,hi⟩ := mem_filter.mp he
    have heK : e ∈ K := mem_filter.mpr ⟨heC,Or.inr (hi.elim
      (fun he => Or.inl (he.symm ▸ hv)) (fun he => Or.inr (he.symm ▸ hv)))⟩
    exact (mem_boundaryColorVertices A K v).mpr ⟨e,mem_filter.mpr ⟨heK,hi⟩⟩
  have hKcard : K.card ≤ q₀ + t := by
    let D := Z.biUnion (fun v => quotientIncidences (ends A) C v)
    have hKD : K ⊆ B ∪ D := by
      intro e he
      obtain ⟨heC,he⟩ := mem_filter.mp he
      rcases he with hb | hx | hy
      · exact mem_union_left _ (mem_filter.mpr ⟨heC,hb⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨heC,Or.inl rfl⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hy,mem_filter.mpr ⟨heC,Or.inr rfl⟩⟩)
    have hD : D.card ≤ t := card_biUnion_le.trans (by simpa only [hC,sum_const_nat,mul_one] using hExc)
    exact (card_le_card hKD).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((boundary_copy_finset_card H group).le.trans hBoundary) hD))
  have hCore (i : I) : U i ⊆ P.shore {i} := by
    intro v hv
    have hp := ordinaryQuotient_part U hDis i hv
    simp only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton]
    exact hp
  have hAdded (i : I) (v : V) (hv : v ∈ P.shore {i}) (hn : v ∉ U i) :
      v ∈ boundaryColorVertices A K := by
    apply hKZ
    apply mem_compl.mpr
    rintro huv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp huv
    have hp : P.part v = i := by simpa [QuotientParts.shore] using hv
    have hj' : P.part v = j := ordinaryQuotient_part U hDis j hj
    exact hn ((hj'.symm.trans hp) ▸ hj)
  obtain ⟨D,hKD,hDC,hNew,hReal,hEven⟩ := compress_matching_with_fixed_boundary A P U C K
    hC (subset_univ _) hCore hAdded
  have hOutside (e : Copies A) (he : e ∈ D) :
      ¬ ∃ i, (ends A e).1 ∈ (U i : Set V) ∧ (ends A e).2 ∈ (U i : Set V) := by
    rintro ⟨i,hx,hy⟩
    by_cases heK : e ∈ K
    · have hb := (mem_filter.mp heK).2
      have hxg := hGroup i _ hx
      have hyg := hGroup i _ hy
      have hxZ : (ends A e).1 ∉ Z := fun h => (mem_compl.mp h) (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
      have hyZ : (ends A e).2 ∉ Z := fun h => (mem_compl.mp h) (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)
      simp [clusterBoundaryPair,hxg,hyg,hxZ,hyZ] at hb
    · have hne := (P.mem_real_iff A e).mp (hReal e he heK)
      exact hne ((ordinaryQuotient_part U hDis i hx).trans (ordinaryQuotient_part U hDis i hy).symm)
  have hAvail (e : Copies A) (he : e ∈ D) : e.2.val < g.mult e.1 := by
    have heH := copy_edge_of_simple H e
    have hg := (completeOrdinaryCores_adj_of_not_same_core G _ (hOutside e he)).mp
      (hH (edge_end_adjacency H heH))
    have heG : e.1 ∈ G.edgeSet := (endpoints_eq e.1) ▸ ((mem_edgeSet (G := G)).mpr hg)
    have hh := e.2.isLt
    change e.2.val < (ofSimpleGraph H).mult e.1 at hh
    simpa only [g,ofSimpleGraph,ite_eq_left heG,ite_eq_left heH] using hh
  obtain ⟨inc,hInc,hlen,hCounts,hCovered⟩ := transfer_cluster_matching_copies g A D hAvail
  let F := (univ : Finset ↥D).map inc
  have hSize : F.card ≤ q₀+t+(Fintype.card I - 1) := by
    rw [hlen]
    have h := card_sdiff_add_card_eq_card hKD
    omega
  refine ⟨F,hSize,?_,?_,?_,?_,?_,?_⟩
  · intro v
    rw [hCounts]
    exact (card_le_card (filter_subset_filter _ hDC)).trans_eq (hC v)
  · intro v hv
    have hOcc := (mem_boundaryColorVertices g F v).mp (hCovered.symm ▸
      (mem_boundaryColorVertices A D v).mpr (by
        obtain ⟨e,he⟩ := (mem_boundaryColorVertices A K v).mp (hKZ v hv)
        exact ⟨e,mem_filter.mpr ⟨hKD (mem_filter.mp he).1,(mem_filter.mp he).2⟩⟩))
    exact le_antisymm (by rw [hCounts]; exact (card_le_card (filter_subset_filter _ hDC)).trans_eq (hC v))
      (card_pos.mpr hOcc)
  · intro i
    rw [hCovered]
    exact hEven i
  · intro e he i
    obtain ⟨c,_,rfl⟩ := mem_map.mp he
    change ¬ ((endpoints (inc c).1).1 ∈ U i ∧ (endpoints (inc c).1).2 ∈ U i)
    rw [hInc]
    exact fun h => hOutside c.val c.property ⟨i,h.1,h.2⟩
  · intro e he
    obtain ⟨c,_,rfl⟩ := mem_map.mp he
    rw [hInc]
    exact copy_edge_of_simple H c.val
  · intro e he hk
    obtain ⟨a,ha⟩ := copy_exists_of_simple_edge H he
    have haK : a ∈ K := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change clusterBoundaryPair group (endpoints a.1).1 (endpoints a.1).2 ∨
        (endpoints a.1).1 ∈ Z ∨ (endpoints a.1).2 ∈ Z
      rwa [ha]
    let c : ↥D := ⟨a,hKD haK⟩
    exact ⟨inc c,mem_map.mpr ⟨c,mem_univ _,rfl⟩,(hInc c).trans ha⟩

omit [Fintype V] in
theorem cluster_boundary_pair_endpoints {J : Type*} (group : V → Option J) (x y : V) :
    clusterBoundaryPair group (endpoints s(x,y)).1 (endpoints s(x,y)).2 ↔
      clusterBoundaryPair group x y := by
  rcases (Sym2.mk_eq_mk_iff (p := endpoints s(x,y)) (q := (x,y))).mp (endpoints_eq s(x,y)) with h | h
  · simp only [h]
  · have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact hx.symm ▸ hy.symm ▸ clusterBoundaryPair_swap group y x

/-- A way to complete exterior copies through the cores, with an
optional condition on the ambient residual for the next round. -/
def ClusterCoreCompletion {I : Type*} (g : MultiGraph V) (U : I → Finset V)
    (budget : ℕ) (Good : MultiGraph V → Prop) : Prop :=
  ∀ F : Finset (Copies g), F.card ≤ budget →
    (∀ e ∈ F, ∀ i, ¬ ((ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i)) →
    (∀ v, (quotientIncidences (ends g) F v).card ≤ 1) →
    (∀ v, (∀ i, v ∉ U i) → (quotientIncidences (ends g) F v).card = 1) →
    (∀ i, Even ((U i) \ boundaryColorVertices g F).card) →
    ∃ L : Finset (Copies g), F ⊆ L ∧
      (∀ v, (quotientIncidences (ends g) L v).card = 1) ∧
      (∀ e ∈ L, e ∉ F → ∃ i, (ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i) ∧
      Good (g.subtractCopies (boundaryGraphOfCopies g L))

set_option maxHeartbeats 1200000 in
/-- Apply any valid core completion to the compressed exterior
copies. Boundary agreement and the exterior size bound are
independent of how the core matchings were selected. -/
theorem exists_replacement_matching_with_core_completion
    {I : Type*} [Fintype I] [Nonempty I] {J : Type*}
    (G H : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
    (q₀ t : ℕ) (Good : MultiGraph V → Prop)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hGroup : ∀ i v, v ∈ U i → group v = some (index i))
    (hH : H ≤ completeOrdinaryCores G (fun i => (U i : Set V)))
    (hPerfect : ∀ v, ∃! w, H.Adj v w)
    (hBoundary : (sampledClusterBoundary H group).edgeFinset.card ≤ q₀)
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hComplete : ClusterCoreCompletion (ofSimpleGraph G) U (q₀ + t + (Fintype.card I - 1)) Good) :
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
      (∀ x y, clusterBoundaryPair group x y → (N.Adj x y ↔ H.Adj x y)) ∧
      (∀ e ∈ H.edgeSet, (∀ i, (endpoints e).1 ∉ U i) ∨ (∀ i, (endpoints e).2 ∉ U i) →
        e ∈ N.edgeSet) ∧
      (matchingExteriorEdges N univ U).card ≤ q₀ + t + (Fintype.card I - 1) ∧
      Good ((ofSimpleGraph G).subtractCopies (ofSimpleGraph N)) ∧
      (∀ x y, (∀ i, ¬ (x ∈ U i ∧ y ∈ U i)) → N.Adj x y → H.Adj x y) := by
  let g := ofSimpleGraph G
  obtain ⟨F,hFsize,hF,hExt,hEven,hOutside,hFH,hFixed⟩ :=
    compress_auxiliary_cluster_matching G H group U index hDis hGroup hH hPerfect q₀ t hBoundary hExc
  have hZ (v : V) (hv : ∀ i, v ∉ U i) : v ∈ (univ.biUnion U)ᶜ := by simp [hv]
  obtain ⟨L,hFL,hL,hInternal,hGood⟩ :=
    hComplete F hFsize hOutside hF (fun v hv => hExt v (hZ v hv)) hEven
  obtain ⟨N,hGraph,hPerfectN,hN⟩ := copy_matching_graph g L hL
  have hIn (e : Sym2 V) (he : ∃ f ∈ F, f.1 = e) : e ∈ N.edgeSet := by
    obtain ⟨f,hf,rfl⟩ := he
    exact (hN _).mpr ⟨f,hFL hf,rfl⟩
  refine ⟨N,?_,hPerfectN,?_,?_,?_,by rw [hGraph]; exact hGood,?_⟩
  · intro x y hxy
    obtain ⟨f,_,hf⟩ := (hN s(x,y)).mp ((mem_edgeSet (G := N)).mpr hxy)
    exact (mem_edgeSet (G := G)).mp (hf ▸ copy_edge_of_simple G f)
  · intro x y hxy
    rw [← mem_edgeSet,← mem_edgeSet]
    have hb := (cluster_boundary_pair_endpoints group x y).mpr hxy
    constructor
    · intro he
      obtain ⟨f,hf,hfe⟩ := (hN s(x,y)).mp he
      have hfF : f ∈ F := by
        by_contra hfF
        obtain ⟨i,hx,hy⟩ := hInternal f hf hfF
        have hfg : clusterBoundaryPair group (ends g f).1 (ends g f).2 := by
          change clusterBoundaryPair group (endpoints f.1).1 (endpoints f.1).2
          rwa [hfe]
        change (ends g f).1 ∈ U i at hx
        change (ends g f).2 ∈ U i at hy
        simp [clusterBoundaryPair,hGroup i _ hx,hGroup i _ hy] at hfg
      exact hfe ▸ hFH f hfF
    · intro he
      exact hIn _ (hFixed _ he (Or.inl hb))
  · intro e he h
    exact hIn _ (hFixed _ he (Or.inr (h.imp (hZ _) (hZ _))))
  · refine (card_le_card (show matchingExteriorEdges N univ U ⊆ F.image Sigma.fst from ?_)).trans
      (card_image_le.trans hFsize)
    intro e he
    obtain ⟨hEdge,hOutside⟩ := mem_filter.mp he
    obtain ⟨f,hf,rfl⟩ := (hN e).mp (mem_edgeFinset.mp hEdge)
    refine mem_image.mpr ⟨f,?_,rfl⟩
    by_contra hfF
    obtain ⟨i,hx,hy⟩ := hInternal f hf hfF
    apply hOutside
    refine ⟨i,mem_univ _,fun v hv => ?_⟩
    rw [← endpoints_eq f.1,Sym2.mem_iff] at hv
    exact hv.elim (fun hv => hv.symm ▸ hx) (fun hv => hv.symm ▸ hy)

  · intro x y hout hxy
    obtain ⟨f,hf,hfe⟩ := (hN s(x,y)).mp ((mem_edgeSet (G := N)).mpr hxy)
    have hfF : f ∈ F := by
      by_contra h
      obtain ⟨i,hx,hy⟩ := hInternal f hf h
      have hfCore (v : V) (hv : v ∈ f.1) : v ∈ U i := by
        rw [← endpoints_eq f.1,Sym2.mem_iff] at hv
        exact hv.elim (fun hv => hv.symm ▸ hx) (fun hv => hv.symm ▸ hy)
      exact hout i ⟨hfCore x (by simp [hfe]),hfCore y (by simp [hfe])⟩
    exact (mem_edgeSet (G := H)).mp (hfe ▸ hFH f hfF)

/-- Build the original one-round core completion from robust
cores directly. The adaptive version can supply the same interface
from saved prefix systems. -/
theorem exists_static_cluster_core_completion (α γ ν τ σ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧
      ∀ {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V) (U : I → Finset V)
        (budget : ℕ) (Δ : I → ℝ) (_hDis : Pairwise fun i j => Disjoint (U i) (U j)),
      (∀ i, n₀ ≤ (U i).card ∧ α * ((U i).card : ℝ) ≤ Δ i ∧
        1 ≤ Δ i - γ * (U i).card ∧
        (∀ v : ↥(U i), |((G.induce (U i : Set V)).degree v : ℝ) - Δ i| ≤ ε * (U i).card) ∧
        KLOS.ExpandsInside (G.induce (U i : Set V)) ν τ univ ∧
        (2 * (budget : ℕ) : ℝ) ≤ ε * (U i).card ∧
        1 ≤ ε * (U i).card) →
      ClusterCoreCompletion (ofSimpleGraph G) U budget (fun _ => True) := by
  obtain ⟨ε,n₀,hε,hComplete⟩ := exists_cluster_completion_of_even_uncovered α γ ν τ σ hα hαOne
    hγ hν hντ hτ hσ
  refine ⟨ε,n₀,hε,?_⟩
  intro V I _ _ G U budget Δ hDis hRobust F hFsize _ hF hExt hEven
  let g := ofSimpleGraph G
  have hSupport : g.supportGraph = G := by
    ext x y
    change 0 < (if s(x,y) ∈ G.edgeSet then 1 else 0) ↔ G.Adj x y
    split
    · exact iff_of_true (by decide) ((mem_edgeSet (G := G)).mp ‹s(x,y) ∈ G.edgeSet›)
    · exact iff_of_false (by decide) (fun ha => ‹s(x,y) ∉ G.edgeSet› ((mem_edgeSet (G := G)).mpr ha))
  obtain ⟨L,hFL,hL,hInternal⟩ := hComplete g U hDis F Δ hF hExt hEven (fun i => by
      obtain ⟨hn,hd,hr,hDegree,hExpand,hRoom,hLoad⟩ := hRobust i
      have hs : (F.card : ℝ) ≤ ((budget : ℕ) : ℝ) := by exact_mod_cast hFsize
      have hDegreeEq (v : ↥(U i)) : (g.supportGraph.induce (U i : Set V)).degree v =
          (G.induce (U i : Set V)).degree v := by
        rw [SimpleGraph.degree,SimpleGraph.degree]
        congr 1
        ext w
        simp only [mem_neighborFinset,hSupport]
      exact ⟨hn,hd,hr,fun v => by rw [hDegreeEq]; exact hDegree v,
        by simpa only [hSupport] using hExpand,(mul_le_mul_of_nonneg_left hs (by norm_num)).trans hRoom,hLoad⟩)
  exact ⟨L,hFL,hL,hInternal,trivial⟩

set_option maxHeartbeats 1200000 in
/-- Complete the transferred matching in the ordinary cores. The
result is supported on the original graph and agrees with the
auxiliary matching on every pair crossing the protected boundary. -/
theorem exists_replacement_matching_of_auxiliary (α γ ν τ σ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧
      ∀ {V I J : Type*} [Fintype V] [Fintype I] [Nonempty I]
        (G H : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
        (q₀ t : ℕ) (Δ : I → ℝ),
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i v, v ∈ U i → group v = some (index i)) →
      H ≤ completeOrdinaryCores G (fun i => (U i : Set V)) →
      (∀ v, ∃! w, H.Adj v w) →
      (sampledClusterBoundary H group).edgeFinset.card ≤ q₀ →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (∀ i, n₀ ≤ (U i).card ∧ α * ((U i).card : ℝ) ≤ Δ i ∧
        1 ≤ Δ i - γ * (U i).card ∧
        (∀ v : ↥(U i), |((G.induce (U i : Set V)).degree v : ℝ) - Δ i| ≤ ε * (U i).card) ∧
        KLOS.ExpandsInside (G.induce (U i : Set V)) ν τ univ ∧
        (2 * (q₀ + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * (U i).card ∧
        1 ≤ ε * (U i).card) →
      ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
        (∀ x y, clusterBoundaryPair group x y → (N.Adj x y ↔ H.Adj x y)) ∧
        (∀ e ∈ H.edgeSet, (∀ i, (endpoints e).1 ∉ U i) ∨ (∀ i, (endpoints e).2 ∉ U i) →
          e ∈ N.edgeSet) ∧
        (matchingExteriorEdges N univ U).card ≤ q₀ + t + (Fintype.card I - 1) := by
  obtain ⟨ε,n₀,hε,hComplete⟩ := exists_static_cluster_core_completion α γ ν τ σ hα hαOne
    hγ hν hντ hτ hσ
  refine ⟨ε,n₀,hε,?_⟩
  intro V I J _ _ _ G H group U index q₀ t Δ hDis hGroup hH hPerfect hBoundary hExc hRobust
  obtain ⟨N,hNG,hN,hKeep,hExt,hSize,_,_⟩ := exists_replacement_matching_with_core_completion
    G H group U index q₀ t (fun _ => True) hDis hGroup hH hPerfect hBoundary hExc
    (hComplete G U (q₀ + t + (Fintype.card I - 1)) Δ hDis hRobust)
  exact ⟨N,hNG,hN,hKeep,hExt,hSize⟩

set_option maxHeartbeats 1200000 in
/-- Build the auxiliary matching from a sample and apply the given
core completion. All but the stated number of prescribed edges
survive, and the residual condition is retained. -/
theorem exists_cluster_replacement_with_core_completion
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (G M R : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
    (q₀ t : ℕ) (Good : MultiGraph V → Prop)
    (hI : Fintype.card I ≤ 4) (hJ : Fintype.card J ≤ 4)
    (hMG : M ≤ G) (hRG : R ≤ G) (hM : ∀ v, ∃! w, M.Adj v w)
    (hR : ∀ v, R.degree v ≤ 1)
    (hSame : ∀ x y, R.Adj x y → group x = group y)
    (hAcross : ∀ x y, R.Adj x y → (x ∉ univ.biUnion U ↔ y ∈ univ.biUnion U))
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hGroup : ∀ i v, v ∈ U i → group v = some (index i))
    (hFrozen : (sampledClusterBoundary M group).edgeFinset.card ≤ q₀)
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hCore : ∀ i, 2 * t + 4 + 2 * q₀ < (U i).card)
    (hNbr : ∀ j v, group v = some j → v ∉ univ.biUnion U →
      2 * t + 4 + 2 * q₀ <
        (G.neighborSet v ∩ ⋃ i : {i : I // index i = j}, (U i.val : Set V)).ncard)
    (hComplete : ClusterCoreCompletion (ofSimpleGraph G) U (q₀ + t + (Fintype.card I - 1)) Good) :
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
      (∀ x y, clusterBoundaryPair group x y → (N.Adj x y ↔ M.Adj x y)) ∧
      (R.edgeFinset \ N.edgeFinset).card ≤ 2 * q₀ + 4 * 135720 ∧
      (matchingExteriorEdges N univ U).card ≤ q₀ + t + (Fintype.card I - 1) ∧
      Good ((ofSimpleGraph G).subtractCopies (ofSimpleGraph N)) := by
  have hUnion : (↑(univ.biUnion U) : Set V) = ⋃ i, (U i : Set V) := by
    ext v
    simp
  obtain ⟨H,hH,hPerfect,hKeep,hLost⟩ :=
    exists_cluster_auxiliary_matching_of_original_cores G M R group index
      (fun i => (U i : Set V)) q₀ t hI hJ hMG hRG hM hR hSame
      (fun x y hxy => by simpa only [← hUnion,mem_coe] using hAcross x y hxy)
      hGroup (fun i j hij => by simpa only [disjoint_coe] using hDis hij) hFrozen
      (by simpa only [← hUnion,← coe_compl,Set.ncard_coe_finset] using hExc)
      (fun i => by simpa only [Set.ncard_coe_finset] using hCore i)
      (fun j v hg hv => hNbr j v hg (by simpa only [← hUnion,mem_coe] using hv))
  have hSampleEq : sampledClusterBoundary H group = sampledClusterBoundary M group := by
    ext x y
    change H.Adj x y ∧ clusterBoundaryPair group x y ↔ M.Adj x y ∧ clusterBoundaryPair group x y
    exact ⟨fun ⟨he,hb⟩ => ⟨(hKeep x y hb).mp he,hb⟩,fun ⟨he,hb⟩ => ⟨(hKeep x y hb).mpr he,hb⟩⟩
  obtain ⟨N,hNG,hPerfectN,hKeepN,hExt,hSize,hGood,_⟩ := exists_replacement_matching_with_core_completion
    G H group U index q₀ t Good hDis hGroup hH hPerfect (hSampleEq.symm ▸ hFrozen) hExc hComplete
  refine ⟨N,hNG,hPerfectN,fun x y hb => (hKeepN x y hb).trans (hKeep x y hb),?_,hSize,hGood⟩
  refine (card_le_card (show R.edgeFinset \ N.edgeFinset ⊆ R.edgeFinset \ H.edgeFinset from ?_)).trans hLost
  intro e he
  obtain ⟨heR,heN⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨heR,fun heH => heN (mem_edgeFinset.mpr (hExt e (mem_edgeFinset.mp heH) ?_))⟩
  have hFrom := hAcross _ _ (edge_end_adjacency R (mem_edgeFinset.mp heR))
  have hOutside (v : V) (hv : v ∉ univ.biUnion U) (i : I) : v ∉ U i :=
    fun hu => hv (mem_biUnion.mpr ⟨i,mem_univ _,hu⟩)
  by_cases hx : (endpoints e).1 ∈ univ.biUnion U
  · exact Or.inr (hOutside _ (fun hy => (hFrom.mpr hy) hx))
  · exact Or.inl (hOutside _ hx)

set_option maxHeartbeats 1200000 in
/-- Starting from the sampled matching, build a replacement in the
original graph that retains the protected boundary and all but the
stated number of prescribed edges. -/
theorem exists_cluster_replacement_retaining_prescribed (α γ ν τ σ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧
      ∀ {V I J : Type*} [Fintype V] [Fintype I] [Nonempty I] [Fintype J]
        (G M R : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
        (q₀ t : ℕ) (Δ : I → ℝ),
      Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
      M ≤ G → R ≤ G → (∀ v, ∃! w, M.Adj v w) →
      (∀ v, R.degree v ≤ 1) →
      (∀ x y, R.Adj x y → group x = group y) →
      (∀ x y, R.Adj x y → (x ∉ univ.biUnion U ↔ y ∈ univ.biUnion U)) →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i v, v ∈ U i → group v = some (index i)) →
      (sampledClusterBoundary M group).edgeFinset.card ≤ q₀ →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (∀ i, 2 * t + 4 + 2 * q₀ < (U i).card) →
      (∀ j v, group v = some j → v ∉ univ.biUnion U →
        2 * t + 4 + 2 * q₀ <
          (G.neighborSet v ∩ ⋃ i : {i : I // index i = j}, (U i.val : Set V)).ncard) →
      (∀ i, n₀ ≤ (U i).card ∧ α * ((U i).card : ℝ) ≤ Δ i ∧
        1 ≤ Δ i - γ * (U i).card ∧
        (∀ v : ↥(U i), |((G.induce (U i : Set V)).degree v : ℝ) - Δ i| ≤ ε * (U i).card) ∧
        KLOS.ExpandsInside (G.induce (U i : Set V)) ν τ univ ∧
        (2 * (q₀ + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * (U i).card ∧
        1 ≤ ε * (U i).card) →
      ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
        (∀ x y, clusterBoundaryPair group x y → (N.Adj x y ↔ M.Adj x y)) ∧
        (R.edgeFinset \ N.edgeFinset).card ≤ 2 * q₀ + 4 * 135720 ∧
        (matchingExteriorEdges N univ U).card ≤ q₀ + t + (Fintype.card I - 1) := by
  obtain ⟨ε,n₀,hε,hComplete⟩ := exists_static_cluster_core_completion α γ ν τ σ hα hαOne
    hγ hν hντ hτ hσ
  refine ⟨ε,n₀,hε,?_⟩
  intro V I J _ _ _ _ G M R group U index q₀ t Δ hI hJ hMG hRG hM hR hSame hAcross
    hDis hGroup hFrozen hExc hCore hNbr hRobust
  obtain ⟨N,hNG,hN,hKeep,hLoss,hSize,_⟩ :=
    exists_cluster_replacement_with_core_completion G M R group U index q₀ t (fun _ => True)
      hI hJ hMG hRG hM hR hSame hAcross hDis hGroup hFrozen hExc hCore hNbr
      (hComplete G U (q₀ + t + (Fintype.card I - 1)) Δ hDis hRobust)
  exact ⟨N,hNG,hN,hKeep,hLoss,hSize⟩

/-- Every edge crossing a tested cut is part of the protected boundary. -/
theorem cluster_test_crossing_is_boundary {J : Type*} [Fintype J] (group : V → Option J)
    (S : Finset V) (hS : S ∈ clusterCutTests group) {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    clusterBoundaryPair group x y := by
  obtain ⟨⟨A,B⟩,hAB,rfl⟩ := mem_image.mp hS
  obtain ⟨_,hB⟩ := mem_product.mp hAB
  by_contra h
  simp only [clusterBoundaryPair,not_or,not_ne_iff] at h
  obtain ⟨hnx,_,hEq⟩ := h
  have hxB : x ∉ B := fun h => hnx (mem_filter.mp (mem_powerset.mp hB h)).2
  have hyB : y ∉ B := fun h => hnx (hEq.trans (mem_filter.mp (mem_powerset.mp hB h)).2)
  apply hy
  have hxA : ∃ j ∈ A, group x = some j := by simpa [clusterCutUnion,hxB] using hx
  simpa [clusterCutUnion,hyB,← hEq] using hxA

/-- Convert agreement on the protected boundary into the tested
cut agreement required for preserving all odd-cut bounds. -/
theorem cluster_residual_no_odd_overfull_of_boundary_agreement {I J : Type*} [Fintype J]
    (G M N : SimpleGraph V) (h b t : ℕ) (hh : 0 < h)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h) (hb : 10 * b ≤ h) (ht : 10 * t ≤ h)
    (group : V → Option J) (cores : Finset I) (U : I → Finset V) (index : I → J)
    (hGroup : ∀ i ∈ cores, ∀ v ∈ U i, group v = some (index i))
    (hExc : (cores.biUnion U)ᶜ.card ≤ t)
    (hBoundary : ∀ v, group v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => group w ≠ group v), (ofSimpleGraph G).mult s(v,w)) ≤ h)
    (hLocal : ∀ X : Finset V, Odd X.card → (ofSimpleGraph G).cutSize X ≤ h + b →
      (∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hAgree : ∀ X : Finset V, Odd X.card → (ofSimpleGraph G).cutSize X ≤ h + b →
      ∀ i ∈ cores, ∀ j ∈ cores, index i = index j →
        (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X))
    (hLocalResidual : ∀ X : Finset V, Odd X.card →
      ((ofSimpleGraph G).subtractCopies (ofSimpleGraph N)).cutSize X < h - 1 →
      (∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1)
    (hExterior : (matchingExteriorEdges N cores U).card + 1 ≤ b)
    (hM : ∀ v, ∃! w, M.Adj v w) (hN : ∀ v, ∃! w, N.Adj v w)
    (hSubM : M ≤ G) (hSubN : N ≤ G)
    (hKeep : ∀ x y, clusterBoundaryPair group x y → (N.Adj x y ↔ M.Adj x y))
    (hSafe : ∀ S ∈ clusterCutTests group,
      (Odd S.card → h - 1 ≤ ((ofSimpleGraph G).subtractCopies (ofSimpleGraph M)).cutSize S) ∧
      (Even S.card → ∀ v, h - 1 ≤ ((ofSimpleGraph G).subtractCopies (ofSimpleGraph M)).cutSize
        (toggleCutVertex S v))) :
    let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph N)
    L.IsRegularOfDegree (h - 1) ∧ L.NoOddOverfull (h - 1) := by
  have hMult (P Q : SimpleGraph V) (hPQ : P ≤ Q) (e : Sym2 V) :
      (ofSimpleGraph P).mult e ≤ (ofSimpleGraph Q).mult e := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [ofSimpleGraph,mem_edgeSet]
      split
      · rw [ite_eq_left (hPQ ‹P.Adj x y›)]
      · exact Nat.zero_le _
  have hRegOne (P : SimpleGraph V) (hP : ∀ v, ∃! w, P.Adj v w) :
      (ofSimpleGraph P).IsRegularOfDegree 1 := by
    intro v
    rw [degree_ofSimpleGraph]
    exact degree_one_of_unique_adjacency P hP v
  have hKeepMult (S : Finset V) (hS : S ∈ clusterCutTests group) (x : V) (hx : x ∈ S)
      (y : V) (hy : y ∉ S) : (ofSimpleGraph M).mult s(x,y) = (ofSimpleGraph N).mult s(x,y) := by
    have he := hKeep x y (cluster_test_crossing_is_boundary group S hS hx hy)
    simp only [ofSimpleGraph,mem_edgeSet]
    by_cases ha : N.Adj x y
    · rw [ite_eq_left ha,ite_eq_left (he.mp ha)]
    · rw [ite_eq_right ha,ite_eq_right (fun hb => ha (he.mpr hb))]
  have hCut := cluster_cut_replacement_preserves_odd_cuts (ofSimpleGraph G) M N h b t hh hReg
    (fun e => by change (if e ∈ G.edgeSet then 1 else 0) ≤ 1; split <;> decide) hb ht group cores U index
    hGroup hExc hBoundary hLocal hAgree hLocalResidual hExterior (hRegOne M hM) (hRegOne N hN)
    (hMult M G hSubM) (hMult N G hSubN) hKeepMult hSafe
  let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph N)
  have hL : L.IsRegularOfDegree (h - 1) :=
    regular_subtract _ _ (hMult N G hSubN) hReg (hRegOne N hN)
  refine ⟨hL,fun X hOdd => ?_⟩
  exact not_lt.mp (fun hBad => (hCut X hOdd).not_gt ((L.odd_overfull_iff_small_cut hL X hOdd).mp hBad))

end OverfullWork.ChenShan
