module

public import OverfullWork.ChenShanMatchingRetention

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

universe u v w

variable {V : Type u} [Fintype V]

/-- Complete each ordinary core to a clique. Away from the cores
this leaves the original adjacency available without additions. -/
def completeOrdinaryCores {I : Type*} (G : SimpleGraph V) (S : I → Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ∃ i, x ∈ S i ∧ y ∈ S i)
  symm := ⟨fun _ _ h => h.elim (fun hh => Or.inl hh.symm)
    (fun ⟨hne,i,hx,hy⟩ => Or.inr ⟨hne.symm,i,hy,hx⟩)⟩
  loopless := ⟨fun x h => h.elim (fun hh => G.loopless.irrefl x hh) (fun hh => hh.1 rfl)⟩

omit [Fintype V] in
theorem le_completeOrdinaryCores {I : Type*} (G : SimpleGraph V) (S : I → Set V) :
    G ≤ completeOrdinaryCores G S :=
  fun _ _ h => Or.inl h

omit [Fintype V] in
theorem completeOrdinaryCores_clique {I : Type*} (G : SimpleGraph V) (S : I → Set V) (i : I) :
    (completeOrdinaryCores G S).IsClique (S i) :=
  fun _ hx _ hy hne => Or.inr ⟨hne,i,hx,hy⟩

omit [Fintype V] in
theorem completeOrdinaryCores_adj_of_not_same_core {I : Type*} (G : SimpleGraph V)
    (S : I → Set V) {x y : V} (h : ¬ ∃ i, x ∈ S i ∧ y ∈ S i) :
    (completeOrdinaryCores G S).Adj x y ↔ G.Adj x y :=
  ⟨fun hxy => hxy.elim id (fun hh => (h hh.2).elim),fun hxy => Or.inl hxy⟩

private def graphOnSupport {G M : SimpleGraph V} (h : M ≤ G) : G.Subgraph where
  verts := M.support
  Adj := M.Adj
  adj_sub := fun hxy => h hxy
  edge_vert := fun hxy => hxy.mem_support_left
  symm := M.symm

private theorem unique_neighbor_of_small_degree (M : SimpleGraph V) (hM : ∀ v, M.degree v ≤ 1)
    {x y z : V} (hxy : M.Adj x y) (hxz : M.Adj x z) : y = z :=
by
  have hCard : (M.neighborFinset x).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    exact hM x
  exact card_le_one.mp hCard y (by simpa only [mem_neighborFinset] using hxy)
    z (by simpa only [mem_neighborFinset] using hxz)

/-- Invoke Lemma 5.22 on one completed cluster with its sampled
perfect matching and prescribed simple matching. -/
theorem exists_local_clique_matching_retention {I : Type v} [Fintype I] [DecidableEq V]
    (G M N : SimpleGraph V) (hMG : M ≤ G) (hNG : N ≤ G)
    (hPerfect : ∀ v, ∃! u, M.Adj v u) (hMatch : ∀ x y z, N.Adj x y → N.Adj x z → y = z)
    (S : I → Set V) (X : Set V) (hX : X = (⋃ i, S i)ᶜ)
    (hFour : Fintype.card I ≤ 4) (hDis : ∀ i j, i ≠ j → ∀ v ∈ S i, v ∉ S j)
    (hCliques : ∀ i, G.IsClique (S i))
    (hCoreSize : ∀ i, 2 * X.ncard + 4 < (S i).ncard)
    (hNeighbors : ∀ v ∈ X, 2 * X.ncard + 4 < (G.neighborSet v ∩ ⋃ i, S i).ncard)
    (hAcross : ∀ x y, N.Adj x y → (x ∈ X ↔ y ∉ X)) :
    ∃ P : SimpleGraph V, P ≤ G ∧ (∀ v, ∃! u, P.Adj v u) ∧
      (N.edgeFinset \ P.edgeFinset).card ≤ 135720 := by
  let M' := G.toSubgraph M hMG
  let N' := graphOnSupport hNG
  have hM' : M'.IsPerfectMatching := Subgraph.isPerfectMatching_iff.mpr hPerfect
  have hN' : N'.IsMatching := by
    intro x hx
    obtain ⟨y,hy⟩ := N.mem_support.mp hx
    exact ⟨y,hy,fun z hz => hMatch x z y hz hy⟩
  obtain ⟨P,hP,hLoss⟩ := exists_perfect_matching_retaining_exceptional_core_edges G S X hX
    hFour hDis hCliques hCoreSize hNeighbors ⟨M',hM'⟩ N' hN' hAcross
  refine ⟨P.spanningCoe,fun _ _ h => P.adj_sub h,Subgraph.isPerfectMatching_iff.mp hP,?_⟩
  have he : (↑(N.edgeFinset \ P.spanningCoe.edgeFinset) : Set (Sym2 V)) = N'.edgeSet \ P.edgeSet := by
    rw [coe_sdiff,coe_edgeFinset,coe_edgeFinset,Subgraph.edgeSet_spanningCoe]
    rfl
  rw [← Set.ncard_coe_finset,he]
  exact hLoss

set_option maxHeartbeats 1100000 in
/-- Assemble the auxiliary matching on disjoint live clusters,
leaving the already matched boundary vertices fixed. Prescribed
edges lost at the boundary cost at most one per occupied vertex;
the remaining losses sum over the clusters. -/
theorem assemble_cluster_auxiliary_matching {J : Type v} [Fintype J]
    (G B N : SimpleGraph V) (W : J → Set V)
    (hBG : B ≤ G) (hB : ∀ v, B.degree v ≤ 1) (hN : ∀ v, N.degree v ≤ 1)
    (hLive : ∀ j, W j ⊆ B.supportᶜ)
    (hDis : Pairwise fun j k => Disjoint (W j) (W k))
    (hCover : ∀ v ∉ B.support, ∃ j, v ∈ W j)
    (hNWithin : ∀ x y, N.Adj x y → x ∉ B.support → y ∉ B.support →
      ∃ j, x ∈ W j ∧ y ∈ W j)
    (P : ∀ j, SimpleGraph ↥(W j)) (hPG : ∀ j, P j ≤ G.induce (W j))
    (hP : ∀ j v, ∃! u, (P j).Adj v u)
    (c : ℕ) (hLost : ∀ j, ((N.induce (W j)).edgeFinset \ (P j).edgeFinset).card ≤ c) :
    ∃ H : SimpleGraph V, H ≤ G ∧ B ≤ H ∧ (∀ v, ∃! u, H.Adj v u) ∧
      (∀ x y, H.Adj x y → ¬ B.Adj x y → ∃ j, x ∈ W j ∧ y ∈ W j) ∧
      (N.edgeFinset \ H.edgeFinset).card ≤ B.support.ncard + Fintype.card J * c := by
  let emb (j : J) : ↥(W j) ↪ V := Function.Embedding.subtype _
  let R (j : J) := (P j).map (emb j)
  let H := B ⊔ ⨆ j, R j
  have hR (j : J) {x y : V} (h : (R j).Adj x y) :
      ∃ u v : ↥(W j), (P j).Adj u v ∧ u.val = x ∧ v.val = y :=
    (SimpleGraph.map_adj (emb j) (P j) x y).mp h
  have hHAdj (x y : V) : H.Adj x y ↔ B.Adj x y ∨ ∃ j, (R j).Adj x y := by
    simp only [H,sup_adj,iSup_adj]
  have hH : H ≤ G := by
    intro x y h
    rcases (hHAdj x y).mp h with hb | ⟨j,hj⟩
    · exact hBG hb
    · obtain ⟨u,v,huv,rfl,rfl⟩ := hR j hj
      exact hPG j huv
  have hBH : B ≤ H := le_sup_left
  have hWithin (x y : V) (h : H.Adj x y) (hn : ¬ B.Adj x y) :
      ∃ j, x ∈ W j ∧ y ∈ W j := by
    obtain ⟨j,hj⟩ := ((hHAdj x y).mp h).resolve_left hn
    obtain ⟨u,v,_,rfl,rfl⟩ := hR j hj
    exact ⟨j,u.property,v.property⟩
  have hPerfect (v : V) : ∃! u, H.Adj v u := by
    by_cases hv : v ∈ B.support
    · obtain ⟨u,hu⟩ := B.mem_support.mp hv
      refine ⟨u,hBH hu,?_⟩
      intro w hw
      rcases (hHAdj v w).mp hw with hw | ⟨j,hj⟩
      · exact unique_neighbor_of_small_degree B hB hw hu
      · obtain ⟨x,_,_,hx,_⟩ := hR j hj
        exact (hLive j x.property (hx.symm ▸ hv)).elim
    · obtain ⟨j,hj⟩ := hCover v hv
      let x : ↥(W j) := ⟨v,hj⟩
      obtain ⟨u,hu,hUnique⟩ := hP j x
      have hru : (R j).Adj v u.val :=
        (SimpleGraph.map_adj (emb j) (P j) v u.val).mpr ⟨x,u,hu,rfl,rfl⟩
      refine ⟨u.val,(hHAdj v u.val).mpr (Or.inr ⟨j,hru⟩),?_⟩
      intro w hw
      rcases (hHAdj v w).mp hw with hw | ⟨k,hk⟩
      · exact (hv hw.mem_support_left).elim
      · obtain ⟨x',w',h',hx,rfl⟩ := hR k hk
        have he : j = k := by
          by_contra hn
          exact Set.disjoint_left.mp (hDis hn) hj (hx ▸ x'.property)
        subst k
        have hx' : x' = x := Subtype.ext hx
        exact congrArg Subtype.val (hUnique w' (hx' ▸ h'))
  let U := (Set.toFinite B.support).toFinset
  let lostAtBoundary := U.biUnion (fun v => N.incidenceFinset v)
  let lostInBlock (j : J) := ((N.induce (W j)).edgeFinset \ (P j).edgeFinset).map (emb j).sym2Map
  have hLostSubset : N.edgeFinset \ H.edgeFinset ⊆ lostAtBoundary ∪ univ.biUnion lostInBlock := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨heN,heH⟩ := mem_sdiff.mp he
      have hEdge : N.Adj x y := mem_edgeFinset.mp heN
      by_cases hx : x ∈ B.support
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,by simpa [U] using hx,
          mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heN,by simp⟩⟩)
      · by_cases hy : y ∈ B.support
        · exact mem_union_left _ (mem_biUnion.mpr ⟨y,by simpa [U] using hy,
            mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heN,by simp⟩⟩)
        · obtain ⟨j,hxj,hyj⟩ := hNWithin x y hEdge hx hy
          let u : ↥(W j) := ⟨x,hxj⟩
          let v : ↥(W j) := ⟨y,hyj⟩
          have hLocal : s(u,v) ∈ (N.induce (W j)).edgeFinset := mem_edgeFinset.mpr hEdge
          have hMiss : s(u,v) ∉ (P j).edgeFinset := by
            intro hHit
            exact heH (mem_edgeFinset.mpr ((hHAdj x y).mpr (Or.inr ⟨j,
              (SimpleGraph.map_adj (emb j) (P j) x y).mpr ⟨u,v,mem_edgeFinset.mp hHit,rfl,rfl⟩⟩)))
          exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,
            mem_map.mpr ⟨s(u,v),mem_sdiff.mpr ⟨hLocal,hMiss⟩,rfl⟩⟩)
  have hUSize : U.card = B.support.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    exact Set.Finite.coe_toFinset _
  have hBoundaryBound : lostAtBoundary.card ≤ B.support.ncard := by
    calc
      _ ≤ ∑ v ∈ U, (N.incidenceFinset v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ U, 1 := sum_le_sum (fun v _ => (card_incidenceFinset_eq_degree N v).trans_le (hN v))
      _ = _ := by simpa only [sum_const_nat,mul_one] using hUSize
  have hLocalBound : (univ.biUnion lostInBlock).card ≤ Fintype.card J * c := by
    calc
      _ ≤ ∑ j, (lostInBlock j).card := card_biUnion_le
      _ ≤ ∑ _j : J, c := sum_le_sum (fun j _ => by simpa only [lostInBlock,card_map] using hLost j)
      _ = _ := by simp
  refine ⟨H,hH,hBH,hPerfect,hWithin,?_⟩
  have hCount := (card_le_card hLostSubset).trans
    ((card_union_le _ _).trans (Nat.add_le_add hBoundaryBound hLocalBound))
  rw [← Set.ncard_coe_finset,coe_sdiff,coe_edgeFinset,coe_edgeFinset] at hCount ⊢
  exact hCount

/-- Edges incident with a marked vertex or joining different
clusters are the frozen boundary of the sampled matching. -/
def clusterBoundaryPair {J : Type*} (group : V → Option J) (x y : V) : Prop :=
  group x = none ∨ group y = none ∨ group x ≠ group y

def sampledClusterBoundary {J : Type*} (M : SimpleGraph V) (group : V → Option J) : SimpleGraph V where
  Adj x y := M.Adj x y ∧ clusterBoundaryPair group x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,by
    rcases h.2 with hx | hy | hne
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hy
    · exact Or.inr (Or.inr hne.symm)⟩⟩
  loopless := ⟨fun x h => M.loopless.irrefl x h.1⟩

/-- The remaining part of a cluster after removing the vertices
covered by the frozen boundary. -/
def liveCluster {J : Type*} (M : SimpleGraph V) (group : V → Option J) (j : J) : Set V :=
  {v | group v = some j ∧ v ∉ (sampledClusterBoundary M group).support}

private theorem sampled_boundary_degree_le_one (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! u, M.Adj v u) {J : Type*} (group : V → Option J) (v : V) :
    (sampledClusterBoundary M group).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  apply card_le_one.mpr
  intro u hu w hw
  have h₁ : (sampledClusterBoundary M group).Adj v u := by simpa only [mem_neighborFinset] using hu
  have h₂ : (sampledClusterBoundary M group).Adj v w := by simpa only [mem_neighborFinset] using hw
  exact (hPerfect v).unique h₁.1 h₂.1

private theorem sampled_boundary_support_bound (B : SimpleGraph V) :
    B.support.ncard ≤ 2 * B.edgeFinset.card := by
  let U := B.edgeFinset.biUnion (fun e => e.toFinset)
  have hSub : B.support ⊆ (U : Set V) := by
    intro v hv
    obtain ⟨w,hw⟩ := B.mem_support.mp hv
    exact mem_biUnion.mpr ⟨s(v,w),mem_edgeFinset.mpr hw,by simp⟩
  have hCard : U.card ≤ 2 * B.edgeFinset.card := calc
    _ ≤ ∑ e ∈ B.edgeFinset, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e ∈ B.edgeFinset, 2 := sum_le_sum (fun e _ => by rw [Sym2.card_toFinset]; split <;> decide)
    _ = _ := by simp [Nat.mul_comm]
  exact (Set.ncard_le_ncard hSub).trans (by simpa using hCard)

omit [Fintype V] in
private theorem live_cluster_perfect_matching (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! u, M.Adj v u) {J : Type*} (group : V → Option J) (j : J)
    (v : ↥(liveCluster M group j)) : ∃! u, (M.induce (liveCluster M group j)).Adj v u := by
  obtain ⟨u,hu,hUnique⟩ := hPerfect v.val
  obtain ⟨hvG,hvFree⟩ := v.property
  have hm : ¬ clusterBoundaryPair group v.val u := fun h =>
    hvFree ((sampledClusterBoundary M group).mem_support.mpr ⟨u,hu,h⟩)
  have huG : group u = some j := (not_ne_iff.mp (fun h => hm (Or.inr (Or.inr h)))).symm.trans hvG
  have huFree : u ∉ (sampledClusterBoundary M group).support := by
    intro h
    obtain ⟨w,hw⟩ := (sampledClusterBoundary M group).mem_support.mp h
    have hEq := (hPerfect u).unique hw.1 hu.symm
    exact hvFree ((hEq ▸ hw).symm.mem_support_left)
  refine ⟨⟨u,huG,huFree⟩,hu,?_⟩
  intro w hw
  exact Subtype.ext (hUnique w.val hw)

set_option maxHeartbeats 1000000 in
/-- Apply Lemma 5.22 cluster by cluster after freezing the sampled
boundary. The auxiliary host adds edges only within the remaining
ordinary cores, and the loss is at most twice the number of
frozen edges plus 135720 for each cluster. -/
theorem exists_cluster_auxiliary_matching {J : Type v} [Fintype J]
    {I : J → Type w} [∀ j, Fintype (I j)]
    (G M N : SimpleGraph V) (group : V → Option J)
    (hMG : M ≤ G) (hNG : N ≤ G) (hPerfect : ∀ v, ∃! u, M.Adj v u)
    (hN : ∀ v, N.degree v ≤ 1)
    (hGroup : ∀ x y, N.Adj x y → group x = group y)
    (S : ∀ j, I j → Set ↥(liveCluster M group j))
    (hFour : ∀ j, Fintype.card (I j) ≤ 4)
    (hDis : ∀ j (i i' : I j), i ≠ i' → ∀ v ∈ S j i, v ∉ S j i')
    (hCoreSize : ∀ j i, 2 * ((⋃ k, S j k)ᶜ : Set ↥(liveCluster M group j)).ncard + 4 < (S j i).ncard)
    (hNeighbors : ∀ j v, v ∉ (⋃ i, S j i) →
      2 * ((⋃ k, S j k)ᶜ : Set ↥(liveCluster M group j)).ncard + 4 <
        (((G.induce (liveCluster M group j)).neighborSet v) ∩ ⋃ i, S j i).ncard)
    (hAcross : ∀ j (x y : ↥(liveCluster M group j)), N.Adj x.val y.val →
      (x ∉ (⋃ i, S j i) ↔ y ∈ ⋃ i, S j i)) :
    ∃ H : SimpleGraph V,
      H ≤ completeOrdinaryCores G (fun p : Sigma I => Subtype.val '' S p.1 p.2) ∧
      (∀ v, ∃! u, H.Adj v u) ∧
      (∀ x y, clusterBoundaryPair group x y → (H.Adj x y ↔ M.Adj x y)) ∧
      (N.edgeFinset \ H.edgeFinset).card ≤ 2 * (sampledClusterBoundary M group).edgeFinset.card +
        Fintype.card J * 135720 := by
  let A := completeOrdinaryCores G (fun p : Sigma I => Subtype.val '' S p.1 p.2)
  let B := sampledClusterBoundary M group
  let W := liveCluster M group
  have hGA : G ≤ A := le_completeOrdinaryCores G _
  have hW (j : J) : W j ⊆ B.supportᶜ := fun _ h => h.2
  have hCover (x : V) (hx : x ∉ B.support) : ∃ j, x ∈ W j := by
    cases hg : group x with
    | none =>
      obtain ⟨y,hy,_⟩ := hPerfect x
      exact (hx (B.mem_support.mpr ⟨y,hy,Or.inl hg⟩)).elim
    | some j => exact ⟨j,hg,hx⟩
  have hPair : Pairwise fun j k => Disjoint (W j) (W k) := by
    intro j k hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (Option.some.inj (hx.1.symm.trans hy.1))
  have hNWithin (x y : V) (hxy : N.Adj x y) (hx : x ∉ B.support) (hy : y ∉ B.support) :
      ∃ j, x ∈ W j ∧ y ∈ W j := by
    obtain ⟨j,hxj⟩ := hCover x hx
    exact ⟨j,hxj,(hGroup x y hxy).symm.trans hxj.1,hy⟩
  have hLocal (j : J) :
      ∃ P : SimpleGraph ↥(W j), P ≤ A.induce (W j) ∧ (∀ v, ∃! u, P.Adj v u) ∧
        ((N.induce (W j)).edgeFinset \ P.edgeFinset).card ≤ 135720 := by
    have hClique (i : I j) : (A.induce (W j)).IsClique (S j i) := by
      intro x hx y hy hne
      have h := completeOrdinaryCores_clique G (fun p : Sigma I => Subtype.val '' S p.1 p.2) ⟨j,i⟩
      exact h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
        (fun he => hne (Subtype.ext he))
    have hNbr (x : ↥(W j)) (hx : x ∈ (⋃ i, S j i)ᶜ) :
        2 * ((⋃ i, S j i)ᶜ : Set ↥(W j)).ncard + 4 <
          ((A.induce (W j)).neighborSet x ∩ ⋃ i, S j i).ncard :=
      (hNeighbors j x hx).trans_le (Set.ncard_le_ncard (Set.inter_subset_inter_left _
        (fun _ h => hGA h)))
    apply exists_local_clique_matching_retention (A.induce (W j)) (M.induce (W j))
      (N.induce (W j)) (fun _ _ h => hGA (hMG h)) (fun _ _ h => hGA (hNG h))
      (live_cluster_perfect_matching M hPerfect group j)
      (fun _ _ _ h h' => Subtype.ext (unique_neighbor_of_small_degree N hN h h'))
      (S j) (⋃ i, S j i)ᶜ rfl (hFour j) (hDis j) hClique (hCoreSize j) hNbr
    intro x y h
    simpa using hAcross j x y h
  choose P hPG hP hLoss using hLocal
  obtain ⟨H,hHA,hBH,hHP,hOnly,hLost⟩ := assemble_cluster_auxiliary_matching A B N W
    (fun _ _ h => hGA (hMG h.1)) (sampled_boundary_degree_le_one M hPerfect group) hN
    hW hPair hCover hNWithin P hPG hP 135720 hLoss
  refine ⟨H,hHA,hHP,?_,hLost.trans (Nat.add_le_add_right (sampled_boundary_support_bound B) _)⟩
  intro x y hb
  constructor
  · intro hx
    by_cases he : B.Adj x y
    · exact he.1
    · obtain ⟨j,hxj,hyj⟩ := hOnly x y hx he
      have heq : group x = group y := hxj.1.trans hyj.1.symm
      rcases hb with hn | hn | hn
      · rw [hxj.1] at hn
        cases hn
      · rw [hyj.1] at hn
        cases hn
      · exact (hn heq).elim
  · exact fun h => hBH ⟨h,hb⟩

/-- Restricting a subset of a cluster to the live vertices loses
at most twice the number of frozen matching edges. -/
theorem live_cluster_ncard_loss {J : Type v} (M : SimpleGraph V) (group : V → Option J)
    (j : J) (A : Set V) (hA : ∀ v ∈ A, group v = some j) :
    A.ncard ≤ ({v : ↥(liveCluster M group j) | v.val ∈ A} : Set ↥(liveCluster M group j)).ncard +
      2 * (sampledClusterBoundary M group).edgeFinset.card := by
  let B := sampledClusterBoundary M group
  let A' : Set ↥(liveCluster M group j) := {v | v.val ∈ A}
  have hImage : Subtype.val '' A' = A \ B.support := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.property.2⟩
    · rintro ⟨hv,hvB⟩
      exact ⟨⟨v,hA v hv,hvB⟩,hv,rfl⟩
  have hCount : (A \ B.support).ncard = A'.ncard := by
    rw [← hImage,Set.ncard_image_of_injective _ Subtype.val_injective]
  have hPartition := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B.support
  have hRest : (A ∩ B.support).ncard ≤ 2 * B.edgeFinset.card :=
    (Set.ncard_le_ncard Set.inter_subset_right).trans (sampled_boundary_support_bound B)
  rw [← hPartition,hCount,add_comm ((A ∩ B.support).ncard)]
  exact Nat.add_le_add_left hRest _

/-- The size and neighbor hypotheses for Lemma 5.22 after
freezing the sampled boundary follow from corresponding
pre-freeze bounds with room for the frozen endpoints. -/
theorem live_cluster_retention_margins {J : Type v} {I : Type w}
    (G M : SimpleGraph V) (group : V → Option J) (j : J) (t : ℕ) (U : I → Set V)
    (hGroup : ∀ i v, v ∈ U i → group v = some j) :
    let W := liveCluster M group j
    let S (i : I) : Set ↥W := {v | v.val ∈ U i}
    let X : Set ↥W := (⋃ i, S i)ᶜ
    let loss := 2 * (sampledClusterBoundary M group).edgeFinset.card
    X.ncard ≤ t →
    (∀ i, 2 * t + 4 + loss < (U i).ncard) →
    (∀ v ∈ X, 2 * t + 4 + loss < (G.neighborSet v.val ∩ ⋃ i, U i).ncard) →
    (∀ i, 2 * X.ncard + 4 < (S i).ncard) ∧
    ∀ v ∈ X, 2 * X.ncard + 4 < ((G.induce W).neighborSet v ∩ ⋃ i, S i).ncard := by
  intro W S X loss hX hCore hNbr
  constructor
  · intro i
    have hDrop := live_cluster_ncard_loss M group j (U i) (hGroup i)
    change (U i).ncard ≤ (S i).ncard + loss at hDrop
    have h := hCore i
    omega
  · intro v hv
    let A := G.neighborSet v.val ∩ ⋃ i, U i
    have hCol (x : V) (hx : x ∈ A) : group x = some j := by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.2
      exact hGroup i x hi
    have hDrop := live_cluster_ncard_loss M group j A hCol
    have hEq : {x : ↥W | x.val ∈ A} = (G.induce W).neighborSet v ∩ ⋃ i, S i := by
      ext x
      simp only [A,Set.mem_ofPred_eq,Set.mem_inter_iff,mem_neighborSet,induce_adj,Set.mem_iUnion]
      rfl
    rw [hEq] at hDrop
    change A.ncard ≤ _ + loss at hDrop
    have hh := hNbr v hv
    change 2 * t + 4 + loss < A.ncard at hh
    omega

/-- A live core obtained by restricting an original ordinary core. -/
def liveOrdinaryCore {I J : Type*} (M : SimpleGraph V) (group : V → Option J)
    (index : I → J) (U : I → Set V) (j : J) (i : {i : I // index i = j}) :
    Set ↥(liveCluster M group j) :=
  {x | x.val ∈ U i.val}

omit [Fintype V] in
private theorem live_core_union_membership {I J : Type*} (M : SimpleGraph V)
    (group : V → Option J) (index : I → J) (U : I → Set V)
    (hGroup : ∀ i v, v ∈ U i → group v = some (index i))
    (j : J) (x : ↥(liveCluster M group j)) :
    x ∈ ⋃ i, liveOrdinaryCore M group index U j i ↔ x.val ∈ ⋃ i, U i := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,hi⟩
  · rintro ⟨i,hi⟩
    have hEq : index i = j := Option.some.inj ((hGroup i x.val hi).symm.trans x.property.1)
    exact ⟨⟨i,hEq⟩,hi⟩

set_option maxHeartbeats 1100000 in
/-- Use the original core partition and pre-freeze margins to
construct the cliquified auxiliary matching in Lemma 5.23.
Its boundary agrees with the sample and the loss is bounded by
the paper's `2 * q₀ + 4 * 135720`. -/
theorem exists_cluster_auxiliary_matching_of_original_cores
    {I : Type w} [Fintype I] {J : Type v} [Fintype J]
    (G M N : SimpleGraph V) (group : V → Option J) (index : I → J) (U : I → Set V)
    (q₀ t : ℕ) (hI : Fintype.card I ≤ 4) (hJ : Fintype.card J ≤ 4)
    (hMG : M ≤ G) (hNG : N ≤ G) (hPerfect : ∀ v, ∃! u, M.Adj v u)
    (hN : ∀ v, N.degree v ≤ 1)
    (hNGroup : ∀ x y, N.Adj x y → group x = group y)
    (hNAcross : ∀ x y, N.Adj x y → (x ∉ ⋃ i, U i ↔ y ∈ ⋃ i, U i))
    (hUGroup : ∀ i v, v ∈ U i → group v = some (index i))
    (hDis : Pairwise fun i i' => Disjoint (U i) (U i'))
    (hFrozen : (sampledClusterBoundary M group).edgeFinset.card ≤ q₀)
    (hExceptional : ((⋃ i, U i)ᶜ : Set V).ncard ≤ t)
    (hCore : ∀ i, 2 * t + 4 + 2 * q₀ < (U i).ncard)
    (hNbr : ∀ j v, group v = some j → v ∉ ⋃ i, U i →
      2 * t + 4 + 2 * q₀ < (G.neighborSet v ∩ ⋃ i : {i : I // index i = j}, U i.val).ncard) :
    ∃ H : SimpleGraph V, H ≤ completeOrdinaryCores G U ∧
      (∀ v, ∃! u, H.Adj v u) ∧
      (∀ x y, clusterBoundaryPair group x y → (H.Adj x y ↔ M.Adj x y)) ∧
      (N.edgeFinset \ H.edgeFinset).card ≤ 2 * q₀ + 4 * 135720 := by
  let S (j : J) (i : {i : I // index i = j}) := liveOrdinaryCore M group index U j i
  have hFour (j : J) : Fintype.card {i : I // index i = j} ≤ 4 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hI
  have hF : 2 * (sampledClusterBoundary M group).edgeFinset.card ≤ 2 * q₀ :=
    Nat.mul_le_mul_left _ hFrozen
  have hMargins (j : J) : let X : Set ↥(liveCluster M group j) := (⋃ i, S j i)ᶜ
      (∀ i, 2 * X.ncard + 4 < (S j i).ncard) ∧
      ∀ v ∈ X, 2 * X.ncard + 4 < ((G.induce (liveCluster M group j)).neighborSet v ∩ ⋃ i, S j i).ncard := by
    intro X
    have hX : X.ncard ≤ t := by
      have hSub : Subtype.val '' X ⊆ ((⋃ i, U i)ᶜ : Set V) := by
        rintro _ ⟨x,hx,rfl⟩ hx'
        exact hx ((live_core_union_membership M group index U hUGroup j x).mpr hx')
      have h := (Set.ncard_le_ncard hSub).trans hExceptional
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h
    apply live_cluster_retention_margins G M group j t (fun i : {i : I // index i = j} => U i.val)
      (fun i v hv => (hUGroup i.val v hv).trans (congrArg some i.property)) hX
    · intro i
      exact (Nat.add_le_add_left hF _).trans_lt (hCore i.val)
    · intro v hv
      exact (Nat.add_le_add_left hF _).trans_lt
        (hNbr j v.val v.property.1 (fun h => hv ((live_core_union_membership M group index U hUGroup j v).mpr h)))
  obtain ⟨H,hH,hHP,hBoundary,hLost⟩ := exists_cluster_auxiliary_matching G M N group hMG hNG hPerfect
    hN hNGroup S hFour (fun j i i' hne v hv hv' =>
      Set.disjoint_left.mp (hDis (fun h => hne (Subtype.ext h))) hv hv')
    (fun j => (hMargins j).1) (fun j x hx => (hMargins j).2 x hx)
    (fun j x y hxy => by
      rw [live_core_union_membership M group index U hUGroup j x,
        live_core_union_membership M group index U hUGroup j y]
      exact hNAcross x.val y.val hxy)
  refine ⟨H,hH.trans ?_,hHP,hBoundary,hLost.trans
    (Nat.add_le_add hF (Nat.mul_le_mul_right _ hJ))⟩
  intro x y hxy
  rcases hxy with h | ⟨hne,⟨j,i⟩,hx,hy⟩
  · exact Or.inl h
  · obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact Or.inr ⟨hne,i.val,hu,hv⟩

end OverfullWork.ChenShan
