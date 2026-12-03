/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusResidualExceptionalInterval
public import OverfullWork.OsthusStadenSuperregularAfterBridgeTrim
public import OverfullWork.PurePairPreservation

@[expose] public section

/-!
# One special path system with prescribed exceptional endpoints

Lemma 7.6 of Kühn–Osthus on one interval and style (`exists_original_interval_of_physical_pairs`,
`exists_original_interval_after_prefix_deletion`) chooses the neighbours of the exceptional
vertices itself, which needs many neighbours at each exceptional vertex. The `_of_endpoints`
versions below take the exceptional endpoints as an input (an injective
`endpoint : Bool × Z → V` with the prescribed arcs), so they apply to hosts whose exceptional
vertices have exactly the prescribed arcs (as for the shortcuts of a special path system in
Csaba–Kühn–Lo–Osthus–Treglown).
-/

namespace OverfullWork.DirectedRobustExpansion

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

/-- `exists_original_interval_of_physical_pairs` with the exceptional endpoints
prescribed instead of chosen: the endpoints lie in the clusters away from the boundary cluster
and its neighbours, are injective, are adjacent to (resp. from) their exceptional vertex, and
respect the cap per cluster. -/
theorem exists_original_interval_of_physical_pairs_of_endpoints
    (d δ ε ν τ γ : ℝ) (hν : 0 < ν) (hWidth : ε+ν ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) (hd : 2*ε < d)
    (hCost : ν ≤ (d-2*ε)*τ) (hDegrees : γ ≤ d-2*ε) (hTol : 2*δ ≤ ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {n : ℕ}
      (G : Digraph V) (R : Digraph (Fin (n+1))) (Z T : Finset V) (C : Fin (n+1) → Finset V)
      (m e endpointCap routeCap : ℕ),
      let A := univ.biUnion C ∪ T
      let E := (windingEndpointPositions (0 : Fin (n+1))).biUnion C
      let s := finRotate (n+1)
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      (∀ i, Disjoint (C i) T) → Disjoint A Z →
      (∀ i, (C i).card = m) → T.card = m →
      ∀ endpoint : Bool × Z → V, Function.Injective endpoint → (∀ p, endpoint p ∈ E) →
      (∀ z : Z, G.Adj (endpoint (false,z)) z ∧ G.Adj z (endpoint (true,z))) →
      (∀ i, ((univ : Finset (Bool × Z)).filter (fun p => endpoint p ∈ C i)).card ≤ endpointCap) →
      2*(routeCap+2+2*endpointCap)+e < m-endpointCap →
      (∀ i, ¬R.Adj i i) →
      (∃ radius growth cutoff budget : ℕ, IsRobustAt R radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree R i) ∧ (∀ i, cutoff ≤ inDegree R i) ∧
        Z.card*(2*((n+1)/growth+3)) < routeCap*(budget+1)) →
      (∀ i j, R.Adj i j → ∀ X ⊆ C i, ∀ Y ⊆ C j,
        e < X.card → e < Y.card → 0 < incidences G X Y) →
      loss < m → N ≤ m-loss →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      (∀ i, IsLowerSuperregularPair G δ d (C i) (if s i = 0 then T else C (s i))) →
      Nonempty (OriginalInterval G Z A (C 0) T) := by
  classical
  obtain ⟨N,hN⟩ := exists_original_interval_of_scheduled_chords_lower.{u}
    d δ ε ν τ γ hν hWidth hε hε1 hτγ hγ hd hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro V _ n G R Z T C m e endpointCap routeCap A E s loss
    hDis hTerm hAZ hSize hT endpointV hEInj hEPos hEAdj hECap hRoom hLoop hRoutes hRect hm hMin hHall hPay hSR
  let W := ↥(A \ T)
  obtain ⟨cluster,coord₀,first₀,last₀,hFirst₀,hLast₀,hOrd₀,hMaps₀⟩ :=
    exists_physical_winding_interval_coordinates C 0 T hDis hTerm ((hSize 0).trans hT.symm)
  let B := (univ : Finset W).filter (fun x => cluster x = 0)
  let B₀ := intervalCluster cluster 0
  let eB : B ≃ B₀ := ⟨
    fun x => ⟨x.val,(mem_intervalCluster _ _ _).mpr (mem_filter.mp x.prop).2⟩,
    fun x => ⟨x.val,mem_filter.mpr ⟨mem_univ _,(mem_intervalCluster _ _ _).mp x.prop⟩⟩,
    fun x => Subtype.ext rfl,fun x => Subtype.ext rfl⟩
  let coord : W ⊕ B ≃ A := (Equiv.sumCongr (Equiv.refl W) eB).trans coord₀
  let first : B ≃ C 0 := eB.trans first₀
  let last : B ≃ T := eB.trans last₀
  let f : W ⊕ B ↪ V := coord.toEmbedding.trans (Function.Embedding.subtype _)
  let a : W ↪ V := Function.Embedding.inl.trans f
  have hOrd (x : W) : a x = x.val := hOrd₀ x
  have hMaps (J : Finset (Fin (n+1))) :
      (univ.filter (fun x : W => cluster x ∈ J)).map a = J.biUnion C := by
    have he : a = Function.Embedding.inl.trans
        (coord₀.toEmbedding.trans (Function.Embedding.subtype _)) := by
      ext x
      exact (hOrd x).trans (hOrd₀ x).symm
    rw [he]
    convert hMaps₀ J using 2
    ext x
    simp only [mem_filter,mem_univ,true_and]
  have hCell (i : Fin (n+1)) : (intervalCluster cluster i).map a = C i := by
    have h := hMaps {i}
    have hset : ({i} : Finset (Fin (n+1))).biUnion C = C i := by
      ext x
      simp
    rw [hset] at h
    have he : intervalCluster cluster i =
        (univ : Finset W).filter (fun x => cluster x ∈ ({i} : Finset (Fin (n+1)))) := by
      ext x
      simp only [mem_intervalCluster,mem_filter,mem_univ,true_and,mem_singleton]
    rw [he]
    exact h
  have hM (i : Fin (n+1)) : (intervalCluster cluster i).card = m := by
    rw [← card_map a,hCell,hSize]
  have hEnd : (univ : Finset B).map (Function.Embedding.inr.trans f) = T := by
    ext v
    constructor
    · intro hv
      obtain ⟨b,_,he⟩ := mem_map.mp hv
      change (coord (Sum.inr b)).val = v at he
      have he' : (coord (Sum.inr b)).val = (last b).val := hLast₀ (eB b)
      rw [he'] at he
      exact he ▸ (last b).prop
    · intro hv
      let y : T := ⟨v,hv⟩
      refine mem_map.mpr ⟨last.symm y,mem_univ _,?_⟩
      exact (hLast₀ (eB (last.symm y))).trans (congrArg Subtype.val (last.apply_symm_apply y))
  have hB : B = intervalCluster cluster 0 := by
    ext x
    simp only [B,mem_intervalCluster,mem_filter,mem_univ,true_and]
  let L := pullDirectedPair a ((wrappedTargetEmbedding B).trans f) G
  have hFree (i : Fin (n+1)) : IsLowerSuperregularPair L δ d
      (intervalCluster cluster i) (intervalCluster cluster (s i)) := by
    obtain ⟨c,hc,hc1,hcPair⟩ := hSR i
    refine ⟨c,hc,hc1,?_⟩
    apply superregular_pullDirectedPair
    rw [hCell]
    by_cases h : s i = 0
    · rw [h,←hB,map_wrapped_target_boundary,hEnd]
      simpa only [if_pos h] using hcPair
    · have hApart : Disjoint (intervalCluster cluster (s i)) B := by
        rw [hB]
        exact disjoint_left.mpr fun x hx hy => h
          (((mem_intervalCluster _ _ _).mp hx).symm.trans ((mem_intervalCluster _ _ _).mp hy))
      rw [map_wrapped_target_outside _ _ _ hApart,hCell]
      simpa only [if_neg h] using hcPair
  let H := pullDirectedPair a a G
  have hChord (i j : Fin (n+1)) (hij : R.Adj i j) :
      ∀ X ⊆ intervalCluster cluster i, ∀ Y ⊆ intervalCluster cluster j,
        e < X.card → e < Y.card → 0 < incidences H X Y := by
    intro X hX Y hY hXC hYC
    rw [incidences_pull_pair]
    apply hRect i j hij
    · rw [←hCell i]
      exact map_subset_map.mpr hX
    · rw [←hCell j]
      exact map_subset_map.mpr hY
    · rwa [card_map]
    · rwa [card_map]
  let S := (univ : Finset W).filter (fun x => cluster x ∈ windingEndpointPositions (0 : Fin (n+1)))
  have hS : S.map a = E := hMaps _
  have hm' : 0 < m := by omega
  have hW : Nonempty W := by
    obtain ⟨x,_⟩ := card_pos.mp (hm'.trans_eq (hM 0).symm)
    exact ⟨x⟩
  let : Inhabited W := ⟨Classical.choice hW⟩
  -- the prescribed endpoints, pulled back to the quotient coordinates
  have hEW (p : Bool × Z) : endpointV p ∈ A \ T := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hEPos p)
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩),?_⟩
    exact fun hT' => disjoint_left.mp (hTerm i) hx hT'
  let endpoint (p : Bool × Z) : W := ⟨endpointV p,hEW p⟩
  have hEval (p : Bool × Z) : a (endpoint p) = endpointV p := hOrd _
  have hClusterOf (x : W) (i : Fin (n+1)) : cluster x = i ↔ x.val ∈ C i := by
    constructor
    · intro h
      rw [←hCell i,←hOrd x]
      exact mem_map_of_mem a ((mem_intervalCluster _ _ _).mpr h)
    · intro h
      rw [←hCell i] at h
      obtain ⟨y,hy,he⟩ := mem_map.mp h
      have hxy : y = x := a.injective (he.trans (hOrd x).symm)
      subst hxy
      exact (mem_intervalCluster _ _ _).mp hy
  have hInj : Function.Injective endpoint := fun p q h =>
    hEInj (congrArg Subtype.val h)
  have hPos (p : Bool × Z) := (mem_windingEndpointPositions 0 (cluster (endpoint p))).mp (by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hEPos p)
    rwa [(hClusterOf (endpoint p) i).mpr hx])
  have hAdj (z : Z) : G.Adj (coord (Sum.inl (endpoint (false,z)))).val z ∧
      G.Adj z (coord (Sum.inl (endpoint (true,z)))).val := by
    have h1 : (coord (Sum.inl (endpoint (false,z)))).val = endpointV (false,z) := hEval _
    have h2 : (coord (Sum.inl (endpoint (true,z)))).val = endpointV (true,z) := hEval _
    rw [h1,h2]
    exact hEAdj z
  have hCap (i : Fin (n+1)) : ((univ : Finset (Bool × Z)).filter
      (fun p => cluster (endpoint p) = i)).card ≤ endpointCap := by
    convert hECap i using 2
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact hClusterOf (endpoint p) i
  obtain ⟨radius,growth,cutoff,budget,hRob,hGrowth,hAvoid,ho,hi,hMass⟩ := hRoutes
  have hCap' := hCap
  exact hN G H L R Z A (C 0) T cluster coord first last endpoint
    m (m-endpointCap) e endpointCap routeCap budget radius growth cutoff
    (fun b => hFirst₀ (eB b)) (fun b => hLast₀ (eB b)) hAZ hInj
    (fun p => (hPos p).1) (fun z => (hPos (true,z)).2.1) (fun z => (hPos (false,z)).2.2) hAdj
    (fun _ _ _ _ h => h) (split_wrapped_pair_lifts G B f) hM hCap'
    (by omega) hRoom hLoop hRob hGrowth hAvoid ho hi hMass hChord hm hMin hHall hPay hFree

/-- `exists_original_interval_after_prefix_deletion` with prescribed exceptional
endpoints, built in the residual host `(G \ H) \ O`, where `O` only has arcs at exceptional
vertices (it removes the exceptional arcs reserved for other pieces). -/
theorem exists_original_interval_after_prefix_deletion_of_endpoints
    (d δ ε ν τ γ : ℝ) (hν : 0 < ν) (hWidth : ε+ν ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) (hd : 2*ε < d)
    (hCost : ν ≤ (d-2*ε)*τ) (hDegrees : γ ≤ d-2*ε) (hTol : 2*δ ≤ ε) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] {n : ℕ}
      (G H : Digraph W) (R : Digraph (Fin (n+1))) (Z Uₜ T : Finset W)
      (U C : Fin (n+1) → Finset W)
      (K m e endpointCap routeCap ordinaryLoss exceptionalLoss : ℕ) (O : Digraph W)
      (ε₀ a η : ℝ),
      let A := univ.biUnion C ∪ T
      let E := (windingEndpointPositions (0 : Fin (n+1))).biUnion C
      let s := finRotate (n+1)
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      H ≤ G →
      (∀ x ∉ Z, inDegree H x ≤ ordinaryLoss ∧ outDegree H x ≤ ordinaryLoss) →
      (∀ x ∈ Z, inDegree H x ≤ exceptionalLoss ∧ outDegree H x ≤ exceptionalLoss) →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      (∀ i, Disjoint (C i) T) → Disjoint A Z →
      (∀ i, (C i).card = m) → T.card = m →
      (∀ i, (U i).card = K*m) → Uₜ.card = K*m →
      (∀ i, C i ⊆ U i) → T ⊆ Uₜ →
      (∀ i, Disjoint (U i) Z) → Disjoint Uₜ Z →
      (∀ i, UniformProfileCell (inProfile G) (U i) (C i) K ε₀) →
      (∀ i, UniformProfileCell (outProfile G) (U i) (C i) K ε₀) →
      UniformProfileCell (outProfile G) Uₜ T K ε₀ →
      (∀ x y, O.Adj x y → x ∈ Z ∨ y ∈ Z) →
      ∀ endpoint : Bool × Z → W, Function.Injective endpoint → (∀ p, endpoint p ∈ E) →
      (∀ z : Z, ((G \ H) \ O).Adj (endpoint (false,z)) z ∧ ((G \ H) \ O).Adj z (endpoint (true,z))) →
      (∀ i, ((univ : Finset (Bool × Z)).filter (fun p => endpoint p ∈ C i)).card ≤ endpointCap) →
      2*(routeCap+2+2*endpointCap)+e < m-endpointCap →
      (∀ i, ¬R.Adj i i) →
      (∃ radius growth cutoff budget : ℕ, IsRobustAt R radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree R i) ∧ (∀ i, cutoff ≤ inDegree R i) ∧
        Z.card*(2*((n+1)/growth+3)) < routeCap*(budget+1)) →
      loss < m → N ≤ m-loss →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      0 < K → 0 ≤ ε₀ → 0 ≤ a → 0 < η → η ≤ 1 →
      (K:ℝ)*ε₀ ≤ η → 2*(ε₀+a) ≤ η →
      (ordinaryLoss:ℝ) ≤ a*((m:ℝ)*η) →
      η < d-ε₀-a → (m:ℝ)*η ≤ (e:ℝ)+1 →
      0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 (K:ℝ)*ε₀+a) ≤ δ → (ordinaryLoss:ℝ) ≤ a*((m:ℝ)*δ) →
      (∀ i j, R.Adj i j → IsUniform G ε₀ (U i) (U j) ∧ d ≤ density G (U i) (U j)) →
      (∀ i, IsLowerSuperregularPair G ε₀ d (U i) (if s i = 0 then Uₜ else U (s i))) →
      Nonempty (OriginalInterval ((G \ H) \ O) Z A (C 0) T) := by
  obtain ⟨N,hN⟩ := exists_original_interval_of_physical_pairs_of_endpoints.{u}
    d δ ε ν τ γ hν hWidth hε hε1 hτγ hγ hd hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro W _ n G H R Z Uₜ T U C K m e endpointCap routeCap ordinaryLoss exceptionalLoss O
    ε₀ a η A E s loss hHG hOrd hExc hDis hTerm hAZ hSize hT hU hUT hUC hSubT hUZ hUTZ
    hRefIn hRefOut hRefT hO endpoint hEInj hEPos hEAdj hECap hRoom hLoop hRoutes hm hMin hHall hPay
    hK hε₀ ha hη hη1 hScale hCTol hCBudget hGap hCut hδ hδ1 hFloor hSTol hSBudget hReg hSup
  have hM : 0 < m := by omega
  have hNon (i : Fin (n+1)) : (C i).Nonempty := card_pos.mp (hM.trans_eq (hSize i).symm)
  have hScale' (i : Fin (n+1)) : ((U i).card:ℝ)*ε₀ ≤ ((C i).card:ℝ)*η := by
    rw [hU,hSize,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg m)
    nlinarith only [h]
  have hRect (i j : Fin (n+1)) (hij : R.Adj i j) := residual_style_chord_rectangles G H hHG
    (U i) (U j) (C i) (C j) (hUC i) (hUC j) (hNon i) (hNon j)
    d ε₀ η a ordinaryLoss e hη hη1 ha (hScale' i) (hScale' j) hCTol (by rwa [hSize i])
    hGap (by rwa [hSize i]) (by rwa [hSize j])
    (fun y hy => (hOrd y (fun hz => disjoint_left.mp (hUZ j) hy hz)).1) (hReg i j hij).1 (hReg i j hij).2
  have hSucc (i : Fin (n+1)) : IsLowerSuperregularPair (G \ H) δ d
      (C i) (if s i = 0 then T else C (s i)) := by
    have hl := hSup i
    have hSrc (x : W) (hx : x ∈ U i) : outDegree H x ≤ ordinaryLoss :=
      (hOrd x (fun hz => disjoint_left.mp (hUZ i) hx hz)).2
    by_cases h : s i = 0
    · rw [if_pos h] at hl ⊢
      exact IsLowerSuperregularPair.on_residual_style_cells G H hHG (U i) Uₜ (C i) T
        (hUC i) hSubT (hNon i) ((hSize i).trans hT.symm)
        K ordinaryLoss d ε₀ δ a hK hε₀ hδ hδ1 ha hFloor
        (by rw [hSize i]; exact hU i) (by rwa [hT]) (hRefIn i) hRefT hSTol (by rwa [hSize i]) hSrc
        (fun y hy => (hOrd y (fun hz => disjoint_left.mp hUTZ hy hz)).1) hl
    · rw [if_neg h] at hl ⊢
      exact IsLowerSuperregularPair.on_residual_style_cells G H hHG (U i) (U (s i)) (C i) (C (s i))
        (hUC i) (hUC (s i)) (hNon i) ((hSize i).trans (hSize (s i)).symm)
        K ordinaryLoss d ε₀ δ a hK hε₀ hδ hδ1 ha hFloor
        (by rw [hSize i]; exact hU i) (by rw [hSize (s i)]; exact hU (s i)) (hRefIn i) (hRefOut (s i)) hSTol (by rwa [hSize i]) hSrc
        (fun y hy => (hOrd y (fun hz => disjoint_left.mp (hUZ (s i)) hy hz)).1) hl
  -- the exceptional deletion `O` does not touch arcs between ordinary vertices
  have hNZ (i : Fin (n+1)) (x : W) (hx : x ∈ C i) : x ∉ Z :=
    fun hz => disjoint_left.mp (hUZ i) (hUC i hx) hz
  have hNZT (x : W) (hx : x ∈ T) : x ∉ Z := fun hz => disjoint_left.mp hUTZ (hSubT hx) hz
  have hAgree (x y : W) (hx : x ∉ Z) (hy : y ∉ Z) :
      (G \ H).Adj x y ↔ ((G \ H) \ O).Adj x y := by
    simp only [Digraph.sdiff_adj]
    constructor
    · intro h
      exact ⟨h,fun ho => (hO x y ho).elim hx hy⟩
    · exact fun h => h.1
  have hRect' (i j : Fin (n+1)) (hij : R.Adj i j) :
      ∀ X ⊆ C i, ∀ Y ⊆ C j, e < X.card → e < Y.card → 0 < incidences ((G \ H) \ O) X Y := by
    intro X hX Y hY hXc hYc
    rw [←incidences_congr_on (G \ H) ((G \ H) \ O) X Y
      (fun u hu v hv => hAgree u v (hNZ i u (hX hu)) (hNZ j v (hY hv)))]
    exact hRect i j hij X hX Y hY hXc hYc
  have hSucc' (i : Fin (n+1)) : IsLowerSuperregularPair ((G \ H) \ O) δ d
      (C i) (if s i = 0 then T else C (s i)) := by
    obtain ⟨c,hc,hc1,hp⟩ := hSucc i
    refine ⟨c,hc,hc1,hp.congr_on ?_⟩
    intro x hx y hy
    apply hAgree x y (hNZ i x hx)
    by_cases h : s i = 0
    · rw [if_pos h] at hy
      exact hNZT y hy
    · rw [if_neg h] at hy
      exact hNZ (s i) y hy
  exact hN ((G \ H) \ O) R Z T C m e endpointCap routeCap hDis hTerm hAZ
    hSize hT endpoint hEInj hEPos hEAdj hECap hRoom hLoop hRoutes hRect' hm hMin hHall hPay hSucc'

/-- `exists_original_interval_after_prefix_deletion_of_endpoints` with the profile, uniformity and
superregularity hypotheses taken in an ordinary digraph `G₀` that agrees with the host `G` on
arcs between ordinary vertices (so the exceptional vertices impose no profile conditions). -/
theorem exists_original_interval_after_prefix_deletion_of_endpoints_ordinary
    (d δ ε ν τ γ : ℝ) (hν : 0 < ν) (hWidth : ε+ν ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) (hd : 2*ε < d)
    (hCost : ν ≤ (d-2*ε)*τ) (hDegrees : γ ≤ d-2*ε) (hTol : 2*δ ≤ ε) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] {n : ℕ}
      (G G₀ H : Digraph W) (R : Digraph (Fin (n+1))) (Z Uₜ T : Finset W)
      (U C : Fin (n+1) → Finset W)
      (K m e endpointCap routeCap ordinaryLoss exceptionalLoss : ℕ) (O : Digraph W)
      (ε₀ a η : ℝ),
      let A := univ.biUnion C ∪ T
      let E := (windingEndpointPositions (0 : Fin (n+1))).biUnion C
      let s := finRotate (n+1)
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      H ≤ G → (∀ x y, x ∉ Z → y ∉ Z → (G₀.Adj x y ↔ G.Adj x y)) →
      (∀ x ∉ Z, inDegree H x ≤ ordinaryLoss ∧ outDegree H x ≤ ordinaryLoss) →
      (∀ x ∈ Z, inDegree H x ≤ exceptionalLoss ∧ outDegree H x ≤ exceptionalLoss) →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      (∀ i, Disjoint (C i) T) → Disjoint A Z →
      (∀ i, (C i).card = m) → T.card = m →
      (∀ i, (U i).card = K*m) → Uₜ.card = K*m →
      (∀ i, C i ⊆ U i) → T ⊆ Uₜ →
      (∀ i, Disjoint (U i) Z) → Disjoint Uₜ Z →
      (∀ i, UniformProfileCell (inProfile G₀) (U i) (C i) K ε₀) →
      (∀ i, UniformProfileCell (outProfile G₀) (U i) (C i) K ε₀) →
      UniformProfileCell (outProfile G₀) Uₜ T K ε₀ →
      (∀ x y, O.Adj x y → x ∈ Z ∨ y ∈ Z) →
      ∀ endpoint : Bool × Z → W, Function.Injective endpoint → (∀ p, endpoint p ∈ E) →
      (∀ z : Z, ((G \ H) \ O).Adj (endpoint (false,z)) z ∧ ((G \ H) \ O).Adj z (endpoint (true,z))) →
      (∀ i, ((univ : Finset (Bool × Z)).filter (fun p => endpoint p ∈ C i)).card ≤ endpointCap) →
      2*(routeCap+2+2*endpointCap)+e < m-endpointCap →
      (∀ i, ¬R.Adj i i) →
      (∃ radius growth cutoff budget : ℕ, IsRobustAt R radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree R i) ∧ (∀ i, cutoff ≤ inDegree R i) ∧
        Z.card*(2*((n+1)/growth+3)) < routeCap*(budget+1)) →
      loss < m → N ≤ m-loss →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      0 < K → 0 ≤ ε₀ → 0 ≤ a → 0 < η → η ≤ 1 →
      (K:ℝ)*ε₀ ≤ η → 2*(ε₀+a) ≤ η →
      (ordinaryLoss:ℝ) ≤ a*((m:ℝ)*η) →
      η < d-ε₀-a → (m:ℝ)*η ≤ (e:ℝ)+1 →
      0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 (K:ℝ)*ε₀+a) ≤ δ → (ordinaryLoss:ℝ) ≤ a*((m:ℝ)*δ) →
      (∀ i j, R.Adj i j → IsUniform G₀ ε₀ (U i) (U j) ∧ d ≤ density G₀ (U i) (U j)) →
      (∀ i, IsLowerSuperregularPair G₀ ε₀ d (U i) (if s i = 0 then Uₜ else U (s i))) →
      Nonempty (OriginalInterval ((G \ H) \ O) Z A (C 0) T) := by
  obtain ⟨N,hN⟩ := exists_original_interval_of_physical_pairs_of_endpoints.{u}
    d δ ε ν τ γ hν hWidth hε hε1 hτγ hγ hd hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro W _ n G G₀ H R Z Uₜ T U C K m e endpointCap routeCap ordinaryLoss exceptionalLoss O
    ε₀ a η A E s loss hHG hG₀ hOrd hExc hDis hTerm hAZ hSize hT hU hUT hUC hSubT hUZ hUTZ
    hRefIn hRefOut hRefT hO endpoint hEInj hEPos hEAdj hECap hRoom hLoop hRoutes hm hMin hHall hPay
    hK hε₀ ha hη hη1 hScale hCTol hCBudget hGap hCut hδ hδ1 hFloor hSTol hSBudget hReg hSup
  have hM : 0 < m := by omega
  -- the ordinary part of the deletion
  let H₀ : Digraph W := ⟨fun x y => H.Adj x y ∧ x ∉ Z ∧ y ∉ Z⟩
  have hH₀G₀ : H₀ ≤ G₀ := fun x y h => (hG₀ x y h.2.1 h.2.2).mpr (hHG h.1)
  have hOrd₀ (x : W) (hx : x ∉ Z) :
      inDegree H₀ x ≤ ordinaryLoss ∧ outDegree H₀ x ≤ ordinaryLoss := by
    have hi : inDegree H₀ x ≤ inDegree H x := by
      unfold inDegree inNeighbours
      exact card_le_card (fun y hy => by
        simp only [mem_filter,mem_univ,true_and] at hy ⊢
        exact hy.1)
    have ho : outDegree H₀ x ≤ outDegree H x := by
      unfold outDegree
      exact card_le_card (fun y hy => by
        simp only [mem_filter,mem_univ,true_and] at hy ⊢
        exact hy.1)
    exact ⟨hi.trans (hOrd x hx).1,ho.trans (hOrd x hx).2⟩
  have hNon (i : Fin (n+1)) : (C i).Nonempty := card_pos.mp (hM.trans_eq (hSize i).symm)
  have hScale' (i : Fin (n+1)) : ((U i).card:ℝ)*ε₀ ≤ ((C i).card:ℝ)*η := by
    rw [hU,hSize,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg m)
    nlinarith only [h]
  have hRect (i j : Fin (n+1)) (hij : R.Adj i j) := residual_style_chord_rectangles G₀ H₀ hH₀G₀
    (U i) (U j) (C i) (C j) (hUC i) (hUC j) (hNon i) (hNon j)
    d ε₀ η a ordinaryLoss e hη hη1 ha (hScale' i) (hScale' j) hCTol (by rwa [hSize i])
    hGap (by rwa [hSize i]) (by rwa [hSize j])
    (fun y hy => (hOrd₀ y (fun hz => disjoint_left.mp (hUZ j) hy hz)).1) (hReg i j hij).1 (hReg i j hij).2
  have hSucc (i : Fin (n+1)) : IsLowerSuperregularPair (G₀ \ H₀) δ d
      (C i) (if s i = 0 then T else C (s i)) := by
    have hl := hSup i
    have hSrc (x : W) (hx : x ∈ U i) : outDegree H₀ x ≤ ordinaryLoss :=
      (hOrd₀ x (fun hz => disjoint_left.mp (hUZ i) hx hz)).2
    by_cases h : s i = 0
    · rw [if_pos h] at hl ⊢
      exact IsLowerSuperregularPair.on_residual_style_cells G₀ H₀ hH₀G₀ (U i) Uₜ (C i) T
        (hUC i) hSubT (hNon i) ((hSize i).trans hT.symm)
        K ordinaryLoss d ε₀ δ a hK hε₀ hδ hδ1 ha hFloor
        (by rw [hSize i]; exact hU i) (by rwa [hT]) (hRefIn i) hRefT hSTol (by rwa [hSize i]) hSrc
        (fun y hy => (hOrd₀ y (fun hz => disjoint_left.mp hUTZ hy hz)).1) hl
    · rw [if_neg h] at hl ⊢
      exact IsLowerSuperregularPair.on_residual_style_cells G₀ H₀ hH₀G₀ (U i) (U (s i)) (C i) (C (s i))
        (hUC i) (hUC (s i)) (hNon i) ((hSize i).trans (hSize (s i)).symm)
        K ordinaryLoss d ε₀ δ a hK hε₀ hδ hδ1 ha hFloor
        (by rw [hSize i]; exact hU i) (by rw [hSize (s i)]; exact hU (s i)) (hRefIn i) (hRefOut (s i)) hSTol (by rwa [hSize i]) hSrc
        (fun y hy => (hOrd₀ y (fun hz => disjoint_left.mp (hUZ (s i)) hy hz)).1) hl
  -- the exceptional deletion `O` does not touch arcs between ordinary vertices
  have hNZ (i : Fin (n+1)) (x : W) (hx : x ∈ C i) : x ∉ Z :=
    fun hz => disjoint_left.mp (hUZ i) (hUC i hx) hz
  have hNZT (x : W) (hx : x ∈ T) : x ∉ Z := fun hz => disjoint_left.mp hUTZ (hSubT hx) hz
  have hAgree (x y : W) (hx : x ∉ Z) (hy : y ∉ Z) :
      (G₀ \ H₀).Adj x y ↔ ((G \ H) \ O).Adj x y := by
    simp only [Digraph.sdiff_adj]
    rw [hG₀ x y hx hy]
    constructor
    · rintro ⟨hg,hh⟩
      exact ⟨⟨hg,fun h => hh ⟨h,hx,hy⟩⟩,fun ho => (hO x y ho).elim hx hy⟩
    · rintro ⟨⟨hg,hh⟩,-⟩
      exact ⟨hg,fun h => hh h.1⟩
  have hRect' (i j : Fin (n+1)) (hij : R.Adj i j) :
      ∀ X ⊆ C i, ∀ Y ⊆ C j, e < X.card → e < Y.card → 0 < incidences ((G \ H) \ O) X Y := by
    intro X hX Y hY hXc hYc
    rw [←incidences_congr_on (G₀ \ H₀) ((G \ H) \ O) X Y
      (fun u hu v hv => hAgree u v (hNZ i u (hX hu)) (hNZ j v (hY hv)))]
    exact hRect i j hij X hX Y hY hXc hYc
  have hSucc' (i : Fin (n+1)) : IsLowerSuperregularPair ((G \ H) \ O) δ d
      (C i) (if s i = 0 then T else C (s i)) := by
    obtain ⟨c,hc,hc1,hp⟩ := hSucc i
    refine ⟨c,hc,hc1,hp.congr_on ?_⟩
    intro x hx y hy
    apply hAgree x y (hNZ i x hx)
    by_cases h : s i = 0
    · rw [if_pos h] at hy
      exact hNZT y hy
    · rw [if_neg h] at hy
      exact hNZ (s i) y hy
  exact hN ((G \ H) \ O) R Z T C m e endpointCap routeCap hDis hTerm hAZ
    hSize hT endpoint hEInj hEPos hEAdj hECap hRoom hLoop hRoutes hRect' hm hMin hHall hPay hSucc'

end OverfullWork.DirectedRobustExpansion
