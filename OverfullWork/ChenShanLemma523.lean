module

public import OverfullWork.ChenShanClusterResidualLocalization
public import OverfullWork.ChenShanClusterSamplingBudget

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies KLOS
open scoped Classical

variable {V I J : Type*} [Fintype V] [Fintype I]

set_option maxHeartbeats 900000 in
/-- Count the neighbours inside the cores of one cluster by
subtracting the other groups and the exceptional vertices. -/
theorem cluster_degree_le_core_neighbors_add_boundary
    (G : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
    (hGroup : ∀ i v, v ∈ U i → group v = some (index i)) (j : J) (v : V) :
    G.degree v ≤ (G.neighborSet v ∩ ⋃ i : {i : I // index i = j}, (U i.val : Set V)).ncard +
      (∑ w ∈ univ.filter (fun w => group w ≠ some j), (ofSimpleGraph G).mult s(v,w)) +
      ((univ.biUnion U)ᶜ : Finset V).card := by
  let Z : Finset V := (univ.biUnion U)ᶜ
  let B := (G.neighborFinset v).filter (fun w => group w ≠ some j)
  let C := (G.neighborFinset v).filter (fun w => ∃ i : {i : I // index i = j}, w ∈ U i.val)
  have hCover : G.neighborFinset v ⊆ C ∪ B ∪ Z := by
    intro w hw
    by_cases hz : w ∈ Z
    · exact mem_union_right _ hz
    apply mem_union_left
    by_cases hb : group w ≠ some j
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hb⟩)
    apply mem_union_left
    have hu : w ∈ univ.biUnion U := by simpa [Z] using hz
    obtain ⟨i,_,hwU⟩ := mem_biUnion.mp hu
    have hi : index i = j := Option.some.inj ((hGroup i w hwU).symm.trans (not_not.mp hb))
    exact mem_filter.mpr ⟨hw,⟨⟨i,hi⟩,hwU⟩⟩
  have hB : B.card = ∑ w ∈ univ.filter (fun w => group w ≠ some j), (ofSimpleGraph G).mult s(v,w) := by
    let T := univ.filter (fun w => group w ≠ some j)
    have hFilter : B = T.filter (G.Adj v) := by
      ext w
      simp [B,T,mem_neighborFinset,and_comm]
    rw [hFilter,card_eq_sum_ones,sum_filter]
    refine sum_congr rfl (fun w _ => ?_)
    simp [ofSimpleGraph,mem_edgeSet]
  have hC : (C : Set V) = G.neighborSet v ∩ ⋃ i : {i : I // index i = j}, (U i.val : Set V) := by
    ext w
    simp only [C,mem_coe,mem_filter,mem_neighborFinset,Set.mem_inter_iff,mem_neighborSet,
      Set.mem_iUnion]
  calc
    _ = (G.neighborFinset v).card := (card_neighborFinset_eq_degree G v).symm
    _ ≤ (C ∪ B ∪ Z).card := card_le_card hCover
    _ ≤ C.card + B.card + Z.card := (card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    _ = _ := by rw [hB,← Set.ncard_coe_finset C,hC]

set_option maxHeartbeats 1800000 in
/-- The sampling and odd-cut argument of Lemma 5.23 applies to a
core completion that keeps a residual invariant for the next round. -/
theorem lemma523_with_core_completion {V I J : Type*}
    [Fintype V] [Fintype I] [Nonempty I] [Fintype J]
    (G R : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
    (h k₀ a t t₀ : ℕ) (ν τ : ℝ) (hν : 0 < ν) (hτ : τ ≤ 1 / 2)
    (Good : MultiGraph V → Prop) :
    let q₀ := 4096 * (t₀ + 6)
    let b₀ := 2 * (t + t₀ + q₀ + 30)
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
    44 * 2^(t₀ + 4) < h → h ≤ k₀ → k₀ ≤ 1024 * h →
    10 * a ≤ h - 1 → 10 * b₀ ≤ h →
    (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
    (univ.filter fun v => group v = none).card ≤ t₀ →
    (G.edgeFinset.filter fun e =>
      group (endpoints e).1 ≠ none ∧ group (endpoints e).2 ≠ none ∧
        group (endpoints e).1 ≠ group (endpoints e).2).card ≤ 6 * k₀ →
    R ≤ G → (∀ v, R.degree v ≤ 1) →
    (∀ x y, R.Adj x y → group x = group y) →
    (∀ x y, R.Adj x y → (x ∉ univ.biUnion U ↔ y ∈ univ.biUnion U)) →
    (Pairwise fun i j => Disjoint (U i) (U j)) →
    (∀ i v, v ∈ U i → group v = some (index i)) →
    ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
    (∀ v, group v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => group w ≠ group v), (ofSimpleGraph G).mult s(v,w)) ≤ h) →
    (∀ X : Finset V, Odd X.card → (ofSimpleGraph G).cutSize X ≤ h + b₀ →
      ∀ i j, index i = index j → (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X)) →
    (∀ i, 2 * t + 4 + 2 * q₀ < (U i).card ∧
      (∀ v, h - a ≤ (G.induce (U i : Set V)).degree v) ∧
      ExpandsInside (G.induce (U i : Set V)) ν τ univ ∧
      τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10 ∧
      (h : ℝ) + b₀ < (ν / 2 * (U i).card)^2) →
    ClusterCoreCompletion (ofSimpleGraph G) U (q₀ + t + (Fintype.card I - 1)) Good →
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
      (R.edgeFinset \ N.edgeFinset).card ≤ 2 * q₀ + 4 * 135720 ∧
      let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph N)
      Good L ∧ L.IsRegularOfDegree (h - 1) ∧ L.NoOddOverfull (h - 1) := by
  intro q₀ b₀ hI hJ hLarge hDegree hReserve ha hb hReg hNo hMarks hInter hRG hR
    hRGroup hAcross hDis hGroup hExc hBoundary hAgree hCore hComplete
  obtain ⟨M,hM,hMG,hFrozen,hSafe⟩ :=
    exists_cluster_sample_with_paper_budget G group h k₀ t₀ hLarge hDegree hReserve hJ hReg hNo hMarks hInter
  have hNbr (j : J) (v : V) (hv : group v = some j) :
      2 * t + 4 + 2 * q₀ <
        (G.neighborSet v ∩ ⋃ i : {i : I // index i = j}, (U i.val : Set V)).ncard := by
    have hCount := cluster_degree_le_core_neighbors_add_boundary G group U index hGroup j v
    have hOut := hBoundary v (by simp [hv])
    rw [hv] at hOut
    have hDeg : G.degree v = h := (degree_ofSimpleGraph G v).symm.trans (hReg v)
    omega
  obtain ⟨N,hNG,hN,hKeep,hLost,hExterior,hGood⟩ :=
    exists_cluster_replacement_with_core_completion G M R group U index q₀ t Good hI hJ hMG hRG
      hM hR hRGroup hAcross hDis hGroup hFrozen hExc (fun i => (hCore i).1)
      (fun j v hv _ => hNbr j v hv) hComplete
  have hOne : 1 < h := by
    have hPow : 0 < (2 : ℕ)^(t₀+4) := by positivity
    omega
  have hMinorDis (i : I) (_ : i ∈ univ) (j : I) (_ : j ∈ univ) (hne : i ≠ j) :
      Disjoint (U i) (U j) := hDis hne
  have hMin (i : I) := (hCore i).2.1
  have hExp (i : I) := (hCore i).2.2.1
  have hRange (i : I) := (hCore i).2.2.2.1
  have hScale (i : I) := (hCore i).2.2.2.2
  have hLocal (X : Finset V) (hX : (ofSimpleGraph G).cutSize X ≤ h + b₀) :
      (∑ i : I, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1 := by
    refine ordinary_core_cut_localization (ofSimpleGraph G) univ U (fun i => G.induce (U i : Set V))
      hMinorDis ?_ h a b₀ (by omega) (by omega) hb ν τ hν.le hτ
      (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) X hX
    · intro i _ x y hxy
      change 0 < (if s(x.val,y.val) ∈ G.edgeSet then 1 else 0)
      have he : s(x.val,y.val) ∈ G.edgeSet := (mem_edgeSet (G := G)).mpr hxy
      simp [he]
    · intro v
      convert hMin i v using 2
    · convert hExp i using 1
    · have hh : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
      linarith only [hh,hRange i]
    · have hm : ν / 2 * ((U i).card : ℝ) ≤ ν * (U i).card :=
        mul_le_mul_of_nonneg_right (by linarith only [hν]) (Nat.cast_nonneg _)
      exact (hScale i).trans_le (pow_le_pow_left₀ (by positivity) hm 2)
  have hLocalResidual (X : Finset V)
      (hX : ((ofSimpleGraph G).subtractCopies (ofSimpleGraph N)).cutSize X < h - 1) :
      (∑ i : I, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1 := by
    refine cluster_residual_cut_localization G N univ U
      (fun v => (degree_one_of_unique_adjacency N hN v).le) hMinorDis h a hOne ha
      ν (ν/2) τ (by linarith only [hν]) (by positivity) hτ
      (fun i _ => hMin i) (fun i _ => hExp i) (fun i _ => ?_) (fun i _ => hRange i)
      (fun i _ => ?_) X hX.le
    · have hTwo : (2 : ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
      have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
      by_contra! hBad
      have hνn : 0 ≤ ν/2 * ((U i).card : ℝ) := by positivity
      have hh : ν/2 * ((U i).card : ℝ) ≤ 1 := by linarith only [hBad]
      have hs := pow_le_pow_left₀ hνn hh 2
      linarith only [hs,hTwo,hb0,hScale i]
    · have hh : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
      have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
      linarith only [hh,hb0,hScale i]
  refine ⟨N,hNG,hN,hLost,hGood,cluster_residual_no_odd_overfull_of_boundary_agreement G M N h b₀ t (by omega)
    hReg hb (by omega) group univ U index (fun i _ => hGroup i) hExc hBoundary
    (fun X _ => hLocal X) (fun X ho hc i _ j _ => hAgree X ho hc i j)
    (fun X _ => hLocalResidual X) (by omega) hM hN hMG hNG hKeep hSafe⟩


set_option maxHeartbeats 1800000 in
/-- Lemma 5.23 with explicit margins for the common sampling,
localization and adaptive-completion parameters. -/
theorem lemma523_with_explicit_margins (α γ ν τ σ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (n₀ : ℕ), 0 < ε ∧
    ∀ {V I J : Type*} [Fintype V] [Fintype I] [Nonempty I] [Fintype J]
      (G R : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
      (h k₀ a t t₀ : ℕ) (Δ : I → ℝ),
    let q₀ := 4096 * (t₀ + 6)
    let b₀ := 2 * (t + t₀ + q₀ + 30)
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
    44 * 2^(t₀ + 4) < h → h ≤ k₀ → k₀ ≤ 1024 * h →
    10 * a ≤ h - 1 → 10 * b₀ ≤ h →
    (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
    (univ.filter fun v => group v = none).card ≤ t₀ →
    (G.edgeFinset.filter fun e =>
      group (endpoints e).1 ≠ none ∧ group (endpoints e).2 ≠ none ∧
        group (endpoints e).1 ≠ group (endpoints e).2).card ≤ 6 * k₀ →
    R ≤ G → (∀ v, R.degree v ≤ 1) →
    (∀ x y, R.Adj x y → group x = group y) →
    (∀ x y, R.Adj x y → (x ∉ univ.biUnion U ↔ y ∈ univ.biUnion U)) →
    (Pairwise fun i j => Disjoint (U i) (U j)) →
    (∀ i v, v ∈ U i → group v = some (index i)) →
    ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
    (∀ v, group v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => group w ≠ group v), (ofSimpleGraph G).mult s(v,w)) ≤ h) →
    (∀ X : Finset V, Odd X.card → (ofSimpleGraph G).cutSize X ≤ h + b₀ →
      ∀ i j, index i = index j → (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X)) →
    (∀ i, 2 * t + 4 + 2 * q₀ < (U i).card ∧
      n₀ ≤ (U i).card ∧ α * ((U i).card : ℝ) ≤ Δ i ∧ 1 ≤ Δ i - γ * (U i).card ∧
      (∀ v : ↥(U i), |((G.induce (U i : Set V)).degree v : ℝ) - Δ i| ≤ ε * (U i).card) ∧
      ExpandsInside (G.induce (U i : Set V)) ν τ univ ∧
      (2 * (q₀ + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * (U i).card ∧
      1 ≤ ε * (U i).card ∧
      (∀ v, h - a ≤ (G.induce (U i : Set V)).degree v) ∧
      τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10 ∧
      (h : ℝ) + b₀ < (ν / 2 * (U i).card)^2) →
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
      (R.edgeFinset \ N.edgeFinset).card ≤ 2 * q₀ + 4 * 135720 ∧
      let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph N)
      L.IsRegularOfDegree (h - 1) ∧ L.NoOddOverfull (h - 1) := by
  obtain ⟨ε,n₀,hε,hCompletion⟩ := exists_static_cluster_core_completion
    α γ ν τ σ hα hαOne hγ hν hντ hτ hσ
  refine ⟨ε,n₀,hε,?_⟩
  intro V I J _ _ _ _ G R group U index h k₀ a t t₀ Δ q₀ b₀ hI hJ hLarge hDegree hReserve ha hb
    hReg hNo hMarks hInter hRG hR hRGroup hAcross hDis hGroup hExc hBoundary hAgree hCore
  have hτHalf : τ ≤ 1 / 2 := by linarith only [hτ,hαOne]
  have hComplete : ClusterCoreCompletion (ofSimpleGraph G) U (q₀ + t + (Fintype.card I - 1))
      (fun _ => True) := by
    refine hCompletion G U (q₀ + t + (Fintype.card I - 1)) Δ hDis (fun i => ?_)
    obtain ⟨_,hn,hd,hr,hDegrees,hExp,hSize,hLoad,_,_,_⟩ := hCore i
    exact ⟨hn,hd,hr,hDegrees,hExp,hSize,hLoad⟩
  obtain ⟨N,hNG,hN,hLoss,_,hRegular,hNoOdd⟩ :=
    lemma523_with_core_completion G R group U index h k₀ a t t₀ ν τ hν hτHalf (fun _ => True)
      hI hJ hLarge hDegree hReserve ha hb hReg hNo hMarks hInter hRG hR hRGroup hAcross hDis
      hGroup hExc hBoundary hAgree (fun i => by
        obtain ⟨hOrder,_,_,_,_,hExp,_,_,hMin,hRange,hScale⟩ := hCore i
        exact ⟨hOrder,hMin,hExp,hRange,hScale⟩) hComplete
  exact ⟨N,hNG,hN,hLoss,hRegular,hNoOdd⟩

end OverfullWork.ChenShan
