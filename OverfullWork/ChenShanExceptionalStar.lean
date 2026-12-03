module

public import OverfullWork.ChenShanClusterReplacement
public import OverfullWork.ChenShanClusterResidualLocalization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies KLOS
open scoped Classical symmDiff

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Each ordinary core gets its own label. Exceptional vertices are
singletons in the whole-core cut tests. -/
noncomputable def exceptionalStarCoreLabel (U : I → Finset V) (v : V) : Option I :=
  if h : ∃ i, v ∈ U i then some h.choose else none

omit [Fintype V] in
theorem exceptional_star_core_label_eq (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) {v : V} (hv : v ∈ U i) :
    exceptionalStarCoreLabel U v = some i := by
  have h : ∃ j, v ∈ U j := ⟨i,hv⟩
  simp only [exceptionalStarCoreLabel,dite_eq_left h,Option.some.injEq]
  by_contra hn
  exact Finset.disjoint_left.mp (hDis hn) h.choose_spec hv

theorem exceptional_star_core_label_none (U : I → Finset V) (v : V) :
    exceptionalStarCoreLabel U v = none ↔ v ∈ ((univ.biUnion U)ᶜ : Finset V) := by
  by_cases h : ∃ i, v ∈ U i <;> simp [exceptionalStarCoreLabel,h]

/-- No cut test separates two vertices of one core. -/
theorem exceptional_star_test_whole (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (Y : Finset V) (hY : Y ∈ clusterCutTests (exceptionalStarCoreLabel U))
    (i : I) (x y : V) (hx : x ∈ U i) (hy : y ∈ U i) : x ∈ Y ↔ y ∈ Y := by
  obtain ⟨⟨A,B⟩,hAB,rfl⟩ := mem_image.mp hY
  have hB := mem_powerset.mp (mem_product.mp hAB).2
  have hNot (v : V) (hv : v ∈ U i) : v ∉ B := by
    intro hb
    have he := (mem_filter.mp (hB hb)).2
    rw [exceptional_star_core_label_eq U hDis i hv] at he
    exact Option.some_ne_none _ he
  simp [clusterCutUnion,exceptional_star_core_label_eq U hDis i hx,
    exceptional_star_core_label_eq U hDis i hy,hNot x hx,hNot y hy]

set_option maxHeartbeats 950000 in
/-- When each exceptional vertex is tested separately, localization
alone places an odd cut among the tested cuts or their one-vertex changes. -/
theorem exceptional_star_odd_cut_is_test (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (X : Finset V) (hOdd : Odd X.card)
    (hNear : (∑ i, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1) :
    X ∈ clusterCutTests (exceptionalStarCoreLabel U) ∨
      ∃ Y ∈ clusterCutTests (exceptionalStarCoreLabel U),
        Even Y.card ∧ ∃ v ∈ univ.biUnion U, X = toggleCutVertex Y v := by
  let label := exceptionalStarCoreLabel U
  let A := univ.filter (fun i => coreMajorityIn (U i) X)
  let B := X.filter (fun v => label v = none)
  let Y := clusterCutUnion label A B
  have hY : Y ∈ clusterCutTests label := by
    refine mem_image.mpr ⟨(A,B),mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩,rfl⟩
    exact mem_powerset.mpr (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
  have hMarked (v : V) (hv : label v = none) : v ∈ Y ↔ v ∈ X := by
    simp [Y,clusterCutUnion,B,hv]
  have hCore (i : I) (v : V) (hv : v ∈ U i) : v ∈ Y ↔ coreMajorityIn (U i) X := by
    have he : label v = some i := exceptional_star_core_label_eq U hDis i hv
    simp [Y,clusterCutUnion,A,B,he]
  let W := X ∆ Y
  have hSub : W ⊆ univ.biUnion (fun i => coreMinority (U i) X) := by
    intro v hv
    have hIn : v ∈ univ.biUnion U := by
      by_contra hn
      have he : label v = none := (exceptional_star_core_label_none U v).mpr (mem_compl.mpr hn)
      have he' := hMarked v he
      change v ∈ X ∆ Y at hv
      rw [mem_symmDiff] at hv
      tauto
    obtain ⟨i,hi,hvU⟩ := mem_biUnion.mp hIn
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    change v ∈ X ∆ Y at hv
    by_cases hm : coreMajorityIn (U i) X
    · have hvY := (hCore i v hvU).mpr hm
      simp [mem_symmDiff,hvY] at hv
      simp [coreMinority,hm,hvU,hv]
    · have hvY : v ∉ Y := fun h => hm ((hCore i v hvU).mp h)
      simp [mem_symmDiff,hvY] at hv
      simp [coreMinority,hm,hvU,hv]
  have hCount : W.card ≤ 1 := calc
    _ ≤ (univ.biUnion (fun i => coreMinority (U i) X)).card := card_le_card hSub
    _ ≤ ∑ i, (coreMinority (U i) X).card := card_biUnion_le
    _ ≤ 1 := by simpa only [core_minority_card] using hNear
  have hXY : Y ∆ W = X := by
    ext v
    simp only [W,mem_symmDiff]
    tauto
  by_cases hEmpty : W.card = 0
  · have hEq : Y = X := by
      rw [card_eq_zero.mp hEmpty] at hXY
      have hId : Y ∆ (∅ : Finset V) = Y := by
        ext w
        simp [mem_symmDiff]
      exact hId.symm.trans hXY
    exact Or.inl (hEq ▸ hY)
  · obtain ⟨v,hv⟩ := card_eq_one.mp (show W.card = 1 by omega)
    have hFlip : toggleCutVertex Y v = Y ∆ ({v} : Finset V) := by
      ext w
      by_cases hvY : v ∈ Y <;> by_cases he : w = v <;>
        simp [toggleCutVertex,hvY,he,mem_symmDiff]
    have hEq : X = toggleCutVertex Y v := by rw [hFlip,← hv,hXY]
    have hvMinor := hSub (show v ∈ W by simp [hv])
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hvMinor
    have hvCore : v ∈ U i := by
      unfold coreMinority at hvi
      split at hvi
      · exact sdiff_subset hvi
      · exact inter_subset_left hvi
    refine Or.inr ⟨Y,hY,?_,v,mem_biUnion.mpr ⟨i,hi,hvCore⟩,hEq⟩
    by_contra! hNot
    have ho := Nat.not_even_iff_odd.mp hNot
    rw [hEq,toggleCutVertex] at hOdd
    by_cases hvY : v ∈ Y
    · rw [ite_eq_left hvY,card_erase_of_mem hvY,Nat.odd_iff] at hOdd
      rw [Nat.odd_iff] at ho
      omega
    · rw [ite_eq_right hvY,card_insert_of_notMem hvY,Nat.odd_iff] at hOdd
      rw [Nat.odd_iff] at ho
      omega

/-- With all cores in one group, the protected edges of a perfect
matching are charged only to exceptional vertices. -/
theorem exceptional_star_compression_boundary (M : SimpleGraph V) (Z : Finset V)
    (hM : ∀ v, ∃! w, M.Adj v w) :
    (sampledClusterBoundary M (fun v => if v ∈ Z then none else some ())).edgeFinset.card ≤ Z.card := by
  let group (v : V) : Option Unit := if v ∈ Z then none else some ()
  let B := Z.biUnion (fun v => M.incidenceFinset v)
  have hSub : (sampledClusterBoundary M group).edgeFinset ⊆ B := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy := (mem_edgeSet (G := sampledClusterBoundary M group)).mp (mem_edgeFinset.mp he)
      have hMxy := (mem_edgeSet (G := M)).mpr hxy.1
      by_cases hx : x ∈ Z
      · exact mem_biUnion.mpr ⟨x,hx,mem_incidenceFinset.mpr ⟨hMxy,by simp⟩⟩
      by_cases hy : y ∈ Z
      · exact mem_biUnion.mpr ⟨y,hy,mem_incidenceFinset.mpr ⟨hMxy,by simp⟩⟩
      have hBoundary : clusterBoundaryPair group x y := hxy.2
      simp [clusterBoundaryPair,group,hx,hy] at hBoundary
  calc
    _ ≤ B.card := card_le_card hSub
    _ ≤ ∑ v ∈ Z, (M.incidenceFinset v).card := card_biUnion_le
    _ = Z.card := by simp [card_incidenceFinset_eq_degree,degree_one_of_unique_adjacency M hM]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 1800 in
/-- Lemma 5.25 with explicit cut-localization margins and a supplied
core completion. The completion may carry a reserve invariant into
the next round. -/
theorem lemma525_with_core_completion [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (h a t : ℕ) (ν ν' τ : ℝ)
    (hI : Fintype.card I ≤ 4) (hh : 1 < h) (ha : 10 * a ≤ h - 1)
    (hν : ν' ≤ ν) (hν' : 0 ≤ ν') (hτ : τ ≤ 1 / 2)
    (hReg : (ofSimpleGraph G).IsRegularOfDegree h) (hNo : (ofSimpleGraph G).NoOddOverfull h)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hMin : ∀ i v, h - a ≤ (G.induce (U i : Set V)).degree v)
    (hExp : ∀ i, ExpandsInside (G.induce (U i : Set V)) ν τ univ)
    (hSlack : ∀ i, 1 ≤ (ν - ν') * (U i).card)
    (hRange : ∀ i, τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10)
    (hScale : ∀ i, ((h - 1 : ℕ) : ℝ) < (ν' * (U i).card)^2)
    (v : V) (hv : ∀ i, v ∉ U i) (P : Sym2 V → Prop) (hStar : ∀ e, P e → v ∈ e)
    (hSize : 11 * 2^(t+4) < (G.edgeFinset.filter P).card)
    (Good : MultiGraph V → Prop)
    (hComplete : ClusterCoreCompletion (ofSimpleGraph G) U (t + t + (Fintype.card I - 1)) Good) :
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ w, ∃! u, N.Adj w u) ∧
      (N.edgeFinset.filter P).Nonempty ∧
      let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph N)
      L.IsRegularOfDegree (h - 1) ∧ L.NoOddOverfull (h - 1) ∧ Good L := by
  let g := ofSimpleGraph G
  let Z : Finset V := (univ.biUnion U)ᶜ
  let T := clusterCutTests (exceptionalStarCoreLabel U)
  have hLabels : (univ.filter (fun v => exceptionalStarCoreLabel U v = none)) = Z := by
    ext x
    simp [Z,exceptional_star_core_label_none]
  have hT : T.card ≤ 2^(t+4) := by
    refine (cluster_cut_tests_card (exceptionalStarCoreLabel U)).trans ?_
    rw [hLabels]
    have hZ : Z.card ≤ t := hExc
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMass : (∑ e ∈ univ.filter P, (g.mult e : ℝ)) = (G.edgeFinset.filter P).card := by
    have hFilter : (univ.filter P).filter (fun e => e ∈ G.edgeSet) = G.edgeFinset.filter P := by
      ext e
      simp [mem_edgeFinset,and_comm]
    calc
      _ = ∑ _e ∈ (univ.filter P).filter (fun e => e ∈ G.edgeSet), (1 : ℝ) := by
        simp only [sum_filter]
        apply sum_congr rfl
        intro e _
        by_cases he : e ∈ G.edgeSet <;> simp [g,ofSimpleGraph,he]
      _ = _ := by rw [hFilter]; simp
  have hBudget : 11 * (T.card : ℝ) < ∑ e ∈ univ.filter P, (g.mult e : ℝ) := by
    rw [hMass]
    exact_mod_cast (Nat.mul_le_mul_left 11 hT |>.trans_lt hSize)
  have hOdd (X : Finset V) (hX : Odd X.card) : h ≤ g.cutSize X :=
    le_of_not_gt (fun hBad => (not_lt_of_ge (hNo X hX))
      ((g.odd_overfull_iff_small_cut hReg X hX).mpr hBad))
  obtain ⟨M,hM,hMS,hHit,hSafe⟩ :=
    exists_matching_hits_star_preserves_cut_tests g h (by omega) hReg hOdd T P v hStar hBudget
  have hMG : M ≤ G := by
    intro x y hxy
    have he := hMS s(x,y)
    by_contra hn
    simp [g,ofSimpleGraph,mem_edgeSet,hxy,hn] at he
  let group (v : V) : Option Unit := if v ∈ Z then none else some ()
  have hGrou (i : I) (x : V) (hx : x ∈ U i) : group x = some () := by
    have hx' : x ∉ Z := fun hh => (mem_compl.mp hh) (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
    simp [group,hx']
  have hMB := (exceptional_star_compression_boundary M Z hM).trans hExc
  obtain ⟨N,hNG,hN,_,hExcKeep,_,hGood,hExterior⟩ :=
    exists_replacement_matching_with_core_completion G M group U (fun _ => ()) t t Good
      hDis hGrou (hMG.trans (le_completeOrdinaryCores G _)) hM hMB hExc hComplete
  have hHit' : (N.edgeFinset.filter P).Nonempty := by
    obtain ⟨e,he⟩ := hHit
    obtain ⟨heM,heP⟩ := mem_filter.mp he
    have he := hStar e heP
    rw [← endpoints_eq e,Sym2.mem_iff] at he
    have heN := hExcKeep e (mem_edgeFinset.mp heM) (he.elim
      (fun hx => Or.inl (fun i => hx ▸ hv i)) (fun hy => Or.inr (fun i => hy ▸ hv i)))
    exact ⟨e,mem_filter.mpr ⟨mem_edgeFinset.mpr heN,heP⟩⟩
  have hNS (e : Sym2 V) : (ofSimpleGraph N).mult e ≤ g.mult e := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      change (if N.Adj x y then 1 else 0) ≤ (if G.Adj x y then 1 else 0)
      by_cases hxy : N.Adj x y
      · simp [hxy,hNG hxy]
      · simp [hxy]
  have hRegN : (ofSimpleGraph N).IsRegularOfDegree 1 := fun x =>
    (degree_ofSimpleGraph N x).trans (degree_one_of_unique_adjacency N hN x)
  have hRegM : (ofSimpleGraph M).IsRegularOfDegree 1 := fun x =>
    (degree_ofSimpleGraph M x).trans (degree_one_of_unique_adjacency M hM x)
  let L := g.subtractCopies (ofSimpleGraph N)
  have hRegL : L.IsRegularOfDegree (h - 1) := regular_subtract _ _ hNS hReg hRegN
  refine ⟨N,hNG,hN,hHit',hRegL,?_,hGood⟩
  intro X ho
  by_contra! hBad
  have hFail := ((L.odd_overfull_iff_small_cut hRegL X ho).mp hBad)
  have hNear := cluster_residual_cut_localization G N univ U
    (fun v => (degree_one_of_unique_adjacency N hN v).le)
    (fun i _ j _ hij => hDis hij) h a hh ha ν ν' τ hν hν' hτ
    (fun i _ => hMin i) (fun i _ => hExp i) (fun i _ => hSlack i) (fun i _ => hRange i)
    (fun i _ => hScale i) X hFail.le
  have hCross (Y : Finset V) (hY : Y ∈ T) :=
    matching_cut_counts_le_after_compression (ofSimpleGraph M) (ofSimpleGraph N) hRegM hRegN Y
      (fun x hx y hy => by
        have hout (i : I) : ¬ (x ∈ U i ∧ y ∈ U i) :=
          fun hxy => hy ((exceptional_star_test_whole U hDis Y hY i x y hxy.1 hxy.2).mp hx)
        change (if N.Adj x y then 1 else 0) ≤ (if M.Adj x y then 1 else 0)
        by_cases hxy : N.Adj x y
        · simp [hxy,hExterior x y hout hxy]
        · simp [hxy])
  have hLift (hLe : (ofSimpleGraph N).cutSize X ≤ (ofSimpleGraph M).cutSize X) :
      (g.subtractCopies (ofSimpleGraph M)).cutSize X < h - 1 := by
    have hB := (matchingCutFailure_iff_subtract g N h (by omega) hNS X).mpr hFail
    apply (matchingCutFailure_iff_subtract g M h (by omega) hMS X).mp
    unfold matchingCutFailure at hB ⊢
    omega
  rcases exceptional_star_odd_cut_is_test U hDis X ho hNear with hX | ⟨Y,hY,hEven,w,_,rfl⟩
  · exact (not_lt_of_ge ((hSafe X hX).1 ho)) (hLift (hCross X hX).1)
  · exact (not_lt_of_ge ((hSafe Y hY).2 hEven w)) (hLift ((hCross Y hY).2 w))

end OverfullWork.ChenShan
