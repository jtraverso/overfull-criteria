module

public import OverfullWork.ChenShanPairedCutRobustLift
public import OverfullWork.DirectedCleanReducedPartition
public import OverfullWork.PairedPartition

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

universe u v

private def symmetricDigraph {V : Type u} (G : SimpleGraph V) : Digraph V where
  Adj := G.Adj

private def symmetricSupport {V : Type u} (D : Digraph V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (D.Adj i j ∨ D.Adj j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem cut_neighbours_symmetric {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    DirectedRobustExpansion.inNeighbours (symmetricDigraph G) A v = neighboursIn G A v := by
  rw [DirectedRobustExpansion.inNeighbours, neighboursIn_eq_filter_card]
  congr 1
  ext w
  rw [Finset.mem_filter, Finset.mem_filter]
  change (w ∈ A ∧ G.Adj w v) ↔ (w ∈ A ∧ G.Adj v w)
  exact and_congr_right (fun _ => ⟨fun h => G.adj_symm h, fun h => G.adj_symm h⟩)

private theorem directed_robust_of_expandsInside {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ν τ : ℝ)
    (h : ExpandsInside G ν τ univ) :
    DirectedRobustExpansion.IsRealRobust (symmetricDigraph G) ν τ := by
  intro A hLower hUpper
  have hGrow := h A (subset_univ _) (by simpa only [card_univ] using hLower)
    (by simpa only [card_univ] using hUpper)
  have hEq : DirectedRobustExpansion.realNeighbourhood (symmetricDigraph G) ν A =
      robustNeighbourhoodIn G ν univ A := by
    ext v
    rw [DirectedRobustExpansion.realNeighbourhood, robustNeighbourhoodIn,
      Finset.mem_filter, Finset.mem_filter, card_univ, cut_neighbours_symmetric]
  rw [hEq]
  simpa only [card_univ] using hGrow

private theorem expandsInside_of_directed_robust {I : Type u} [Fintype I]
    (R : Digraph I) (ν τ : ℝ) (hLoop : ∀ i, ¬ R.Adj i i)
    (h : DirectedRobustExpansion.IsRealRobust R ν τ) :
    ExpandsInside (symmetricSupport R) ν τ univ := by
  intro S _ hLower hUpper
  have hGrow := h S (by simpa only [card_univ] using hLower) (by simpa only [card_univ] using hUpper)
  have hNeighbours (v : I) : DirectedRobustExpansion.inNeighbours R S v ≤
      neighboursIn (symmetricSupport R) S v := by
    rw [DirectedRobustExpansion.inNeighbours, neighboursIn_eq_filter_card]
    apply card_le_card
    intro x hx
    obtain ⟨hxS,hxR⟩ := mem_filter.mp hx
    have hNe : v ≠ x := fun e => hLoop v (e ▸ hxR)
    exact mem_filter.mpr ⟨hxS, hNe, Or.inr hxR⟩
  have hSub : DirectedRobustExpansion.realNeighbourhood R ν S ⊆
      robustNeighbourhoodIn (symmetricSupport R) ν univ S := by
    intro v hv
    obtain ⟨_, hv'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [card_univ]
      exact hv'.trans (by exact_mod_cast hNeighbours v)⟩
  simpa only [card_univ] using hGrow.trans (by exact_mod_cast card_le_card hSub)

private theorem exceptional_eq_uncovered {V I : Type u} [Fintype V] [Fintype I]
    (g : V → Option I) :
    DirectedClusterQuotient.exceptional g =
      (univ.biUnion (DirectedClusterQuotient.cluster g))ᶜ := by
  ext v
  simp only [DirectedClusterQuotient.exceptional, mem_filter, mem_univ, true_and, mem_compl,
    mem_biUnion, DirectedClusterQuotient.mem_cluster]
  cases g v <;> simp

private theorem symmetric_density_lower {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (d : ℝ) (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : d ≤ DirectedRegularPairs.density (symmetricDigraph G) X Y) :
    d*(X.card:ℝ)*(Y.card:ℝ) ≤ (KLOS.incidences G X Y:ℝ) := by
  rw [DirectedRegularPairs.density, DirectedRobustExpansion.incidences,
    show (∑ v ∈ Y, DirectedRobustExpansion.inNeighbours (symmetricDigraph G) X v) =
      KLOS.incidences G X Y by simp only [KLOS.incidences, cut_neighbours_symmetric]] at h
  have hX' : (0:ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hY' : (0:ℝ) < Y.card := by exact_mod_cast hY.card_pos
  simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hX' hY')).mp h

/-- Lemma 3.21. Given a robust expander and a prescribed pairing,
there is a balanced cut that splits every pair, keeps linear degree
toward both sides, and is robust in both directions. The expansion
margin is measured against the combined order of the two shores. -/
theorem exists_paired_robust_cut_with_degree_counts (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/8) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ {V : Type u} {P : Type v} [Fintype V] [Fintype P]
        (G : SimpleGraph V) [DecidableRel G.Adj] (pairing : (P × Bool) ≃ V),
        N ≤ Fintype.card V → ExpandsInside G ν τ univ →
        (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
        ∃ A : Finset V, A.card = Fintype.card P ∧ Aᶜ.card = Fintype.card P ∧
          (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
          (∀ v, α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G A v ∧
            α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G Aᶜ v ∧
            |(neighboursIn G A v:ℝ)-(G.degree v:ℝ)/2| < δ*Fintype.card V ∧
            |(neighboursIn G Aᶜ v:ℝ)-(G.degree v:ℝ)/2| < δ*Fintype.card V) ∧
          ExpandsAcross G η (4*τ) A Aᶜ ∧ ExpandsAcross G η (4*τ) Aᶜ A := by
  let γ := ν/2
  let θ := min (1/16:ℝ) (min (ν/8000) (α/12))
  let d := θ^4/8
  let ε := d/8
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγτ : γ ≤ τ := by dsimp [γ]; linarith only [hν,hντ]
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθCap : θ ≤ 1/16 := min_le_left _ _
  have hθν : θ ≤ ν/8000 := (min_le_right _ _).trans (min_le_left _ _)
  have hθα : θ ≤ α/12 := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdOne : d ≤ 1 := by
    have h := pow_le_pow_left₀ hθ.le (show θ ≤ 1 by linarith only [hθCap]) 4
    norm_num at h
    dsimp [d]; linarith only [h]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεCap : ε ≤ 1/2 := by dsimp [ε]; linarith only [hdOne]
  have hεSmall : d/16 ≤ θ := by
    have hPow : θ^3 ≤ 1 := pow_le_one₀ hθ.le (by linarith only [hθCap])
    have h := mul_le_mul_of_nonneg_left hPow hθ.le
    dsimp [d]
    nlinarith only [h,hθ]
  have hMargin : 2*(d/16)+ε+d < θ^4/2 := by
    dsimp [ε,d]
    linarith only [pow_pos hθ 4]
  let k := max 2 ⌈100/γ⌉₊
  obtain ⟨N₁,K,hReg⟩ := DirectedClusterQuotient.exists_robust_directed_regular_partition.{u}
    ν τ α θ ε (d/16) d k hν hτ hα hθ hθCap (by linarith only [hθν,hν])
    hθα hε hεCap (by positivity) hεSmall hd.le hMargin
  have hC : 4*θ ≤ γ/1000 := by dsimp [γ]; linarith only [hθν]
  refine ⟨(d/2)*γ^2/200, by positivity, ?_⟩
  intro δ hδ
  obtain ⟨N₂,hCut⟩ := exists_paired_robust_cut_from_regular_clusters_with_degree_counts
    α γ τ (4*θ) (d/2) δ (max 1 K) hδ hα hγ hγτ hτCap (by positivity) hC (by positivity)
    (by linarith only [hdOne]) (Nat.zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨max N₁ N₂, ?_⟩
  intro V P _ _ G _ pairing hn hRob hDegree
  have hDegreeIn (v : V) : DirectedRobustExpansion.inDegree (symmetricDigraph G) v = G.degree v := by
    rw [DirectedRobustExpansion.inDegree, cut_neighbours_symmetric, neighboursIn_eq_filter_card]
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [mem_neighborFinset]
  have hDegreeOut (v : V) : DirectedRobustExpansion.outDegree (symmetricDigraph G) v = G.degree v := by
    rw [DirectedRobustExpansion.outDegree, ← card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [Finset.mem_filter, mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨mem_univ _,h⟩⟩
  obtain ⟨I, inst, g, R, w, hw, hSize, hLower, hUpper, hExceptional, hLoop, hReduced, _, _, hPairs⟩ :=
    hReg (symmetricDigraph G) ((le_max_left _ _).trans hn)
      (directed_robust_of_expandsInside G ν τ hRob)
      (fun v => by rw [hDegreeIn]; exact hDegree v)
      (fun v => by rw [hDegreeOut]; exact hDegree v)
  let _ : Fintype I := inst
  let cluster := DirectedClusterQuotient.cluster g
  have hDensity {i j : I} (hij : R.Adj i j) (X : Finset V) (hX : X ⊆ cluster i)
      (Y : Finset V) (hY : Y ⊆ cluster j)
      (hXL : γ*(w:ℝ)/20 ≤ X.card) (hYL : γ*(w:ℝ)/20 ≤ Y.card) :
      (d/2)*(X.card:ℝ)*(Y.card:ℝ) ≤ (KLOS.incidences G X Y:ℝ) := by
    obtain ⟨hUniform,hCell⟩ := hPairs i j hij
    have hTol : 2*ε ≤ γ/20 := by
      change 2*(d/8) ≤ (ν/2)/20
      linarith only [hεSmall,hθν,hν]
    have hWeight : (0:ℝ) < γ*(w:ℝ)/20 := by positivity
    have hXPos : X.Nonempty := card_pos.mp (by exact_mod_cast hWeight.trans_le hXL)
    have hYPos : Y.Nonempty := card_pos.mp (by exact_mod_cast hWeight.trans_le hYL)
    have hSizeX : ((cluster i).card:ℝ)*(2*ε) ≤ X.card := by
      rw [hSize i]
      have h := mul_le_mul_of_nonneg_left hTol (Nat.cast_nonneg (α := ℝ) w)
      linarith only [h,hXL]
    have hSizeY : ((cluster j).card:ℝ)*(2*ε) ≤ Y.card := by
      rw [hSize j]
      have h := mul_le_mul_of_nonneg_left hTol (Nat.cast_nonneg (α := ℝ) w)
      linarith only [h,hYL]
    have h := DirectedRegularPairs.density_on_subcells (symmetricDigraph G) hUniform hCell hX hY hSizeX hSizeY
    apply symmetric_density_lower G X Y (d/2) hXPos hYPos
    dsimp [ε] at h
    linarith only [h,hd]
  apply hCut G (symmetricSupport R) pairing cluster w ((le_max_right _ _).trans hn)
    hLower (hUpper.trans (le_max_right _ _)) hw hSize
    (fun _ _ hij => DirectedClusterQuotient.clusters_disjoint g hij)
    (by rwa [← exceptional_eq_uncovered g]) hDegree
    (expandsInside_of_directed_robust R γ (2*τ) hLoop hReduced)
  intro i j hij X hX Y hY hXL hYL
  rcases hij.2 with hForward | hReverse
  · exact hDensity hForward X hX Y hY hXL hYL
  · have h := hDensity hReverse Y hY X hX hYL hXL
    rw [KLOS.incidences_comm G Y X] at h
    nlinarith only [h]

theorem exists_paired_robust_cut (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/8) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ {V : Type u} {P : Type v} [Fintype V] [Fintype P]
        (G : SimpleGraph V) [DecidableRel G.Adj] (pairing : (P × Bool) ≃ V),
        N ≤ Fintype.card V → ExpandsInside G ν τ univ →
        (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
        ∃ A : Finset V, A.card = Fintype.card P ∧ Aᶜ.card = Fintype.card P ∧
          (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
          (∀ v, α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G A v ∧
            α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G Aᶜ v) ∧
          ExpandsAcross G η (4*τ) A Aᶜ ∧ ExpandsAcross G η (4*τ) Aᶜ A := by
  obtain ⟨η,hη,hCut⟩ := exists_paired_robust_cut_with_degree_counts.{u,v} ν τ α hν hντ hτ hτCap hα
  obtain ⟨N,hCut⟩ := hCut 1 (by norm_num)
  refine ⟨η,hη,N,?_⟩
  intro V P _ _ G _ pairing hn hRob hMin
  obtain ⟨A,hA,hB,hPair,hDeg,hAB,hBA⟩ := hCut G pairing hn hRob hMin
  exact ⟨A,hA,hB,hPair,fun v => ⟨(hDeg v).1,(hDeg v).2.1⟩,hAB,hBA⟩

/-- A matching can prescribe some of the pairs in the robust cut.
The free vertices are paired before applying Lemma 3.21. -/
theorem exists_paired_robust_cut_extending (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/8) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (p : (Fin t × Bool) ↪ V),
      N ≤ Fintype.card V → Fintype.card V = 2*m → t ≤ m →
      ExpandsInside G ν τ univ → (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
      ∃ A : Finset V, A.card = m ∧ Aᶜ.card = m ∧
        (∀ i, p (i,false) ∈ A ↔ p (i,true) ∈ Aᶜ) ∧
        (∀ v, α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G A v ∧
          α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G Aᶜ v) ∧
        ExpandsAcross G η (4*τ) A Aᶜ ∧ ExpandsAcross G η (4*τ) Aᶜ A := by
  obtain ⟨η,hη,N,hCut⟩ := exists_paired_robust_cut.{u,0} ν τ α hν hντ hτ hτCap hα
  refine ⟨η,hη,N,?_⟩
  intro V _ G _ m t p hN hEven ht hRob hDegree
  obtain ⟨e,hExt⟩ := PairedPartition.exists_pairing_extending hEven ht p
  obtain ⟨A,hA,hB,hPair,hMin,hForward,hBackward⟩ := hCut G e hN hRob hDegree
  exact ⟨A,hA.trans (Fintype.card_fin _),hB.trans (Fintype.card_fin _),
    fun i => by simpa only [hExt] using hPair (Fin.castLE ht i),hMin,hForward,hBackward⟩

end OverfullWork.ChenShan
