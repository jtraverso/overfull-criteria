module

public import OverfullWork.ChenShanClusterReplacement

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Edge deletion spends at most its maximum degree in the robust
neighbour threshold, without changing the interval of tested set sizes. -/
theorem expandsInside_sdiff_same_range [DecidableEq V] (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (ν ν' τ : ℝ) (d : ℕ)
    (hν : ν' ≤ ν) (hSlack : (d : ℝ) ≤ (ν - ν') * Fintype.card V)
    (hF : ∀ v, F.degree v ≤ d) (hExpand : ExpandsInside G ν τ univ) :
    ExpandsInside (G \ F) ν' τ univ := by
  intro S hS hLower hUpper
  have hSub : robustNeighbourhoodIn G ν univ S ⊆ robustNeighbourhoodIn (G \ F) ν' univ S := by
    intro v hv
    have hn := (mem_filter.mp hv).2
    have hd : (F.degree v : ℝ) ≤ d := by exact_mod_cast hF v
    have hl : (neighboursIn G S v : ℝ) ≤ neighboursIn (G \ F) S v + F.degree v := by
      exact_mod_cast RobustExpansion.neighboursIn_le_sdiff_add_degree G F S v
    simp only [card_univ] at hn
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [card_univ]
    linarith only [hn,hl,hd,hSlack]
  have hCard : ((robustNeighbourhoodIn G ν univ S).card : ℝ) ≤
      (robustNeighbourhoodIn (G \ F) ν' univ S).card := by exact_mod_cast card_le_card hSub
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _)) _).trans
    ((hExpand S hS hLower hUpper).trans hCard)

omit [Fintype V] in
private theorem residual_supportGraph (G M : SimpleGraph V) :
    ((ofSimpleGraph G).subtractCopies (ofSimpleGraph M)).supportGraph = G \ M := by
  ext x y
  change 0 < (if s(x,y) ∈ G.edgeSet then 1 else 0) - (if s(x,y) ∈ M.edgeSet then 1 else 0) ↔
    G.Adj x y ∧ ¬ M.Adj x y
  by_cases hG : G.Adj x y <;> by_cases hM : M.Adj x y <;> simp [mem_edgeSet,hG,hM]

private theorem induced_matching_degree_le_one (M : SimpleGraph V) (U : Finset V)
    (hM : ∀ v, M.degree v ≤ 1) (v : ↥U) : (M.induce (U : Set V)).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  apply card_le_one_iff.mpr
  intro x y hx hy
  apply Subtype.ext
  have h : ∀ {x y}, x ∈ M.neighborFinset v.val → y ∈ M.neighborFinset v.val → x = y :=
    card_le_one_iff.mp (show (M.neighborFinset v.val).card ≤ 1 by
      rw [card_neighborFinset_eq_degree]; exact hM v.val)
  exact h ((mem_neighborFinset M _ _).mpr ((mem_neighborFinset (M.induce (U : Set V)) v x).mp hx))
    ((mem_neighborFinset M _ _).mpr ((mem_neighborFinset (M.induce (U : Set V)) v y).mp hy))

set_option maxHeartbeats 1000000 in
/-- The residual uses the same core vertex sets. A matching deletion
reduces the minimum core degree by at most one and preserves the
expansion range needed by Lemma 3.17. -/
theorem cluster_residual_cut_localization {I : Type*}
    (G M : SimpleGraph V) (cores : Finset I) (U : I → Finset V)
    (hM : ∀ v, M.degree v ≤ 1)
    (hDis : ∀ i ∈ cores, ∀ j ∈ cores, i ≠ j → Disjoint (U i) (U j))
    (h a : ℕ) (hh : 1 < h) (ha : 10 * a ≤ h - 1)
    (ν ν' τ : ℝ) (hν : ν' ≤ ν) (hν' : 0 ≤ ν') (hτ : τ ≤ 1 / 2)
    (hMin : ∀ i ∈ cores, ∀ v, h - a ≤ (G.induce (U i : Set V)).degree v)
    (hExp : ∀ i ∈ cores, ExpandsInside (G.induce (U i : Set V)) ν τ univ)
    (hSlack : ∀ i ∈ cores, 1 ≤ (ν - ν') * (U i).card)
    (hRange : ∀ i ∈ cores, τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10)
    (hScale : ∀ i ∈ cores, ((h - 1 : ℕ) : ℝ) < (ν' * (U i).card)^2)
    (X : Finset V) (hCut : ((ofSimpleGraph G).subtractCopies (ofSimpleGraph M)).cutSize X ≤ h - 1) :
    (∑ i ∈ cores, min (ordinaryCoreShore (U i) X).card (ordinaryCoreShore (U i) X)ᶜ.card) ≤ 1 := by
  let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph M)
  let P (i : I) := G.induce (U i : Set V)
  let F (i : I) := M.induce (U i : Set V)
  let Q (i : I) := P i \ F i
  have hQ (i : I) : Q i ≤ L.supportGraph.induce (U i : Set V) := by
    rw [show L.supportGraph = G \ M from residual_supportGraph G M]
    exact fun _ _ h => h
  have hDeg (i : I) (hi : i ∈ cores) (v : ↥(U i)) : h - 1 - a ≤ (Q i).degree v := by
    have hF := induced_matching_degree_le_one M (U i) hM v
    have hD := hMin i hi v
    have hLoss := RobustExpansion.neighboursIn_le_sdiff_add_degree (P i) (F i) univ v
    have hAll (K : SimpleGraph ↥(U i)) [DecidableRel K.Adj] : neighboursIn K univ v = K.degree v := by
      rw [RobustExpansion.neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    rw [hAll,hAll] at hLoss
    change (F i).degree v ≤ 1 at hF
    change h - a ≤ (P i).degree v at hD
    change (P i).degree v ≤ (Q i).degree v + (F i).degree v at hLoss
    omega
  refine ordinary_core_cut_localization L cores U Q hDis (fun i _ => hQ i)
    (h - 1) a 0 (by omega) ha (by simp) ν' τ hν' hτ ?_ ?_ hRange
    (fun i hi => by simpa using hScale i hi) X (by simpa using hCut)
  · intro i hi v
    convert hDeg i hi v using 2
  · intro i hi
    have h := expandsInside_sdiff_same_range (G.induce (U i : Set V))
      (M.induce (U i : Set V)) ν ν' τ 1 hν
      (by
        have hCard : Fintype.card (↑(U i) : Set V) = (U i).card :=
          Fintype.card_of_finset' (U i) (fun _ => Iff.rfl)
        rw [Nat.cast_one,hCard]
        exact hSlack i hi)
      (induced_matching_degree_le_one M (U i) hM) (hExp i hi)
    convert h using 1

end OverfullWork.ChenShan
