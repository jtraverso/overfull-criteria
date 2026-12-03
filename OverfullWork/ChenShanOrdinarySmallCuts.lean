module

public import OverfullWork.KLOSRobustComponents

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore OddCutDeficit
open scoped Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The expansion window costs at least the square of the robust
neighborhood threshold in crossing edges, as in Lemma 3.17. -/
theorem ordinary_core_cut_large_in_expansion_window
    (P : SimpleGraph W) [DecidableRel P.Adj] (ν τ : ℝ) (hν : 0 ≤ ν)
    (hExp : ExpandsInside P ν τ univ) (X : Finset W)
    (hLo : τ * Fintype.card W ≤ X.card)
    (hHi : (X.card : ℝ) ≤ (1 - τ) * Fintype.card W) :
    (ν * Fintype.card W)^2 ≤ cutEdges P X := by
  let n : ℝ := Fintype.card W
  let T := robustNeighbourhoodIn P ν univ X
  have hExpand : (X.card : ℝ) + ν * n ≤ T.card := by
    simpa only [n,T,card_univ] using
      hExp X (subset_univ _) (by simpa only [card_univ] using hLo) (by simpa only [card_univ] using hHi)
  have hCount : ((T \ X).card : ℝ) + ((T ∩ X).card : ℝ) = T.card := by
    exact_mod_cast card_sdiff_add_card_inter T X
  have hInter : ((T ∩ X).card : ℝ) ≤ X.card := by exact_mod_cast card_le_card inter_subset_right
  have hOut : ν * n ≤ ((T \ X).card : ℝ) := by linarith only [hExpand,hCount,hInter]
  have hThreshold (v : W) (hv : v ∈ T \ X) : ν * n ≤ (neighboursIn P X v : ℝ) := by
    simpa only [n,card_univ] using (mem_filter.mp (mem_sdiff.mp hv).1).2
  have hRestricted : (∑ v ∈ T \ X, neighboursIn P X v) ≤ cutEdges P X := by
    rw [← incidences_compl_self]
    exact sum_le_sum_of_subset_of_nonneg (fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2)
      (fun _ _ _ => Nat.zero_le _)
  have hSum : (∑ v ∈ T \ X, (neighboursIn P X v : ℝ)) ≤ cutEdges P X := by
    exact_mod_cast hRestricted
  calc
    _ ≤ ((T \ X).card : ℝ) * (ν * n) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hOut (mul_nonneg hν (by positivity))
    _ = ∑ _v ∈ T \ X, ν * n := by simp
    _ ≤ _ := (sum_le_sum hThreshold).trans hSum

/-- A small shore in a simple core loses at most its order minus one
neighbors at each vertex. The bound counts every internal cut edge
once. -/
theorem ordinary_core_cut_lower_small_shore
    (P : SimpleGraph W) [DecidableRel P.Adj] (k a : ℕ)
    (hMin : ∀ v, k - a ≤ P.degree v) (X : Finset W) :
    X.card * (k - a) ≤ cutEdges P X + X.card * (X.card - 1) := by
  have hDegree : X.card * (k - a) ≤ ∑ v ∈ X, P.degree v := by
    calc
      _ = ∑ _v ∈ X, (k - a) := by simp
      _ ≤ _ := sum_le_sum (fun v _ => hMin v)
  have hInternal := NearTightOddSetGeometry.twice_internalEdges_le P X
  have hId := internal_cut_identity P X
  omega

/-- Below the expansion-scale cut threshold, a core pays at least
four fifths of its degree target for every vertex on its smaller shore. -/
theorem ordinary_core_cut_small_shore_cost
    (P : SimpleGraph W) [DecidableRel P.Adj] (k a b : ℕ) (ν τ : ℝ)
    (hν : 0 ≤ ν) (hτ : τ ≤ 1/2) (hExp : ExpandsInside P ν τ univ)
    (hMin : ∀ v, k - a ≤ P.degree v)
    (hErr : 10 * a ≤ k) (hRange : τ * Fintype.card W ≤ (k : ℝ) / 10)
    (hScale : (k : ℝ) + b < (ν * Fintype.card W)^2)
    (X : Finset W) (hCut : cutEdges P X ≤ k + b) :
    4 * k * min X.card Xᶜ.card ≤ 5 * cutEdges P X := by
  have hSmall (Y : Finset W) (hBal : Y.card ≤ Yᶜ.card) (hCutY : cutEdges P Y ≤ k + b) :
      4 * k * Y.card ≤ 5 * cutEdges P Y := by
    have hHalf : (Y.card : ℝ) ≤ (Fintype.card W : ℝ) / 2 := by
      have hN : 2 * Y.card ≤ Fintype.card W := by
        have hSum := card_add_card_compl Y
        omega
      have hReal : (2 : ℝ) * Y.card ≤ Fintype.card W := by exact_mod_cast hN
      linarith
    have hHi : (Y.card : ℝ) ≤ (1 - τ) * Fintype.card W := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - τ by linarith)
        (Nat.cast_nonneg (Fintype.card W))
      linarith only [h,hHalf]
    have hS : (Y.card : ℝ) < τ * Fintype.card W := by
      by_contra! hn
      have hLower := ordinary_core_cut_large_in_expansion_window P ν τ hν hExp Y hn hHi
      have hUpper : (cutEdges P Y : ℝ) ≤ (k : ℝ) + b := by exact_mod_cast hCutY
      exact (not_le_of_gt hScale) (hLower.trans hUpper)
    have hTen : 10 * Y.card ≤ k := by
      have hh : (10 : ℝ) * Y.card ≤ k := by linarith only [hS,hRange]
      exact_mod_cast hh
    have hPoint : 4 * k ≤ 5 * (k - a - (Y.card - 1)) := by omega
    have hBound := ordinary_core_cut_lower_small_shore P k a hMin Y
    have hOne : Y.card * (k - a - (Y.card - 1)) ≤ cutEdges P Y := by
      rw [Nat.mul_sub_left_distrib]
      exact Nat.sub_le_of_le_add hBound
    calc
      _ ≤ (5 * (k - a - (Y.card - 1))) * Y.card := Nat.mul_le_mul_right _ hPoint
      _ = 5 * (Y.card * (k - a - (Y.card - 1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hOne
  by_cases h : X.card ≤ Xᶜ.card
  · rw [min_eq_left h]
    exact hSmall X h hCut
  · have h' : Xᶜ.card ≤ X.card := le_of_not_ge h
    rw [min_eq_right h']
    rw [← NearTightOddSetGeometry.cutEdges_compl P X]
    exact hSmall Xᶜ (by simpa only [compl_compl] using h')
      (by rwa [NearTightOddSetGeometry.cutEdges_compl])

/-- Summing the smaller-shore costs leaves at most one misplaced
core vertex when the total cut is at most the degree target plus
one tenth of that target. -/
theorem ordinary_core_small_shores_sum_le_one {I : Type*} (cores : Finset I)
    (small cut : I → ℕ) (k b : ℕ) (hk : 0 < k) (hb : 10 * b ≤ k)
    (hCost : ∀ i ∈ cores, 4 * k * small i ≤ 5 * cut i)
    (hCut : (∑ i ∈ cores, cut i) ≤ k + b) :
    (∑ i ∈ cores, small i) ≤ 1 := by
  have hSum : 4 * k * (∑ i ∈ cores, small i) ≤ 5 * (∑ i ∈ cores, cut i) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum hCost
  by_contra! hn
  have hLow := Nat.mul_le_mul_left (4 * k) (show 2 ≤ ∑ i ∈ cores, small i by omega)
  have hHi := Nat.mul_le_mul_left 5 hCut
  omega

end OverfullWork.ChenShan
