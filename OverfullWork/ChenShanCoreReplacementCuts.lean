module

public import OverfullWork.KLOSRobustComponents

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore OddCutDeficit RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every cut of the replacement core whose smaller side has at
least two vertices has more than (k) crossing edges, under the
degree and expansion margins of Lemma 4.1. -/
theorem replacement_cut_gt_of_two_le
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (μ τ k a : ℝ)
    (hμ : 0 < μ) (hk : 0 < k) (hτ : τ ≤ 1/2)
    (hRange : τ*(Fintype.card V:ℝ) ≤ k/10)
    (hError : 2*a+1 ≤ k/5)
    (hLarge : k < (μ*(Fintype.card V:ℝ))^2)
    (hDegree : ∀ v, k-2*a-1 ≤ (Q.degree v:ℝ))
    (hExpand : ExpandsInside Q μ τ univ)
    (X : Finset V) (hTwo : 2 ≤ X.card) (hHalf : (X.card:ℝ) ≤ (Fintype.card V:ℝ)/2) :
    k < (cutEdges Q X:ℝ) := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hCut : cutEdges Q X = ∑ v ∈ Xᶜ, neighboursIn Q X v :=
    (incidences_compl_self Q X).symm
  by_cases hSize : τ*n ≤ (X.card:ℝ)
  · let N := robustNeighbourhoodIn Q μ univ X
    let D := N \ X
    have hUpper : (X.card:ℝ) ≤ (1-τ)*n := by
      nlinarith only [hHalf,mul_le_mul_of_nonneg_right hτ hn]
    have hN : (X.card:ℝ)+μ*n ≤ N.card :=
      hExpand X (subset_univ _) (by simpa only [card_univ] using hSize)
        (by simpa only [card_univ] using hUpper)
    have hD : μ*n ≤ (D.card:ℝ) := by
      have h := card_sdiff_add_card_eq_card (inter_subset_left : N ∩ X ⊆ N)
      have h' : (N \ (N ∩ X)).card = D.card := by
        congr 1
        ext v
        simp [D]
      rw [h'] at h
      have hC := card_le_card (inter_subset_right : N ∩ X ⊆ X)
      have hTot : (N.card:ℝ) ≤ (D.card:ℝ)+(X.card:ℝ) := by
        exact_mod_cast (show N.card ≤ D.card+X.card by omega)
      linarith only [hTot,hN]
    have hPay : μ*n*(D.card:ℝ) ≤ (cutEdges Q X:ℝ) := by
      rw [hCut,Nat.cast_sum]
      calc
        _ = ∑ _ ∈ D, μ*n := by simp [mul_comm]
        _ ≤ ∑ v ∈ D, (neighboursIn Q X v:ℝ) := by
          apply sum_le_sum
          intro v hv
          simpa only [card_univ] using (mem_filter.mp (mem_sdiff.mp hv).1).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2) (fun _ _ _ => Nat.cast_nonneg _)
    have hProd := mul_le_mul_of_nonneg_left hD (mul_nonneg hμ.le hn)
    nlinarith only [hLarge,hPay,hProd]
  · let c := k-2*a-1-(X.card:ℝ)
    have hc : 7*k/10 ≤ c := by dsimp [c]; linarith only [hRange,hSize,hError]
    have hDeg (v : V) : c ≤ (neighboursIn Q Xᶜ v:ℝ) := by
      have h := LowSetEdgePreprocessing.neighboursIn_add_compl Q X v
      have h' : (neighboursIn Q X v:ℝ)+(neighboursIn Q Xᶜ v:ℝ) = Q.degree v := by
        exact_mod_cast h
      have hIn : (neighboursIn Q X v:ℝ) ≤ X.card := by
        exact_mod_cast neighboursIn_le_card Q X v
      dsimp only [c]
      linarith only [h',hIn,hDegree v]
    have hCut' : cutEdges Q X = ∑ v ∈ X, neighboursIn Q Xᶜ v :=
      (incidences_compl_self Q X).symm.trans (incidences_comm Q X Xᶜ)
    have hSum : c*(X.card:ℝ) ≤ (cutEdges Q X:ℝ) := by
      rw [hCut',Nat.cast_sum]
      calc
        _ = ∑ _ ∈ X, c := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun v _ => hDeg v)
    have hTwo' : (2:ℝ) ≤ X.card := by exact_mod_cast hTwo
    have hPay := mul_le_mul hc hTwo' (by norm_num : (0:ℝ) ≤ 2)
      ((by positivity : 0 ≤ 7*k/10).trans hc)
    linarith only [hk,hSum,hPay]

end OverfullWork.ChenShan
