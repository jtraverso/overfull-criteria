module

public import OverfullWork.ChenShanBalancedCoreDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion OddCutDeficit
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The bipartite cleanup in the proof of Theorem 1.1. The incidence
budget identifies the vertices of low crossing degree. Equalizing
the two surviving shores pays their imbalance and the original
low-degree deletions. -/
theorem quarter_trim_bipartite_part (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (ρ θ Δ : ℝ) (n : ℕ)
    (hρ : 0 < ρ) (hρOne : ρ ≤ 1) (hθ : 0 < θ) (hScale : 8*Real.sqrt ρ ≤ θ)
    (hDensity : (1/4+2*θ)*(n:ℝ) ≤ Δ) (hOrder : Fintype.card V ≤ n)
    (hMin : ∀ v, Δ-ρ*(n:ℝ) ≤ (G.degree v:ℝ))
    (hClose : CloseToBipartite G ρ A B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = B'.card ∧
      (((A \ A').card:ℝ)+((B \ B').card:ℝ)) ≤ 5*Real.sqrt ρ*n ∧
      Δ-8*Real.sqrt ρ*n ≤ (A'.card:ℝ) ∧ (n:ℝ)/4 ≤ A'.card ∧
      (∀ v ∈ A', Δ-7*Real.sqrt ρ*n ≤ (neighboursIn G B' v:ℝ)) ∧
      (∀ v ∈ B', Δ-7*Real.sqrt ρ*n ≤ (neighboursIn G A' v:ℝ)) := by
  let n' := (Fintype.card V:ℝ)
  let t := Real.sqrt ρ*n'
  have hn' : 0 < n' := by dsimp [n']; exact_mod_cast Fintype.card_pos (α := V)
  have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr hρ) hn'
  have hOrder' : n' ≤ n := by dsimp [n']; exact_mod_cast hOrder
  have hRoot : ρ ≤ Real.sqrt ρ := Real.le_sqrt_self_iff.mpr hρOne
  have hρn' : ρ*n' ≤ t := mul_le_mul_of_nonneg_right hRoot hn'.le
  have htN : t ≤ Real.sqrt ρ*n := mul_le_mul_of_nonneg_left hOrder' (Real.sqrt_nonneg _)
  have hρN : ρ*(n:ℝ) ≤ Real.sqrt ρ*n := mul_le_mul_of_nonneg_right hRoot (Nat.cast_nonneg _)
  have hBudget : (incidences G Bᶜ A:ℝ) + incidences G Aᶜ B ≤ 2*t^2 := by
    rw [incidences_comm G Bᶜ A, incidences_comm G Aᶜ B]
    have h := incidences_away_sum G A B hClose.1
    have hCount : (incidences G A Bᶜ:ℝ) + incidences G B Aᶜ =
        2*(internalEdges G A:ℝ)+2*(internalEdges G B:ℝ)+OddCutDeficit.cutEdges G (A ∪ B) := by
      exact_mod_cast h
    have hSquare : t^2 = ρ*n'^2 := by dsimp [t]; rw [mul_pow,Real.sq_sqrt hρ.le]
    linarith only [hCount,hClose.2.2.2.2,hSquare,
      Nat.cast_nonneg (α := ℝ) (OddCutDeficit.cutEdges G (A ∪ B))]
  have hExists (X Y : Finset V) (hX : t ≤ X.card)
      (hMass : (incidences G Yᶜ X:ℝ) ≤ 2*t^2) :
      ∃ v ∈ X, (neighboursIn G Yᶜ v:ℝ) ≤ 2*t := by
    by_contra! h
    have hNonempty : X.Nonempty := card_pos.mp (by exact_mod_cast ht.trans_le hX)
    have hs : 2*t*(X.card:ℝ) < (incidences G Yᶜ X:ℝ) := by
      unfold incidences
      push_cast
      calc
        _ = ∑ _ ∈ X, 2*t := by simp [mul_comm]
        _ < _ := sum_lt_sum_of_nonempty hNonempty h
    have hb := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2*t by positivity)
    nlinarith only [hb,hs,hMass]
  obtain ⟨x,_,hx⟩ := hExists A B hClose.2.1
    (by linarith only [hBudget,Nat.cast_nonneg (α := ℝ) (incidences G Aᶜ B)])
  obtain ⟨y,_,hy⟩ := hExists B A hClose.2.2.1
    (by linarith only [hBudget,Nat.cast_nonneg (α := ℝ) (incidences G Bᶜ A)])
  have degreeSplit (X : Finset V) (v : V) :
      (neighboursIn G X v:ℝ)+(neighboursIn G Xᶜ v:ℝ) = (G.degree v:ℝ) := by
    exact_mod_cast LowSetEdgePreprocessing.neighboursIn_add_compl G X v
  have hSide (X : Finset V) (v : V) (hAway : (neighboursIn G Xᶜ v:ℝ) ≤ 2*t) :
      Δ-3*Real.sqrt ρ*n ≤ (X.card:ℝ) := by
    have hCard : (neighboursIn G X v:ℝ) ≤ X.card := by exact_mod_cast neighboursIn_le_card G X v
    linarith only [degreeSplit X v,hMin v,hAway,hCard,hρN,htN]
  have hA := hSide A y hy
  have hB := hSide B x hx
  let E (X Y : Finset V) := X.filter (fun v => t < (neighboursIn G Yᶜ v:ℝ))
  have hE (X Y : Finset V) : t*((E X Y).card:ℝ) ≤ (incidences G Yᶜ X:ℝ) := by
    have h : t*((E X Y).card:ℝ) ≤ (incidences G Yᶜ (E X Y):ℝ) := by
      unfold incidences
      push_cast
      calc
        _ = ∑ _ ∈ E X Y, t := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
    exact h.trans (by exact_mod_cast incidences_mono G (Subset.rfl : Yᶜ ⊆ Yᶜ) (filter_subset _ _))
  have hECount : ((E A B).card:ℝ)+((E B A).card:ℝ) ≤ 2*t := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    nlinarith only [hE A B,hE B A,hBudget]
  let X := A \ E A B
  let Y := B \ E B A
  have hX : X ⊆ A := sdiff_subset
  have hY : Y ⊆ B := sdiff_subset
  have hAX : (X.card:ℝ)+((E A B).card:ℝ) = (A.card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun v => t < (neighboursIn G Bᶜ v:ℝ)) A)
  have hBY : (Y.card:ℝ)+((E B A).card:ℝ) = (B.card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun v => t < (neighboursIn G Aᶜ v:ℝ)) B)
  let m := min X.card Y.card
  obtain ⟨A',hA'X,hAm⟩ := exists_subset_card_eq (s := X) (show m ≤ X.card from min_le_left _ _)
  obtain ⟨B',hB'Y,hBm⟩ := exists_subset_card_eq (s := Y) (show m ≤ Y.card from min_le_right _ _)
  have hA'A := hA'X.trans hX
  have hB'B := hB'Y.trans hY
  have hLeftLoss : (((A \ A').card:ℕ):ℝ)+(m:ℝ) = (A.card:ℝ) := by
    exact_mod_cast (show (A \ A').card+m = A.card by rw [← hAm]; exact card_sdiff_add_card_eq_card hA'A)
  have hRightLoss : (((B \ B').card:ℕ):ℝ)+(m:ℝ) = (B.card:ℝ) := by
    exact_mod_cast (show (B \ B').card+m = B.card by rw [← hBm]; exact card_sdiff_add_card_eq_card hB'B)
  have hImbalance := abs_le.mp hClose.2.2.2.1
  have hTotalLoss : (((A \ A').card:ℕ):ℝ)+(((B \ B').card:ℕ):ℝ) ≤ 5*Real.sqrt ρ*n := by
    have hNonnegA := Nat.cast_nonneg (α := ℝ) (E A B).card
    have hNonnegB := Nat.cast_nonneg (α := ℝ) (E B A).card
    by_cases h : X.card ≤ Y.card
    · have hm : (m:ℝ) = X.card := by dsimp [m]; rw [min_eq_left h]
      linarith only [hLeftLoss,hRightLoss,hAX,hm,hImbalance.1,hECount,hNonnegB,hρn',htN]
    · have hm : (m:ℝ) = Y.card := by dsimp [m]; rw [min_eq_right (le_of_not_ge h)]
      linarith only [hLeftLoss,hRightLoss,hBY,hm,hImbalance.2,hECount,hNonnegA,hρn',htN]
  have hmLow : Δ-8*Real.sqrt ρ*n ≤ (m:ℝ) := by
    linarith only [hA,hLeftLoss,hTotalLoss,Nat.cast_nonneg (α := ℝ) (B \ B').card]
  have hmQuarter : (n:ℝ)/4 ≤ (m:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [hDensity,hmLow,h,mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) n)]
  have hRetained (Q Q' : Finset V) (v : V) (hQ : Q' ⊆ Q)
      (hAway : (neighboursIn G Qᶜ v:ℝ) ≤ t)
      (hLost : ((Q \ Q').card:ℝ) ≤ 5*Real.sqrt ρ*n) :
      Δ-7*Real.sqrt ρ*n ≤ (neighboursIn G Q' v:ℝ) := by
    have hDrop := neighboursIn_after_vertex_deletion G Q (Q \ Q') v
    rw [Finset.sdiff_sdiff_eq_self hQ] at hDrop
    have hDrop' : (neighboursIn G Q v:ℝ) ≤ (neighboursIn G Q' v:ℝ)+(Q \ Q').card := by
      exact_mod_cast hDrop
    linarith only [hMin v,degreeSplit Q v,hAway,hLost,hDrop',hρN,htN]
  refine ⟨A',hA'A,B',hB'B,hAm.trans hBm.symm,hTotalLoss,by rwa [hAm],by rwa [hAm],?_,?_⟩
  · intro v hv
    obtain ⟨hvA,hvE⟩ := mem_sdiff.mp (hA'X hv)
    exact hRetained B B' v hB'B
      (le_of_not_gt (fun h => hvE (mem_filter.mpr ⟨hvA,h⟩)))
      (by linarith only [hTotalLoss,Nat.cast_nonneg (α := ℝ) (A \ A').card])
  · intro v hv
    obtain ⟨hvB,hvE⟩ := mem_sdiff.mp (hB'Y hv)
    exact hRetained A A' v hA'A
      (le_of_not_gt (fun h => hvE (mem_filter.mpr ⟨hvB,h⟩)))
      (by linarith only [hTotalLoss,Nat.cast_nonneg (α := ℝ) (B \ B').card])

end OverfullWork.ChenShan
