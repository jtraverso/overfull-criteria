module

public import OverfullWork.KLOSRobustPartition
public import OverfullWork.ChenShanBalancedCoreDeletion
public import OverfullWork.ChenShanOrdinaryReserveDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The ordinary-core cleanup in the proof of Theorem 1.1. Removing
the low internal degree vertices from an ordinary partition part
preserves the required minimum degree and robust expansion. -/
theorem quarter_trim_ordinary_part (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ ν τ θ : ℝ} {D n : ℕ} (Δ : ℝ) (P : RobustPartition G D ρ ν τ)
    (i : ↥P.labels) (hi : i ∉ P.bipartite)
    (hθ : 0 < θ) (hρ : 0 < ρ) (hρν : ρ < ν/100) (hντ : ν ≤ τ) (hτ : τ ≤ 1/2)
    (hScale : 3*ρ ≤ θ) (hDensity : (1/4+2*θ)*(n:ℝ) ≤ Δ)
    (hLoss : Δ-ρ*(n:ℝ) ≤ (D:ℝ)) (hOrder : Fintype.card V ≤ n) :
    let T := assignmentPart P.assign i
    ∃ W ⊆ T, ((T \ W).card:ℝ) ≤ ρ*n ∧
      Δ-3*ρ*n+1 ≤ (W.card:ℝ) ∧ (n:ℝ)/4 ≤ W.card ∧
      (∀ v ∈ W, Δ-3*ρ*n ≤ (neighboursIn G W v:ℝ)) ∧
      ExpandsInside G (ν/2) (2*τ) W := by
  intro T
  let n' := (Fintype.card V:ℝ)
  let B := T.filter (fun v => (neighboursIn G T v:ℝ) < (D:ℝ)-ρ*n')
  let W := T \ B
  have hn' : 0 < n' := by dsimp [n']; exact_mod_cast Fintype.card_pos (α := V)
  have hOrd : n' ≤ n := by dsimp [n']; exact_mod_cast hOrder
  have hρn := mul_le_mul_of_nonneg_left hOrd hρ.le
  have hρOne : ρ < 1 := by linarith only [hρν,hντ,hτ]
  have hB : (B.card:ℝ) ≤ ρ*n' := P.core i
  have hBT : B ⊆ T := filter_subset _ _
  have hW : W ⊆ T := sdiff_subset
  have hWT : T \ W = B := by rw [show W = T \ B from rfl, Finset.sdiff_sdiff_eq_self hBT]
  have hPositive : (B.card:ℝ) < T.card := by
    have hRoot : ρ < Real.sqrt ρ := by
      have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
      have hr' : Real.sqrt ρ < 1 := by simpa using Real.sqrt_lt_sqrt hρ.le hρOne
      nlinarith only [mul_lt_mul_of_pos_left hr' hr, Real.sq_sqrt hρ.le]
    exact hB.trans_lt ((mul_lt_mul_of_pos_right hRoot hn').trans_le (P.ordinary i hi).1.1)
  have hDegree (v : V) (hv : v ∈ W) : Δ-3*ρ*n ≤ (neighboursIn G W v:ℝ) := by
    obtain ⟨hvT,hvB⟩ := mem_sdiff.mp hv
    have hGood : (D:ℝ)-ρ*n' ≤ neighboursIn G T v :=
      le_of_not_gt (fun h => hvB (mem_filter.mpr ⟨hvT,h⟩))
    have hDrop : (neighboursIn G T v:ℝ) ≤ (neighboursIn G W v:ℝ)+(B.card:ℝ) := by
      exact_mod_cast neighboursIn_after_vertex_deletion G T B v
    linarith only [hGood,hDrop,hLoss,hB,hρn]
  obtain ⟨v,hv⟩ := card_pos.mp (by
    have hlt : B.card < T.card := by exact_mod_cast hPositive
    rw [show W = T \ B from rfl,card_sdiff_of_subset hBT]
    exact Nat.sub_pos_of_lt hlt : 0 < W.card)
  have hSize : Δ-3*ρ*n+1 ≤ (W.card:ℝ) := by
    have h : neighboursIn G W v + 1 ≤ W.card := by
      rw [neighboursIn_eq_filter_card]
      have hSub : W.filter (G.Adj v) ⊆ W.erase v := by
        intro x hx
        obtain ⟨hxW,hxv⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨hxv.ne.symm,hxW⟩
      exact (Nat.add_le_add_right (card_le_card hSub) 1).trans_eq (card_erase_add_one hv)
    have h' : (neighboursIn G W v:ℝ)+1 ≤ W.card := by exact_mod_cast h
    linarith only [hDegree v hv,h']
  have hScaleN := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg (α := ℝ) n)
  have hN : (n:ℝ)/4 ≤ W.card := by
    nlinarith only [hDensity,hSize,hScaleN,mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) n)]
  have hT : (n:ℝ)/4 ≤ T.card := hN.trans (by exact_mod_cast card_le_card hW)
  have hν : 0 ≤ ν := by linarith only [hρ,hρν]
  have hτ₀ : 0 ≤ τ := hν.trans hντ
  have hBν : (B.card:ℝ) ≤ ν*(T.card:ℝ)/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hρν.le (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hT hν
    linarith only [hB,hρn,h₁,h₂,mul_nonneg hν (Nat.cast_nonneg (α := ℝ) T.card)]
  have hTR : (T.card:ℝ)/2 ≤ W.card := by
    have h₁ := mul_le_mul_of_nonneg_right (hντ.trans hτ) (Nat.cast_nonneg (α := ℝ) T.card)
    have hCard : (W.card:ℝ)+(B.card:ℝ) = (T.card:ℝ) := by
      exact_mod_cast (show W.card+B.card = T.card by rw [show W = T \ B from rfl,card_sdiff_of_subset hBT]; exact Nat.sub_add_cancel (card_le_card hBT))
    linarith only [hBν,h₁,hCard,Nat.cast_nonneg (α := ℝ) T.card]
  refine ⟨W, hW, by rw [hWT]; exact hB.trans hρn, hSize,hN,hDegree,?_⟩
  exact ordinary_expansion_after_deletion G G T W ν τ hW hν hτ₀ hτ hTR
    (hWT.symm ▸ hBν) (fun _ => by simp; positivity) (P.ordinary i hi).2

end OverfullWork.ChenShan
