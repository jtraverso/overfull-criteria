module

public import OverfullWork.KLOSRobustComponents

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 3.16. Linear minimum degree fills the two portions of the
expansion window exposed by lowering its cutoff. -/
theorem ordinary_expansion_shrink_range (G : SimpleGraph V) [DecidableRel G.Adj]
    (α ν τ σ : ℝ) (hα : 0 < α) (hαOne : α ≤ 1)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ α/4)
    (hσ : 0 < σ) (_hστ : σ ≤ τ)
    (hDegree : ∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v)
    (hExpand : ExpandsInside G ν τ univ) :
    ExpandsInside G (min ν (α*σ/4)) σ univ := by
  intro S hS hLower hUpper
  let n := (Fintype.card V:ℝ)
  let r := min ν (α*σ/4)
  let R := robustNeighbourhoodIn G r univ S
  have hr : 0 ≤ r := (lt_min hν (by positivity : 0 < α*σ/4)).le
  have hrν : r ≤ ν := min_le_left _ _
  have hrσ : r ≤ α*σ/4 := min_le_right _ _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  change (S.card:ℝ)+r*(univ : Finset V).card ≤ R.card
  rw [card_univ]
  change (S.card:ℝ)+r*n ≤ R.card
  by_cases hSmall : (S.card:ℝ) < τ*n
  · by_contra! hFail
    have hSPos : (0:ℝ) < S.card := by
      have h₀ : 0 < n := by
        by_contra! h
        have hnZero : n = 0 := le_antisymm h hn
        have hS₀ : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
        rw [hnZero,mul_zero] at hSmall
        exact (not_lt_of_ge hS₀) hSmall
      have h := mul_pos hσ h₀
      exact h.trans_le (by simpa only [card_univ] using hLower)
    have hTotal : α*n*(S.card:ℝ) ≤ (incidences G S R:ℝ)+incidences G S Rᶜ := by
      rw [← Nat.cast_add,incidences_add_compl,Nat.cast_sum]
      calc
        _ = ∑ _ ∈ S, α*n := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun v _ => hDegree v)
    have hSmall' : (S.card:ℝ) < α*n/4 := by
      have h := mul_le_mul_of_nonneg_right hτ hn
      linarith only [h,hSmall]
    have hR : (R.card:ℝ) ≤ α*n/2 := by
      have h := mul_le_mul_of_nonneg_right (hrν.trans (hντ.trans hτ)) hn
      linarith only [hFail,h,hSmall']
    have hInto : (incidences G S R:ℝ) ≤ (α*n/2)*(S.card:ℝ) := by
      have h := incidences_le_card_mul G S R
      have h' : (incidences G S R:ℝ) ≤ (S.card:ℝ)*(R.card:ℝ) := by exact_mod_cast h
      have h'' := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) S.card)
      nlinarith only [h',h'']
    have hOutside : (incidences G S Rᶜ:ℝ) ≤ r*n^2 := by
      unfold incidences
      push_cast
      have hCard : (Rᶜ.card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_univ Rᶜ
      calc
        _ ≤ ∑ _ ∈ Rᶜ, r*n := by
          apply sum_le_sum
          intro v hv
          apply le_of_lt (lt_of_not_ge ?_)
          intro hvR
          exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _, by
            simpa only [card_univ] using hvR⟩)
        _ = (Rᶜ.card:ℝ)*(r*n) := by simp
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hCard (mul_nonneg hr hn)]
    have hPay : r*n^2 ≤ α*n*(S.card:ℝ)/4 := by
      have hSL : σ*n ≤ (S.card:ℝ) := by simpa only [card_univ] using hLower
      have h₁ := mul_le_mul_of_nonneg_right hrσ (sq_nonneg n)
      have h₂ := mul_le_mul_of_nonneg_left hSL (show 0 ≤ α*n from mul_nonneg hα.le hn)
      nlinarith only [h₁,h₂]
    have hnPos : 0 < n := hSPos.trans_le (by dsimp [n]; exact_mod_cast card_le_univ S)
    nlinarith only [hTotal,hInto,hOutside,hPay,mul_pos (mul_pos hα hnPos) hSPos]
  · have hLo : τ*n ≤ S.card := le_of_not_gt hSmall
    by_cases hLarge : (S.card:ℝ) ≤ (1-τ)*n
    · have h := hExpand S hS (by simpa only [card_univ] using hLo)
        (by simpa only [card_univ] using hLarge)
      have hScale := mul_le_mul_of_nonneg_right hrν hn
      have hSub : robustNeighbourhoodIn G ν univ S ⊆ R := by
        intro v hv
        obtain ⟨hvU,hvN⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hvU,(by simpa only [card_univ] using hScale :
          r*((univ : Finset V).card:ℝ) ≤ ν*((univ : Finset V).card:ℝ)).trans hvN⟩
      have hCard : ((robustNeighbourhoodIn G ν univ S).card:ℝ) ≤ R.card := by
        exact_mod_cast card_le_card hSub
      simp only [card_univ] at h
      linarith only [h,hScale,hCard]
    · have hAll : R = univ := by
        apply eq_univ_of_forall
        intro v
        have hDeg : (G.degree v:ℝ)+(S.card:ℝ) ≤ (neighboursIn G S v:ℝ)+n := by
          dsimp [n]
          exact_mod_cast degree_add_card_le_neighboursIn_add_order G S v
        have hτScale := mul_le_mul_of_nonneg_right hτ hn
        have hScale := mul_le_mul_of_nonneg_right (hrν.trans (hντ.trans hτ)) hn
        exact mem_filter.mpr ⟨mem_univ _,by
          rw [card_univ]
          change r*n ≤ (neighboursIn G S v:ℝ)
          linarith only [hDegree v,hDeg,lt_of_not_ge hLarge,hτScale,hScale,
            mul_nonneg hα.le hn]⟩
      have hrσ' : r ≤ σ := by
        have h := mul_le_mul_of_nonneg_right hαOne hσ.le
        linarith only [h,hrσ,hσ]
      have hScale := mul_le_mul_of_nonneg_right hrσ' hn
      have hHi : (S.card:ℝ) ≤ (1-σ)*n := by simpa only [card_univ] using hUpper
      rw [hAll,card_univ]
      change (S.card:ℝ)+r*n ≤ n
      linarith only [hScale,hHi]

end OverfullWork.ChenShan
