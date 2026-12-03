module

public import OverfullWork.KLOSExpansionStability

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A minimum-degree bound fills in the small and large sets when
the expansion window is decreased and the surplus is reduced. -/
theorem lemma531_expansion_smaller_window (G : SimpleGraph V) [DecidableRel G.Adj]
    (d ν τ ν' τ' : ℝ) (hd : 0 < d) (hτ : τ ≤ d/4)
    (hν' : 0 < ν') (hνν : ν' ≤ ν) (hντ : ν' ≤ τ')
    (hττ : τ' ≤ τ) (hSmall : ν' ≤ d/2*τ')
    (hMin : ∀ v, d*(Fintype.card V : ℝ) ≤ G.degree v)
    (hExp : ExpandsInside G ν τ univ) :
    ExpandsInside G ν' τ' univ := by
  intro X _ hLower hUpper
  let n := (Fintype.card V : ℝ)
  let A := robustNeighbourhoodIn G ν' univ X
  change τ' * n ≤ X.card at hLower
  change (X.card : ℝ) ≤ (1-τ') * n at hUpper
  change (X.card : ℝ) + ν'*n ≤ A.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  by_cases hn0 : n = 0
  · simp only [hn0,mul_zero,add_zero] at hUpper ⊢
    exact hUpper.trans (Nat.cast_nonneg _)
  have hnPos : 0 < n := lt_of_le_of_ne hn (Ne.symm hn0)
  by_cases hXlo : τ*n ≤ X.card
  · by_cases hXhi : (X.card : ℝ) ≤ (1-τ)*n
    · have hOld := hExp X (subset_univ _) hXlo hXhi
      have hA : robustNeighbourhoodIn G ν univ X ⊆ A := by
        intro v hv
        obtain ⟨hvU,hv⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hvU,(mul_le_mul_of_nonneg_right hνν hn).trans hv⟩
      have hC : ((robustNeighbourhoodIn G ν univ X).card : ℝ) ≤ A.card := by
        exact_mod_cast card_le_card hA
      have hMul := mul_le_mul_of_nonneg_right hνν hn
      change (X.card : ℝ) + ν*n ≤ (robustNeighbourhoodIn G ν univ X).card at hOld
      linarith only [hOld,hC,hMul]
    · have hAll : A = univ := by
        apply eq_univ_of_forall
        intro v
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have hh : (G.degree v : ℝ) + X.card ≤ (neighboursIn G X v : ℝ) + n := by
          dsimp [n]
          exact_mod_cast degree_add_card_le_neighboursIn_add_order G X v
        have hGap : (ν'+τ)*n ≤ d*n :=
          mul_le_mul_of_nonneg_right (by linarith only [hντ,hττ,hτ,hd]) hn
        change ν'*n ≤ (neighboursIn G X v : ℝ)
        nlinarith only [hh,hMin v,lt_of_not_ge hXhi,hGap]
      rw [hAll,card_univ]
      have hMul := mul_le_mul_of_nonneg_right hντ hn
      nlinarith only [hUpper,hMul]
  · have hXPos : (0 : ℝ) < X.card :=
      (mul_pos (hν'.trans_le hντ) hnPos).trans_le hLower
    have hLo : d*n*(X.card : ℝ) ≤ (∑ x ∈ X, (G.degree x : ℝ)) := by
      calc
        _ = ∑ _ ∈ X, d*n := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun v _ => hMin v)
    have hN : (incidences G X A : ℝ) ≤ (X.card : ℝ)*A.card := by
      exact_mod_cast incidences_le_card_mul G X A
    have hOut : (incidences G X Aᶜ : ℝ) ≤ ν'*n*n := by
      unfold incidences
      push_cast
      calc
        _ ≤ ∑ _ ∈ Aᶜ, ν'*n := by
          apply sum_le_sum
          intro v hv
          apply le_of_lt
          exact lt_of_not_ge (fun h => (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,h⟩))
        _ = (ν'*n)*Aᶜ.card := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by dsimp [n]; exact_mod_cast card_le_univ (Aᶜ : Finset V)) (mul_nonneg hν'.le hn)
    have hTotal := incidences_add_compl G X A
    have hTotal' : (incidences G X A : ℝ) + (incidences G X Aᶜ : ℝ) =
        ∑ x ∈ X, (G.degree x : ℝ) := by exact_mod_cast hTotal
    have hMass : ν'*n*n ≤ (d*n/2)*X.card := by
      have hh := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ n*n by positivity)
      have hhh := mul_le_mul_of_nonneg_left hLower (show 0 ≤ d*n/2 by positivity)
      nlinarith only [hh,hhh]
    have hCard : d*n/2 ≤ (A.card : ℝ) := by
      apply le_of_mul_le_mul_right _ hXPos
      nlinarith only [hLo,hN,hOut,hTotal',hMass]
    have hScale := mul_le_mul_of_nonneg_right (show τ+ν' ≤ d/2 by
      linarith only [hντ,hττ,hτ]) hn
    nlinarith only [lt_of_not_ge hXlo,hScale,hCard]

end OverfullWork.ChenShan
