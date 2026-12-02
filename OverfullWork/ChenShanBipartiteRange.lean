module

public import OverfullWork.KLOSRobustComponents
public import OverfullWork.BipartiteRobustMargin
public import OverfullWork.RobustExpansionDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset PrunedCore RobustExpansion KLOS BipartiteRobustMargin
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Forward robust expansion, with the source and target thresholds
measured in their respective shores, as in Chen–Shan. -/
def ExpandsToReal (A B : Finset V) (ν τ : ℝ) : Prop :=
  ∀ S : Finset V, S ⊆ A → τ * (A.card : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-τ) * (A.card : ℝ) →
    (S.card : ℝ) + ν * (B.card : ℝ) ≤ (robustNeighbourhoodIn G ν B S).card

/-- Chen–Shan Lemma 5.12. The count for small sets uses simplicity,
and the reverse degree bound covers the upper end of the new range. -/
theorem expandsToReal_shrink_range (A B : Finset V) (α ν τ σ : ℝ)
    (hSize : A.card = B.card) (hν : 0 < ν) (hσ : 0 < σ) (hστ : σ ≤ τ)
    (hτα : τ < α/8)
    (hForward : ∀ x ∈ A, α*(B.card:ℝ) ≤ (neighboursIn G B x:ℝ))
    (hBackward : ∀ y ∈ B, α*(A.card:ℝ) ≤ (neighboursIn G A y:ℝ))
    (hExpand : ExpandsToReal G A B ν τ) :
    ExpandsToReal G A B (min ν (α*σ/4)) σ := by
  intro S hSA hLower hUpper
  by_cases hZero : B.card = 0
  · have hS : S.card = 0 := by have := card_le_card hSA; omega
    simp [hS,hZero]
  let m : ℝ := B.card
  let s : ℝ := S.card
  let μ := min ν (α*σ/4)
  let Y := robustNeighbourhoodIn G μ B S
  change s + μ*m ≤ (Y.card:ℝ)
  rw [hSize] at hLower hUpper
  change σ*m ≤ s at hLower
  change s ≤ (1-σ)*m at hUpper
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast Nat.pos_of_ne_zero hZero
  have hα : 0 < α := by linarith
  have hαOne : α ≤ 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (hSize.symm ▸ Nat.pos_of_ne_zero hZero)
    have hDegree : (neighboursIn G B x:ℝ) ≤ m := by
      dsimp only [m]; exact_mod_cast neighboursIn_le_card G B x
    exact (mul_le_mul_iff_of_pos_right hm).mp
      ((hForward x hx).trans (hDegree.trans_eq (one_mul m).symm))
  have hμ : 0 < μ := lt_min hν (by positivity)
  have hμσ : μ ≤ σ := by
    change min ν (α*σ/4) ≤ σ
    exact (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hαOne hσ.le,hσ])
  have hμm : μ*m ≤ σ*m := mul_le_mul_of_nonneg_right hμσ hm.le
  have hτm : τ*m < α*m/8 := by
    linarith only [mul_lt_mul_of_pos_right hτα hm]
  have hμmτ : μ*m ≤ τ*m := hμm.trans (mul_le_mul_of_nonneg_right hστ hm.le)
  by_cases hSmall : s < τ*m
  · have hRow : α*m*s ≤ (incidences G S B:ℝ) := by
      rw [incidences_comm G S B]
      unfold incidences
      push_cast
      calc
        _ = ∑ _ ∈ S, α*m := by simp [s,mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => hForward x (hSA hx)
    have hSub : Y ⊆ B := robustNeighbourhoodIn_subset G μ B S
    have hCounts : incidences G S B = incidences G S Y + incidences G S (B \ Y) := by
      unfold incidences
      exact ((add_comm _ _).trans (sum_sdiff (f := fun v => neighboursIn G S v) hSub)).symm
    have hInside : (incidences G S Y:ℝ) ≤ (Y.card:ℝ)*s := by
      dsimp only [s]
      exact_mod_cast (incidences_le_card_mul G S Y).trans_eq (Nat.mul_comm _ _)
    have hOutside : (incidences G S (B \ Y):ℝ) ≤ μ*m*m := by
      unfold incidences
      push_cast
      calc
        _ ≤ ∑ _ ∈ B \ Y, μ*m := by
          apply sum_le_sum
          intro y hy
          obtain ⟨hyB,hyY⟩ := mem_sdiff.mp hy
          exact le_of_lt (lt_of_not_ge (fun h => hyY (mem_filter.mpr ⟨hyB,h⟩)))
        _ = μ*m*((B \ Y).card:ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          dsimp only [m]
          exact_mod_cast card_le_card sdiff_subset) (mul_nonneg hμ.le hm.le)
    have hBudget : μ*m*m ≤ α*m*s/4 := by
      have hμ' : μ ≤ α*σ/4 := min_le_right _ _
      calc
        _ ≤ (α*σ/4)*m*m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hμ' hm.le) hm.le
        _ = (α*m/4)*(σ*m) := by ring
        _ ≤ (α*m/4)*s := mul_le_mul_of_nonneg_left hLower (by positivity)
        _ = _ := by ring
    have hs : 0 < s := (mul_pos hσ hm).trans_le hLower
    have hY : 3*α*m/4 ≤ (Y.card:ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hs).mp
      rw [hCounts,Nat.cast_add] at hRow
      linarith only [hRow,hInside,hOutside,hBudget]
    linarith only [hY,hSmall,hτm,hμmτ,mul_pos hα hm]
  · by_cases hLarge : (1-τ)*m < s
    · have hY : B ⊆ Y := by
        intro y hy
        have hDeg := hBackward y hy
        rw [hSize] at hDeg
        have hNeighbours : (neighboursIn G A y:ℝ)+s ≤ (neighboursIn G S y:ℝ)+m := by
          dsimp only [s,m]
          rw [← hSize]
          exact_mod_cast subset_neighbour_bound G A S hSA y
        refine mem_filter.mpr ⟨hy,?_⟩
        change μ*m ≤ (neighboursIn G S y:ℝ)
        linarith only [hDeg,hNeighbours,hLarge,hτm,hμmτ,mul_pos hα hm]
      have hYCard : m ≤ (Y.card:ℝ) := by
        dsimp only [m]
        exact_mod_cast card_le_card hY
      linarith only [hYCard,hμm,hUpper]
    · have hOld : s+ν*m ≤ (robustNeighbourhoodIn G ν B S).card := by
        apply hExpand S hSA <;> rw [hSize]
        · exact le_of_not_gt hSmall
        · exact le_of_not_gt hLarge
      have hMonotone : robustNeighbourhoodIn G ν B S ⊆ Y := by
        intro y hy
        obtain ⟨hyB,hDegree⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hyB,(mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le).trans hDegree⟩
      have hCard : ((robustNeighbourhoodIn G ν B S).card:ℝ) ≤ (Y.card:ℝ) := by
        exact_mod_cast card_le_card hMonotone
      have hThreshold : μ*m ≤ ν*m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le
      linarith only [hThreshold,hOld,hCard]

/-- Real thresholds and the integer thresholds of the finite graph API
define the same forward expansion. -/
theorem expandsToReal_iff_integer (A B : Finset V) (ν τ : ℝ) (hν : 0 ≤ ν) :
    ExpandsToReal G A B ν τ ↔
      ExpandsTo G A B ⌈ν*(B.card:ℝ)⌉₊ ⌈τ*(A.card:ℝ)⌉₊ := by
  have hRadius (S : Finset V) :
      robustNeighbourhoodIn G ν B S = neighbours G B ⌈ν*(B.card:ℝ)⌉₊ S := by
    ext y
    simp only [robustNeighbourhoodIn,neighbours,mem_filter,Nat.ceil_le]
  have hUpper (S : Finset V) (hSA : S ⊆ A) :
      S.card + ⌈τ*(A.card:ℝ)⌉₊ ≤ A.card ↔ (S.card:ℝ) ≤ (1-τ)*(A.card:ℝ) := by
    constructor
    · intro h
      have hCast : (S.card:ℝ) + (⌈τ*(A.card:ℝ)⌉₊:ℝ) ≤ A.card := by exact_mod_cast h
      linarith only [hCast,Nat.le_ceil (τ*(A.card:ℝ))]
    · intro h
      have hNat := card_le_card hSA
      have hCeil : ⌈τ*(A.card:ℝ)⌉₊ ≤ A.card-S.card := by
        apply Nat.ceil_le.mpr
        rw [Nat.cast_sub hNat]
        linarith only [h]
      omega
  constructor
  · intro h S hSA hSmall hLarge
    have he := h S hSA (Nat.ceil_le.mp hSmall) ((hUpper S hSA).mp hLarge)
    rw [hRadius] at he
    let Y := neighbours G B ⌈ν*(B.card:ℝ)⌉₊ S
    change (S.card:ℝ) + ν*(B.card:ℝ) ≤ Y.card at he
    have hS : S.card ≤ Y.card := by
      exact_mod_cast (show (S.card:ℝ) ≤ Y.card from by
        linarith only [he,mul_nonneg hν (Nat.cast_nonneg (α := ℝ) B.card)])
    have hCeil : ⌈ν*(B.card:ℝ)⌉₊ ≤ Y.card-S.card := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hS]
      linarith only [he]
    change S.card + ⌈ν*(B.card:ℝ)⌉₊ ≤ Y.card
    omega
  · intro h S hSA hSmall hLarge
    have he := h S hSA (Nat.ceil_le.mpr hSmall) ((hUpper S hSA).mpr hLarge)
    rw [hRadius]
    have hCast : (S.card:ℝ) + (⌈ν*(B.card:ℝ)⌉₊:ℝ) ≤
        ((neighbours G B ⌈ν*(B.card:ℝ)⌉₊ S).card:ℝ) := by exact_mod_cast he
    linarith only [hCast,Nat.le_ceil (ν*(B.card:ℝ))]

/-- The range and radius required by the matching packer after reserve
sampling with rate `p`. The initial minimum degree may be as low as
half its nominal bound. -/
theorem expandsToReal_for_small_matching_reserve (A B : Finset V) (α ν τ p : ℝ)
    (hSize : A.card = B.card) (hα : 0 < α) (hαOne : α ≤ 1)
    (hν : 0 < ν) (hτ : 0 < τ) (hp : 0 < p) (hτα : τ < α/16)
    (hForward : ∀ x ∈ A, (α/2)*(B.card:ℝ) ≤ (neighboursIn G B x:ℝ))
    (hBackward : ∀ y ∈ B, (α/2)*(A.card:ℝ) ≤ (neighboursIn G A y:ℝ))
    (hExpand : ExpandsToReal G A B ν τ) :
    let σ := min τ (p*α/200)
    let μ := min ν (α*σ/8)
    0 < μ ∧ μ ≤ σ ∧ σ < p*α/100 ∧ ExpandsToReal G A B μ σ := by
  intro σ μ
  have hσ : 0 < σ := lt_min hτ (by positivity)
  have hμ : 0 < μ := lt_min hν (by positivity)
  have hμσ : μ ≤ σ :=
    (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hαOne hσ.le,hσ])
  have hσp : σ < p*α/100 := (min_le_right _ _).trans_lt (by nlinarith only [mul_pos hp hα])
  have h := expandsToReal_shrink_range G A B (α/2) ν τ σ hSize hν hσ (min_le_left _ _)
    (by linarith only [hτα]) hForward hBackward hExpand
  have hRadius : (α/2)*σ/4 = α*σ/8 := by ring
  exact ⟨hμ,hμσ,hσp,by simpa only [hRadius] using h⟩

/-- The forward form of Lemma 3.12(1). A bound on the deleted degree
on the receiving shore suffices to retain the stated robust radius. -/
theorem expandsToReal_after_edge_deletion (A B : Finset V) (ν ν' τ : ℝ)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hν' : ν' ≤ ν)
    (hDelete : ∀ y ∈ B, (F.degree y:ℝ) ≤ (ν-ν')*(B.card:ℝ))
    (hExpand : ExpandsToReal G A B ν τ) :
    ExpandsToReal (G \ F) A B ν' τ := by
  intro S hSA hLow hHigh
  have hSub : robustNeighbourhoodIn G ν B S ⊆ robustNeighbourhoodIn (G \ F) ν' B S := by
    intro y hy
    obtain ⟨hyB,hNear⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hyB,?_⟩
    have hLoss : (neighboursIn G S y:ℝ) ≤
        (neighboursIn (G \ F) S y:ℝ)+(F.degree y:ℝ) := by
      exact_mod_cast neighboursIn_le_sdiff_add_degree G F S y
    linarith only [hNear,hLoss,hDelete y hyB]
  have hCard : ((robustNeighbourhoodIn G ν B S).card:ℝ) ≤
      (robustNeighbourhoodIn (G \ F) ν' B S).card := by exact_mod_cast card_le_card hSub
  have hRadius := mul_le_mul_of_nonneg_right hν' (Nat.cast_nonneg (α := ℝ) B.card)
  have h := hExpand S hSA hLow hHigh
  linarith only [hCard,hRadius,h]

end OverfullWork.ChenShan
