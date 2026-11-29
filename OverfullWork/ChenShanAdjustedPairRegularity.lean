module

public import OverfullWork.DirectedPairSplitEnergy
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs DirectedPairEnergy
open scoped Classical

variable {V : Type*} [Fintype V]

/-- When a rectangle is restricted, its density changes by at most the
fraction of pairs discarded. This also covers empty restricted sets. -/
private theorem density_change_of_subrectangle (D : Digraph V) (A B X Y : Finset V)
    (hX : X ⊆ A) (hY : Y ⊆ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ((A \ X).card:ℝ) ≤ a*A.card) (hB : ((B \ Y).card:ℝ) ≤ b*B.card) :
    |density D A B-density D X Y| ≤ a+b := by
  let W := fun ij : Bool × Bool => mass (splitCell A X ij.1) (splitCell B Y ij.2)
  let d := fun ij : Bool × Bool => density D (splitCell A X ij.1) (splitCell B Y ij.2)
  let k : Bool × Bool := (true,true)
  have hW : (∑ ij,W ij) = mass A B := split_mass_sum A B X Y hX hY
  have hD : (∑ ij,W ij*d ij) = mass A B*density D A B :=
    (split_mass_density_sum D A B X Y hX hY).trans (density_mass D A B).symm
  have hDev : (∑ ij,W ij*(d ij-d k)) = mass A B*(density D A B-d k) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hW,hD]
  let others := (univ : Finset (Bool × Bool)).erase k
  have hOthers : (∑ ij ∈ others,W ij) + mass X Y = mass A B := by
    simpa only [others, W, k, splitCell, ite_true, hW] using
      (sum_erase_add (s := (univ : Finset (Bool × Bool))) W (mem_univ k)).trans hW
  have hAbs : |mass A B*(density D A B-d k)| ≤ ∑ ij ∈ others,W ij := by
    rw [← hDev]
    have hSum := sum_erase_add (s := (univ : Finset (Bool × Bool)))
      (fun ij => W ij*(d ij-d k)) (mem_univ k)
    rw [sub_self,mul_zero,add_zero] at hSum
    rw [← hSum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ij _ => ?_)
    have hNonneg : 0 ≤ W ij := by unfold W mass; positivity
    have hDiff : |d ij-d k| ≤ 1 := by
      apply abs_le.mpr
      dsimp [d]
      exact ⟨by linarith only [density_nonneg D (splitCell A X ij.1) (splitCell B Y ij.2),
          density_le_one D (splitCell A X k.1) (splitCell B Y k.2)],
        by linarith only [density_le_one D (splitCell A X ij.1) (splitCell B Y ij.2),
          density_nonneg D (splitCell A X k.1) (splitCell B Y k.2)]⟩
    rw [abs_mul,abs_of_nonneg hNonneg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hDiff hNonneg
  have hArea : 0 ≤ mass A B := by unfold mass; positivity
  rcases hArea.eq_or_lt with hZero | hPos
  · have hSub : mass X Y ≤ mass A B := by
      unfold mass
      gcongr
    have hXZero : mass X Y = 0 := le_antisymm (hSub.trans hZero.ge) (by unfold mass; positivity)
    have hAZ : density D A B = 0 := by
      change (incidences D A B:ℝ)/mass A B = 0
      rw [← hZero,div_zero]
    have hXZ : density D X Y = 0 := by
      change (incidences D X Y:ℝ)/mass X Y = 0
      rw [hXZero,div_zero]
    rw [hAZ,hXZ,sub_self,abs_zero]
    exact add_nonneg ha hb
  · have hMassLoss : mass A B-mass X Y ≤ mass A B*(a+b) := by
      have hx : ((A\X).card:ℝ)+(X.card:ℝ) = A.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hX
      have hy : ((B\Y).card:ℝ)+(Y.card:ℝ) = B.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hY
      unfold mass
      calc
        _ = ((A\X).card:ℝ)*B.card+(X.card:ℝ)*(B\Y).card := by
          rw [← hx,← hy]
          ring
        _ ≤ (a*A.card)*B.card+(A.card:ℝ)*(b*B.card) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) ?_
          exact mul_le_mul (by exact_mod_cast card_le_card hX) hB (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)
        _ = _ := by ring
    have hBound : |mass A B*(density D A B-d k)| ≤ mass A B*(a+b) :=
      hAbs.trans ((le_of_eq (eq_sub_of_add_eq hOthers)).trans hMassLoss)
    rw [abs_mul,abs_of_pos hPos] at hBound
    simpa only [d,k,splitCell,ite_true] using (mul_le_mul_iff_right₀ hPos).mp hBound

/-- A cleaned or rebalanced pair inherits regularity from its original
coarse pair. On tested cuts, the fractions outside the original
clusters are at most ζ / ε on either side. -/
theorem uniform_and_density_after_cell_changes (D : Digraph V) (U W A B : Finset V)
    {η ζ ε : ℝ} (hζ : 0 ≤ ζ) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hReg : IsUniform D η U W)
    (hLossA : ((A \ U).card:ℝ) ≤ ζ*A.card) (hLossB : ((B \ W).card:ℝ) ≤ ζ*B.card)
    (hScaleA : (U.card:ℝ)*η+ζ*A.card ≤ ε*A.card)
    (hScaleB : (W.card:ℝ)*η+ζ*B.card ≤ ε*B.card)
    (hBudget : 2*(η+2*ζ/ε) ≤ ε) :
    IsUniform D ε A B ∧ |density D A B-density D U W| < η+2*ζ/ε := by
  have hCut (X : Finset V) (hX : X ⊆ A) (Y : Finset V) (hY : Y ⊆ B)
      (hXL : (A.card:ℝ)*ε ≤ X.card) (hYL : (B.card:ℝ)*ε ≤ Y.card) :
      |density D X Y-density D U W| < η+2*ζ/ε := by
    have hSmall (S T C : Finset V) (hS : S ⊆ T)
        (hSize : (T.card:ℝ)*ε ≤ S.card) (hLoss : ((T\C).card:ℝ) ≤ ζ*T.card)
        (hScale : (C.card:ℝ)*η+ζ*T.card ≤ ε*T.card) :
        ((S\(S ∩ C)).card:ℝ) ≤ (ζ/ε)*S.card ∧ (C.card:ℝ)*η ≤ (S ∩ C).card := by
      have hSubset : S\(S ∩ C) ⊆ T\C := by
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hx,hn⟩
        exact mem_sdiff.mpr ⟨hS hx,fun hc => hn (mem_inter.mpr ⟨hx,hc⟩)⟩
      have hBound : ((S\(S ∩ C)).card:ℝ) ≤ ζ*T.card :=
        (by exact_mod_cast card_le_card hSubset : ((S\(S ∩ C)).card:ℝ) ≤ (T\C).card).trans hLoss
      have hSum : ((S\(S ∩ C)).card:ℝ)+((S ∩ C).card:ℝ) = S.card := by
        exact_mod_cast card_sdiff_add_card_eq_card (inter_subset_left : S ∩ C ⊆ S)
      refine ⟨hBound.trans ?_,?_⟩
      · calc
          _ = (ζ/ε)*((T.card:ℝ)*ε) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hSize (div_nonneg hζ hε.le)
      · linarith only [hBound,hSum,hScale,hSize]
    obtain ⟨hA,hAL⟩ := hSmall X A U hX hXL hLossA hScaleA
    obtain ⟨hB,hBL⟩ := hSmall Y B W hY hYL hLossB hScaleB
    have hDelta := density_change_of_subrectangle D X Y (X ∩ U) (Y ∩ W)
      inter_subset_left inter_subset_left (div_nonneg hζ hε.le) (div_nonneg hζ hε.le) hA hB
    have hRegCut := hReg (X ∩ U) inter_subset_right (Y ∩ W) inter_subset_right hAL hBL
    have hTri := abs_sub_le (density D X Y) (density D (X ∩ U) (Y ∩ W)) (density D U W)
    calc
      _ ≤ _ := hTri
      _ < (ζ/ε+ζ/ε)+η := add_lt_add_of_le_of_lt hDelta hRegCut
      _ = _ := by ring
  have hFull := hCut A Subset.rfl B Subset.rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
  refine ⟨?_,hFull⟩
  intro X hX Y hY hXL hYL
  have hTriangle := abs_sub_le (density D X Y) (density D U W) (density D A B)
  rw [abs_sub_comm (density D U W) (density D A B)] at hTriangle
  linarith only [hTriangle,hCut X hX Y hY hXL hYL,hFull,hBudget]

end OverfullWork.ChenShan
