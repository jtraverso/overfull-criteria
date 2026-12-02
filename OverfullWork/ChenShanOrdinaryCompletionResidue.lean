module

public import OverfullWork.ChenShanOrdinaryReserveDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The fixed cut in Lemma 5.15 remains robust after the loss of
reserve edges used to complete the selected colors. -/
theorem ordinary_completion_preserves_crossing_expansion
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (A B : Finset V) (ν τ : ℝ) (hν : 0 ≤ ν)
    (hLoss : ∀ v ∈ B, ((G \ H).degree v:ℝ) ≤ (ν/2)*((A ∪ B).card:ℝ))
    (hExpand : ExpandsAcross G ν τ A B) :
    ExpandsAcross H (ν/2) τ A B := by
  intro S hS hLo hHi
  let W := A ∪ B
  have hSub : robustNeighbourhoodIn G ν W S ∩ B ⊆ robustNeighbourhoodIn H (ν/2) W S ∩ B := by
    intro v hv
    obtain ⟨hN,hB⟩ := mem_inter.mp hv
    obtain ⟨hW,hCount⟩ := mem_filter.mp hN
    have hD : (neighboursIn G S v:ℝ) ≤ (neighboursIn H S v:ℝ)+(G \ H).degree v := by
      exact_mod_cast ordinary_neighbour_loss_of_sdiff G H S v
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hW,by linarith only [hCount,hD,hLoss v hB]⟩,hB⟩
  have hCard : ((robustNeighbourhoodIn G ν W S ∩ B).card:ℝ) ≤
      (robustNeighbourhoodIn H (ν/2) W S ∩ B).card := by exact_mod_cast card_le_card hSub
  have h := hExpand S hS hLo hHi
  linarith only [h,hCard,mul_nonneg hν (Nat.cast_nonneg (α := ℝ) W.card)]

end OverfullWork.ChenShan
