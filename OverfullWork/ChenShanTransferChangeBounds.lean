module

public import OverfullWork.ChenShanThreeCellTransfers
public import OverfullWork.ChenShanWalkCleaningBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

/-- Per-cell changes charged to a bound on departures from subcluster
zero. The two sibling subclusters only receive vertices. -/
structure ThreeCellAdjustmentBounds {I V : Type*}
    (B C : I × Fin 3 → Finset V) (c u : ℕ) : Prop where
  removed : ∀ p, (B p \ C p).card ≤ if p.2 = 0 then c else 0
  inserted : ∀ p, (C p \ B p).card ≤ if p.2 = 0 then c+u else u

theorem physical_transfer_departures_le {I : Type*} {q : ℕ}
    (E : Fin q → Finset ((I × Fin 3) × (I × Fin 3)))
    (L : I → Finset (Fin q)) (c : ℕ) (hCap : ∀ i, (L i).card ≤ c)
    (index : (Σ j, ↥(E j)) → (Σ i, ↥(L i))) (hInj : Function.Injective index)
    (hCoords : ∀ e, (index e).1 = e.2.val.1.1 ∧ (index e).2.val = e.1 ∧ e.2.val.1.2 = 0) :
    ∀ p, cellTransferCount (fun (e : Σ j, ↥(E j)) => e.2.val.1) p ≤
      if p.2 = 0 then c else 0 := by
  rintro ⟨i,k⟩
  let S : Finset (Σ j, ↥(E j)) := univ.filter (fun e => e.2.val.1 = (i,k))
  have hS : cellTransferCount (fun (e : Σ j, ↥(E j)) => e.2.val.1) (i,k) = S.card := by
    unfold cellTransferCount
    congr 1
    ext e
    simp only [S,mem_filter]
  rw [hS]
  change S.card ≤ if k = 0 then c else 0
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl]
    have hI (e : S) : (index e.val).1 = i := by
      have he : e.val.2.val.1 = (i,0) := (mem_filter.mp e.property).2
      exact (hCoords e.val).1.trans (congrArg Prod.fst he)
    let f (e : S) : L i := ⟨(index e.val).2.val,by
      exact Eq.mp (congrArg (fun k => (index e.val).2.val ∈ L k) (hI e))
        (index e.val).2.property⟩
    have hf : Function.Injective f := by
      intro e e' h
      apply Subtype.ext
      apply hInj
      have hh (p : S) : index p.val = ⟨i,f p⟩ := by
        apply Sigma.ext (hI p)
        exact (Subtype.heq_iff_coe_eq (fun k => Iff.of_eq (congrArg (fun i => k ∈ L i) (hI p)))).mpr rfl
      rw [hh e,hh e',h]
    exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf :
      S.card ≤ (L i).card).trans (hCap i)
  · rw [ite_eq_right hk]
    apply le_of_eq
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e _ he
    exact hk ((congrArg Prod.snd he).symm.trans (hCoords e).2.2)

/-- The departure cap bounds lost vertices. The exact terminal sizes
then bound gains, even in the cells that started with extra vertices. -/
theorem three_cell_adjustment_bounds_of_accounting {I M V : Type*} [Fintype M]
    (B C : I × Fin 3 → Finset V) (src dst : M → I × Fin 3)
    (hCount : CellTransferAccounting B C src dst)
    (m u c : ℕ) (added : I → ℕ)
    (hOld : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (hNew : ∀ p, (C p).card = m+u)
    (hOut : ∀ p, cellTransferCount src p ≤ if p.2 = 0 then c else 0) :
    ThreeCellAdjustmentBounds B C c u := by
  refine ⟨fun p => (hCount.removed p).trans (hOut p),?_⟩
  rintro ⟨i,k⟩
  have h := hCount.balance (i,k)
  rw [hNew,hOld] at h
  have hc := hOut (i,k)
  have hIns := hCount.inserted (i,k)
  by_cases hk : k = 0 <;> simp only [hk,ite_true,ite_false] at h hc hIns ⊢ <;> omega

/-- Track the original vertices of one cell through an adjustment.
The surviving original vertices are its old originals that lie in
the new cell. All other vertices in the new cell count as added. -/
theorem surviving_original_cell_bounds {V : Type*} (B C O : Finset V)
    (hO : O ⊆ B) {m u c : ℕ} (hSize : m ≤ O.card) (hNew : C.card = m+u)
    (hLoss : (B \ C).card ≤ c) :
    let P := O ∩ C
    let U := C \ P
    C \ U = P ∧ O \ P ⊆ B \ C ∧ (O \ P).card ≤ c ∧ U.card ≤ c+u := by
  intro P U
  have hPC : P ⊆ C := inter_subset_right
  have hPO : P ⊆ O := inter_subset_left
  have hSub : O \ P ⊆ B \ C := by
    intro x hx
    obtain ⟨hxO,hxP⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hO hxO,fun hxC => hxP (mem_inter.mpr ⟨hxO,hxC⟩)⟩
  have hDrop := (card_le_card hSub).trans hLoss
  have hOCard := card_sdiff_add_card_eq_card hPO
  have hCCard := card_sdiff_add_card_eq_card hPC
  change U.card+P.card = C.card at hCCard
  refine ⟨?_,hSub,hDrop,by omega⟩
  change C \ (C \ (O ∩ C)) = O ∩ C
  ext x
  simp only [mem_sdiff,mem_inter]
  tauto

/-- Under the transfer cap, cleaned original-neighbor counts survive
the adjustment. Added vertices can use a margin of the same size. -/
theorem degree_bounds_after_cell_transfers {V : Type*} (B C O Q : Finset V)
    (hO : O ⊆ B) {m u c : ℕ} (hSize : m ≤ O.card) (hNew : C.card = m+u)
    (hLoss : (B \ C).card ≤ c)
    {ρ ε d t : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hSizeError : |(O.card:ℝ)-C.card| ≤ t) :
    let U := C \ (O ∩ C)
    (|profileCount O Q-ρ*O.card| ≤ ε*O.card →
      |profileCount (C \ U) Q-ρ*C.card| ≤ ε*O.card+c+t) ∧
    (d*C.card+c ≤ profileCount O Q → d*C.card ≤ profileCount (C \ U) Q) := by
  intro U
  obtain ⟨hOrig,_,hDrop,_⟩ := surviving_original_cell_bounds B C O hO hSize hNew hLoss
  have hBefore : (max (O \ (C \ U)).card ((C \ U) \ O).card : ℕ) ≤ c := by
    rw [hOrig,sdiff_eq_empty_iff_subset.mpr inter_subset_left,card_empty,max_eq_left (Nat.zero_le _)]
    exact hDrop
  have hBeforeR : ((max (O \ (C \ U)).card ((C \ U) \ O).card : ℕ) : ℝ) ≤ c := by
    exact_mod_cast hBefore
  exact ⟨fun h => cleaned_profile_after_walk_adjustment O C U Q hρ hρ₁ h hBeforeR hSizeError,
    fun h => walk_added_profile_capacity O C U Q hBeforeR h⟩

end OverfullWork.ChenShan
