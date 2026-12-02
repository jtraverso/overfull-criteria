module

public import OverfullWork.ChenShanChordReserveComponents
public import OverfullWork.ChenShanChordParameterChoice
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion InducedDigraphSampling DirectedRegularPairs
open scoped Classical

universe u

private theorem weaken_chord_pair {V : Type*} [Fintype V] {H : Digraph V}
    {A B : Finset V} {ε η d d' : ℝ} (h : IsLowerSuperregularPair H ε d A B)
    (hε : ε ≤ η) (hd : d' ≤ d) : IsLowerSuperregularPair H η d' A B := by
  obtain ⟨p,hp,hOne,hReg,hCenter,hOut,hIn⟩ := h
  refine ⟨p,hd.trans hp,hOne,?_,hCenter.trans hε,?_,?_⟩
  · intro X hX Y hY hx hy
    exact (hReg X hX Y hY ((mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)).trans hx)
      ((mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)).trans hy)).trans_le hε
  · intro x hx
    exact (hOut x hx).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))
  · intro y hy
    exact (hIn y hy).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

set_option maxHeartbeats 1600000 in
/-- Apply the chord reserve theorem to the physical base clusters and
walk rows. The size of the ordinary vertex set is obtained from the
row partition. All deletion and rounding estimates come from the
same round-margin witness. -/
theorem exists_chord_reserve_on_recut_partitions (d : ℝ)
    (P : ChordReserveParameters d) (C : ℝ) (hC : 0 < C) :
    ∃ N₁ N₂ : ℕ, ∀ {V : Type u} [Fintype V]
      (Z : Finset V) (G : Digraph V) {h f ℓ s n t len : ℕ}
      {A₀ B₀ : Finset V} {DA GA : Digraph V}
      {input : PaletteSpecialFactorInput h f ℓ s n Zᶜ A₀ B₀ DA GA}
      {original : PaletteSpecialFactorWitness input}
      (fine : PaletteSpecialFactorReplacement original G)
      (X : Fin t → Finset V) (Y : Fin len → Finset V)
      (mB m r₁ r₂ r rDiamond : ℕ) (ε γ : ℝ),
      let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
      let X' i := (X i).subtype (· ∈ Zᶜ)
      let Y' i := (Y i).subtype (· ∈ Zᶜ)
      ε ≤ P.ε₀ → N₁ ≤ mB → N₂ ≤ 4*m → 0 < mB → 0 < m → 2*(len:ℝ) ≤ C →
      (∀ i, X i ⊆ Zᶜ) → (∀ v ∈ Zᶜ, ∃ i, v ∈ X i) →
      Pairwise (fun i j => Disjoint (X i) (X j)) → (∀ i, (X i).card = mB) →
      (∀ i, Y i ⊆ Zᶜ) → (∀ v ∈ Zᶜ, ∃ i, v ∈ Y i) →
      Pairwise (fun i j => Disjoint (Y i) (Y j)) → (∀ i, (Y i).card = 4*m) →
      (∀ i, IsLowerSuperregularPair G ε d (X i) (X (finRotate t i))) →
      (∀ i, IsLowerSuperregularPair G ε d (Y i) (Y (finRotate len i))) →
      ChordReserveRoundMargins P mB m n r₁ r₂ s r rDiamond γ →
      ∃ (B : Digraph ↥Zᶜ) (Q : Fin len × Fin 4 → Finset ↥Zᶜ)
        (M : ∀ i, Fin r₂ → Q i ≃ Q (((finRotate len).prodCongr (Equiv.refl (Fin 4))) i)),
        let L := liftDirectedPair e e B
        let U := liftDirectedPair e e (successorCellMatchingUnion Q
          ((finRotate len).prodCongr (Equiv.refl (Fin 4))) M)
        let CA := L ⊔ U
        CA ≤ G \ fine.arcUnion ∧ Disjoint L U ∧
        (∀ i, IsSuperregularPair B P.ηB ((r₁:ℝ)/mB) (X' i) (X' (finRotate t i))) ∧
        (∀ x y, B.Adj x y → ∃ i, x ∈ X' i ∧ y ∈ X' (finRotate t i)) ∧
        (∀ j v, (∃ z, v ∈ Q (j,z)) ↔ v ∈ Y' j) ∧
        (∀ i, (Q i).card = m) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧
        (∀ i p z, p ≠ z → ∀ x, M i p x ≠ M i z x) ∧
        ∀ v, let k := if v ∈ Z then 0 else r₁+r₂
          inDegree CA v = k ∧ outDegree CA v = k := by
  obtain ⟨N₁,N₂,hN⟩ := exists_chord_reserve_components_after_palette.{u}
    C P.ε₀ P.εD P.εB P.ηB P.δB P.εW P.ηW P.dB d P.aD P.aW
    hC P.base_delete_pos P.base_delete_one P.base_sample_error P.base_sample_pos P.base_sample_one
    P.base_final_pos P.base_final_one P.base_loss_nonneg P.base_final_error
    P.walk_sample_pos P.walk_final_pos P.walk_final_one P.base_delete_nonneg P.walk_delete_nonneg
    P.base_density_pos P.walk_density P.base_delete_error P.walk_delete_error
  refine ⟨N₁,N₂,?_⟩
  intro V _ Z G h f ℓ s n t len A₀ B₀ DA GA input original fine X Y mB m r₁ r₂ r rDiamond ε γ
    e X' Y' hε hBase hWalk hmB hm hLen hSubX hCoverX hDisX hSizeX
    hSubY hCoverY hDisY hSizeY hX hY bounds
  obtain ⟨hCX,hCovX,hDX,hPairsX⟩ := normalize_chord_reserve_partition Zᶜ G X (finRotate t)
    P.ε₀ P.dB hSubX hCoverX hDisX (fun i => weaken_chord_pair (hX i) hε P.base_density_le)
  obtain ⟨hCY,hCovY,hDY,hPairsY⟩ := normalize_chord_reserve_partition Zᶜ G Y (finRotate len)
    P.εW d hSubY hCoverY hDisY
    (fun i => weaken_chord_pair (hY i) (hε.trans P.walk_input_error) le_rfl)
  have hAll : (univ : Finset (Fin len)).biUnion Y = Zᶜ := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => hSubY i hi, hCoverY x⟩
  have hCard : Fintype.card ↥Zᶜ = len*(4*m) := by
    rw [Fintype.card_coe,←hAll,card_biUnion (fun i _ j _ hij => hDisY hij)]
    simp [hSizeY]
  have hRatio : 2*(Fintype.card ↥Zᶜ:ℝ) ≤ C*(4*m:ℕ) := by
    rw [hCard,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hLen (Nat.cast_nonneg _)
  exact hN Z G fine X' (finRotate t) Y' (finRotate len) r₁ r₂ mB m
    bounds.cutBase bounds.cutWalk bounds.loss hCovX hCovY
    (fun _ _ hij => hDX hij) (fun _ _ hij => hDY hij) hBase hmB
    (fun i => (hCX i).trans (hSizeX i))
    (fun i => hWalk.trans_eq ((hCY i).trans (hSizeY i)).symm)
    hm (fun i => (hCY i).trans (hSizeY i)) hRatio hPairsX hPairsY
    bounds.base_delete bounds.base_cut bounds.base_demand bounds.base_rectangles bounds.base_loss
    bounds.base_loss_budget bounds.walk_delete bounds.walk_cut_pos bounds.walk_cut bounds.walk_demand
    bounds.walk_degree

end OverfullWork.ChenShan
