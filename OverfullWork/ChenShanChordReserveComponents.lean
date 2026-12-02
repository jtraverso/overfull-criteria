module

public import OverfullWork.ChenShanResidualSpecialFactors
public import OverfullWork.KuhnOsthusChordReserveConstruction
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion InducedDigraphSampling
open scoped Classical

universe u

set_option maxHeartbeats 1500000

/-- Put the physical cycle clusters or walk rows in retained-core
coordinates. Cardinalities, coverage, and the same superregular pairs
are preserved. -/
theorem normalize_chord_reserve_partition {V J : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : Digraph V) (X : J → Finset V) (σ : Equiv.Perm J)
    (ε d : ℝ) (hSub : ∀ i, X i ⊆ S) (hCover : ∀ x ∈ S, ∃ i, x ∈ X i)
    (hDis : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hPairs : ∀ i, IsLowerSuperregularPair G ε d (X i) (X (σ i))) :
    let Y i := (X i).subtype (· ∈ S)
    (∀ i, (Y i).card = (X i).card) ∧ (∀ v : S, ∃ i, v ∈ Y i) ∧
      Pairwise (fun i j => Disjoint (Y i) (Y j)) ∧
      ∀ i, IsLowerSuperregularPair (induced G S) ε d (Y i) (Y (σ i)) := by
  intro Y
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hMap (i : J) : (Y i).map e = X i := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact mem_subtype.mp hv
    · intro hx
      exact mem_map.mpr ⟨⟨x,hSub i hx⟩,mem_subtype.mpr hx,rfl⟩
  refine ⟨fun i => (card_map e).symm.trans (congrArg Finset.card (hMap i)),?_,?_,?_⟩
  · intro v
    obtain ⟨i,hi⟩ := hCover v v.prop
    exact ⟨i,mem_subtype.mpr hi⟩
  · intro i j hij
    exact disjoint_left.mpr fun v hi hj => disjoint_left.mp (hDis hij)
      (mem_subtype.mp hi) (mem_subtype.mp hj)
  · intro i
    obtain ⟨ρ,hρ,hOne,hPair⟩ := hPairs i
    refine ⟨ρ,hρ,hOne,superregular_pullDirectedPair G e e _ _ ε ρ ?_⟩
    rwa [hMap,hMap]

/-- Construct the two physical components of the chord absorber after
reserving the initial fine special factors. This is the reserve part
of Granet's Lemma C.1(i), using the quantitative cycle and walk pair
construction of Kühn–Osthus. The ordinary vertices are the retained
core, and the special factors have no arcs on its complement. -/
theorem exists_chord_reserve_components_after_palette
    (C ε₀ εD εB ηB δB εW ηW dB dW aD aW : ℝ)
    (hC : 0 < C) (hεD : 0 < εD) (hεD₁ : εD ≤ 1) (hSmall : εD ≤ εB/4)
    (hεB : 0 < εB) (hεB₁ : εB ≤ 1) (hηB : 0 < ηB) (hηB₁ : ηB ≤ 1)
    (hδB : 0 ≤ δB) (hTolB : 2*(εB+δB) ≤ ηB)
    (hεW : 0 < εW) (hηW : 0 < ηW) (hηW₁ : ηW ≤ 1)
    (haD : 0 ≤ aD) (haW : 0 ≤ aW) (hdB : 0 < dB) (hFloorW : 2*εW ≤ dW)
    (hTolD : 2*(ε₀+aD) ≤ εD) (hTolW : 2*(4*εW+aW) ≤ ηW) :
    ∃ N₁ N₂ : ℕ, ∀ {V : Type u} {I J : Type*} [Fintype V]
      (Z : Finset V) (G : Digraph V)
      {h f ℓ s n : ℕ} {A₀ B₀ : Finset V} {DA GA : Digraph V}
      {input : PaletteSpecialFactorInput h f ℓ s n Zᶜ A₀ B₀ DA GA}
      {original : PaletteSpecialFactorWitness input}
      (P : PaletteSpecialFactorReplacement original G)
      (A : I → Finset ↥Zᶜ) (σ : Equiv.Perm I) (D : J → Finset ↥Zᶜ) (ω : Equiv.Perm J)
      (r₁ r₂ mB m h₁ h₂ loss : ℕ),
      let R := induced G Zᶜ
      let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
      (∀ x, ∃ i, x ∈ A i) → (∀ x, ∃ j, x ∈ D j) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
      N₁ ≤ mB → 0 < mB → (∀ i, (A i).card = mB) →
      (∀ j, N₂ ≤ (D j).card) → 0 < m → (∀ j, (D j).card = 4*m) →
      2*(Fintype.card ↥Zᶜ:ℝ) ≤ C*(4*m:ℕ) →
      (∀ i, IsLowerSuperregularPair R ε₀ dB (A i) (A (σ i))) →
      (∀ j, IsLowerSuperregularPair R εW dW (D j) (D (ω j))) →
      (s:ℝ) ≤ aD*((mB:ℝ)*εD) →
      (mB:ℝ)*εB ≤ h₁ →
      (((r₁+2*h₁ : ℕ):ℝ) ≤ (dB-εB)*(mB:ℝ)) →
      (r₁:ℝ) ≤ (dB-2*εB)*(mB:ℝ) →
      (dB+εB)*(mB:ℝ) ≤ (r₁:ℝ)+loss →
      (loss:ℝ) ≤ δB*((mB:ℝ)*ηB) →
      ((r₁+s:ℕ):ℝ) ≤ aW*((m:ℝ)*ηW) →
      0 < h₂ → (m:ℝ)*ηW ≤ h₂ → (r₂:ℝ) < (dW-2*ηW)*h₂ →
      ((h₂+r₂:ℕ):ℝ) ≤ (dW-ηW)*(m:ℝ) →
      ∃ (B : Digraph ↥Zᶜ) (Q : J × Fin 4 → Finset ↥Zᶜ)
        (M : ∀ i, Fin r₂ → Q i ≃ Q ((ω.prodCongr (Equiv.refl (Fin 4))) i)),
        let L := liftDirectedPair e e B
        let U := liftDirectedPair e e (successorCellMatchingUnion Q
          (ω.prodCongr (Equiv.refl (Fin 4))) M)
        let CA := L ⊔ U
        CA ≤ G \ P.arcUnion ∧ Disjoint L U ∧
        (∀ i, IsSuperregularPair B ηB ((r₁:ℝ)/mB) (A i) (A (σ i))) ∧
        (∀ x y, B.Adj x y → ∃ i, x ∈ A i ∧ y ∈ A (σ i)) ∧
        (∀ j v, (∃ h, v ∈ Q (j,h)) ↔ v ∈ D j) ∧
        (∀ i, (Q i).card = m) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
        (∀ i p z, p ≠ z → ∀ x, M i p x ≠ M i z x) ∧
        ∀ v, let d := if v ∈ Z then 0 else r₁+r₂
          inDegree CA v = d ∧ outDegree CA v = d := by
  obtain ⟨N₁,N₂,hConstruct⟩ := kuhn_osthus_lemma_9_4_of_normalized_pairs.{u}
    C ε₀ εD εB ηB δB εW ηW dB dW aD aW hC hεD hεD₁ hSmall hεB hεB₁ hηB hηB₁
    hδB hTolB hεW hηW hηW₁ haD haW hdB hFloorW hTolD hTolW
  refine ⟨N₁,N₂,?_⟩
  intro V I J _ Z G h f ℓ s n A₀ B₀ DA GA input original P A σ D ω r₁ r₂ mB m h₁ h₂ loss R e
    hCoverA hCoverD hDisA hDisD hMinY hY hCardA hMinD hm hCardD hRatio hPairA hPairD
    hDelA hCutA hDemandA hDegA hLossA hBudgetA hDelD hh₂ hCutD hDemandD hDegD
  obtain ⟨B,Q,M,hB,hW,hBP,hBN,hQC,hQS,hQD,hMD,hTot⟩ :=
    hConstruct G P.arcUnion Z A σ D ω 0 r₁ r₂ s mB m h₁ h₂ loss P.arcUnion_le
      (fun v => by by_cases hv : v ∈ Z <;> simpa [hv] using P.arcUnion_semidegrees v)
      hCoverA hCoverD hDisA hDisD hMinY hY hCardA hMinD hm hCardD hRatio hPairA hPairD
      hDelA hCutA hDemandA hDegA hLossA hBudgetA hDelD hh₂ hCutD hDemandD hDegD
  let L := liftDirectedPair e e B
  let U := liftDirectedPair e e (successorCellMatchingUnion Q
    (ω.prodCongr (Equiv.refl (Fin 4))) M)
  have hU : U ≤ G \ P.arcUnion := fun _ _ h => ⟨(hW h).1,fun he => (hW h).2 (Or.inl he)⟩
  obtain ⟨_,hEL,hEU,hLU,hDegree⟩ := hTot
  refine ⟨B,Q,M,sup_le hB hU,hLU,hBP,hBN,?_,hQS,hQD,hMD,?_⟩
  · intro j v
    simpa only [mem_biUnion,mem_univ,true_and] using (congrArg (v ∈ ·) (hQC j)).to_iff
  intro v
  change inDegree (L ⊔ U) v = (if v ∈ Z then 0 else r₁+r₂) ∧
    outDegree (L ⊔ U) v = (if v ∈ Z then 0 else r₁+r₂)
  have hDis : Disjoint P.arcUnion (L ⊔ U) := hEL.sup_right hEU
  obtain ⟨ho,hi⟩ := degrees_sup_of_disjoint P.arcUnion (L ⊔ U) (disjoint_iff_inf_le.mp hDis) v
  have hTotal := hDegree v
  change (inDegree ((P.arcUnion ⊔ L) ⊔ U) v = _ ∧
    outDegree ((P.arcUnion ⊔ L) ⊔ U) v = _) at hTotal
  rw [sup_assoc,hi,ho] at hTotal
  obtain ⟨hEi,hEo⟩ := P.arcUnion_semidegrees v
  by_cases hv : v ∈ Z
  · simp [hv] at hEi hEo hTotal ⊢
    omega
  · simp [hv] at hEi hEo hTotal ⊢
    omega

end OverfullWork.ChenShan
