module

public import OverfullWork.ChenShanRecutAbsorberPairs
public import OverfullWork.ChenShanResidualSpecialFactors
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v w

/-- Keep the three packs in the order used in Granet's proof of Lemma 6.24.
The initial fine pack is available before the chord absorber is chosen.
The coarse pack is then available after removing arcs from the first
half, and the final fine pack after removing the regular remainder from
the second half. All three preserve the actual palette endpoints. -/
theorem exists_recut_replacement_reserves (d₀ : ℝ) (hd : 0 < d₀) (hdOne : d₀ ≤ 1)
    (εCap : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩) :
    let γ := paletteReplacementFraction (d₀/2)
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ εCap.val ∧ 0 < γ ∧ ∃ cellMin₀ : ℕ,
      ∀ (C : ℕ) (β : ℝ), 0 < C → 0 < β → ∃ hostMin : ℕ,
      ∀ {W : Type u} {V : Type v} {I : Type w} {T : Type}
        [Fintype W] [Fintype V] [DecidableEq V] [Fintype I] [Fintype T]
        (emb : W ↪ V) {D : Digraph W} {side : W → Bool}
        {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC sF sC nF nC : ℕ}
        (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
        {core A B : Finset V} {DF GF DC GC : Digraph V}
        {fine : PaletteSpecialFactorInput (Fintype.card T) f ℓF sF nF core A B DF GF}
        {coarse : PaletteSpecialFactorInput 1 7 ℓC sC nC core A B DC GC}
        (P : PaletteSpecialFactorWitness fine) (Q : PaletteSpecialFactorWitness coarse)
        (reserve : Digraph V) (εFinal εFine : ℝ),
        0 ≤ εFinal → 2*εFinal ≤ d₀ →
        max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine →
        εFine ≤ δ/4 →
        (Fintype.card T)*(f*(2*ℓF))+7*(2*ℓC)+Fintype.card (Copy (Fin f) I)*(2*(L+1)) ≤ C →
        hostMin ≤ Fintype.card V →
        β*Fintype.card V ≤ (nF:ℝ) → β*Fintype.card V*(2*((L:ℝ)+1)) ≤ (nC:ℝ) →
        cellMin₀ ≤ nF → cellMin₀ ≤ nC →
        (sF:ℝ) ≤ γ*nF → (sC:ℝ) ≤ γ*nC →
        RecutPathsAbsorber (T := T) emb R fine.clusters coarse.clusters reserve εFinal d₀ →
        ∃ H : Digraph V, H ⊔ (reserve \ H) = reserve ∧ Disjoint H (reserve \ H) ∧
          Nonempty (PaletteSpecialFactorReplacement P H) ∧
          (∀ (removed : Digraph V) (k : ℕ), (k:ℝ) ≤ γ*nC →
            (∀ v, inDegree removed v ≤ k ∧ outDegree removed v ≤ k) →
            Nonempty (PaletteSpecialFactorReplacement Q (H \ removed))) ∧
          (∀ (removed : Digraph V) (k : ℕ), (k:ℝ) ≤ γ*nF →
            (∀ v, inDegree removed v ≤ k ∧ outDegree removed v ≤ k) →
            Nonempty (PaletteSpecialFactorReplacement P ((reserve \ H) \ removed))) ∧
          (∀ i, IsLowerSuperregularPair H δ (d₀/2)
            (coarse.clusters (0,i)) (coarse.clusters (0,finRotate _ i))) ∧
          ∃ (len mW : ℕ) (rows : Fin len → Finset V),
            len = Fintype.card (Copy (Fin f) I)*(2*(L+1)) ∧
            (∀ i, (rows i).card = mW) ∧
            (∀ i, (coarse.clusters i).card = (2*(L+1))*mW) ∧
            Pairwise (fun i j => Disjoint (rows i) (rows j)) ∧
            (∀ x, (∃ i, x ∈ rows i) ↔ ∃ i, x ∈ coarse.clusters i) ∧
            (∀ i, IsLowerSuperregularPair H δ (d₀/2) (rows i) (rows (finRotate len i))) ∧
            ∃ (parent : Fin len → Fin (7*(2*ℓC))) (colour : Fin len → Bool),
              (∀ i, rows i ⊆ coarse.clusters (0,parent i)) ∧
              (∀ j b, partDegree parent colour b j = L+1 ∧
                partDegree (parent ∘ finRotate len) colour b j = L+1) ∧
              ∃ layout : BiWalkOccurrenceLayout (finRotate _) parent colour (L+1),
                ∀ j, coarse.clusters (0,j) ⊆
                  if layout.shore j then (R.shore true).map emb else (R.shore false).map emb := by
  let γ := paletteReplacementFraction (d₀/2)
  obtain ⟨ε₀,hε₀,hγ,nMin,hPack⟩ := exists_uniform_palette_replacement_after_deletion.{v}
    (d₀/2) (by positivity) (by linarith only [hdOne])
  let δ := min (min 1 εCap.val) ε₀
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) εCap.prop) hε₀
  have hδOne : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδCap : δ ≤ εCap.val := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,hδCap,hγ,nMin,?_⟩
  intro C β hC hβ
  obtain ⟨N,hSplit⟩ := exists_half_split_of_superregular_pairs.{v,0} C hC β δ hβ hδ hδOne
  refine ⟨N,?_⟩
  intro W V I T _ _ _ _ _ emb D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀
    ℓF ℓC sF sC nF nC R core A B DF GF DC GC fine coarse P Q reserve εFinal εFine
    hε hDensity hRef hFineSmall hCount hn hMassF hMassC hSizeF hSizeC hRoundF hRoundC hSetup
  have hCoarseSize : 0 < 7*(2*ℓC) := by have := coarse.hℓ; omega
  let i₀ : Fin (7*(2*ℓC)) := ⟨0,hCoarseSize⟩
  obtain ⟨len,mW,rows,hLen,hRowsCard,hCoarseCard,hRowsDis,hRowsCover,hRows,hParents⟩ :=
    hSetup.exists_walk_rows emb R fine.clusters coarse.clusters reserve εFinal d₀ (by have := fine.hf; omega)
  have hSizeIdentity : (nC:ℝ) = (2*((L:ℝ)+1))*(mW:ℝ) := by
    have he := (coarse.cluster_size (0,i₀)).symm.trans (hCoarseCard (0,i₀))
    exact_mod_cast he
  have hRowMass : β*Fintype.card V ≤ (mW:ℝ) := by
    rw [hSizeIdentity,mul_comm (2*((L:ℝ)+1))] at hMassC
    exact (mul_le_mul_iff_of_pos_right (by positivity : 0 < 2*((L:ℝ)+1))).mp hMassC
  have hParentMass : β*Fintype.card V ≤ (nC:ℝ) := by
    rw [hSizeIdentity]
    have hTwo : (1:ℝ) ≤ 2*((L:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) L]
    exact hRowMass.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hTwo)
  let J := ((Fin (Fintype.card T) × Fin (f*(2*ℓF))) ⊕ Fin (7*(2*ℓC))) ⊕ Fin len
  let tests : J → Finset V := Sum.elim (Sum.elim fine.clusters (fun i => coarse.clusters (0,i))) rows
  have : Nonempty J := ⟨.inl (.inr i₀)⟩
  have hCards : Fintype.card J ≤ C := by simpa only [J,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,hLen] using hCount
  have hSizes (j : J) : β*Fintype.card V ≤ ((tests j).card:ℝ) := by
    rcases j with (j | i) | i
    · change β*Fintype.card V ≤ ((fine.clusters j).card:ℝ)
      rwa [fine.cluster_size]
    · change β*Fintype.card V ≤ ((coarse.clusters (0,i)).card:ℝ)
      rwa [coarse.cluster_size]
    · change β*Fintype.card V ≤ ((rows i).card:ℝ)
      rwa [hRowsCard]
  have hFineNonneg : 0 ≤ εFine := (by linarith only [hε] : 0 ≤ 2*εFinal).trans
    ((le_max_left _ _).trans hRef)
  have hCoarseSmall : εFinal ≤ δ/4 := by
    linarith only [hε,(le_max_left _ _).trans hRef,hFineSmall]
  obtain ⟨hFineOld,hCoarseOld⟩ := hSetup.successor_pairs emb R fine.clusters coarse.clusters
    reserve εFinal εFine d₀ (by have := fine.hf; omega) hε hDensity hRef
    (by linarith only [hFineSmall,hδOne])
  obtain ⟨H,_,hUnion,hSep,hKeep⟩ := hSplit tests reserve hCards hn hSizes
  have hFine (j i) := hKeep (.inl (.inl (j,i))) (.inl (.inl (j,finRotate _ i)))
    εFine d₀ hFineNonneg hFineSmall (hFineOld j i)
  have hCoarse (i) := hKeep (.inl (.inr i)) (.inl (.inr (finRotate _ i)))
    εFinal d₀ hε hCoarseSmall (hCoarseOld i)
  have hδSmall : δ ≤ ε₀ := min_le_right _ _
  have hBot (v : V) : inDegree (⊥ : Digraph V) v ≤ 0 ∧ outDegree (⊥ : Digraph V) v ≤ 0 := by
    simp [inDegree,inNeighbours,outDegree]
  have hEq : H \ (⊥ : Digraph V) = H := by
    ext x y
    simp
  have hZero : ((0:ℕ):ℝ) ≤ γ*nF := by
    simpa only [Nat.cast_zero] using
      (mul_nonneg hγ.le (Nat.cast_nonneg nF : (0:ℝ) ≤ nF))
  have hFirst := hPack P H ⊥ δ 0 hδSmall hSizeF hZero hRoundF hBot
    (fun j i => (hFine j i).1)
  refine ⟨H,hUnion,hSep,hEq ▸ hFirst,?_,?_,fun i => (hCoarse i).1,len,mW,rows,hLen,
    hRowsCard,hCoarseCard,hRowsDis,?_,?_,hParents⟩
  · intro removed k hk hLoss
    exact hPack Q H removed δ k hδSmall hSizeC hk hRoundC hLoss
      (fun j i => by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact (hCoarse i).1)
  · intro removed k hk hLoss
    exact hPack P (reserve \ H) removed δ k hδSmall hSizeF hk hRoundF hLoss
      (fun j i => (hFine j i).2)
  · intro x
    simpa only [mem_biUnion,mem_univ,true_and] using (congrArg (x ∈ ·) hRowsCover).to_iff
  · intro i
    exact (hKeep (.inr i) (.inr (finRotate len i)) εFinal d₀ hε hCoarseSmall (hRows i)).1

end OverfullWork.ChenShan.ExpandedCycleVisit
