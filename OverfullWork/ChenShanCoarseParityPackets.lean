module

public import OverfullWork.ChenShanChordOrdinaryIntervals
public import OverfullWork.KuhnOsthusParityWindingFactors

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion InducedDigraphSampling DirectedRegularPairs
open scoped Classical

/-- Use the actual coarse replacements as the packets of the parity
absorber. The empty exceptional side is introduced only after restricting
to the retained core. The packet union is exactly the original coarse
replacement arc union on that core. -/
theorem PaletteSpecialFactorReplacement.exists_coarse_parity_packets
    {V : Type*} [Fintype V] {core A B : Finset V} {D G H : Digraph V}
    {q r m : ℕ} {I : PaletteSpecialFactorInput 1 7 q r m core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H) :
    letI : DecidableEq ↥core := Classical.decEq _
    let Z : Finset ↥core := ∅
    let e := (exceptionalCoordinates Z).toEmbedding
    let emb : ↥Zᶜ ↪ ↥core := Function.Embedding.subtype _
    let idx : Fin (7*(2*q)) ≃ Fin (14*q) := finCongr (by omega)
    let C (i : Fin 1 × Fin (7*(2*q))) := (I.clusters i).subtype (· ∈ core)
    let hk : 0 < 14*q := by have := I.hℓ; omega
    ∃ X : Fin (14*q) → Finset ↥Zᶜ,
      (∀ j, (X (idx j)).map emb = C (0,j)) ∧
      (∀ i, (X i).card = m) ∧ (∀ x, ∃ i, x ∈ X i) ∧
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧
      ∃ packets : Fin r → ParityExceptionalPacket
          (pullDirectedPair e e (induced H core)) (cyclicCluster X hk) q,
        (⨆ i, (packets i).original) = pullDirectedPair e e (induced P.arcUnion core) ∧
        Pairwise (fun i j => Disjoint (packets i).original (packets j).original) ∧
        (∀ x : ↥Zᶜ ⊕ ↥Z, let d := match x with | .inl _ => r | .inr _ => 7*r
          inDegree (⨆ i, (packets i).original) x = d ∧
          outDegree (⨆ i, (packets i).original) x = d) ∧
        ∀ t i, (packets t).absorptionOrder i =
          pullDirectedPair e e (induced (P.paths (0,parityIntervalOrder i) t).unionPaths core) := by
  classical
  intro Z e emb idx C hk
  letI : DecidableEq ↥core := Classical.decEq _
  let X (i : Fin (14*q)) := (C (0,idx.symm i)).subtype (· ∈ Zᶜ)
  have hMap (i : Fin (14*q)) : (X i).map emb = C (0,idx.symm i) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact mem_subtype.mp hv
    · intro hx
      exact mem_map.mpr ⟨⟨x,by simp [Z]⟩,mem_subtype.mpr hx,rfl⟩
  have hCSize (j : Fin (7*(2*q))) : (C (0,j)).card = m := by
    let e₀ : ↥core ↪ V := Function.Embedding.subtype _
    have he : (C (0,j)).map e₀ = I.clusters (0,j) := by
      ext v
      constructor
      · rintro hv
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
        exact mem_subtype.mp hx
      · intro hv
        exact mem_map.mpr ⟨⟨v,I.cluster_in_core _ hv⟩,mem_subtype.mpr hv,rfl⟩
    exact (card_map e₀).symm.trans ((congrArg Finset.card he).trans (I.cluster_size _))
  have hSize (i : Fin (14*q)) : (X i).card = m :=
    (card_map emb).symm.trans ((congrArg Finset.card (hMap i)).trans (hCSize (idx.symm i)))
  have hCover (v : ↥Zᶜ) : ∃ i, v ∈ X i := by
    obtain ⟨⟨j,i⟩,hi⟩ := I.cluster_cover v.val.val v.val.prop
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    refine ⟨idx i,mem_subtype.mpr (mem_subtype.mpr ?_)⟩
    simpa only [idx.symm_apply_apply] using hi
  have hApart : Pairwise (fun i j => Disjoint (X i) (X j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (I.cluster_disjoint (show (0,idx.symm i) ≠ (0,idx.symm j) from
      fun h => hij (idx.symm.injective (congrArg Prod.snd h))))
      (mem_subtype.mp (mem_subtype.mp hx)) (mem_subtype.mp (mem_subtype.mp hy))
  obtain ⟨F,hF,_,hFDis,hFUnion⟩ := P.exists_ordinary_intervals
  have hNE : Nonempty ↥Zᶜ := ⟨(card_pos.mp ((hSize ⟨0,hk⟩).symm ▸ I.hn)).choose⟩
  have hProjection := @parity_packets_of_original_winding_factors ↥core _
    (induced H core) q r m Z hNE X (by have := I.hℓ; omega)
    hCover (fun _ _ hij => hApart hij) hSize
  dsimp only at hProjection
  have he (i : Fin (7*(2*q))) : (X (idx i)).map emb = C (0,i) := by
    rw [hMap,idx.symm_apply_apply]
  let cells (j : Fin 1 × Fin (7*(2*q))) := (X (idx j.2)).map emb
  have hCells : C = cells := by
    funext j
    obtain ⟨s,i⟩ := j
    rw [show s = 0 from Subsingleton.elim _ _]
    exact (he i).symm
  let next := (Equiv.refl (Fin 1)).prodCongr (finRotate 7)
  let area (cells : Fin 1 × Fin (7*(2*q)) → Finset ↥core) (j : Fin 1 × Fin 7) :=
    (univ : Finset (Fin (2*q))).biUnion (fun i => cells (j.1,intervalPosition j.2 i))
  let start (cells : Fin 1 × Fin (7*(2*q)) → Finset ↥core) (j : Fin 1 × Fin 7) :=
    cells (j.1,intervalPosition j.2 ⟨0,by omega⟩)
  let F' (i : Fin r) (j : Fin 1 × Fin 7) :=
    (F i j).castSets
      (congrArg (fun C₀ => area C₀ j ∪ start C₀ (next j)) hCells)
      (congrArg (fun C₀ => start C₀ j) hCells) (congrArg (fun C₀ => start C₀ (next j)) hCells)
  have hArcs (i : Fin r) (j : Fin 1 × Fin 7) : (F' i j).digraph = (F i j).digraph :=
    OriginalInterval.castSets_digraph _ _ _ _
  obtain ⟨packets,hE,hDis,hReg,hMark⟩ := hProjection F' (by simpa only [hArcs] using hFDis)
  simp only [hArcs] at hE
  refine ⟨X,he,hSize,hCover,hApart,packets,hE.trans (congrArg (pullDirectedPair e e) hFUnion),hDis,?_,?_⟩
  · intro x
    cases x with
    | inl x => exact hReg (.inl x)
    | inr x => exact hReg (.inr x)
  · intro t i
    rw [hMark,hArcs,hF]

end OverfullWork.ChenShan
