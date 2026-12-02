module

public import OverfullWork.ChenShanChordReserveOnRecut
public import OverfullWork.ChenShanRecutReplacementReserves
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v w

/-- The physical chord reserve and the three replacements of a fixed
pair of original palette witnesses. -/
def RecutChordAndReplacementReserves
    {V : Type*} [Fintype V] {d₀ : ℝ}
    (param : ChordReserveParameters (d₀/2))
    {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {h f ℓF ℓC sF sC nF nC : ℕ}
    {fine : PaletteSpecialFactorInput h f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 ℓC sC nC Zᶜ A B DC GC}
    (P : PaletteSpecialFactorWitness fine) (Q : PaletteSpecialFactorWitness coarse)
    (reserve : Digraph V) (m r₁ r₂ r : ℕ) : Prop :=
  ∃ H : Digraph V, H ⊔ (reserve \ H) = reserve ∧ Disjoint H (reserve \ H) ∧
    ∃ First : PaletteSpecialFactorReplacement P H,
    ∃ (len slots : ℕ) (rows : Fin len → Finset V)
      (parent : Fin len → Fin (7*(2*ℓC))) (colour : Fin len → Bool)
      (Base : Digraph ↥Zᶜ) (quarters : Fin len × Fin 4 → Finset ↥Zᶜ)
      (M : ∀ i, Fin r₂ → quarters i ≃ quarters (((finRotate len).prodCongr (Equiv.refl (Fin 4))) i)),
    let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
    let Lbase := liftDirectedPair e e Base
    let U := liftDirectedPair e e (successorCellMatchingUnion quarters
      ((finRotate len).prodCongr (Equiv.refl (Fin 4))) M)
    let CA := Lbase ⊔ U
    CA ≤ H \ First.arcUnion ∧ Disjoint Lbase U ∧
    (∀ v, let k := if v ∈ Z then 0 else r₁+r₂
      inDegree CA v = k ∧ outDegree CA v = k) ∧
    (∃ η : ℝ, 0 < η ∧ η ≤ param.ε₀ ∧
      ∀ i, IsLowerSuperregularPair H η (d₀/2)
        (coarse.clusters (0,i)) (coarse.clusters (0,finRotate _ i))) ∧
    nC = (2*slots)*(4*m) ∧
    (∃ eqWidth : f*(2*ℓF) = 7*(2*ℓC), ∀ j i,
      fine.clusters (j,i) ⊆ coarse.clusters (0,finCongr eqWidth i)) ∧
    (∀ i, rows i ⊆ coarse.clusters (0,parent i)) ∧
    (∃ layout : BiWalkOccurrenceLayout (finRotate _) parent colour slots,
      ∀ j, coarse.clusters (0,j) ⊆ if layout.shore j then B else A) ∧
    (∀ j v, (∃ z, v ∈ quarters (j,z)) ↔ v.val ∈ rows j) ∧
    (∀ v, ∃ i, v ∈ quarters i) ∧
    (∀ i, (quarters i).card = m) ∧ Pairwise (fun i j => Disjoint (quarters i) (quarters j)) ∧
    (∀ i a b, a ≠ b → ∀ x, M i a x ≠ M i b x) ∧
    (∀ i, IsSuperregularPair Base param.ηB ((r₁:ℝ)/nC)
      ((coarse.clusters (0,i)).subtype (· ∈ Zᶜ))
      ((coarse.clusters (0,finRotate _ i)).subtype (· ∈ Zᶜ))) ∧
    (∀ x y, Base.Adj x y → ∃ i, x.val ∈ coarse.clusters (0,i) ∧
      y.val ∈ coarse.clusters (0,finRotate _ i)) ∧
    Nonempty (PaletteSpecialFactorReplacement Q (H \ (CA ⊔ First.arcUnion))) ∧
    ∀ J : Digraph V, (∀ v, inDegree J v ≤ r ∧ outDegree J v ≤ r) →
      Nonempty (PaletteSpecialFactorReplacement P ((reserve \ H) \ J))

/-- Change the spelling of the core in a palette without changing its
clusters, colored edges, or paths. -/
def paletteInputCastCore
    {V : Type*} [Fintype V] {core core' A B : Finset V}
    {h f ℓ s n : ℕ} {D G : Digraph V}
    (e : core = core')
    (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) :
    PaletteSpecialFactorInput h f ℓ s n core' A B D G :=
  e ▸ I

def paletteWitnessCastCore
    {V : Type*} [Fintype V] {core core' A B : Finset V}
    {h f ℓ s n : ℕ} {D G : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (e : core = core') (P : PaletteSpecialFactorWitness I) :
    PaletteSpecialFactorWitness (paletteInputCastCore e I) := by
  subst core'
  exact P

@[simp] theorem paletteInputCastCore_clusters
    {V : Type*} [Fintype V] {core core' A B : Finset V}
    {h f ℓ s n : ℕ} {D G : Digraph V}
    (e : core = core') (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) :
    (paletteInputCastCore e I).clusters = I.clusters := by
  subst core'
  rfl

@[simp] theorem paletteWitnessCastCore_arc
    {V : Type*} [Fintype V] {core core' A B : Finset V}
    {h f ℓ s n : ℕ} {D G : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (e : core = core') (P : PaletteSpecialFactorWitness I) (i : Fin s)
    (a : (Fin h × Fin f) × (Fin (2*ℓ) × Fin n)) :
    (paletteWitnessCastCore e P).arc i a = P.arc i a := by
  subst core'
  rfl

@[simp] theorem paletteWitnessCastCore_realEdges
    {V : Type*} [Fintype V] {core core' A B : Finset V}
    {h f ℓ s n : ℕ} {D G : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (e : core = core') (P : PaletteSpecialFactorWitness I) :
    (paletteWitnessCastCore e P).realEdges = P.realEdges := by
  subst core'
  rfl

/-- Express the chord result on the core used by the path constructor,
which indexes the two shores by their union. -/
def RecutChordOnCore
    {V : Type*} [Fintype V] {d₀ : ℝ}
    (param : ChordReserveParameters (d₀/2))
    {core A B : Finset V} {DF GF DC GC : Digraph V}
    {h f ℓF ℓC sF sC nF nC : ℕ}
    {fine : PaletteSpecialFactorInput h f ℓF sF nF core A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 ℓC sC nC core A B DC GC}
    (P : PaletteSpecialFactorWitness fine) (Q : PaletteSpecialFactorWitness coarse)
    (reserve : Digraph V) (m r₁ r₂ r : ℕ) : Prop :=
  let e : core = (coreᶜ)ᶜ := (compl_compl core).symm
  RecutChordAndReplacementReserves (Z := coreᶜ) param
    (paletteWitnessCastCore e P) (paletteWitnessCastCore e Q) reserve m r₁ r₂ r

set_option maxHeartbeats 2000000 in
/-- Construct the chord reserve and the replacements in the order of
Granet's three claims, from the same recut and the same round margins.
The first fine pack is removed before the chord reserve is built.
Their union is removed before the coarse pack is built. -/
theorem exists_recut_chord_and_replacement_reserves
    (d₀ : ℝ) (hd : 0 < d₀) (hdOne : d₀ ≤ 1)
    (param : ChordReserveParameters (d₀/2)) :
    let γ := paletteReplacementFraction (d₀/2)
    ∃ δ : ℝ, 0 < δ ∧ ∃ cellMin₀ : ℕ,
      ∀ (CWalk : ℝ), 0 < CWalk → ∃ baseMin walkMin : ℕ,
      ∀ (C : ℕ) (β : ℝ), 0 < C → 0 < β → ∃ hostMin : ℕ,
        ∀ {W : Type u} {V : Type v} {I : Type w} {T : Type}
          [Fintype W] [Fintype V] [Fintype I] [Fintype T]
          (emb : W ↪ V) {D : Digraph W} {side : W → Bool}
          {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC sF sC nF nC : ℕ}
          (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
          (Z : Finset V) {A B : Finset V} {DF GF DC GC : Digraph V}
          {fine : PaletteSpecialFactorInput (Fintype.card T) f ℓF sF nF Zᶜ A B DF GF}
          {coarse : PaletteSpecialFactorInput 1 7 ℓC sC nC Zᶜ A B DC GC}
          (P : PaletteSpecialFactorWitness fine) (Q : PaletteSpecialFactorWitness coarse)
          (reserve : Digraph V) (εFinal εFine : ℝ) (m r₁ r₂ r : ℕ),
          0 ≤ εFinal → 2*εFinal ≤ d₀ →
          max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine → εFine ≤ δ/4 →
          (Fintype.card T)*(f*(2*ℓF))+7*(2*ℓC)+Fintype.card (Copy (Fin f) I)*(2*(L+1)) ≤ C →
          2*((Fintype.card (Copy (Fin f) I)*(2*(L+1)):ℕ):ℝ) ≤ CWalk →
          hostMin ≤ Fintype.card V →
          β*Fintype.card V ≤ (nF:ℝ) → β*Fintype.card V*(2*((L:ℝ)+1)) ≤ (nC:ℝ) →
          cellMin₀ ≤ nF → cellMin₀ ≤ nC → baseMin ≤ nC → walkMin ≤ 4*m →
          0 < m → nC = (2*(L+1))*(4*m) →
          ChordReserveRoundMargins param nC m nF r₁ r₂ sF r sC γ →
          A = (R.shore false).map emb → B = (R.shore true).map emb →
          RecutPathsAbsorber (T := T) emb R fine.clusters coarse.clusters reserve εFinal d₀ →
          RecutChordAndReplacementReserves param P Q reserve m r₁ r₂ r := by
  obtain ⟨δ,hδ,hδCap,hγ,cellMin₀,hSplit⟩ :=
    exists_recut_replacement_reserves.{u,v,w} d₀ hd hdOne
      (εCap := ⟨param.ε₀,param.initial_pos⟩)
  refine ⟨δ,hδ,cellMin₀,?_⟩
  intro CWalk hCWalk
  obtain ⟨N₁,N₂,hChord⟩ :=
    exists_chord_reserve_on_recut_partitions.{v} (d₀/2) param CWalk hCWalk
  refine ⟨N₁,N₂,?_⟩
  intro C β hC hβ
  obtain ⟨N,hApply⟩ := hSplit C β hC hβ
  refine ⟨N,?_⟩
  intro W V I T _ _ _ _ emb D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀
    ℓF ℓC sF sC nF nC R Z A B DF GF DC GC fine coarse P Q reserve εFinal εFine
    m r₁ r₂ r hε hDensity hRef hFineSmall hCount hLen hN hMassF hMassC hFineCut hCoarseCut
    hBase hWalk hm hSizeEq bounds hA hB hSetup
  obtain ⟨H,hUnion,hSep,⟨First⟩,hCoarse,hFine,hBasePairs,len,mW,rows,hLenEq,
    hRowsCard,hParentToRow,hRowsDis,hRowsCover,hRowPairs,parent,colour,hParent,_,hLayout⟩ :=
    hApply emb R P Q reserve εFinal εFine hε hDensity hRef hFineSmall hCount hN
      hMassF hMassC hFineCut hCoarseCut bounds.fine_rounds bounds.coarse_rounds hSetup
  let i₀ : Fin (7*(2*ℓC)) := ⟨0,by have := coarse.hℓ; omega⟩
  have hRowSize : mW = 4*m := by
    have he := (hParentToRow (0,i₀)).symm.trans ((coarse.cluster_size (0,i₀)).trans hSizeEq)
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hRowsCore (x : V) : (∃ i, x ∈ rows i) ↔ x ∈ Zᶜ :=
    (hRowsCover x).trans ⟨fun ⟨i,hi⟩ => coarse.cluster_in_core i hi,coarse.cluster_cover x⟩
  have hBaseCover (x : V) (hx : x ∈ Zᶜ) : ∃ i, x ∈ coarse.clusters (0,i) := by
    obtain ⟨⟨j,i⟩,hi⟩ := coarse.cluster_cover x hx
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨i,hi⟩
  obtain ⟨Base,quarters,M,hCASub,hCompDis,hBaseReg,hBaseSupport,hQRows,hQSize,hQDis,hM,hDeg⟩ :=
    hChord Z H First (fun i => coarse.clusters (0,i)) rows nC m r₁ r₂ r sC δ _ hδCap
      hBase hWalk coarse.hn hm (by simpa only [hLenEq] using hLen)
      (fun i => coarse.cluster_in_core (0,i)) hBaseCover
      (fun _ _ hij => coarse.cluster_disjoint (fun he => hij (congrArg Prod.snd he)))
      (fun i => coarse.cluster_size (0,i))
      (fun i _ hx => (hRowsCore _).mp ⟨i,hx⟩)
      (fun x hx => (hRowsCore x).mpr hx)
      hRowsDis (fun i => (hRowsCard i).trans hRowSize) hBasePairs hRowPairs bounds
  let e : ↥Zᶜ ↪ V := Function.Embedding.subtype (· ∈ Zᶜ)
  let CA := liftDirectedPair e e Base ⊔ liftDirectedPair e e (successorCellMatchingUnion quarters
    ((finRotate len).prodCongr (Equiv.refl (Fin 4))) M)
  have hDelDis : Disjoint CA First.arcUnion := disjoint_iff_inf_le.mpr fun _ _ h =>
    (hCASub h.1).2 h.2
  have hLoss (x : V) :
      inDegree (CA ⊔ First.arcUnion) x ≤ r₁+r₂+sF ∧
      outDegree (CA ⊔ First.arcUnion) x ≤ r₁+r₂+sF := by
    obtain ⟨ho,hi⟩ := degrees_sup_of_disjoint CA First.arcUnion (disjoint_iff_inf_le.mp hDelDis) x
    obtain ⟨hCI,hCO⟩ := hDeg x
    obtain ⟨hFI,hFO⟩ := First.arcUnion_semidegrees x
    change inDegree CA x = _ at hCI
    change outDegree CA x = _ at hCO
    rw [hi,ho,hCI,hCO,hFI,hFO]
    by_cases hx : x ∈ Z <;> simp [hx]
  have hFineSub := hSetup.fine_le_coarse emb R fine.clusters coarse.clusters reserve εFinal d₀
  refine ⟨H,hUnion,hSep,First,len,L+1,rows,parent,colour,Base,quarters,M,hCASub,hCompDis,hDeg,⟨δ,hδ,hδCap,hBasePairs⟩,hSizeEq,
    hFineSub,hParent,?_,?_,?_,hQSize,
    hQDis,hM,hBaseReg,?_,hCoarse _ _ bounds.coarse_delete hLoss,
    fun J hJ => hFine J r bounds.fine_delete hJ⟩
  · simpa only [hA,hB] using hLayout
  · intro j v
    exact (hQRows j v).trans mem_subtype
  · intro v
    obtain ⟨j,hj⟩ := (hRowsCore v.val).mpr v.prop
    obtain ⟨a,ha⟩ := (hQRows j v).mpr (mem_subtype.mpr hj)
    exact ⟨(j,a),ha⟩
  · intro x y he
    obtain ⟨i,hx,hy⟩ := hBaseSupport x y he
    exact ⟨i,mem_subtype.mp hx,mem_subtype.mp hy⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
