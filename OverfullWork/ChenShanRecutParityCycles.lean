module

public import OverfullWork.ChenShanCoarseParityAbsorber
public import OverfullWork.ChenShanRecutChordCycles

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs InducedDigraphSampling
open scoped Classical

universe u

/-- Completed cycles with the marked paths excluded from the physical partition. -/
def RecutRemainderCycles
    {V : Type*} [Fintype V] {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {p f ℓF q sF sC nF nC r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
    (finePaths : PaletteSpecialFactorWitness fine) (coarsePaths : PaletteSpecialFactorWitness coarse)
    (reserve H CA J : Digraph V) (T : Digraph ↥Zᶜ) (C : Digraph V)
    (P : PaletteSpecialFactorReplacement coarsePaths (H \ C)) : Prop :=
  ∃ (Late : PaletteSpecialFactorReplacement finePaths ((reserve \ H) \ J))
    (F : Fin (r*(f*(f*(2*ℓF)))) → Equiv.Perm ↥Zᶜ)
    (Q : Fin (sC*7) → Equiv.Perm ↥Zᶜ)
    (mark : (Fin sF × (Fin p × Fin f)) ≃ Fin (r*(f*(f*(2*ℓF))))),
  (∀ i, HasSpanningCycle (fun x y => F i x = y)) ∧
  (∀ i, HasSpanningCycle (fun x y => Q i x = y)) ∧
  (∀ i j, i ≠ j → ∀ v, F i v ≠ F j v) ∧
  (∀ i j, i ≠ j → ∀ v, Q i v ≠ Q j v) ∧
  (∀ b, induced (Late.paths b.2 b.1).unionPaths Zᶜ ≤ ⟨fun x y => F (mark b) x = y⟩) ∧
  (∀ i j, induced (P.paths (0,parityIntervalOrder j) i).unionPaths Zᶜ ≤
    ⟨fun x y => Q (finProdFinEquiv (i,j)) x = y⟩) ∧
  (∀ i, ∃! b : Fin sF × (Fin p × Fin f),
    induced (Late.paths b.2 b.1).unionPaths Zᶜ ≤ ⟨fun x y => F i x = y⟩) ∧
  (∀ i, ∃! b : Fin sC × Fin 7,
    induced (P.paths (0,parityIntervalOrder b.2) b.1).unionPaths Zᶜ ≤
      ⟨fun x y => Q i x = y⟩) ∧
  let X := matchingUnion F \ induced Late.arcUnion Zᶜ
  let Y := matchingUnion Q \ induced P.arcUnion Zᶜ
  Disjoint X Y ∧ X ⊔ Y = induced J Zᶜ ⊔ induced CA Zᶜ ⊔ T

/-- Absorption with both physical reserves fixed before supplying the ordinary remainder. -/
def RecutAbsorbsRemainder
    {V : Type*} [Fintype V] {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {p f ℓF q sF sC nF nC r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
    (finePaths : PaletteSpecialFactorWitness fine) (coarsePaths : PaletteSpecialFactorWitness coarse)
    (reserve H CA : Digraph V) (T : Digraph ↥Zᶜ) : Prop :=
  ∃ (C : Digraph V) (P : PaletteSpecialFactorReplacement coarsePaths (H \ C)),
  CA ≤ C ∧ C ≤ H ∧
  ∀ J : Digraph V,
    (∀ v, inDegree J v ≤ r ∧ outDegree J v ≤ r) →
    (∀ v : ↥Zᶜ, inDegree (induced J Zᶜ) v = r ∧ outDegree (induced J Zᶜ) v = r) →
    (∀ x y : ↥Zᶜ, (induced J Zᶜ).Adj x y →
      (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) →
    Disjoint J CA → Disjoint T (induced J Zᶜ) →
    RecutRemainderCycles (r := r) finePaths coarsePaths reserve H CA J T C P

/-- The two marked cycle families produced from the same retained
core, with the exact partition of the physical arcs after removing the marks. -/
def RecutMarkedParityCycles
    {V : Type*} [Fintype V] {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {p f ℓF q sF sC nF nC r₁ r₂ r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
    (finePaths : PaletteSpecialFactorWitness fine) (coarsePaths : PaletteSpecialFactorWitness coarse)
    (reserve : Digraph V) : Prop :=
  ∃ (H CA : Digraph V) (T : Digraph ↥Zᶜ),
    H ≤ reserve ∧ CA ≤ H ∧ T ≤ induced (H \ CA) Zᶜ ∧
    (∀ x y, CA.Adj x y → x ∈ Zᶜ ∧ y ∈ Zᶜ) ∧
    (∀ v : ↥Zᶜ, inDegree (induced CA Zᶜ) v = r₁+r₂ ∧
      outDegree (induced CA Zᶜ) v = r₁+r₂) ∧
    (∀ v, inDegree T v = 5*sC ∧ outDegree T v = 5*sC) ∧
    RecutAbsorbsRemainder (r := r) finePaths coarsePaths reserve H CA T

set_option maxHeartbeats 3500000 in
/-- Complete the parity stage on the same recut as the chord stage. For
each allowed remainder, the two families partition its physical arcs
together with the chord and parity reserves once their marks are removed. -/
theorem RecutChordCycleCompletion.exists_parity_cycles
    (q : ℕ) (hq : 15 ≤ q) (d₀ : ℝ) (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1) :
    let a := parityRoutingTolerance (d₀/2)/256
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V]
      {Z A B : Finset V} {DF GF DC GC reserve : Digraph V}
      {p f ℓF sF sC nF nC m r₁ r₂ r : ℕ}
      {param : ChordReserveParameters (d₀/2)}
      {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
      {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
      {finePaths : PaletteSpecialFactorWitness fine} {coarsePaths : PaletteSpecialFactorWitness coarse},
      RecutChordCycleCompletion param (r₁ := r₁) (r₂ := r₂) (r := r) finePaths coarsePaths reserve →
      f*(2*ℓF) = 7*(2*q) →
      sC+(p*f-1)*sF = r₁+r₂+r →
      nC = 2*m → param.ε₀ ≤ a → 0 < m → N ≤ 2*m →
      ((r₁+r₂+sF:ℕ):ℝ) ≤ a*((2*m:ℕ)*(4*a)) →
      (sC:ℝ) ≤ a*((2*m:ℕ)*(10*a)) →
      ((6*sC:ℕ):ℝ) ≤ a*((2*m:ℕ)*(22*a)) → 3 ≤ a^2*(2*m:ℕ) →
      RecutMarkedParityCycles (Z := Z) (r₁ := r₁) (r₂ := r₂) (r := r) finePaths coarsePaths reserve := by
  intro a
  obtain ⟨N,hParity⟩ := exists_coarse_parity_absorber.{u} q hq (d₀/2) (by linarith) (by linarith)
  refine ⟨N,?_⟩
  intro V _ Z A B DF GF DC GC reserve p f ℓF sF sC nF nC m r₁ r₂ r param fine coarse finePaths coarsePaths
    hRun hWidth hCount hNCEven hE hm hN hLoss hPack hSix hInt
  subst nC
  obtain ⟨H,First,CA,Base,c,hH,hHalf,hCA,⟨η,_,hEta,hPairs⟩,hDeg,hCAcore,hCAdeg,⟨P⟩,hCol,hComplete⟩ := hRun
  let C := CA ⊔ First.arcUnion
  have hCH : C ≤ H := sup_le (hCA.trans (fun _ _ h => h.1)) First.arcUnion_le
  have hHC : CA ≤ H := le_sup_left.trans hCH
  obtain ⟨T,hTdeg,hT,hAbsorb⟩ := hParity H C P η (r₁+r₂+sF) hCH hm hN
    (fun v hv => ⟨(hDeg v hv).1.le,(hDeg v hv).2.le⟩) (hEta.trans hE) hLoss hPack hSix hInt hPairs
  refine ⟨H,CA,T,le_sup_left.trans hH.le,hHC,?_,hCAcore,hCAdeg,hTdeg,C,P,le_sup_left,hCH,?_⟩
  · exact fun _ _ h => ⟨(hT h).1.1,fun hCA' => (hT h).1.2 (Or.inl hCA')⟩
  intro J hMax hReg hBip hJCA hTJ
  obtain ⟨Late,F,hCycle,hDis,hInside,hBound,hD,_,_,⟨mark,hMark,hUnique⟩,hSucc,hDdeg,_⟩ :=
    hComplete J hMax hReg hBip hJCA
  let D := (induced J Zᶜ ⊔ induced CA Zᶜ ⊔ induced Late.arcUnion Zᶜ) \ matchingUnion F
  have hDExact : D = induced CA Zᶜ \ matchingUnion F := hD
  have hDC : D ≤ induced CA Zᶜ := fun _ _ h => (hDExact ▸ h).1
  have hTC : Disjoint T (induced CA Zᶜ) :=
    disjoint_iff_inf_le.mpr fun _ _ h => (hT h.1).1.2 (Or.inl h.2)
  have hPC : Disjoint (induced P.arcUnion Zᶜ) (induced CA Zᶜ) :=
    disjoint_iff_inf_le.mpr fun _ _ h => (P.arcUnion_le h.1).2 (Or.inl h.2)
  have hTP : Disjoint T (induced P.arcUnion Zᶜ) :=
    disjoint_iff_inf_le.mpr fun _ _ h => (hT h.1).2 h.2
  have hDDis : Disjoint D (T ⊔ induced P.arcUnion Zᶜ) :=
    (disjoint_sup_right.mpr ⟨hTC.symm,hPC.symm⟩).mono_left hDC
  have hDdeg' (v : ↥Zᶜ) : inDegree D v = sC ∧ outDegree D v = sC := by
    have he : r₁+r₂+r-(p*f-1)*sF = sC := by omega
    simpa only [he] using hDdeg v
  have hNext (i : Fin (7*(2*q))) (x y : ↥Zᶜ)
      (hx : x.val ∈ coarse.clusters (0,i)) (hxy : D.Adj x y) :
      y.val ∈ coarse.clusters (0,finRotate _ i) := by
    obtain ⟨⟨j,l⟩,hy⟩ := coarse.cluster_cover y.val y.prop
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hl : l = finRotate _ i := by
      apply Fin.ext
      calc
        l.val = (c y).val := (hCol l y.val hy y.prop).symm
        _ = (finRotate _ (c x)).val := congrArg Fin.val (hSucc x y hxy)
        _ = (finRotate _ i).val := by simp only [finRotate_val_modulo,hCol i x.val hx x.prop,hWidth]
    exact hl ▸ hy
  obtain ⟨Q,hQ,hQDis,hQCycle,hQMark⟩ := hAbsorb D hDdeg' hNext hDDis
  have hLJ : Disjoint (induced Late.arcUnion Zᶜ) (induced J Zᶜ) :=
    disjoint_iff_inf_le.mpr fun _ _ h => (Late.arcUnion_le h.1).2 h.2
  have hLC : Disjoint (induced Late.arcUnion Zᶜ) (induced CA Zᶜ) :=
    disjoint_iff_inf_le.mpr fun _ _ h => (Late.arcUnion_le h.1).1.2 (hHC h.2)
  refine ⟨Late,F,Q,mark,hCycle,hQCycle,hDis,hQDis,hMark,hQMark,hUnique,?_,?_⟩
  · let marked (b : Fin sC × Fin 7) := induced (P.paths (0,parityIntervalOrder b.2) b.1).unionPaths Zᶜ
    let graphs (i : Fin (sC*7)) : Digraph ↥Zᶜ := ⟨fun x y => Q i x = y⟩
    apply unique_complete_mark_of_disjoint_cycles graphs marked finProdFinEquiv _ _ (fun b => hQMark b.1 b.2)
    · intro i j hij
      exact disjoint_iff_inf_le.mpr (fun x _ he => hQDis i j hij x (he.1.trans he.2.symm))
    · intro b
      let I := P.paths (0,parityIntervalOrder b.2) b.1
      let j : Fin (2*m) := ⟨0,by omega⟩
      let x : ↥Zᶜ := ⟨I.vertex 0 j,coarse.cluster_in_core _ (I.part 0 le_rfl (by omega) j)⟩
      let y : ↥Zᶜ := ⟨I.vertex 1 j,coarse.cluster_in_core _ (I.part 1 (by decide) (by omega) j)⟩
      exact ⟨x,y,Digraph.iSup_adj.mpr ⟨j,0,le_rfl,by omega,rfl,rfl⟩⟩
  · exact chord_parity_external_partition _ _ _ _ _ _ _ hInside hBound
      (hQ.trans (congrArg (· ⊔ (T ⊔ induced P.arcUnion Zᶜ)) hDExact))
      hLJ hLC hPC hTP.symm hTJ hTC

end OverfullWork.ChenShan.ExpandedCycleVisit
