module

public import OverfullWork.ChenShanRestoredSpecialMatching
public import OverfullWork.ChenShanRecutParityCycles

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion InducedDigraphSampling
open scoped Classical

/-- All selected phases and the exact physical arc partition after removing the marks. -/
def RecutSelectedPhaseMatchingFamilies
    {V : Type*} [Fintype V] {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {p f ℓF q sF sC nF nC r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
    {coarsePaths : PaletteSpecialFactorWitness coarse}
    (finePaths : PaletteSpecialFactorWitness fine)
    (reserve H CA J : Digraph V) (T : Digraph ↥Zᶜ) (C : Digraph V)
    (P : PaletteSpecialFactorReplacement coarsePaths (H \ C)) : Prop :=
    ∃ (Late : PaletteSpecialFactorReplacement finePaths ((reserve \ H) \ J))
      (F : Fin (r*(f*(f*(2*ℓF)))) → Equiv.Perm ↥Zᶜ)
      (Q : Fin (sC*7) → Equiv.Perm ↥Zᶜ)
      (markF : (Fin sF × (Fin p × Fin f)) ≃ Fin (r*(f*(f*(2*ℓF)))))
      (markC : (Fin sC × (Fin 1 × Fin 7)) ≃ Fin (sC*7)),
    (∀ i j, i ≠ j → ∀ v, F i v ≠ F j v) ∧
    (∀ i j, i ≠ j → ∀ v, Q i v ≠ Q j v) ∧
    (∀ b, induced (Late.paths b.2 b.1).unionPaths Zᶜ ≤ ⟨fun x y => F (markF b) x = y⟩) ∧
    (∀ b, induced (P.paths b.2 b.1).unionPaths Zᶜ ≤ ⟨fun x y => Q (markC b) x = y⟩) ∧
    (∀ b, Late.RestoredMarkedMatchings b.2 b.1 (F (markF b))) ∧
    (∀ b, P.RestoredMarkedMatchings b.2 b.1 (Q (markC b))) ∧
    let X := matchingUnion F \ induced Late.arcUnion Zᶜ
    let Y := matchingUnion Q \ induced P.arcUnion Zᶜ
    Disjoint X Y ∧ X ⊔ Y = induced J Zᶜ ⊔ induced CA Zᶜ ⊔ T

/-- The fine and coarse cycles of §5.1.6 yield completed matchings
for every selected phase. Their unmarked physical partition is
retained for the final assembly of the original copies. -/
theorem RecutRemainderCycles.complete_selected_matchings
    {V : Type*} [Fintype V] {Z A B : Finset V} {DF GF DC GC : Digraph V}
    {p f ℓF q sF sC nF nC r : ℕ}
    {fine : PaletteSpecialFactorInput p f ℓF sF nF Zᶜ A B DF GF}
    {coarse : PaletteSpecialFactorInput 1 7 q sC nC Zᶜ A B DC GC}
    {finePaths : PaletteSpecialFactorWitness fine} {coarsePaths : PaletteSpecialFactorWitness coarse}
    {reserve H CA J : Digraph V} {T : Digraph ↥Zᶜ} {C : Digraph V}
    {P : PaletteSpecialFactorReplacement coarsePaths (H \ C)}
    (h : RecutRemainderCycles (Z := Z) (r := r) finePaths coarsePaths reserve H CA J T C P)
    (hCore : Zᶜ = A ∪ B)
    (hCross : ∀ x y : ↥Zᶜ, (induced J Zᶜ ⊔ induced CA Zᶜ ⊔ T).Adj x y →
      (x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A)) :
    RecutSelectedPhaseMatchingFamilies (Z := Z) (r := r) finePaths reserve H CA J T C P := by
  obtain ⟨Late,F,Q,markF,hSpanF,hSpanQ,hDisF,hDisQ,hMarkF,hMarkQ,_,_,hDis,hUnion⟩ := h
  let e : Fin 1 × Fin 7 ≃ Fin 7 := (Equiv.uniqueProd (Fin 7) (Fin 1)).trans parityIntervalOrder.symm
  let markC : (Fin sC × (Fin 1 × Fin 7)) ≃ Fin (sC*7) :=
    ((Equiv.refl (Fin sC)).prodCongr e).trans finProdFinEquiv
  have hContainC (b : Fin sC × (Fin 1 × Fin 7)) :
      induced (P.paths b.2 b.1).unionPaths Zᶜ ≤ ⟨fun x y => Q (markC b) x = y⟩ := by
    rcases b with ⟨i,a,j⟩
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    have hj := hMarkQ i (parityIntervalOrder.symm j)
    rw [parityIntervalOrder.apply_symm_apply] at hj
    exact hj
  refine ⟨Late,F,Q,markF,markC,hDisF,hDisQ,hMarkF,hContainC,?_,?_,hDis,hUnion⟩
  · apply Late.complete_marked_family F markF hCore hSpanF hMarkF hDisF
    intro x y hxy
    apply hCross
    rw [← hUnion]
    exact Or.inl hxy
  · apply P.complete_marked_family Q markC hCore hSpanQ hContainC hDisQ
    intro x y hxy
    apply hCross
    rw [← hUnion]
    exact Or.inr hxy

end OverfullWork.ChenShan.ExpandedCycleVisit
