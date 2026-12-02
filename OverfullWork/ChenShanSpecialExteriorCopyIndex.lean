module

public import OverfullWork.ChenShanSpecialPhaseCopyIndex
public import OverfullWork.ChenShanPaletteCopyEmbedding
public import OverfullWork.ChenShanCopyIndexAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}

/-- Distinct selected palettes and different colors in a palette
use distinct exterior copies. Their original unordered edge is kept. -/
theorem exists_special_exterior_copy_index (M : MultiGraph V) (S : Fin h × Fin f → Finset (Copies M))
    (hGraph : ∀ c, I.graph c = paletteCopySubgraph M (S c))
    (hDis : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ∃ emb : SpecialColouredExteriorCopies I ↪ Copies M,
      (∀ a, emb a ∈ S a.1.1.2) ∧ ∀ a, (emb a).1 = a.2.1 := by
  let color (b : SpecialMarkIndex s h f × Fin 2) : Fin (s*2) := finProdFinEquiv (b.1.1,b.2)
  let E (c : Fin h × Fin f) := (exterior_copies_by_colour (I.colour c)).symm.trans
    (Equiv.cast (congrArg Copies (hGraph c)))
  let fn (a : SpecialColouredExteriorCopies I) :=
    palette_copy_embedding M (S a.1.1.2) (E a.1.1.2 ⟨color a.1,a.2⟩)
  have hMem (a : SpecialColouredExteriorCopies I) : fn a ∈ S a.1.1.2 :=
    palette_copy_embedding_mem _ _ _
  have hEq (a : SpecialColouredExteriorCopies I) : (fn a).1 = a.2.1 := by
    rw [show (fn a).1 = _ from palette_copy_embedding_edge _ _ _]
    dsimp only [E,Equiv.trans_apply]
    rw [cast_copy_edge (hGraph _)]
    have h := exterior_copies_by_colour_edge (I.colour a.1.1.2)
      ((exterior_copies_by_colour (I.colour a.1.1.2)).symm ⟨color a.1,a.2⟩)
    rwa [Equiv.apply_symm_apply] at h
  refine ⟨⟨fn,?_⟩,hMem,hEq⟩
  rintro ⟨⟨⟨j,c⟩,u⟩,a⟩ ⟨⟨⟨j',c'⟩,u'⟩,a'⟩ hh
  have hc : c = c' := by
    by_contra hne
    exact disjoint_left.mp (hDis hne) (hMem ⟨((j,c),u),a⟩) (hh.symm ▸ hMem ⟨((j',c'),u'),a'⟩)
  subst c'
  have he := (E c).injective ((palette_copy_embedding M (S c)).injective hh)
  have hColor : color ((j,c),u) = color ((j',c),u') := congrArg Sigma.fst he
  have hPhase : (j,u) = (j',u') := finProdFinEquiv.injective hColor
  cases hPhase
  exact congrArg (Sigma.mk ((j,c),u)) (Sigma.mk.inj he).2.eq

end OverfullWork.ChenShan
