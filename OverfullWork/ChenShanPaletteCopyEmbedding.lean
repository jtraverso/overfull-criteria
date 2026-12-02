module

public import OverfullWork.ChenShanPaletteSubgraphColouring

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [DecidableEq V]

noncomputable def paletteCopyRow (M : MultiGraph V) (S : Finset (Copies M)) (e : Sym2 V) :
    Fin ((paletteCopySubgraph M S).mult e) ≃ ↥(S.filter (fun c => c.1 = e)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; rfl)

/-- The copies in a selected palette embed in the original copies,
without changing the unordered edge underlying any copy. -/
noncomputable def palette_copy_embedding (M : MultiGraph V) (S : Finset (Copies M)) :
    Copies (paletteCopySubgraph M S) ↪ Copies M where
  toFun c := (paletteCopyRow M S c.1 c.2).val
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ h
    have he : ((paletteCopyRow M S e i).val).1 = e :=
      (mem_filter.mp (paletteCopyRow M S e i).property).2
    have hf : ((paletteCopyRow M S f j).val).1 = f :=
      (mem_filter.mp (paletteCopyRow M S f j).property).2
    change (paletteCopyRow M S e i).val = (paletteCopyRow M S f j).val at h
    have hef := he.symm.trans ((congrArg Sigma.fst h).trans hf)
    subst f
    exact congrArg (Sigma.mk e) ((paletteCopyRow M S e).injective (Subtype.ext h))

theorem palette_copy_embedding_mem (M : MultiGraph V) (S : Finset (Copies M))
    (c : Copies (paletteCopySubgraph M S)) : palette_copy_embedding M S c ∈ S :=
  (mem_filter.mp (paletteCopyRow M S c.1 c.2).property).1

@[simp] theorem palette_copy_embedding_edge (M : MultiGraph V) (S : Finset (Copies M))
    (c : Copies (paletteCopySubgraph M S)) : (palette_copy_embedding M S c).1 = c.1 :=
  (mem_filter.mp (paletteCopyRow M S c.1 c.2).property).2

end OverfullWork.ChenShan
