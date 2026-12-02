module

public import OverfullWork.ChenShanExteriorCopyPartition
public import OverfullWork.ChenShanSpecialFactorEdges

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}

/-- Label the replacement matching in a special phase by its
exterior copies and its augmentation requests. -/
abbrev PaletteSpecialFactorWitness.ExteriorOccurrences (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) :=
  Copies ((I.colour c).colourGraph (finProdFinEquiv (j,u))) ⊕
    {a : P.Augmentation // a.1 = (c,j,u)}

noncomputable def PaletteSpecialFactorWitness.exteriorEnds (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) :
    P.ExteriorOccurrences c j u → V × V :=
  Sum.elim (ends ((I.colour c).colourGraph (finProdFinEquiv (j,u))))
    (fun a => (P.realization.gL a.val,P.realization.gR a.val))

/-- Augmentation vertices are disjoint from the exterior color in
their own phase. The resulting occurrences form a matching. -/
theorem PaletteSpecialFactorWitness.exteriorEnds_unique (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) (v : V) :
    ∀ a b, ((P.exteriorEnds c j u a).1 = v ∨ (P.exteriorEnds c j u a).2 = v) →
      ((P.exteriorEnds c j u b).1 = v ∨ (P.exteriorEnds c j u b).2 = v) → a = b := by
  have hColor := exterior_colour_copy_incidence (I.colour c) (finProdFinEquiv (j,u)) v
  have hDis (a : {a : P.Augmentation // a.1 = (c,j,u)})
      (ha : P.realization.gL a.val = v ∨ P.realization.gR a.val = v)
      (hd : ((I.colour c).colourGraph (finProdFinEquiv (j,u))).degree v = 1) : False := by
    have hEnds := P.augmentation_endpoints a.val
    have hv : v ∈ A ∪ B :=
      ha.elim (fun hx => mem_union_left _ (hx ▸ hEnds.1))
        (fun hy => mem_union_right _ (hy ▸ hEnds.2))
    have hBlock : v ∈ I.blocked (c,j,u) := mem_filter.mpr ⟨hv,hd⟩
    have hUnused := (P.realization.aug_edges a.val).2
    rw [a.property] at hUnused
    exact ha.elim (fun hx => hUnused.1 (hx.symm ▸ hBlock))
      (fun hy => hUnused.2 (hy.symm ▸ hBlock))
  rintro (a | a) (b | b) ha hb
  · exact congrArg Sum.inl (hColor.2 a b ha hb)
  · exact (hDis b hb (hColor.1.mp ⟨a,ha⟩)).elim
  · exact (hDis a ha (hColor.1.mp ⟨b,hb⟩)).elim
  · exact congrArg Sum.inr (Subtype.ext (P.augmentation_unique_incidence a.val b.val
      (a.property.trans b.property.symm) v ha hb))

/-- On the core, the replacement matching covers precisely the
vertices covered by the auxiliary arcs of this marked interval. -/
theorem PaletteSpecialFactorWitness.exteriorEnds_iff_auxiliary (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) (v : V) (hv : v ∈ A ∪ B) :
    (∃ a, (P.exteriorEnds c j u a).1 = v ∨ (P.exteriorEnds c j u a).2 = v) ↔
      ∃ e : SpecialFactorPort h f ℓ n, e.1.1 = c ∧ specialFactorPortPhase e = u ∧
        P.portSource j e ∈ P.realization.U c j e.1.2.val ∧
        (P.portSource j e = v ∨ P.portTarget j e = v) := by
  rw [← P.auxiliary_port_iff c j u v]
  have hColor := (exterior_colour_copy_incidence (I.colour c) (finProdFinEquiv (j,u)) v).1
  constructor
  · rintro ⟨a | a,hAt⟩
    · exact Or.inl (mem_filter.mpr ⟨hv,hColor.mp ⟨a,hAt⟩⟩)
    · exact Or.inr ⟨a.val,a.property,hAt⟩
  · rintro (hAt | ⟨a,ha,hAt⟩)
    · obtain ⟨b,hb⟩ := hColor.mpr (mem_filter.mp hAt).2
      exact ⟨.inl b,hb⟩
    · exact ⟨.inr ⟨a,ha⟩,hAt⟩

/-- Every exterior vertex belongs to the augmented phase matching. -/
theorem PaletteSpecialFactorWitness.exteriorEnds_outside (P : PaletteSpecialFactorWitness I)
    (c : Fin h × Fin f) (j : Fin s) (u : Fin 2) (v : V) (hv : v ∉ A ∪ B) :
    ∃ a, (P.exteriorEnds c j u a).1 = v ∨ (P.exteriorEnds c j u a).2 = v := by
  let i := finProdFinEquiv (j,u)
  have hd := (I.bounds c).covers v (mem_compl.mpr hv) i
  obtain ⟨a,ha⟩ := (exterior_colour_copy_incidence (I.colour c) i v).1.mpr hd
  exact ⟨.inl a,ha⟩

end OverfullWork.ChenShan
