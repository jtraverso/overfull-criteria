module

public import OverfullWork.ChenShanRestoredSpecialMatching

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G W : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
variable {P : PaletteSpecialFactorWitness I}

abbrev SpecialColouredExteriorCopies (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) :=
  Σ b : SpecialMarkIndex s h f × Fin 2,
    Copies ((I.colour b.1.2).colourGraph (finProdFinEquiv (b.1.1,b.2)))

abbrev PaletteSpecialFactorReplacement.PackedSpecialOccurrences (Q : PaletteSpecialFactorReplacement P W)
    (cycles : SpecialMarkIndex s h f → Equiv.Perm ↥core) :=
  ((Σ b, Q.Unmarked b (cycles b)) ⊕ (P.Augmentation ⊕ P.Filling)) ⊕ SpecialColouredExteriorCopies I

/-- Separate the completed special matchings into unmarked arcs,
physical augmentation and filling edges, and the original exterior colors. -/
noncomputable def PaletteSpecialFactorReplacement.phaseCopyIndex
    (Q : PaletteSpecialFactorReplacement P W) (cycles : SpecialMarkIndex s h f → Equiv.Perm ↥core) :
    (Σ b : SpecialMarkIndex s h f × Fin 2, Q.CompletedPhase b.1 (cycles b.1) b.2) →
      Q.PackedSpecialOccurrences cycles
  | ⟨b,.inl e⟩ =>
    match he : e.val.val with
    | .inl x => .inl (.inl ⟨b.1,x⟩)
    | .inr (i,l) =>
      .inl (.inr (.inr ⟨(b.1.1,((b.1.2,i),l)),fun h => e.property (by
        unfold phaseAux
        rw [he]
        exact h)⟩))
  | ⟨b,.inr (.inl e)⟩ => .inr ⟨b,e⟩
  | ⟨_,.inr (.inr a)⟩ => .inl (.inr (.inl a.val))

/-- Each real occurrence belongs to only one phase. For path arcs
the tail shore specifies the phase, and requests retain their tags. -/
theorem PaletteSpecialFactorReplacement.phaseCopyIndex_injective
    (Q : PaletteSpecialFactorReplacement P W) (cycles : SpecialMarkIndex s h f → Equiv.Perm ↥core) :
    Function.Injective (Q.phaseCopyIndex cycles) := by
  have hBit : Function.Injective (fun u : Fin 2 => decide (u ≠ 0)) := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all
  have hReal {b : SpecialMarkIndex s h f} {u u' : Fin 2}
      (e : {x : Q.RestoredPhase b (cycles b) u // ¬ Q.phaseAux b (cycles b) u x})
      (e' : {x : Q.RestoredPhase b (cycles b) u' // ¬ Q.phaseAux b (cycles b) u' x})
      (he : e.val.val = e'.val.val) :
      (⟨(b,u),Sum.inl e⟩ : Σ x : SpecialMarkIndex s h f × Fin 2, Q.CompletedPhase x.1 (cycles x.1) x.2) =
        ⟨(b,u'),Sum.inl e'⟩ := by
    have hu : u = u' := hBit (e.val.property.symm.trans (by
      change (if (Q.restoredEnds b (cycles b) e.val.val).1.val ∈ A then false else true) =
        decide (u' ≠ 0)
      rw [he]
      exact e'.val.property))
    subst u'
    exact congrArg (Sigma.mk (b,u)) (congrArg Sum.inl (Subtype.ext (Subtype.ext he)))
  intro a d he
  rcases a with ⟨⟨b,u⟩,e | ⟨x | x⟩⟩ <;> rcases d with ⟨⟨b',u'⟩,e' | ⟨x' | x'⟩⟩
  · simp only [phaseCopyIndex] at he
    split at he <;> split at he
    next a ha d hd =>
      have hKeys : (⟨b,a⟩ : Σ x, Q.Unmarked x (cycles x)) = ⟨b',d⟩ :=
        Sum.inl.inj (Sum.inl.inj he)
      have hb : b = b' := congrArg Sigma.fst hKeys
      subst b'
      have had : a = d := (Sigma.mk.inj hKeys).2.eq
      exact hReal e e' (ha.trans ((congrArg Sum.inl had).trans hd.symm))
    next => cases he
    next => cases he
    next i l ha i' l' hd =>
      have hf : ((b.1,((b.2,i),l)) : Fin s × SpecialFactorPort h f ℓ n) = (b'.1,((b'.2,i'),l')) :=
        congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj he)))
      have hr : b.1 = b'.1 := congrArg (fun z : Fin s × SpecialFactorPort h f ℓ n => z.1) hf
      have hc : b.2 = b'.2 := congrArg (fun z => z.2.1.1) hf
      have hb := Prod.ext hr hc
      subst b'
      have hIdx : (i,l) = (i',l') :=
        Prod.ext (congrArg (fun z => z.2.1.2) hf) (congrArg (fun z => z.2.2) hf)
      exact hReal e e' (ha.trans ((congrArg Sum.inr hIdx).trans hd.symm))
  · simp only [phaseCopyIndex] at he
    split at he <;> cases he
  · simp only [phaseCopyIndex] at he
    split at he <;> cases he
  · simp only [phaseCopyIndex] at he
    split at he <;> cases he
  · exact congrArg (fun p : SpecialColouredExteriorCopies I => (⟨p.1,Sum.inr (Sum.inl p.2)⟩ : Σ x : SpecialMarkIndex s h f × Fin 2, Q.CompletedPhase x.1 (cycles x.1) x.2))
      (Sum.inr.inj he)
  · cases he
  · simp only [phaseCopyIndex] at he
    split at he <;> cases he
  · cases he
  · have hx : x.val = x'.val := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj he))
    have hk : (b.2,b.1,u) = (b'.2,b'.1,u') :=
      x.property.symm.trans ((congrArg (fun a : P.Augmentation => a.1) hx).trans x'.property)
    have hb : b = b' := Prod.ext (congrArg (fun z => z.2.1) hk) (congrArg Prod.fst hk)
    have hu : u = u' := congrArg (fun z => z.2.2) hk
    subst b'
    subst u'
    exact congrArg (Sigma.mk (b,u)) (congrArg Sum.inr (congrArg Sum.inr (Subtype.ext hx)))

/-- Endpoints after forgetting the phase of a completed occurrence. -/
noncomputable def PaletteSpecialFactorReplacement.packedSpecialEnds
    (Q : PaletteSpecialFactorReplacement P W) (cycles : SpecialMarkIndex s h f → Equiv.Perm ↥core) :
    Q.PackedSpecialOccurrences cycles → V × V
  | .inl (.inl ⟨b,x⟩) => (x.val.val,(cycles b x.val).val)
  | .inl (.inr (.inl a)) => (P.realization.gL a,P.realization.gR a)
  | .inl (.inr (.inr p)) => (P.portSource p.val.1 p.val.2,P.portTarget p.val.1 p.val.2)
  | .inr ⟨b,c⟩ => MultiGraph.GeneralCopies.ends ((I.colour b.1.2).colourGraph (finProdFinEquiv (b.1.1,b.2))) c

theorem PaletteSpecialFactorReplacement.phaseCopyIndex_ends
    (Q : PaletteSpecialFactorReplacement P W) (cycles : SpecialMarkIndex s h f → Equiv.Perm ↥core)
    (b : SpecialMarkIndex s h f × Fin 2) (e : Q.CompletedPhase b.1 (cycles b.1) b.2) :
    Q.packedSpecialEnds cycles (Q.phaseCopyIndex cycles ⟨b,e⟩) =
      Q.completedPhaseEnds b.1 (cycles b.1) b.2 e := by
  rcases e with x | (e | a)
  · simp only [phaseCopyIndex]
    split
    next x' hx =>
      simp only [packedSpecialEnds,completedPhaseEnds,Sum.elim_inl,hx,restoredEnds,intervalOccurrenceEnds]
      rfl
    next i l hx =>
      simp only [packedSpecialEnds,completedPhaseEnds,Sum.elim_inl,hx,restoredEnds,intervalOccurrenceEnds,
        Sum.elim_inr,OrderedClusterPaths.induceOnCore,min_eq_left i.isLt.le,
        min_eq_left (Nat.succ_le_of_lt i.isLt),PaletteSpecialFactorWitness.portSource,
        PaletteSpecialFactorWitness.portTarget]
      rfl
  · rfl
  · rfl

end OverfullWork.ChenShan
