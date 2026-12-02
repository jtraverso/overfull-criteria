module

public import OverfullWork.CopyColouringExtraction
public import OverfullWork.EquitableComponents

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Split the copies of each unordered edge among its parts. The
equivalence retains that unordered edge in every part. -/
noncomputable def partition_copies_by_multiplicity {I : Type*} [Fintype I]
    (M : MultiGraph V) (part : I → MultiGraph V)
    (h : ∀ e, (∑ i, (part i).mult e) = M.mult e) :
    Copies M ≃ Σ i, Copies (part i) :=
  (Equiv.sigmaCongrRight (fun e =>
    Fintype.equivOfCardEq (β := Σ i, Fin ((part i).mult e)) (by simp [h e]))).trans
      { toFun := fun x => ⟨x.2.1,⟨x.1,x.2.2⟩⟩
        invFun := fun x => ⟨x.2.1,⟨x.1,x.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

@[simp] theorem partition_copies_keeps_edge {I : Type*} [Fintype I]
    (M : MultiGraph V) (part : I → MultiGraph V)
    (h : ∀ e, (∑ i, (part i).mult e) = M.mult e) (c : Copies M) :
    (partition_copies_by_multiplicity M part h c).2.1 = c.1 := rfl

/-- For an exterior coloring the parts are exactly its color
classes, so no exterior copy changes its endpoints during assembly. -/
noncomputable def exterior_copies_by_colour {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k) :
    Copies M ≃ Σ i, Copies (C.colourGraph i) :=
  partition_copies_by_multiplicity M C.colourGraph C.sum_col

@[simp] theorem exterior_copies_by_colour_edge {M : MultiGraph V} {k : ℕ}
    (C : M.EdgeColoring k) (c : Copies M) :
    (exterior_copies_by_colour C c).2.1 = c.1 := rfl

private theorem incident_copy_card (M : MultiGraph V) (v : V) :
    (univ.filter (fun c : Copies M => (ends M c).1 = v ∨ (ends M c).2 = v)).card = M.degree v :=
  degree_eq M v

/-- A color of degree at most one at a vertex has at most one
incident exterior copy there, and has one exactly at degree one. -/
theorem exterior_colour_copy_incidence {M : MultiGraph V} {k : ℕ}
    (C : M.EdgeColoring k) (i : Fin k) (v : V) :
    let G := C.colourGraph i
    let touch (c : Copies G) := (ends G c).1 = v ∨ (ends G c).2 = v
    ((∃ c, touch c) ↔ G.degree v = 1) ∧
      ∀ c c', touch c → touch c' → c = c' := by
  intro G touch
  let incident := univ.filter touch
  have hCard : incident.card = G.degree v := incident_copy_card G v
  have hMax : incident.card ≤ 1 := hCard.trans_le (C.colourGraph_degree_le_one i v)
  constructor
  · constructor
    · rintro ⟨c,hc⟩
      have hPos : 0 < incident.card := card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
      omega
    · intro h
      obtain ⟨c,hc⟩ := card_pos.mp (show 0 < incident.card by rw [hCard,h]; decide)
      exact ⟨c,(mem_filter.mp hc).2⟩
  · intro c c' hc hc'
    exact card_le_one.mp hMax c (mem_filter.mpr ⟨mem_univ _,hc⟩)
      c' (mem_filter.mpr ⟨mem_univ _,hc'⟩)

/-- Assemble a factorization from a partition of the original edge
copies into perfect matchings. The equivalence tracks unordered edges
even if a matching uses a different order for its endpoints. -/
theorem factorization_of_copy_partition (M : MultiGraph V) (k : ℕ)
    (hReg : ∀ v, M.degree v = k)
    (E : Fin k → Type*) (endsIn : ∀ i, E i → V × V) (part : Copies M ≃ Σ i, E i)
    (hEdge : ∀ c, s((endsIn (part c).1 (part c).2).1,(endsIn (part c).1 (part c).2).2) = c.1)
    (hPerfect : ∀ i v, ∃! e, (endsIn i e).1 = v ∨ (endsIn i e).2 = v) :
    ∃ C : M.EdgeColoring k, C.IsFactorization := by
  let colour (c : Copies M) := (part c).1
  have hProper : ShannonColouring.IsProperEdgeColouring (ends M) colour := by
    intro c d hne hAdj hSame
    obtain ⟨v,hc,hd⟩ := hAdj
    have hInc (a : Copies M) (ha : ShannonColouring.Incident (ends M) a v) :
        (endsIn (part a).1 (part a).2).1 = v ∨ (endsIn (part a).1 (part a).2).2 = v := by
      have hv := (incident_iff M a v).mp ha
      rw [← hEdge a] at hv
      exact (Sym2.mem_iff.mp hv).imp Eq.symm Eq.symm
    have hEq : part c = part d := by
      have hc' := hInc c hc
      have hd' := hInc d hd
      change (part c).1 = (part d).1 at hSame
      generalize hC : part c = a at *
      generalize hD : part d = b at *
      rcases a with ⟨i,e⟩
      rcases b with ⟨j,f⟩
      cases hSame
      obtain ⟨z,_,hz⟩ := hPerfect i v
      exact congrArg (Sigma.mk i) ((hz e hc').trans (hz f hd').symm)
    exact hne (part.injective hEq)
  let C := edgeColoring M colour hProper
  exact ⟨C,C.isFactorization_of_regular hReg⟩

end OverfullWork.ChenShan
