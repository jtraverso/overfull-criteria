module

public import OverfullWork.ChenShanExteriorCopyPartition
public import OverfullWork.ChenShanCriticalCore
public import OverfullWork.DirectedRobustExpansion
public import OverfullWork.ChenShanCrossingPhysicalGraph

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion
open scoped Classical

variable {V : Type*}

/-- An oriented simple edge has exactly one physical occurrence,
independent of the order chosen for its endpoints. -/
noncomputable def orientation_arc_copies (D : Digraph V) (H : SimpleGraph V)
    (hD : IsOrientationOf D H) :
    {p : V × V // D.Adj p.1 p.2} ≃ H.edgeSet := by
  let f (a : {p : V × V // D.Adj p.1 p.2}) : H.edgeSet :=
    ⟨s(a.val.1,a.val.2),H.mem_edgeSet.mpr (hD.1 _ _ a.property)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have he : s(a.val.1,a.val.2) = s(b.val.1,b.val.2) := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp he with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · exact (hD.2.2 a.val.1 a.val.2 ⟨a.property,by
        rw [h.2,h.1]
        exact b.property⟩).elim
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases hD.2.1 a b (H.mem_edgeSet.mp he) with hab | hba
      · exact ⟨⟨(a,b),hab⟩,rfl⟩
      · exact ⟨⟨(b,a),hba⟩,Subtype.ext Sym2.eq_swap⟩

@[simp] theorem orientation_arc_copies_endpoints (D : Digraph V) (H : SimpleGraph V)
    (hD : IsOrientationOf D H) (p : {p : V × V // D.Adj p.1 p.2}) :
    (orientation_arc_copies D H hD p).val = s(p.val.1,p.val.2) := rfl


/-- Moving the edges incident with the trimmed set keeps exactly the
same multigraph, including the copies parallel to exterior edges. -/
theorem recut_restoration_eq_original (M : MultiGraph V) (H : SimpleGraph V)
    [DecidableRel H.Adj] (Y : Finset V) :
    let moved := restoredCoreEdges H Y
    (M.addCopies (MultiGraph.ofSimpleGraph moved)).addCopies (MultiGraph.ofSimpleGraph (H \ moved)) =
      M.addCopies (MultiGraph.ofSimpleGraph H) := by
  intro moved
  apply MultiGraph.ext_mult
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [MultiGraph.addCopies,MultiGraph.ofSimpleGraph,SimpleGraph.mem_edgeSet,SimpleGraph.sdiff_adj]
    by_cases hx : H.Adj x y
    · by_cases hy : moved.Adj x y <;> simp [hx,hy]
    · have hy : ¬ moved.Adj x y := fun h => hx h.1
      simp [hx,hy]

/-- The ordered crossing-edge set represents every physical edge
of the host exactly once when its support lies between the two shores. -/
theorem crossing_edge_set_equiv {G : SimpleGraph V} (A B : Finset V)
    (hAB : Disjoint A B)
    (hCross : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) :
    ∃ e : ↥(crossingPhysicalEdges G A B) ≃ G.edgeSet,
      ∀ p, (e p).val = s(p.val.1.val,p.val.2.val) := by
  let f (p : ↥(crossingPhysicalEdges G A B)) : G.edgeSet :=
    ⟨s(p.val.1.val,p.val.2.val),G.mem_edgeSet.mpr
      ((mem_crossingPhysicalEdges G A B _ _).mp p.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have he : s(a.val.1.val,a.val.2.val) = s(b.val.1.val,b.val.2.val) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with h | h
      · exact Subtype.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
      · exact (Finset.disjoint_left.mp hAB a.val.1.property (h.1.symm ▸ b.val.2.property)).elim
    · rintro ⟨p,hp⟩
      induction p using Sym2.ind with
      | h x y =>
        have h := G.mem_edgeSet.mp hp
        rcases hCross x y h with h₁ | h₂
        · exact ⟨⟨(⟨x,h₁.1⟩,⟨y,h₁.2⟩),(mem_crossingPhysicalEdges G A B _ _).mpr h⟩,rfl⟩
        · exact ⟨⟨(⟨y,h₂.2⟩,⟨x,h₂.1⟩),(mem_crossingPhysicalEdges G A B _ _).mpr h.symm⟩,
            Subtype.ext Sym2.eq_swap⟩
  exact ⟨Equiv.ofBijective f hf,fun p => rfl⟩

/-- The ordinary colors and the two phases of every fine and coarse
mark together use the original number of colors. -/
noncomputable def recut_palette_phase_index (T : Type) [Fintype T]
    (f sF sC k : ℕ)
    (h : Fintype.card (Unit × Fin f × T)*(2*sF)+7*(2*sC) ≤ k) :
    (Fin (k-(Fintype.card (Unit × Fin f × T)*(2*sF)+7*(2*sC))) ⊕
      ((Fin sF × (Fin (Fintype.card T) × Fin f)) × Fin 2) ⊕
      ((Fin sC × (Fin 1 × Fin 7)) × Fin 2)) ≃ Fin k := by
  apply Fintype.equivOfCardEq
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,one_mul]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,one_mul] at h
  rw [show sF*(Fintype.card T*f)*2 = f*Fintype.card T*(2*sF) by ring,
    show sC*7*2 = 7*(2*sC) by ring]
  exact Nat.sub_add_cancel h

end OverfullWork.ChenShan
