module

public import OverfullWork.ChenShanCrossingRemainderLift
public import OverfullWork.ChenShanRecutOriginalCopies

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

variable {V : Type*}

/-- Two directions of a simple crossing edge represent it by the
same ordered left-right pair, because the shores are disjoint. -/
theorem crossing_pair_edge_injective (A B : Finset V) (hAB : Disjoint A B) :
    Function.Injective (fun p : ↥A × ↥B => s(p.1.val,p.2.val)) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with hs | hs
  · exact Prod.ext (Subtype.ext hs.1) (Subtype.ext hs.2)
  · exact (Finset.disjoint_left.mp hAB p.1.property (hs.1.symm ▸ q.2.property)).elim

section
variable [DecidableEq V]

/-- The lifted ordinary orientation still uses just one direction
of each physical edge, and none of the crossing matching edges. -/
theorem lifted_ordinary_avoids_packed_copies
    (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (S : Finset (↥A × ↥B)) (D : Digraph (↥A ⊕ ↥B))
    (hD : IsOrientationOf D (crossingSimpleGraph (crossingPhysicalEdges G A B \ S))) :
    let inc := (Equiv.Finset.union A B hAB).toEmbedding.trans (Function.Embedding.subtype (· ∈ A ∪ B))
    let J := liftDirectedPair inc inc D
    (∀ x y, ¬ (J.Adj x y ∧ J.Adj y x)) ∧
      ∀ x y, J.Adj x y → ∀ e ∈ S, s(x,y) ≠ s(e.1.val,e.2.val) := by
  intro inc J
  constructor
  · rintro x y ⟨⟨a,b,rfl,rfl,hab⟩,hba⟩
    exact hD.2.2 a b ⟨hab,(liftDirectedPair_adj inc inc D b a).mp hba⟩
  · rintro x y ⟨a,b,rfl,rfl,hab⟩ e heS he
    have h := hD.1 a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact False.elim h
      | inr b =>
        have hOutside : (a,b) ∉ S := (mem_sdiff.mp h).2
        have hp : (a,b) = e := @crossing_pair_edge_injective V A B hAB (a,b) e he
        apply hOutside
        rwa [hp]
    | inr a =>
      cases b with
      | inr b => exact False.elim h
      | inl b =>
        have hOutside : (b,a) ∉ S := (mem_sdiff.mp h).2
        have hEq : s(b.val,a.val) = s(e.1.val,e.2.val) := Sym2.eq_swap.trans he
        have hp : (b,a) = e := @crossing_pair_edge_injective V A B hAB (b,a) e hEq
        apply hOutside
        rwa [hp]

end

end OverfullWork.ChenShan
