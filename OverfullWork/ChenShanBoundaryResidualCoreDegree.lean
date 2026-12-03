module

public import OverfullWork.ChenShanBoundaryResidualStandardCuts
public import OverfullWork.ChenShanBoundaryPackingMargins

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable local instance boundaryResidualCoreDegreeCopyDecidableEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

/-- Every lost support edge through a vertex uses a removed incidence
there, even if the removed colors only cover a subset of vertices. -/
theorem boundary_residual_core_support_degree_le_removed
    (G : MultiGraph V) (S : Finset V) (gone : Finset (Copies G)) (v : ↥S) :
    let R := boundaryGraphOfCopies G (univ \ gone)
    (G.supportGraph.induce (S : Set V)).degree v ≤ (R.supportGraph.induce (S : Set V)).degree v +
      (quotientIncidences (ends G) gone v.val).card := by
  intro R
  let left : Finset (Copies G) := univ \ gone
  let P := G.supportGraph.induce (S : Set V)
  let Q := R.supportGraph.induce (S : Set V)
  have hQP : Q ≤ P := by
    intro x y h
    change 0 < R.mult s(x.val,y.val) at h
    exact h.trans_le (boundary_graph_of_copies_mult_le G left _)
  let orig := quotientIncidences (ends G) (ordinaryCoreCopies G S P le_rfl) v.val
  let keep := quotientIncidences (ends G) (ordinaryCoreCopies G S Q hQP) v.val
  have hKept : orig ∩ left ⊆ keep := by
    intro e he
    obtain ⟨ho,hl⟩ := mem_inter.mp he
    obtain ⟨hp,hi⟩ := mem_filter.mp ho
    obtain ⟨f,hf,heq,hIdx⟩ := (ordinary_core_copy_mem G S P le_rfl e).mp hp
    have hfQ : f ∈ Q.edgeFinset := by
      induction f using Sym2.inductionOn with
      | hf x y =>
        apply mem_edgeFinset.mpr
        change 0 < (left.filter (fun c => c.1 = s(x.val,y.val))).card
        apply card_pos.mpr
        exact ⟨e,mem_filter.mpr ⟨hl,heq.symm⟩⟩
    exact mem_filter.mpr ⟨(ordinary_core_copy_mem G S Q hQP e).mpr ⟨f,hfQ,heq,hIdx⟩,hi⟩
  have hLost : orig ∩ gone ⊆ quotientIncidences (ends G) gone v.val := by
    intro e he
    obtain ⟨he₁,he₂⟩ := mem_inter.mp he
    exact mem_filter.mpr ⟨he₂,(mem_filter.mp he₁).2⟩
  have hBoth : orig ⊆ (orig ∩ left) ∪ (orig ∩ gone) := by
    intro e he
    by_cases hh : e ∈ gone
    · exact mem_union_right _ (mem_inter.mpr ⟨he,hh⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨mem_univ _,hh⟩⟩)
  have hN (J : SimpleGraph ↥S) (hJ : J ≤ P) :
      (quotientIncidences (ends G) (ordinaryCoreCopies G S J hJ) v.val).card = J.degree v := by
    rw [ordinary_core_copy_incidence_card]
    rw [← card_neighborFinset_eq_degree,neighborFinset,Set.toFinset_card]
    exact Nat.card_eq_fintype_card
  calc
    P.degree v = orig.card := (hN P le_rfl).symm
    _ ≤ (orig ∩ left).card + (orig ∩ gone).card :=
      (card_le_card hBoth).trans (card_union_le _ _)
    _ ≤ Q.degree v + (quotientIncidences (ends G) gone v.val).card :=
      add_le_add ((card_le_card hKept).trans_eq (hN Q hQP)) (card_le_card hLost)

/-- At most one support edge at a vertex can disappear per removed
perfect matching. -/
theorem boundary_residual_core_support_degree {C : Type*} [Fintype C]
    (G : MultiGraph V) (S : Finset V) (H : C → Finset (Copies G))
    (hDegree : ∀ c v, (quotientIncidences (ends G) (H c) v).card = 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (H c) (H c')) (v : ↥S) :
    let R := boundaryGraphOfCopies G (univ \ univ.biUnion H)
    (G.supportGraph.induce (S : Set V)).degree v ≤
      (R.supportGraph.induce (S : Set V)).degree v + Fintype.card C := by
  intro R
  have he := boundary_residual_core_support_degree_le_removed G S (univ.biUnion H) v
  rw [boundary_removed_vertex_incidence_card (ends G) H hDegree hDis v.val] at he
  exact he

end OverfullWork.ChenShan
