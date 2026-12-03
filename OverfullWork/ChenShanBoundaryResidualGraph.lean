module

public import OverfullWork.ChenShanBoundaryRemovalCuts
public import OverfullWork.ChenShanBoundaryCoreCopies

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable local instance boundaryResidualCopyDecidableEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

/-- Regard a subset of the original edge copies as a multigraph with
the original vertex set and the retained multiplicities. -/
noncomputable def boundaryGraphOfCopies (G : MultiGraph V) (F : Finset (Copies G)) : MultiGraph V where
  mult e := (F.filter (fun c => c.1 = e)).card
  loopless e he := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro c _ hc
    have hm : G.mult c.1 = 0 := (congrArg G.mult hc).trans (G.loopless e he)
    exact Nat.not_lt_zero _ (c.2.isLt.trans_le hm.le)

theorem boundary_graph_of_copies_degree (G : MultiGraph V) (F : Finset (Copies G)) (v : V) :
    (boundaryGraphOfCopies G F).degree v = (quotientIncidences (ends G) F v).card := by
  rw [MultiGraph.degree]
  have h := sum_card_fiberwise_eq_card_filter F (univ.filter (fun e : Sym2 V => v ∈ e)) Sigma.fst
  refine h.trans ?_
  apply congrArg (fun T : Finset (Copies G) => T.card)
  ext e
  simp only [quotientIncidences,mem_filter,mem_univ,true_and,incident_iff]

theorem boundary_graph_of_copies_cut (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) :
    (boundaryGraphOfCopies G F).cutSize S = (crossingCopies (ends G) F S).card := by
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  let T := S ×ˢ Sᶜ
  have hInj : Set.InjOn f T := by
    intro x hx y hy he
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · have hx' := (mem_product.mp (show x ∈ T from hx)).1
      have hy' := mem_compl.mp (mem_product.mp (show y ∈ T from hy)).2
      have heq : x.1 = y.2 := congrArg Prod.fst h
      exact (hy' (heq ▸ hx')).elim
  have hBetween (e : Copies G) : e.1 ∈ T.image f ↔ CopyCrosses S (ends G e) := by
    rw [mem_image]
    constructor
    · rintro ⟨p,hp,he⟩
      have he' : f p = s((ends G e).1,(ends G e).2) := he.trans (endpoints_eq e.1).symm
      rcases Sym2.mk_eq_mk_iff.mp he' with h | h
      · have hx : ends G e ∈ T := h ▸ hp
        exact Or.inl ⟨(mem_product.mp hx).1,mem_compl.mp (mem_product.mp hx).2⟩
      · have hx : (ends G e).swap ∈ T := h ▸ hp
        exact Or.inr ⟨(mem_product.mp hx).1,mem_compl.mp (mem_product.mp hx).2⟩
    · rintro (h | h)
      · exact ⟨ends G e,mem_product.mpr ⟨h.1,mem_compl.mpr h.2⟩,endpoints_eq e.1⟩
      · exact ⟨(ends G e).swap,mem_product.mpr ⟨h.1,mem_compl.mpr h.2⟩,
          Sym2.eq_swap.trans (endpoints_eq e.1)⟩
  calc
    _ = ∑ p ∈ T, (boundaryGraphOfCopies G F).mult (f p) := (sum_product _ _ _).symm
    _ = ∑ e ∈ T.image f, (boundaryGraphOfCopies G F).mult e := (sum_image hInj).symm
    _ = (F.filter (fun c => c.1 ∈ T.image f)).card := sum_card_fiberwise_eq_card_filter F _ Sigma.fst
    _ = _ := by
      apply congrArg (fun Q : Finset (Copies G) => Q.card)
      ext e
      simp only [crossingCopies,mem_filter,hBetween]

omit [Fintype V] in
/-- The chosen copies of an unused reserve certify that its entire
simple support survives in the residual multigraph. -/
theorem boundary_residual_support_contains_core (G : MultiGraph V) (S : Finset V)
    (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V))
    (F : Finset (Copies G)) (hF : ordinaryCoreCopies G S R hR ⊆ F) :
    R ≤ (boundaryGraphOfCopies G F).supportGraph.induce (S : Set V) := by
  intro x y hxy
  let f : Sym2 ↥S := s(x,y)
  have hf : f ∈ R.edgeSet := hxy
  let e : Copies G := ⟨Sym2.map Subtype.val f,⟨0,coreEdge_mult_pos G S R hR f hf⟩⟩
  have he : e ∈ F := hF ((ordinary_core_copy_mem G S R hR e).mpr
    ⟨f,mem_edgeFinset.mpr hf,rfl,rfl⟩)
  change 0 < (F.filter (fun e => e.1 = s(x.val,y.val))).card
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩

/-- A reserve disjoint from the selected perfect matchings is a
subgraph of the simple residual support on its core. -/
theorem boundary_residual_support_contains_unused_core {C : Type*} [Fintype C]
    (G : MultiGraph V) (S : Finset V)
    (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V))
    (H : C → Finset (Copies G))
    (hDis : ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR)) :
    R ≤ (boundaryGraphOfCopies G (univ \ univ.biUnion H)).supportGraph.induce (S : Set V) := by
  apply boundary_residual_support_contains_core G S R hR
  intro e he
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rintro he'
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp he'
  exact Finset.disjoint_left.mp (hDis c) hc he

/-- The union of copy-disjoint perfect matchings has one incidence
per color at every vertex. -/
theorem boundary_removed_vertex_incidence_card {C E W : Type*} [Fintype C]
    (ends : E → W × W) (H : C → Finset E)
    (hDegree : ∀ c v, (quotientIncidences ends (H c) v).card = 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (H c) (H c')) (v : W) :
    (quotientIncidences ends (univ.biUnion H) v).card = Fintype.card C := by
  let inc (F : Finset E) := quotientIncidences ends F v
  have hGone : inc (univ.biUnion H) = univ.biUnion (fun c => inc (H c)) := by
    ext e
    simp only [inc,quotientIncidences,mem_filter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨⟨c,hc⟩,he⟩
      exact ⟨c,hc,he⟩
    · rintro ⟨c,hc,he⟩
      exact ⟨⟨c,hc⟩,he⟩
  have hDisInc : (↑(univ : Finset C) : Set C).PairwiseDisjoint (fun c => inc (H c)) := by
    intro c _ c' _ h
    exact disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) (hDis c c' h))
  change (inc (univ.biUnion H)).card = _
  rw [hGone,card_biUnion hDisInc]
  change (∑ c, (quotientIncidences ends (H c) v).card) = _
  simp [hDegree]

/-- Deleting pairwise copy-disjoint perfect matchings lowers each
vertex degree by exactly the number of deleted colors. -/
theorem boundary_residual_regular {C : Type*} [Fintype C]
    (G : MultiGraph V) (D : ℕ) (hReg : G.IsRegularOfDegree D)
    (H : C → Finset (Copies G))
    (hDegree : ∀ c v, (quotientIncidences (ends G) (H c) v).card = 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (H c) (H c')) :
    (boundaryGraphOfCopies G (univ \ univ.biUnion H)).IsRegularOfDegree (D - Fintype.card C) := by
  intro v
  let inc (F : Finset (Copies G)) := quotientIncidences (ends G) F v
  let gone : Finset (Copies G) := univ.biUnion H
  have hCnt : (inc gone).card = Fintype.card C :=
    boundary_removed_vertex_incidence_card (ends G) H hDegree hDis v
  have hAll : (inc univ).card = D := by
    rw [← boundary_graph_of_copies_degree]
    have hG : boundaryGraphOfCopies G univ = G :=
      MultiGraph.ext_mult (fun e => edge_fibre_card G e)
    rw [hG]
    exact hReg v
  have hDiff : inc (univ \ gone) = inc univ \ inc gone := by
    ext e
    simp only [inc,quotientIncidences,mem_filter,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨hf,hi⟩
      exact ⟨hi,fun h => hf h.1⟩
    · rintro ⟨hi,hf⟩
      exact ⟨fun h => hf ⟨h,hi⟩,hi⟩
  rw [boundary_graph_of_copies_degree]
  change (inc (univ \ gone)).card = _
  have hs : inc gone ⊆ inc univ := filter_subset_filter _ (subset_univ _)
  rw [hDiff,card_sdiff_of_subset hs,hAll,hCnt]

/-- The residual multigraph has the exact cut size tracked by the
pattern-selection step, independent of the internal completions. -/
theorem concrete_boundary_residual_whole_cut (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V))
    (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ)
    (F H : BoundaryColor count → Finset (Copies G))
    (hSub : ∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j c.1 = true then 1 else 0)
    (hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (hContain : ∀ c, F c ⊆ H c)
    (hInside : ∀ c e, e ∈ H c → e ∉ F c →
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨ ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B)) :
    let X := boundaryWholeShore A B x
    let res := boundaryGraphOfCopies G (univ \ univ.biUnion H)
    res.cutSize X + (∑ p, count p * boundaryPatternCut p x.2.2 x.1 x.2.1) = G.cutSize X := by
  intro X res
  let exterior := univ.biUnion F
  let all := univ.biUnion H
  let internal := all \ exterior
  have hSub' : exterior ⊆ all := by
    intro e he
    obtain ⟨c,hc,hf⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨c,hc,hContain c hf⟩
  have heq : exterior ∪ internal = all := by
    ext e
    simp only [internal,mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun he => hSub' he) And.left,
      fun he => by by_cases hf : e ∈ exterior
                   · exact Or.inl hf
                   · exact Or.inr ⟨he,hf⟩⟩
  have hi (e : Copies G) (he : e ∈ internal) :
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨ ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B) := by
    obtain ⟨ha,hf⟩ := mem_sdiff.mp he
    obtain ⟨c,hc,hec⟩ := mem_biUnion.mp ha
    exact hInside c e hec (fun h => hf (mem_biUnion.mpr ⟨c,hc,h⟩))
  change (boundaryGraphOfCopies G (univ \ all)).cutSize X + _ = _
  rw [boundary_graph_of_copies_cut,← heq]
  exact concrete_boundary_removal_whole_cut G A B hAB x count F hSub hCount hDis internal hi

end OverfullWork.ChenShan
