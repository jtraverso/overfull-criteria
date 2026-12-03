module

public import OverfullWork.ChenShanCompatibleCircuits
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {Q E : Type*} [Fintype Q]

private noncomputable def vertexBit (q x : Q) : ZMod 2 := if q = x then 1 else 0

private noncomputable def edgeBit (q : Q) (f : Sym2 Q) : ZMod 2 := if q ∈ f then 1 else 0

omit [Fintype Q] in
private theorem edgeBit_mk (q x y : Q) (hxy : x ≠ y) :
    edgeBit q s(x,y) = vertexBit q x + vertexBit q y := by
  by_cases hx : q = x
  · have hy : q ≠ y := fun h => hxy (hx.symm.trans h)
    simp [edgeBit,vertexBit,Sym2.mem_iff,hx,hxy]
  · by_cases hy : q = y <;> simp [edgeBit,vertexBit,Sym2.mem_iff,hx,hy,Ne.symm hxy]

omit [Fintype Q] in
private theorem vertexBit_add_self (q x : Q) : vertexBit q x + vertexBit q x = 0 := by
  by_cases hx : q = x
  · simpa [vertexBit,hx] using (show (1 : ZMod 2) + 1 = 0 by decide)
  · simp [vertexBit,hx]

private noncomputable def walkParity (F : SimpleGraph Q) {x y : Q} (p : F.Walk x y) (f : Sym2 Q) :
    ZMod 2 := (p.edges.count f : ℕ)

private theorem walk_parity_boundary (F : SimpleGraph Q) (q : Q) {x y : Q} (p : F.Walk x y) :
    (∑ f ∈ F.edgeFinset, walkParity F p f * edgeBit q f) = vertexBit q x + vertexBit q y := by
  induction p with
  | nil => simp [walkParity,vertexBit_add_self]
  | @cons x y z h p ih =>
    have he : s(x,y) ∈ F.edgeFinset := mem_edgeFinset.mpr h
    have hCons (f : Sym2 Q) : walkParity F (SimpleGraph.Walk.cons h p) f =
        (if f = s(x,y) then 1 else 0) + walkParity F p f := by
      by_cases hf : f = s(x,y)
      · subst f
        simp [walkParity,Walk.edges_cons,add_comm]
      · have hf' : s(x,y) ≠ f := Ne.symm hf
        simp [walkParity,Walk.edges_cons,hf,hf']
    simp_rw [hCons,add_mul]
    rw [sum_add_distrib,ih]
    have hFirst : (∑ f ∈ F.edgeFinset, (if f = s(x,y) then (1 : ZMod 2) else 0) * edgeBit q f) =
        edgeBit q s(x,y) := by
      simp_rw [ite_mul,one_mul,zero_mul]
      exact sum_ite_eq' _ _ _ |>.trans (ite_eq_left he)
    rw [hFirst,edgeBit_mk q x y h.ne,add_assoc,← add_assoc (vertexBit q y),
      vertexBit_add_self,zero_add]

omit [Fintype Q] in
private theorem quotient_incidence_cast_eq_sum (ends : E → Q × Q) (C : Finset E) (q : Q) :
    ((quotientIncidences ends C q).card : ZMod 2) =
      ∑ e ∈ C, edgeBit q s((ends e).1,(ends e).2) := by
  simp only [quotientIncidences,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  have hEq : q ∈ s((ends e).1,(ends e).2) ↔ Incident ends e q := by
    simp [Sym2.mem_iff,Incident,eq_comm (a := q)]
  by_cases h : Incident ends e q <;> simp [edgeBit,hEq,h]

private theorem acyclic_edgeFinset_card_le (F : SimpleGraph Q) (hF : F.IsAcyclic) [Nonempty Q] :
    F.edgeFinset.card ≤ Fintype.card Q - 1 := by
  obtain ⟨T,hle,hT⟩ := (connected_top : (⊤ : SimpleGraph Q).Connected).exists_isTree_le_of_le_of_isAcyclic
    (show F ≤ ⊤ from le_top) hF
  have hCard := hT.2.card_edgeFinset
  have hsub : F.edgeFinset ⊆ T.edgeFinset := by
    intro f hf
    exact mem_edgeFinset.mpr ((edgeSet_mono hle) (mem_edgeFinset.mp hf))
  have hLe := card_le_card hsub
  omega

set_option maxHeartbeats 800000 in
/-- Compress labelled inter-core edges on a spanning forest.
Routing each original edge through the forest and canceling pairs
of occurrences keeps the incidence parity at every core. The
selected edges use original labels, even for parallel input edges. -/
theorem quotient_parity_spanning_forest (ends : E → Q × Q) (C : Finset E)
    (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2) :
    ∃ D ⊆ C, D.card ≤ Fintype.card Q - 1 ∧
      (quotientCopySupport ends D).IsAcyclic ∧
      (∀ q, (quotientIncidences ends D q).card % 2 = (quotientIncidences ends C q).card % 2) ∧
      Set.InjOn (fun e => s((ends e).1,(ends e).2)) ↑D := by
  by_cases hQ : Nonempty Q
  · let _ : Nonempty Q := hQ
    let G := quotientCopySupport ends C
    obtain ⟨F,hFG,hForest,hReach⟩ := G.exists_isAcyclic_reachable_eq_le
    have hWalk (e : ↥C) : F.Reachable (ends e.val).1 (ends e.val).2 := by
      rw [hReach]
      have he : G.Adj (ends e.val).1 (ends e.val).2 :=
        ⟨⟨e.val,e.property,rfl⟩,hLoop e.val e.property⟩
      exact he.reachable
    let p (e : ↥C) : F.Walk (ends e.val).1 (ends e.val).2 := Classical.choice (hWalk e)
    let flow (f : Sym2 Q) : ZMod 2 := ∑ e : ↥C, walkParity F (p e) f
    let U := F.edgeFinset.filter (fun f => flow f = 1)
    have hLabel (f : ↥U) : ∃ e ∈ C, s((ends e).1,(ends e).2) = f.val := by
      have hF := mem_edgeFinset.mp (mem_filter.mp f.property).1
      have hG := edgeSet_mono hFG hF
      change f.val ∈ (fromEdgeSet {g | ∃ e ∈ C, s((ends e).1,(ends e).2) = g}).edgeSet at hG
      rw [edgeSet_fromEdgeSet] at hG
      exact hG.1
    let rep : ↥U ↪ E := ⟨fun f => (hLabel f).choose,fun f g h => by
      apply Subtype.ext
      exact (hLabel f).choose_spec.2.symm.trans ((congrArg (fun e => s((ends e).1,(ends e).2)) h).trans
        (hLabel g).choose_spec.2)⟩
    let D := (univ : Finset ↥U).map rep
    have hSub : D ⊆ C := by
      intro e he
      obtain ⟨f,_,rfl⟩ := mem_map.mp he
      exact (hLabel f).choose_spec.1
    have hD (q r : Q) (h : (quotientCopySupport ends D).Adj q r) : F.Adj q r := by
      have hRaw : (∃ e ∈ D, s((ends e).1,(ends e).2) = s(q,r)) ∧ q ≠ r := h
      obtain ⟨⟨e,he,hEdge⟩,_⟩ := hRaw
      obtain ⟨f,_,rfl⟩ := mem_map.mp he
      have hf := mem_edgeFinset.mp (mem_filter.mp f.property).1
      change s(q,r) ∈ F.edgeSet
      rw [← hEdge]
      change s((ends (hLabel f).choose).1,(ends (hLabel f).choose).2) ∈ F.edgeSet
      rwa [(hLabel f).choose_spec.2]
    have hSize : D.card ≤ Fintype.card Q - 1 := by
      rw [card_map,card_univ,Fintype.card_coe]
      exact (card_le_card (filter_subset _ _)).trans (acyclic_edgeFinset_card_le F hForest)
    refine ⟨D,hSub,hSize,IsAcyclic.anti hD hForest,?_,?_⟩
    · intro q
      apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
      rw [quotient_incidence_cast_eq_sum,quotient_incidence_cast_eq_sum]
      have hCounts : (∑ e ∈ D, edgeBit q s((ends e).1,(ends e).2)) =
          ∑ f ∈ U, edgeBit q f := by
        rw [sum_map,← sum_coe_sort U]
        exact sum_congr rfl (fun f _ => congrArg (edgeBit q) (hLabel f).choose_spec.2)
      have hFlow : (∑ f ∈ U, edgeBit q f) = ∑ f ∈ F.edgeFinset, flow f * edgeBit q f := by
        rw [sum_filter]
        apply sum_congr rfl
        intro f _
        have h : flow f = 0 ∨ flow f = 1 := by
          generalize flow f = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h with hz | ho
        · simp [hz]
        · simp [ho]
      rw [hCounts,hFlow]
      simp_rw [flow,sum_mul]
      rw [sum_comm,← sum_coe_sort C]
      apply sum_congr rfl
      intro e _
      rw [walk_parity_boundary,edgeBit_mk _ _ _ (hLoop e.val e.property)]
    · intro a ha b hb hab
      obtain ⟨x,_,rfl⟩ := mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := mem_map.mp hb
      have hxy : x = y := Subtype.ext
        ((hLabel x).choose_spec.2.symm.trans (hab.trans (hLabel y).choose_spec.2))
      exact congrArg rep hxy
  · have hC : C = ∅ := eq_empty_iff_forall_notMem.mpr (fun e _ => hQ ⟨(ends e).1⟩)
    subst C
    refine ⟨∅,empty_subset _,by simp,?_,by simp,by simp⟩
    have hBot : quotientCopySupport ends (∅ : Finset E) = ⊥ := by
      ext x y
      simp [quotientCopySupport]
    rw [hBot]
    exact isAcyclic_bot

end OverfullWork.ChenShan
