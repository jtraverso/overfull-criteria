module

public import OverfullWork.ChenShanInducedTutte

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Add `k` universal vertices to the graph, all adjacent to each
other. Their role is to account for vertices unmatched in the
original graph. -/
def tutteDeficitAugmentation (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj x y := match x,y with
    | .inl v,.inl w => G.Adj v w
    | .inr i,.inr j => i ≠ j
    | _,_ => True
  symm := ⟨by
    rintro (v|i) (w|j) h
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (v|i) h
    · exact G.irrefl h
    · exact h rfl⟩

omit [Fintype V] in
private theorem augmented_preconnected_of_surviving_vertex (G : SimpleGraph V) (k : ℕ)
    (X : Set (V ⊕ Fin k)) (i : Fin k) (hi : Sum.inr i ∉ X) :
    ((tutteDeficitAugmentation G k).induce Xᶜ).Preconnected := by
  let H := (tutteDeficitAugmentation G k).induce Xᶜ
  let z : ↥(Xᶜ : Set (V ⊕ Fin k)) := ⟨Sum.inr i,hi⟩
  have hReach (x : ↥(Xᶜ : Set (V ⊕ Fin k))) : H.Reachable z x := by
    obtain ⟨v,hv⟩ := x
    rcases v with v | j
    · exact Adj.reachable (show H.Adj z ⟨Sum.inl v,hv⟩ from trivial)
    · by_cases hj : i = j
      · subst j
        exact Reachable.refl _
      · exact Adj.reachable (show H.Adj z ⟨Sum.inr j,hv⟩ from hj)
  exact fun v w => (hReach v).symm.trans (hReach w)

private def augmented_complement_iso (G : SimpleGraph V) (k : ℕ)
    (X : Set (V ⊕ Fin k)) (hX : ∀ i : Fin k, Sum.inr i ∈ X) :
    (G.induce (Sum.inl ⁻¹' X)ᶜ) ≃g ((tutteDeficitAugmentation G k).induce Xᶜ) where
  toEquiv :=
    { toFun := fun x => ⟨Sum.inl x.val,x.property⟩
      invFun := fun x => match x with
        | ⟨Sum.inl v,hv⟩ => ⟨v,hv⟩
        | ⟨Sum.inr i,hi⟩ => False.elim (hi (hX i))
      left_inv := by intro x; rfl
      right_inv := by
        rintro ⟨v,hv⟩
        cases v with
        | inl v => rfl
        | inr i => exact (hv (hX i)).elim }
  map_rel_iff' := by rfl

/-- The sufficiency step for the Tutte–Berge bound. If every excess of
odd components is at most `k`, the even augmentation by `k` universal
vertices has a perfect matching. -/
theorem exists_perfect_matching_of_tutte_deficit_bound (G : SimpleGraph V) (k : ℕ)
    (hEven : Even (Fintype.card V+k))
    (hDeficit : ∀ Y : Set V, (G.induce Yᶜ).oddComponents.ncard ≤ Y.ncard+k) :
    ∃ M : (tutteDeficitAugmentation G k).Subgraph, M.IsPerfectMatching := by
  apply (tutte_induce_complement _).mpr
  intro X
  let H := (tutteDeficitAugmentation G k).induce Xᶜ
  by_cases hX : ∀ i : Fin k, Sum.inr i ∈ X
  · let Y := Sum.inl ⁻¹' X
    have hIso := odd_component_count_eq_of_iso (augmented_complement_iso G k X hX)
    have hSubset : (Sum.inl '' Y) ∪ (Sum.inr '' (Set.univ : Set (Fin k))) ⊆ X := by
      rintro _ (⟨v,hv,rfl⟩|⟨i,_,rfl⟩)
      · exact hv
      · exact hX i
    have hDisjoint : Disjoint (Sum.inl '' Y) (Sum.inr '' (Set.univ : Set (Fin k))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨v,_,rfl⟩ ⟨i,_,he⟩
      exact Sum.inr_ne_inl he
    have hSize : Y.ncard+k ≤ X.ncard := by
      have h := Set.ncard_le_ncard hSubset
      rw [Set.ncard_union_eq hDisjoint,Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective,Set.ncard_univ,
        Nat.card_eq_fintype_card,Fintype.card_fin] at h
      exact h
    exact hIso.symm.trans_le ((hDeficit Y).trans hSize)
  · push Not at hX
    obtain ⟨i,hi⟩ := hX
    have hConn := augmented_preconnected_of_surviving_vertex G k X i hi
    let _ : Subsingleton H.ConnectedComponent := ⟨by
      exact ConnectedComponent.ind₂ (fun v w => ConnectedComponent.sound (hConn v w))⟩
    have hOne : H.oddComponents.ncard ≤ 1 := by
      rw [← Nat.card_coe_set_eq]
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    by_cases hEmpty : X.ncard = 0
    · have hE : X = ∅ := (Set.ncard_eq_zero (Set.toFinite X)).mp hEmpty
      have hEven' : Even (Nat.card ↥(Xᶜ : Set (V ⊕ Fin k))) := by
        rw [Nat.card_coe_set_eq,hE,Set.compl_empty,Set.ncard_univ,
          Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
        exact hEven
      have hEvenCount : Even H.oddComponents.ncard := by
        simpa only [← Nat.not_odd_iff_even, SimpleGraph.odd_ncard_oddComponents] using hEven'
      obtain ⟨j,hj⟩ := hEvenCount
      change H.oddComponents.ncard ≤ X.ncard
      omega
    · exact hOne.trans (Nat.one_le_iff_ne_zero.mpr hEmpty)

/-- Restrict a perfect matching of the augmentation to original
edges. Each unmatched original vertex consumes a distinct added
vertex. -/
theorem exists_matching_of_tutte_deficit_bound (G : SimpleGraph V) (k : ℕ)
    (hEven : Even (Fintype.card V+k))
    (hDeficit : ∀ Y : Set V, (G.induce Yᶜ).oddComponents.ncard ≤ Y.ncard+k) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ k := by
  obtain ⟨P,hP⟩ := exists_perfect_matching_of_tutte_deficit_bound G k hEven hDeficit
  let M : G.Subgraph := {
    verts := {v | ∃ w, P.Adj (Sum.inl v) (Sum.inl w)}
    Adj := fun v w => P.Adj (Sum.inl v) (Sum.inl w)
    adj_sub := fun h => P.adj_sub h
    edge_vert := fun h => ⟨_,h⟩
    symm := ⟨fun _ _ h => P.adj_symm h⟩ }
  have hM : M.IsMatching := by
    intro v hv
    obtain ⟨w,hw⟩ := hv
    refine ⟨w,hw,fun u hu => ?_⟩
    exact Sum.inl_injective (hP.1.eq_of_adj_left hu hw)
  have hMate : ∀ v : ↥(M.vertsᶜ : Set V), ∃ i : Fin k, P.Adj (Sum.inl v.val) (Sum.inr i) := by
    intro v
    obtain ⟨w,hw,_⟩ := (Subgraph.isPerfectMatching_iff.mp hP) (Sum.inl v.val)
    rcases w with w | i
    · exact (v.property ⟨w,hw⟩).elim
    · exact ⟨i,hw⟩
  classical
  choose mate hMateAdj using hMate
  have hInjective : Function.Injective mate := by
    intro v w h
    apply Subtype.ext
    apply Sum.inl_injective
    have hv := P.adj_symm (hMateAdj v)
    have hw := P.adj_symm (hMateAdj w)
    rw [h] at hv
    exact hP.1.eq_of_adj_left hv hw
  refine ⟨M,hM,?_⟩
  rw [← Nat.card_coe_set_eq,← Fintype.card_fin k,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective mate hInjective

end OverfullWork.ChenShan
