module

public import OverfullWork.ChenShanOrdinaryMatchingPairs

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- An induced matching on a closed set of matched vertices. -/
theorem ordinary_induced_matching_of_closed (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (D : Set V) (hD : D ⊆ M.verts)
    (hClosed : ∀ x y, M.Adj x y → x ∈ D → y ∈ D) :
    (M.induce D).IsMatching := by
  intro x hx
  obtain ⟨y,hy,hUnique⟩ := hM (hD hx)
  exact ⟨y,⟨hx,hClosed x y hy hx,hy⟩,fun z hz => hUnique z hz.2.2⟩

/-- Keep the matching on the vertices outside the protected pairs.
All holes survive and the new order has the same parity. -/
theorem ordinary_restrict_matching_away_from_protected (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (D : Finset V) (hD : (D : Set V) ⊆ M.verts)
    (hClosed : ∀ x y, M.Adj x y → (x ∈ D ↔ y ∈ D)) :
    let F := G.induce ((D : Set V)ᶜ)
    ∃ L : F.Subgraph, L.IsMatching ∧ L.vertsᶜ.ncard = M.vertsᶜ.ncard ∧
      (∀ x y, L.Adj x y ↔ M.Adj x.val y.val) ∧
      (Even (Fintype.card V) → Even (Fintype.card ↥((D : Set V)ᶜ))) := by
  intro F
  let W := ↥((D : Set V)ᶜ)
  let e : F →g G := ⟨Subtype.val,fun h => h⟩
  let L := M.comap e
  have hAdj (x y : W) : L.Adj x y ↔ M.Adj x.val y.val :=
    ⟨And.right,fun h => ⟨M.adj_sub h,h⟩⟩
  refine ⟨L,?_,?_,hAdj,?_⟩
  · intro x hx
    obtain ⟨y,hy,hUnique⟩ := hM hx
    let y' : W := ⟨y,fun h => x.property ((hClosed x.val y hy).mpr h)⟩
    exact ⟨y',(hAdj x y').mpr hy,fun z hz => Subtype.ext (hUnique z.val ((hAdj x z).mp hz))⟩
  · rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    let f : ↥(L.vertsᶜ : Set W) ≃ ↥(M.vertsᶜ : Set V) := {
      toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,fun h => x.property (hD h)⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact Nat.card_congr f
  · intro hEven
    have hMatch := ordinary_induced_matching_of_closed G M hM (D : Set V) hD
      (fun x y h => (hClosed x y h).mp)
    have hDEven : Even D.card := by
      have h := hMatch.even_card
      simpa [Subgraph.induce_verts] using h
    have hSum : Fintype.card ↥((D : Set V)ᶜ)+D.card = Fintype.card V := by
      have h : Fintype.card ↥((D : Set V)ᶜ) = Fintype.card V - Fintype.card ↥D :=
        Fintype.card_subtype_compl (fun v : V => v ∈ D)
      rw [Fintype.card_coe] at h
      rw [h]
      exact Nat.sub_add_cancel D.card_le_univ
    obtain ⟨k,hk⟩ := hEven
    obtain ⟨d,hd⟩ := hDEven
    exact ⟨k-d,by omega⟩

omit [Fintype V] in
/-- The protected pairs return unchanged after the active matching
has been completed. Every new edge stays within the active set. -/
theorem ordinary_extend_repaired_matching_over_protected
    (G R : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (D : Finset V) (hD : (D : Set V) ⊆ M.verts)
    (hClosed : ∀ x y, M.Adj x y → (x ∈ D ↔ y ∈ D))
    (Q : ((G ⊔ R).induce ((D : Set V)ᶜ)).Subgraph) (hQ : Q.IsPerfectMatching) :
    ∃ P : (G ⊔ R).Subgraph, P.IsPerfectMatching ∧
      (∀ x y, P.Adj x y ↔
        (x ∈ D ∧ y ∈ D ∧ M.Adj x y) ∨
        ∃ (hx : x ∉ D) (hy : y ∉ D), Q.Adj ⟨x,hx⟩ ⟨y,hy⟩) := by
  let e : (G ⊔ R).induce ((D : Set V)ᶜ) →g (G ⊔ R) := ⟨Subtype.val,fun h => h⟩
  let L := (M.induce (D : Set V)).map (Hom.ofLE (show G ≤ G ⊔ R from le_sup_left))
  let J := Q.map e
  have hL : L.IsMatching :=
    (ordinary_induced_matching_of_closed G M hM (D : Set V) hD
      (fun x y h => (hClosed x y h).mp)).map_ofLE _
  have hJ : J.IsMatching := hQ.1.map e Subtype.val_injective
  have hLV : L.verts = D := by ext v; simp [L]
  have hJV : J.verts = (D : Set V)ᶜ := by
    ext v
    constructor
    · rintro ⟨x,_,rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v,hv⟩,hQ.2 ⟨v,hv⟩,rfl⟩
  have hDis : Disjoint L.support J.support := by
    rw [hL.support_eq_verts,hJ.support_eq_verts,hLV,hJV]
    exact disjoint_compl_right
  refine ⟨L ⊔ J,⟨hL.sup hJ hDis,?_⟩,?_⟩
  · apply Subgraph.isSpanning_iff.mpr
    change L.verts ∪ J.verts = Set.univ
    rw [hLV,hJV,Set.union_compl_self]
  · intro x y
    constructor
    · rintro (⟨a,b,⟨ha,hb,h⟩,rfl,rfl⟩|⟨⟨a,ha⟩,⟨b,hb⟩,h,rfl,rfl⟩)
      · exact Or.inl ⟨ha,hb,h⟩
      · exact Or.inr ⟨ha,hb,h⟩
    · rintro (⟨ha,hb,h⟩|⟨ha,hb,h⟩)
      · exact Or.inl ⟨x,y,⟨ha,hb,h⟩,rfl,rfl⟩
      · exact Or.inr ⟨⟨x,ha⟩,⟨y,hb⟩,h,rfl,rfl⟩

/-- Gluing the protected pairs back preserves the bound on reserve
edges used and keeps all reserve edges away from protected vertices. -/
theorem ordinary_extend_protected_reserve_budget
    (G R : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hSeparate : ∀ x y, M.Adj x y → ¬ R.Adj x y)
    (D : Finset V) (hD : (D : Set V) ⊆ M.verts)
    (hClosed : ∀ x y, M.Adj x y → (x ∈ D ↔ y ∈ D))
    (Q : ((G ⊔ R).induce ((D : Set V)ᶜ)).Subgraph) (hQ : Q.IsPerfectMatching) :
    ∃ P : (G ⊔ R).Subgraph, P.IsPerfectMatching ∧
      (∀ x y, P.Adj x y → x ∈ D → M.Adj x y) ∧
      Nat.card (R ⊓ P.spanningCoe).edgeSet ≤
        Nat.card (R.induce ((D : Set V)ᶜ) ⊓ Q.spanningCoe).edgeSet := by
  obtain ⟨P,hP,hEdge⟩ := ordinary_extend_repaired_matching_over_protected G R M hM D hD hClosed Q hQ
  refine ⟨P,hP,?_,?_⟩
  · intro x y hxy hx
    rcases (hEdge x y).mp hxy with h | ⟨hn,_,_⟩
    · exact h.2.2
    · exact (hn hx).elim
  · let E := (R.induce ((D : Set V)ᶜ) ⊓ Q.spanningCoe).edgeSet
    let T := (R ⊓ P.spanningCoe).edgeSet
    have hImage : ∀ e : E, e.val.map Subtype.val ∈ T := by
      rintro ⟨⟨x,y⟩,he⟩
      have h : (R.induce ((D : Set V)ᶜ)).Adj x y ∧ Q.Adj x y := he
      exact ⟨h.1,(hEdge x.val y.val).mpr (Or.inr ⟨x.property,y.property,h.2⟩)⟩
    let f (e : E) : T := ⟨e.val.map Subtype.val,hImage e⟩
    have hSurj : Function.Surjective f := by
      rintro ⟨⟨x,y⟩,he⟩
      have h : R.Adj x y ∧ P.Adj x y := he
      rcases (hEdge x y).mp h.2 with hM' | ⟨hx,hy,hQ'⟩
      · exact (hSeparate x y hM'.2.2 h.1).elim
      · exact ⟨⟨s(⟨x,hx⟩,⟨y,hy⟩),⟨h.1,hQ'⟩⟩,rfl⟩
    exact Nat.card_le_card_of_surjective f hSurj

end OverfullWork.ChenShan
