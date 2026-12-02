module

public import OverfullWork.ChenShanOrdinaryMatchingDeficit

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph Finset KLOS
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem matching_subgraphOfAdj {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    (G.subgraphOfAdj h).IsMatching := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hEq
  · refine ⟨w,rfl,?_⟩
    intro y hy
    rcases Sym2.eq_iff.mp hy with he | he
    · exact he.2.symm
    · exact (h.ne he.2.symm).elim
  · obtain rfl : x = w := Set.mem_singleton_iff.mp hEq
    refine ⟨v,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
    intro y hy
    rcases Sym2.eq_iff.mp hy with he | he
    · exact (h.ne he.1).elim
    · exact he.1.symm

omit [DecidableEq V] in
/-- Move a hole from a prescribed vertex to a vertex outside the
prescribed set, or cover it outright. The size of the matching
never decreases. -/
private theorem switch_to_cover {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (Z : Set V) {v w : V} (hUncovered : v ∉ M.verts) (hEdge : G.Adj v w)
    (hMate : ∀ u ∈ Z, ¬ M.Adj w u) :
    ∃ N : G.Subgraph, N.IsMatching ∧ v ∈ N.verts ∧
      M.verts ∩ Z ⊆ N.verts ∧ N.vertsᶜ.ncard ≤ M.vertsᶜ.ncard := by
  let L : G.Subgraph := {
    verts := {x | ∃ y, M.Adj x y ∧ x ≠ w ∧ y ≠ w}
    Adj := fun x y => M.Adj x y ∧ x ≠ w ∧ y ≠ w
    adj_sub := fun h => M.adj_sub h.1
    edge_vert := fun h => ⟨_,h⟩
    symm := ⟨fun _ _ h => ⟨M.adj_symm h.1,h.2.2,h.2.1⟩⟩ }
  let E := G.subgraphOfAdj hEdge
  let N := L ⊔ E
  have hL : L.IsMatching := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,hy,fun z hz => hM.eq_of_adj_left hz.1 hy.1⟩
  have hLV : v ∉ L.verts := fun ⟨y,hy⟩ => hUncovered (M.edge_vert hy.1)
  have hLW : w ∉ L.verts := fun ⟨y,hy⟩ => hy.2.1 rfl
  have hDis : Disjoint L.support E.support := by
    rw [hL.support_eq_verts,show E.support = {v,w} from support_subgraphOfAdj hEdge,Set.disjoint_left]
    intro x hx hx'
    rcases Set.mem_insert_iff.mp hx' with rfl | he
    · exact hLV hx
    · exact hLW (Set.mem_singleton_iff.mp he ▸ hx)
  have hN := hL.sup (matching_subgraphOfAdj hEdge) hDis
  have hvN : v ∈ N.verts := Or.inr (Set.mem_insert _ _)
  have hwN : w ∈ N.verts := Or.inr (Or.inr rfl)
  have hLost (x : V) (hx : x ∈ M.verts) (hxN : x ∉ N.verts) : M.Adj w x := by
    have hxw : x ≠ w := fun h => hxN (h.symm ▸ hwN)
    obtain ⟨y,hy,_⟩ := hM hx
    by_contra hn
    have hyw : y ≠ w := fun h => hn (h ▸ M.adj_symm hy)
    exact hxN (Or.inl ⟨y,hy,hxw,hyw⟩)
  have hKeep : M.verts ∩ Z ⊆ N.verts := by
    intro x hx
    by_contra hn
    exact hMate x hx.2 (hLost x hx.1 hn)
  let f (x : ↥(N.vertsᶜ : Set V)) : ↥(M.vertsᶜ : Set V) :=
    if h : x.val ∈ M.verts then ⟨v,hUncovered⟩ else ⟨x.val,h⟩
  have hInj : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    apply Subtype.ext
    by_cases hx : x.val ∈ M.verts <;> by_cases hy : y.val ∈ M.verts
    · exact hM.eq_of_adj_left (hLost _ hx x.property) (hLost _ hy y.property)
    · have h : v = y.val := by simpa only [f,dite_eq_left hx,dite_eq_right hy] using he'
      exact (y.property (h ▸ hvN)).elim
    · have h : x.val = v := by simpa only [f,dite_eq_right hx,dite_eq_left hy] using he'
      exact (x.property (h.symm ▸ hvN)).elim
    · simpa only [f,dite_eq_right hx,dite_eq_right hy] using he'
  refine ⟨N,hN,hvN,hKeep,?_⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hInj

/-- Cover every saturated vertex while preserving the matching
deficiency bound. Each protected vertex forbids at most one choice
of a neighbor for a switch. -/
theorem exists_matching_covering_saturated_of_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (Z : Finset V) (k : ℕ) (hDegree : ∀ v ∈ Z, Z.card < G.degree v)
    (hExists : ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ k) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ k ∧ (Z : Set V) ⊆ M.verts := by
  let P (a : ℕ) := ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ k ∧
    ((Z : Set V) \ M.verts).ncard = a
  have hP : ∃ a, P a := by
    obtain ⟨M,hM,hK⟩ := hExists
    exact ⟨_,M,hM,hK,rfl⟩
  obtain ⟨M,hM,hK,hMin⟩ := Nat.find_spec hP
  refine ⟨M,hM,hK,?_⟩
  intro v hv
  by_contra hUncovered
  let mate (z : V) := if h : z ∈ M.verts then (hM h).exists.choose else v
  have hImages {x y : V} (hy : y ∈ Z) (h : M.Adj x y) : x ∈ Z.image mate := by
    refine mem_image.mpr ⟨y,hy,?_⟩
    have hAdj := M.adj_symm h
    have hY : y ∈ M.verts := M.edge_vert hAdj
    rw [show mate y = (hM hY).exists.choose by simp only [mate,dite_eq_left hY]]
    exact hM.eq_of_adj_left (hM hY).exists.choose_spec hAdj
  have hOutside : ¬ G.neighborFinset v ⊆ Z.image mate := by
    intro h
    have hCount := (card_le_card h).trans (card_image_le (s := Z) (f := mate))
    rw [card_neighborFinset_eq_degree] at hCount
    exact (not_le_of_gt (hDegree v hv)) hCount
  obtain ⟨w,hw,hwOut⟩ := not_subset.mp hOutside
  obtain ⟨N,hN,hvN,hKeep,hSize⟩ := switch_to_cover M hM (Z : Set V) hUncovered
    ((G.mem_neighborFinset v w).mp hw) (fun x hx hadj => hwOut (hImages hx hadj))
  have hS : ((Z : Set V) \ N.verts) ⊆ (Z : Set V) \ M.verts := by
    intro x hx
    exact ⟨hx.1,fun hxM => hx.2 (hKeep ⟨hxM,hx.1⟩)⟩
  have hStrict : ((Z : Set V) \ N.verts) ⊂ (Z : Set V) \ M.verts :=
    lt_of_le_not_ge hS (fun h => (h ⟨hv,hUncovered⟩).2 hvN)
  have hLess := Set.ncard_lt_ncard hStrict
  exact (not_lt_of_ge (Nat.find_min' hP (show P _ from ⟨N,hN,hSize.trans hK,rfl⟩)))
    (hLess.trans_eq hMin)

/-- Step 2 of Lemma 3.22 from the degree estimates (3.14).
The matching covers all saturated vertices and leaves at most the
parity-compatible integer cap on the deficit. -/
theorem exists_ordinary_matching_covering_saturated (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) (d ε γ loss : ℝ) (n k : ℕ) (hn : 0 < n) (hOrder : Fintype.card V ≤ n)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hLoss : 0 ≤ loss)
    (hMass : 1 ≤ ε*n) (hDegree : (2*γ/5)*(n:ℝ) ≤ d-4*ε*(n:ℝ))
    (hLower : ∀ v, d-4*ε*(n:ℝ) ≤ (G.degree v:ℝ))
    (hUpper : ∀ X : Finset V, (incidences G Xᶜ X:ℝ) ≤ (d+4*ε*(n:ℝ))*(X.card:ℝ)+loss)
    (hZ : (Z.card:ℝ) < (2*γ/5)*(n:ℝ))
    (hK : (30/γ)*(ε*(n:ℝ)+loss/n) ≤ k) (hEven : Even (Fintype.card V+k)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ k ∧ (Z : Set V) ⊆ M.verts := by
  apply exists_matching_covering_saturated_of_degree Z k
  · intro v _
    exact_mod_cast hZ.trans_le (hDegree.trans (hLower v))
  · exact exists_ordinary_matching_of_degree_bounds G d ε γ loss n k hn hOrder hγ hε hLoss
      hMass hDegree hLower hUpper hK hEven

end OverfullWork.ChenShan
