module

public import OverfullWork.ChenShanOrdinaryProtectedRepair
public import OverfullWork.ChenShanOrdinaryMatchingHistory

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

set_option maxHeartbeats 600000 in
/-- Finish an ordinary round on the vertices outside the omitted
set. The matching in the full graph uses only previously unused
edges, covers the active vertices, and leaves the protected vertices
untouched by the reserve. -/
theorem exists_ordinary_round_completion (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/16)
    (hα : 0 < α) (hτDegree : τ ≤ α/96) :
    ∃ (δ L : ℝ) (N : ℕ), 0 < δ ∧ 0 < L ∧
      ∀ {V : Type u} [Fintype V] (G R U : SimpleGraph V) (S : Finset V),
      let W := (S : Set V)ᶜ
      let F := (G \ (R ⊔ U)).induce W
      let H := (R \ U).induce W
      letI : DecidableEq ↥W := fun x y => Classical.propDecidable (x = y)
      letI : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
      ∀ (M : F.Subgraph) (Z : Finset ↥W) (b : ℕ),
        R ≤ G → N ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
        M.IsMatching → (Z : Set ↥W) ⊆ M.verts →
        2*(Z.card:ℝ) ≤ (Fintype.card ↥W:ℝ)/2 →
        2*(Z.card:ℝ) ≤ ν*(Fintype.card ↥W:ℝ)/2 →
        M.vertsᶜ.ncard ≤ b → (b:ℝ) ≤ δ*(Fintype.card ↥W:ℝ) →
        ExpandsInside H ν τ univ → (∀ v, α*(Fintype.card ↥W:ℝ) ≤ H.degree v) →
        ∃ P : SimpleGraph V, P ≤ G ∧ Disjoint U P ∧
          (∀ v, (P.neighborSet v).ncard = if v ∈ S then 0 else 1) ∧
          (∀ x ∈ Z, ∀ y, P.Adj x.val y → ¬ R.Adj x.val y) ∧
          (Nat.card (R ⊓ P).edgeSet:ℝ) ≤ L*b := by
  obtain ⟨δ,L,N,hδ,hL,hRepair⟩ :=
    exists_ordinary_protected_repair_with_linear_budget.{u} ν τ α hν hντ hτ hτCap hα hτDegree
  refine ⟨δ,L,N,hδ,hL,?_⟩
  intro V _ G R U S W F H M Z b hRG hN hEven hM hZ hZHalf hZLoss hHoles hSmall hRob hDegree
  let _ : DecidableEq ↥W := fun x y => Classical.propDecidable (x = y)
  let dH : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  let _ : DecidableRel H.Adj := dH
  obtain ⟨D,hZD,hD,hDMatch,hClosed⟩ := exists_matching_closed_protected_set F M hM Z hZ
  have hSep (x y : W) (h : M.Adj x y) : ¬ H.Adj x y := by
    intro hH
    have hF : F.Adj x y := M.adj_sub h
    exact hF.2 (Or.inl hH.1)
  have hDCard : (D.card:ℝ) ≤ 2*(Z.card:ℝ) := by exact_mod_cast hD
  obtain ⟨Q,hQ,hProtect,hCount⟩ := @hRepair ↥W (inferInstance : Fintype ↥W) F H dH M D b hN hEven hM hDMatch hClosed
    (hDCard.trans hZHalf) (hDCard.trans hZLoss) hHoles hSmall hSep hRob hDegree
  let e : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let P := Q.spanningCoe.map e
  have hAdj (v w : V) : P.Adj v w ↔
      ∃ x y : W, Q.Adj x y ∧ x.val = v ∧ y.val = w := by
    simpa only [P,e,Function.Embedding.coeFn_mk,Subgraph.spanningCoe_adj] using SimpleGraph.map_adj e Q.spanningCoe v w
  have hOn (x y : W) : P.Adj x.val y.val ↔ Q.Adj x y := by
    constructor
    · intro h
      obtain ⟨x',y',h',hx,hy⟩ := (hAdj _ _).mp h
      cases Subtype.ext hx
      cases Subtype.ext hy
      exact h'
    · exact fun h => (hAdj _ _).mpr ⟨x,y,h,rfl,rfl⟩
  have hHost (v w : V) (h : P.Adj v w) : G.Adj v w ∧ ¬ U.Adj v w := by
    obtain ⟨x,y,hQxy,rfl,rfl⟩ := (hAdj _ _).mp h
    rcases Q.adj_sub hQxy with h | h
    · exact ⟨h.1,fun hu => h.2 (Or.inr hu)⟩
    · exact ⟨hRG h.1,h.2⟩
  refine ⟨P,fun _ _ h => (hHost _ _ h).1,SimpleGraph.disjoint_left.mpr ?_,?_,?_,?_⟩
  · exact fun x y hU hP => (hHost x y hP).2 hU
  · intro v
    by_cases hv : v ∈ S
    · have hEmpty : P.neighborSet v = ∅ := by
        ext w
        refine ⟨?_,False.elim⟩
        intro hw
        obtain ⟨x,_,_,he,_⟩ := (hAdj v w).mp hw
        exact x.property (he.symm ▸ hv)
      simp [hEmpty,hv]
    · let x : W := ⟨v,hv⟩
      obtain ⟨y,hy,hUnique⟩ := (Subgraph.isPerfectMatching_iff.mp hQ) x
      have hSingle : P.neighborSet v = {y.val} := by
        ext w
        constructor
        · intro hw
          obtain ⟨x',y',h,hx,hy'⟩ := (hAdj v w).mp hw
          have he : x' = x := Subtype.ext hx
          exact (hy'.symm.trans (congrArg Subtype.val (hUnique y' (he ▸ h))))
        · intro hw
          exact hw.symm ▸ (hOn x y).mpr hy
      simp [hSingle,hv]
  · intro x hx y hxy hR
    obtain ⟨x',y',hQxy,hx',hy⟩ := (hAdj _ _).mp hxy
    have he : x' = x := Subtype.ext hx'
    have hMxy := hProtect x y' (he ▸ hQxy) (hZD hx)
    have hAbsent := hSep x y' hMxy
    change ¬ (R.Adj x.val y'.val ∧ ¬ U.Adj x.val y'.val) at hAbsent
    rw [hy] at hAbsent
    exact hAbsent ⟨hR,(hHost _ _ hxy).2⟩
  · let E := (H ⊓ Q.spanningCoe).edgeSet
    let T := (R ⊓ P).edgeSet
    have hImage : ∀ a : E, a.val.map Subtype.val ∈ T := by
      rintro ⟨⟨x,y⟩,ha⟩
      have h : H.Adj x y ∧ Q.Adj x y := ha
      exact ⟨h.1.1,(hOn x y).mpr h.2⟩
    let f (a : E) : T := ⟨a.val.map Subtype.val,hImage a⟩
    have hSurj : Function.Surjective f := by
      rintro ⟨⟨v,w⟩,ha⟩
      have h : R.Adj v w ∧ P.Adj v w := ha
      obtain ⟨x,y,hQxy,rfl,rfl⟩ := (hAdj _ _).mp h.2
      exact ⟨⟨s(x,y),⟨⟨h.1,(hHost _ _ h.2).2⟩,hQxy⟩⟩,rfl⟩
    have h := Nat.card_le_card_of_surjective f hSurj
    exact (by exact_mod_cast h : (Nat.card T:ℝ) ≤ Nat.card E).trans hCount

end OverfullWork.ChenShan
