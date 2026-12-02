module

public import OverfullWork.KahnSpatialMixing
import Mathlib.Data.Finset.Sum

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices reached by at most the given number of steps, with
the option of staying at the current vertex. -/
noncomputable def closedWalkBall (G : SimpleGraph V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | k+1 => (insert v (G.neighborFinset v)).biUnion fun z => closedWalkBall G z k

private theorem mem_closedWalkBall_of_walk (G : SimpleGraph V) {v z : V}
    (p : G.Walk v z) (r : ℕ) (h : p.length ≤ r) : z ∈ closedWalkBall G v r := by
  induction r generalizing v z with
  | zero =>
      cases p with
      | nil => simp [closedWalkBall]
      | cons hq q => simp at h
  | succ r ih =>
      cases p with
      | nil =>
          exact mem_biUnion.mpr ⟨_,mem_insert_self _ _,ih .nil (by simp)⟩
      | cons hq q =>
          exact mem_biUnion.mpr ⟨_,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hq),
            ih q (by simpa using h)⟩

theorem mem_closedWalkBall_of_edist_le (G : SimpleGraph V) {v z : V} {r : ℕ}
    (h : G.edist v z ≤ (r : ℕ∞)) : z ∈ closedWalkBall G v r := by
  obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top (ne_of_lt (h.trans_lt (by simp)))
  apply mem_closedWalkBall_of_walk G p
  have hlen : (p.length : ℕ∞) ≤ (r : ℕ∞) := hp.le.trans h
  exact_mod_cast hlen

theorem card_closedWalkBall_le (G : SimpleGraph V) (B : ℕ)
    (hDeg : ∀ z, G.degree z ≤ B) (v : V) (r : ℕ) :
    (closedWalkBall G v r).card ≤ (B+1)^r := by
  induction r generalizing v with
  | zero => simp [closedWalkBall]
  | succ r ih =>
      have hClosed : (insert v (G.neighborFinset v)).card ≤ B+1 := by
        apply (card_insert_le _ _).trans
        rw [card_neighborFinset_eq_degree]
        exact Nat.succ_le_succ (hDeg v)
      calc
        _ ≤ (insert v (G.neighborFinset v)).card * (B+1)^r :=
          card_biUnion_le_card_mul _ _ _ (fun z _ => ih z)
        _ ≤ (B+1)*(B+1)^r := Nat.mul_le_mul_right _ hClosed
        _ = _ := (pow_succ' ..).symm

/-- The endpoints of an edge event or the vertex of a degree event. -/
noncomputable def siteVertices (G : SimpleGraph V) (S : Finset G.edgeSet) :
    V ⊕ ↥S → Finset V
  | .inl v => {v}
  | .inr e => e.val.val.toFinset

omit [Fintype V] in
theorem card_siteVertices_le (G : SimpleGraph V) (S : Finset G.edgeSet) (i : V ⊕ ↥S) :
    (siteVertices G S i).card ≤ 2 := by
  cases i with
  | inl v => simp [siteVertices]
  | inr e => rw [siteVertices,Sym2.card_toFinset]; split <;> decide

/-- All vertex and edge events touching the indicated metric neighborhood. -/
noncomputable def siteNeighborhood (G : SimpleGraph V) (S : Finset G.edgeSet)
    (r : ℕ) (i : V ⊕ ↥S) : Finset (V ⊕ ↥S) :=
  let A := (siteVertices G S i).biUnion fun z => closedWalkBall G z r
  A.disjSum (A.biUnion fun z => S.attach.filter fun e => z ∈ e.val.val)

theorem mem_siteNeighborhood_of_edist_le (G : SimpleGraph V) (S : Finset G.edgeSet)
    (r : ℕ) (i j : V ⊕ ↥S) {v z : V}
    (hv : v ∈ siteVertices G S i) (hz : z ∈ siteVertices G S j) (h : G.edist v z ≤ (r : ℕ∞)) :
    j ∈ siteNeighborhood G S r i := by
  have hA : z ∈ (siteVertices G S i).biUnion (fun y => closedWalkBall G y r) :=
    mem_biUnion.mpr ⟨v,hv,mem_closedWalkBall_of_edist_le G h⟩
  cases j with
  | inl w =>
      have he : z = w := mem_singleton.mp hz
      subst w
      exact inl_mem_disjSum.mpr hA
  | inr e =>
      exact inr_mem_disjSum.mpr (mem_biUnion.mpr
        ⟨z,hA,mem_filter.mpr ⟨mem_attach _ _,Sym2.mem_toFinset.mp hz⟩⟩)

theorem siteNeighborhood_separated (G : SimpleGraph V) (S : Finset G.edgeSet)
    (r : ℕ) (i j : V ⊕ ↥S) (hj : j ∉ siteNeighborhood G S r i)
    (v : V) (hv : v ∈ siteVertices G S i) (z : V) (hz : z ∈ siteVertices G S j) :
    (r : ℕ∞) < G.edist v z :=
  lt_of_not_ge fun h => hj (mem_siteNeighborhood_of_edist_le G S r i j hv hz h)

/-- A polynomial bound for the mixed vertex/edge neighborhood in (42). -/
theorem card_siteNeighborhood_le (G : SimpleGraph V) (S : Finset G.edgeSet)
    (B r : ℕ) (hDeg : ∀ z, G.degree z ≤ B)
    (i : V ⊕ ↥S) : (siteNeighborhood G S r i).card ≤ 2*(B+1)^(r+1) := by
  let A := (siteVertices G S i).biUnion fun z => closedWalkBall G z r
  have hA : A.card ≤ 2*(B+1)^r :=
    (card_biUnion_le_card_mul _ _ _ (fun z _ => card_closedWalkBall_le G B hDeg z r)).trans
      (Nat.mul_le_mul_right _ (card_siteVertices_le G S i))
  have hCard (z : V) : (S.attach.filter fun e => z ∈ e.val.val).card ≤ B := by
    have hEq : (S.attach.filter fun e => z ∈ e.val.val).map (Function.Embedding.subtype _) =
        incidentEdges G S z := by
      ext e
      rw [mem_map,incidentEdges,mem_filter]
      constructor
      · rintro ⟨f,hf,rfl⟩
        exact ⟨f.property,(mem_filter.mp hf).2⟩
      · rintro ⟨he,hz⟩
        exact ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_attach _ _,hz⟩,rfl⟩
    have hInc : (incidentEdges G S z).card ≤ G.degree z := by
      rw [← G.card_incidenceFinset_eq_degree z,
        ← card_map (f := Function.Embedding.subtype (· ∈ G.edgeSet))]
      apply card_le_card
      intro d hd
      obtain ⟨e,he,rfl⟩ := mem_map.mp hd
      exact G.mem_incidenceFinset.mpr ⟨e.property,(mem_filter.mp he).2⟩
    rw [← hEq,card_map] at hInc
    exact hInc.trans (hDeg z)
  unfold siteNeighborhood
  rw [card_disjSum]
  apply (Nat.add_le_add_left (card_biUnion_le_card_mul A _ _ (fun z _ => hCard z)) _).trans
  calc
    A.card + A.card*B = A.card*(B+1) := by ring
    _ ≤ (2*(B+1)^r)*(B+1) := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [pow_succ,mul_assoc]

/-- The host coordinates far enough from every endpoint of the query. -/
noncomputable def siteRemoteEdges (G : SimpleGraph V) (S : Finset G.edgeSet)
    (r : ℕ) (i : V ⊕ ↥S) : Finset ↥S :=
  S.attach.filter fun e => ∀ v ∈ siteVertices G S i, ∀ z ∈ e.val.val, (r : ℕ∞) ≤ G.edist v z

theorem mem_siteRemoteEdges (G : SimpleGraph V) (S : Finset G.edgeSet)
    (r : ℕ) (i : V ⊕ ↥S) (e : ↥S) :
    e ∈ siteRemoteEdges G S r i ↔
      ∀ v ∈ siteVertices G S i, ∀ z ∈ e.val.val, (r : ℕ∞) ≤ G.edist v z := by
  simp [siteRemoteEdges]

/-- Outside the dependency neighborhood, the coordinates that can affect the
other event are among the coordinates fixed by the query's remote pattern. -/
theorem local_coordinates_subset_remote (G : SimpleGraph V) (S : Finset G.edgeSet)
    (r s : ℕ) (i j : V ⊕ ↥S)
    (hj : j ∉ siteNeighborhood G S (r+s+1) i) :
    S.attach \ siteRemoteEdges G S s j ⊆ siteRemoteEdges G S r i := by
  intro e he
  have hN : ¬ (∀ v ∈ siteVertices G S j, ∀ z ∈ e.val.val, (s : ℕ∞) ≤ G.edist v z) :=
    fun h => (mem_sdiff.mp he).2 ((mem_siteRemoteEdges G S s j e).mpr h)
  push Not at hN
  obtain ⟨w,hw,z,hz,hwz⟩ := hN
  apply (mem_siteRemoteEdges G S r i e).mpr
  intro v hv u hu
  by_contra! huv
  have hwu := endpoints_close G w z s e.val hz hwz u hu
  have huw : G.edist u w < ((s+1 : ℕ) : ℕ∞) := by rwa [edist_comm]
  have hl : G.edist v w < ((r+s+1 : ℕ) : ℕ∞) := by
    apply G.edist_triangle.trans_lt
    rw [show r+s+1 = r+(s+1) by omega,Nat.cast_add]
    exact ENat.add_lt_add_of_lt_of_le (ne_of_lt (huw.trans (by simp))) huv huw.le
  exact (not_lt_of_ge (siteNeighborhood_separated G S _ i j hj v hv w hw).le) hl

end OverfullWork.Kahn
