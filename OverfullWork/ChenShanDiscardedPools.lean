module

public import OverfullWork.ChenShanExpandedInsertions
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Split a finite residual set into batches with prescribed exact
sizes. The type of indices allows zero-size batches. -/
theorem exists_partition_of_discarded_vertices {V J : Type*} [Fintype J]
    (extra : Finset V) (quota : J → ℕ) (hTotal : (∑ j, quota j) = extra.card) :
    ∃ P : J → Finset V,
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      univ.biUnion P = extra ∧ ∀ j, (P j).card = quota j := by
  have hCard : Fintype.card (Σ j, Fin (quota j)) = Fintype.card (↑extra : Type _) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] using hTotal
  let e := Fintype.equivOfCardEq hCard
  let emb : (Σ j, Fin (quota j)) ↪ V :=
    e.toEmbedding.trans (Function.Embedding.subtype (· ∈ extra))
  let embJ (j : J) : Fin (quota j) ↪ V :=
    ⟨fun i => emb ⟨j,i⟩,fun _ _ h => (Sigma.mk.inj_iff.mp (emb.injective h)).2.eq⟩
  let P (j : J) := univ.map (embJ j)
  refine ⟨P,?_,?_,fun j => by simp [P]⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    obtain ⟨b,_,hb⟩ := mem_map.mp hj
    exact hij (congrArg (fun p : Σ j, Fin (quota j) => p.1) (emb.injective (ha.trans hb.symm)))
  · ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact (e ⟨j,i⟩).property
    · intro hx
      obtain ⟨⟨j,i⟩,hi⟩ := e.surjective ⟨x,hx⟩
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_map.mpr
        ⟨i,mem_univ _,congrArg Subtype.val hi⟩⟩

/-- The exact target size of each side implies the residual quota
identity used to form its discarded pools. -/
theorem discarded_quota_of_side_balance {V J : Type*} [Fintype V] [Fintype J]
    (retained : J → Finset V) (side : J → Bool) (vertexSide : V → Bool)
    (hDis : Pairwise (fun i j => Disjoint (retained i) (retained j)))
    (hSide : ∀ j x, x ∈ retained j → vertexSide x = side j)
    (quota : J → ℕ) (b : Bool)
    (hBalance : (univ.filter (fun x => vertexSide x = b)).card =
      ∑ j : {j // side j = b}, ((retained j.val).card+quota j.val)) :
    (∑ j : {j // side j = b}, quota j.val) =
      ((univ.filter (fun x => vertexSide x = b)) \ univ.biUnion retained).card := by
  let U := univ.filter (fun x => vertexSide x = b)
  let R := univ.biUnion retained
  let B := univ.biUnion (fun j : {j // side j = b} => retained j.val)
  have hEq : U ∩ R = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,hxR⟩ := mem_inter.mp hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hxR
      have he := (hSide j x hj).symm.trans (mem_filter.mp hxU).2
      exact mem_biUnion.mpr ⟨⟨j,he⟩,mem_univ _,hj⟩
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hSide _ _ hj).trans j.property⟩,
        mem_biUnion.mpr ⟨j.val,mem_univ _,hj⟩⟩
  have hCard : B.card = ∑ j : {j // side j = b}, (retained j.val).card := by
    exact card_biUnion (fun _ _ _ _ h => hDis (fun e => h (Subtype.ext e)))
  have hSplit := card_sdiff_add_card_inter U R
  rw [hEq,hCard] at hSplit
  rw [sum_add_distrib] at hBalance
  change U.card = _ at hBalance
  change _ = (U \ R).card
  omega

/-- Separate the retained and discarded vertices on each side before
routing. Exact residual quotas determine the discarded pools. Their
unions with the retained sources give disjoint pools and a partition
by labels of the entire original vertex set. -/
theorem exists_labelled_discarded_pools {V L T A : Type*}
    [Fintype V] [Fintype L] [Fintype T] [Fintype A]
    (retained : L × T × A → Finset V)
    (side : A → Bool) (vertexSide : V → Bool)
    (hDis : Pairwise (fun p q => Disjoint (retained p) (retained q)))
    (hSide : ∀ p x, x ∈ retained p → vertexSide x = side p.2.2)
    (quota : L × T × A → ℕ) :
    let missing (b : Bool) := (univ.filter (fun x => vertexSide x = b)) \ univ.biUnion retained
    (∀ b, (∑ p : {p : L × T × A // side p.2.2 = b}, quota p.val) = (missing b).card) →
    ∃ (extra : L × T × A → Finset V) (labels : L → Finset V),
      let pool p := retained p ∪ extra p
      (∀ p, extra p ⊆ missing (side p.2.2) ∧ (extra p).card = quota p) ∧
      (∀ p q, Disjoint (retained p) (extra q)) ∧
      Pairwise (fun p q => Disjoint (pool p) (pool q)) ∧
      (∀ p x, x ∈ pool p → vertexSide x = side p.2.2) ∧
      (∀ l, univ.biUnion (fun p : T × A => pool (l,p)) = labels l) ∧
      Pairwise (fun l k => Disjoint (labels l) (labels k)) ∧ univ.biUnion labels = univ := by
  intro missing hQuota
  have hBatch (b : Bool) := exists_partition_of_discarded_vertices (missing b)
    (fun p : {p : L × T × A // side p.2.2 = b} => quota p.val) (hQuota b)
  choose batch hSep hCov hCard using hBatch
  let extra (p : L × T × A) := batch (side p.2.2) ⟨p,rfl⟩
  let pool (p : L × T × A) := retained p ∪ extra p
  let labels (l : L) := univ.biUnion (fun p : T × A => pool (l,p))
  have hExtraAt (p : L × T × A) (b : Bool) (h : side p.2.2 = b) :
      batch b ⟨p,h⟩ = extra p := by
    subst b
    rfl
  have hMissing (p) : extra p ⊆ missing (side p.2.2) :=
    (subset_biUnion_of_mem (batch (side p.2.2)) (mem_univ ⟨p,rfl⟩)).trans_eq (hCov (side p.2.2))
  have hCross (p q) : Disjoint (retained p) (extra q) := by
    apply disjoint_left.mpr
    intro x hp hq
    exact (mem_sdiff.mp (hMissing q hq)).2 (mem_biUnion.mpr ⟨p,mem_univ _,hp⟩)
  have hExtraSide (p x) (hx : x ∈ extra p) : vertexSide x = side p.2.2 :=
    (mem_filter.mp (mem_sdiff.mp (hMissing p hx)).1).2
  have hExtraDis : Pairwise (fun p q => Disjoint (extra p) (extra q)) := by
    intro p q hpq
    by_cases he : side p.2.2 = side q.2.2
    · have h := hSep (side p.2.2) (show (⟨p,rfl⟩ : {x : L × T × A // side x.2.2 = side p.2.2}) ≠
        ⟨q,he.symm⟩ from fun h => hpq (congrArg Subtype.val h))
      exact hExtraAt q (side p.2.2) he.symm ▸ h
    · exact disjoint_left.mpr fun x hx hy =>
        he ((hExtraSide p x hx).symm.trans (hExtraSide q x hy))
  have hPoolDis : Pairwise (fun p q => Disjoint (pool p) (pool q)) := by
    intro p q hpq
    simp only [pool,disjoint_union_left,disjoint_union_right]
    exact ⟨⟨hDis hpq,(hCross q p).symm⟩,⟨hCross p q,hExtraDis hpq⟩⟩
  refine ⟨extra,labels,fun p => ⟨hMissing p,hCard _ _⟩,hCross,hPoolDis,?_,fun _ => rfl,?_,?_⟩
  · intro p x hx
    exact (mem_union.mp hx).elim (hSide p x) (hExtraSide p x)
  · intro l k hlk
    apply disjoint_biUnion_left _ _ _ |>.mpr
    intro p _
    apply disjoint_biUnion_right _ _ _ |>.mpr
    intro q _
    exact hPoolDis (fun h => hlk (congrArg Prod.fst h))
  · apply eq_univ_of_forall
    intro x
    have hPool : ∃ p, x ∈ pool p := by
      by_cases hx : x ∈ univ.biUnion retained
      · obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx
        exact ⟨p,mem_union_left _ hp⟩
      · have hm : x ∈ missing (vertexSide x) :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩
        rw [← hCov (vertexSide x)] at hm
        obtain ⟨⟨p,hp⟩,_,hx'⟩ := mem_biUnion.mp hm
        refine ⟨p,mem_union_right _ ?_⟩
        exact hExtraAt p (vertexSide x) hp ▸ hx'
    obtain ⟨⟨l,p⟩,hp⟩ := hPool
    exact mem_biUnion.mpr ⟨l,mem_univ _,mem_biUnion.mpr ⟨p,mem_univ _,hp⟩⟩

end OverfullWork.ChenShan
