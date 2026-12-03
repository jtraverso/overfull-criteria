module

public import OverfullWork.MaximumMatchingPeeling

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A deleted edge from `v` to outside its core spends one unit
of the exterior degree. Trimming a core can add at most one unit
per removed vertex. -/
theorem cluster_exterior_degree_deletion_charge (G F N : SimpleGraph V) (U W : Finset V)
    (hFG : F ≤ G) (hNG : N ≤ G) (hSep : Disjoint F N) (v : V) :
    (N.neighborFinset v \ U).card + (F.neighborFinset v \ W).card ≤
      (G.neighborFinset v \ U).card + (U \ W).card := by
  let A := N.neighborFinset v \ U
  let B := F.neighborFinset v \ W
  let C := G.neighborFinset v \ U
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hyA hyB
    exact (SimpleGraph.disjoint_left.mp hSep) v y
      ((mem_neighborFinset F _ _).mp (mem_sdiff.mp hyB).1)
      ((mem_neighborFinset N _ _).mp (mem_sdiff.mp hyA).1)
  have hSub : A ∪ B ⊆ C ∪ (U \ W) := by
    intro y hy
    rcases mem_union.mp hy with hyA | hyB
    · obtain ⟨hyN,hyU⟩ := mem_sdiff.mp hyA
      exact mem_union_left _ (mem_sdiff.mpr
        ⟨(mem_neighborFinset G _ _).mpr (hNG ((mem_neighborFinset N _ _).mp hyN)),hyU⟩)
    · obtain ⟨hyF,hyW⟩ := mem_sdiff.mp hyB
      by_cases hyU : y ∈ U
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hyU,hyW⟩)
      · exact mem_union_left _ (mem_sdiff.mpr
          ⟨(mem_neighborFinset G _ _).mpr (hFG ((mem_neighborFinset F _ _).mp hyF)),hyU⟩)
  exact (card_union_of_disjoint hDis).symm.le.trans ((card_le_card hSub).trans (card_union_le _ _))

/-- Exterior charges telescope even when a core shrinks at some
steps. The total allowance is the initial exterior degree plus
the total drop in the core's order. -/
theorem cluster_exterior_degree_telescope
    (G N : ℕ → SimpleGraph V) (U : ℕ → Finset V) (v : V) (r : ℕ)
    (hStep : ∀ i < r, G (i+1) ≤ G i ∧ N i ≤ G i ∧ Disjoint (G (i+1)) (N i) ∧ U (i+1) ⊆ U i) :
    (∑ i ∈ range r, ((N i).neighborFinset v \ U i).card) +
      ((G r).neighborFinset v \ U r).card + (U r).card ≤
      ((G 0).neighborFinset v \ U 0).card + (U 0).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hSub,hN,hSep,hU⟩ := hStep r (by omega)
    have hNow := cluster_exterior_degree_deletion_charge (G r) (G (r+1)) (N r)
      (U r) (U (r+1)) hSub hN hSep v
    rw [card_sdiff_of_subset hU] at hNow
    have hCard := card_le_card hU
    have hPrev := ih (fun i hi => hStep i (by omega))
    rw [sum_range_succ]
    omega

/-- The part of the degree inside a core and its exterior degree
sum to the ambient degree. -/
theorem cluster_core_degree_add_exterior (G : SimpleGraph V) (U : Finset V) (v : ↥U) :
    (G.induce (U : Set V)).degree v + (G.neighborFinset v.val \ U).card = G.degree v.val := by
  let emb : ↥U ↪ V := Function.Embedding.subtype _
  have hMap : ((G.induce (U : Set V)).neighborFinset v).map emb =
      G.neighborFinset v.val ∩ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset (G.induce (U : Set V)) _ _).mp hy),y.property⟩
    · intro hx
      obtain ⟨hxG,hxU⟩ := mem_inter.mp hx
      exact mem_map.mpr ⟨⟨x,hxU⟩,(mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset G _ _).mp hxG),rfl⟩
  have hCore : (G.induce (U : Set V)).degree v =
      (G.neighborFinset v.val ∩ U).card := by
    rw [← card_neighborFinset_eq_degree,← hMap,card_map]
  have hPart := card_sdiff_add_card_inter (G.neighborFinset v.val) U
  rw [card_neighborFinset_eq_degree,← hCore] at hPart
  exact (Nat.add_comm _ _).trans hPart

/-- Retained core minimum degree after a chain of deletions and
trimmings. The error grows by at most the number of trimmed vertices. -/
theorem cluster_core_degree_after_trimming
    (G N : ℕ → SimpleGraph V) (U : ℕ → Finset V) (r h a s : ℕ)
    (hStep : ∀ i < r, G (i+1) ≤ G i ∧ N i ≤ G i ∧ Disjoint (G (i+1)) (N i) ∧ U (i+1) ⊆ U i)
    (hStart : ∀ v ∈ U 0, ((G 0).neighborFinset v \ U 0).card ≤ a)
    (hRetained : U r ⊆ U 0) (hDrop : (U 0).card ≤ (U r).card + s)
    (hDegree : ∀ v, (G r).degree v = h) (v : ↥(U r)) :
    h - (a + s) ≤ ((G r).induce (U r : Set V)).degree v := by
  have hTel := cluster_exterior_degree_telescope G N U v.val r hStep
  have hInit := hStart v.val (hRetained v.property)
  have hExt : ((G r).neighborFinset v.val \ U r).card ≤ a + s := by omega
  have hPart := cluster_core_degree_add_exterior (G r) (U r) v
  rw [hDegree] at hPart
  omega

/-- A round in which a vertex is omitted spends an exterior
incidence. Thus the total omission load is bounded by the starting
exterior degree and incidences exposed by trimming. -/
theorem cluster_omission_count_telescope
    (G N : ℕ → SimpleGraph V) (U : ℕ → Finset V) (r a s : ℕ)
    (omitted : Fin r → Finset V) (v : V)
    (hStep : ∀ i < r, G (i+1) ≤ G i ∧ N i ≤ G i ∧ Disjoint (G (i+1)) (N i) ∧ U (i+1) ⊆ U i)
    (hStart : ((G 0).neighborFinset v \ U 0).card ≤ a)
    (hDrop : (U 0).card ≤ (U r).card + s)
    (hCharge : ∀ i, v ∈ omitted i → ((N i.val).neighborFinset v \ U i.val).Nonempty) :
    (univ.filter (fun i => v ∈ omitted i)).card ≤ a + s := by
  have hLoad : (univ.filter (fun i => v ∈ omitted i)).card ≤
      ∑ i ∈ range r, ((N i).neighborFinset v \ U i).card := by
    rw [card_filter,← Fin.sum_univ_eq_sum_range (fun i => ((N i).neighborFinset v \ U i).card) r]
    apply sum_le_sum
    intro i _
    split
    · exact card_pos.mpr (hCharge i ‹v ∈ omitted i›)
    · exact Nat.zero_le _
  have hTotal := cluster_exterior_degree_telescope G N U v r hStep
  omega

end OverfullWork.ChenShan
