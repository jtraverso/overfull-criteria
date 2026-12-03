module

public import OverfullWork.ChenShanOrdinarySmallCuts
public import OverfullWork.SimpleColouringBridge

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph OddCutDeficit KLOS
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Restrict the shore to the subtype of an ordinary core. -/
noncomputable def ordinaryCoreShore (S X : Finset V) : Finset ↥S :=
  univ.filter (fun v => v.val ∈ X)

/-- Cuts inside disjoint simple subgraphs of the cores spend distinct
original crossing edges, with all multiplicities available in the
ambient multigraph. -/
theorem ordinary_core_cut_sum_le_ambient {I : Type*} (G : MultiGraph V)
    (cores : Finset I) (S : I → Finset V) (Q : ∀ i, SimpleGraph ↥(S i))
    (hDis : ∀ i ∈ cores, ∀ j ∈ cores, i ≠ j → Disjoint (S i) (S j))
    (hQ : ∀ i ∈ cores, Q i ≤ G.supportGraph.induce (S i : Set V))
    (X : Finset V) :
    (∑ i ∈ cores, cutEdges (Q i) (ordinaryCoreShore (S i) X)) ≤ G.cutSize X := by
  let emb (i : I) : ↥(S i) × ↥(S i) ↪ V × V :=
    (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  let localCut (i : I) := (crossingEdges (Q i) (ordinaryCoreShore (S i) X)).map (emb i)
  have hMem (i : I) (p : V × V) (hp : p ∈ localCut i) : p.1 ∈ S i ∧ p.2 ∈ S i := by
    obtain ⟨e,_,rfl⟩ := mem_map.mp hp
    exact ⟨e.1.property,e.2.property⟩
  have hPairwise : (↑cores : Set I).PairwiseDisjoint localCut := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact Finset.disjoint_left.mp (hDis i hi j hj hne) (hMem i p hp).1 (hMem j p hp').1
  have hSub : cores.biUnion localCut ⊆ crossingEdges G.supportGraph X := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨e,he,rfl⟩ := mem_map.mp hp
    obtain ⟨heShore,hAdj⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp heShore
    have huX : e.1.val ∈ X := (mem_filter.mp hu).2
    have hvX : e.2.val ∉ X := fun h => (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨huX,mem_compl.mpr hvX⟩,hQ i hi hAdj⟩
  have hSupport : cutEdges G.supportGraph X ≤ G.cutSize X := by
    rw [cutEdges_eq_multigraph]
    unfold MultiGraph.cutSize
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    change (if s(x,y) ∈ G.supportGraph.edgeSet then 1 else 0) ≤ _
    split
    · rename_i h
      exact (show 0 < G.mult s(x,y) from h)
    · exact Nat.zero_le _
  calc
    _ = (cores.biUnion localCut).card := by rw [card_biUnion hPairwise]; simp only [localCut,card_map,cutEdges]
    _ ≤ cutEdges G.supportGraph X := card_le_card hSub
    _ ≤ _ := hSupport

/-- Lemma 3.17 with explicit inequalities for the expansion-scale and
small-shore estimates. At most one vertex of the union of the cores
is on a smaller shore of the cut. -/
theorem ordinary_core_cut_localization {I : Type*} (G : MultiGraph V)
    (cores : Finset I) (S : I → Finset V) (Q : ∀ i, SimpleGraph ↥(S i))
    (hDis : ∀ i ∈ cores, ∀ j ∈ cores, i ≠ j → Disjoint (S i) (S j))
    (hQ : ∀ i ∈ cores, Q i ≤ G.supportGraph.induce (S i : Set V))
    (k a b : ℕ) (hk : 0 < k) (ha : 10 * a ≤ k) (hb : 10 * b ≤ k)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hMin : ∀ i ∈ cores, ∀ v, k - a ≤ (Q i).degree v)
    (hExp : ∀ i ∈ cores, ExpandsInside (Q i) ν τ univ)
    (hRange : ∀ i ∈ cores, τ * (S i).card ≤ (k : ℝ) / 10)
    (hScale : ∀ i ∈ cores, (k : ℝ) + b < (ν * (S i).card)^2)
    (X : Finset V) (hCut : G.cutSize X ≤ k + b) :
    (∑ i ∈ cores, min (ordinaryCoreShore (S i) X).card (ordinaryCoreShore (S i) X)ᶜ.card) ≤ 1 := by
  let cut (i : I) := cutEdges (Q i) (ordinaryCoreShore (S i) X)
  have hTotal : (∑ i ∈ cores, cut i) ≤ k + b :=
    (ordinary_core_cut_sum_le_ambient G cores S Q hDis hQ X).trans hCut
  apply ordinary_core_small_shores_sum_le_one cores _ cut k b hk hb _ hTotal
  intro i hi
  have hLocal : cut i ≤ k + b := (single_le_sum (fun j _ => Nat.zero_le (cut j)) hi).trans hTotal
  exact ordinary_core_cut_small_shore_cost (Q i) k a b ν τ hν hτ (hExp i hi) (hMin i hi) ha
    (by simpa only [Fintype.card_coe] using hRange i hi)
    (by simpa only [Fintype.card_coe] using hScale i hi)
    (ordinaryCoreShore (S i) X) hLocal

end OverfullWork.ChenShan
