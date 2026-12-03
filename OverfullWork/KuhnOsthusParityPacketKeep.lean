/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusParityWindingFactors

@[expose] public section

/-!
# Parity packets that remember their pieces

A parity packet is assembled from seven original interval pieces, and its absorption order lists
the original arcs of those seven pieces in the order `parityPieceOrder = 2, 4, 3, 1, 5, 6, 0`.
`exists_parity_packet_of_original_intervals`, `project_wound_intervals_to_parity_packet`,
`project_wound_interval_family_to_parity_packets` and
`parity_packets_of_original_winding_factors` only record the union of the seven pieces; the
`_keep` versions below add the per-piece (block) identities, used for the Hamilton cycles that
absorb the parity factors in Csaba–Kühn–Lo–Osthus–Treglown, Lemma 2.9.4(ii)(b).
-/

namespace OverfullWork.DirectedRobustExpansion

open Finset Function OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical

/-- The order in which a parity packet lists its seven interval pieces. -/
def parityPieceOrder : Fin 7 → Fin 7 := ![2,4,3,1,5,6,0]

/-- `exists_parity_packet_of_original_intervals` with the pieces kept: the `k`-th
absorption block of the packet is the pullback of the piece `parityPieceOrder k`. -/
theorem exists_parity_packet_of_original_intervals_keep {W : Type*} [Fintype W]
    {G : Digraph W} (Z : Finset W) [Nonempty ↥Zᶜ] {q : ℕ}
    (X : Fin (14*q) → Finset ↥Zᶜ) (hq : 0 < q) :
    let A := cyclicCluster X (by omega)
    let a : ↥Zᶜ ↪ W := Embedding.subtype _
    let e := (exceptionalCoordinates Z).toEmbedding
    ∀ (F : ∀ i : Fin 7, OriginalInterval G Z
      ((clusterIntervalVertices A (2*q*i.val) (2*q*(i.val+1))).map a)
      ((A (2*q*i.val)).map a) ((A (2*q*(i.val+1))).map a)),
    ∃ E : ParityExceptionalPacket (pullDirectedPair e e G) A q,
      E.original = pullDirectedPair e e (⨆ i, (F i).digraph) ∧
      ∀ k, E.absorptionOrder k = pullDirectedPair e e (F (parityPieceOrder k)).digraph := by
  intro A a e F
  have get (i : Fin 7) (b c : ℕ) (hb : 2*q*i.val = b) (hc : 2*q*(i.val+1) = c) :
      ∃ (P : IntervalPathCover ⊤ (clusterIntervalVertices A b c) (A b) (A c))
        (K : ProjectedExceptionalArcs (pullDirectedPair e e G) P.digraph (id : ↥Z → ↥Z)),
        K.original = pullDirectedPair e e (F i).digraph := by
    subst b
    subst c
    obtain ⟨H,P,K,hK⟩ := (F i).exists_projected_exceptional_arcs
    exact ⟨P.rehost le_top,K,hK⟩
  obtain ⟨P₁,K₁,h₁⟩ := get 0 0 (2*q) (by simp) (by simp)
  obtain ⟨P₂,K₂,h₂⟩ := get 1 (2*q) (4*q) (by simp) (by change 2*q*2 = 4*q; omega)
  obtain ⟨P₃,K₃,h₃⟩ := get 2 (4*q) (6*q) (by change 2*q*2 = 4*q; omega)
    (by change 2*q*3 = 6*q; omega)
  obtain ⟨P₄,K₄,h₄⟩ := get 3 (6*q) (8*q) (by change 2*q*3 = 6*q; omega)
    (by change 2*q*4 = 8*q; omega)
  obtain ⟨P₅,K₅,h₅⟩ := get 4 (8*q) (10*q) (by change 2*q*4 = 8*q; omega)
    (by change 2*q*5 = 10*q; omega)
  obtain ⟨P₆,K₆,h₆⟩ := get 5 (10*q) (12*q) (by change 2*q*5 = 10*q; omega)
    (by change 2*q*6 = 12*q; omega)
  obtain ⟨P₇,K₇,h₇⟩ := get 6 (12*q) (14*q) (by change 2*q*6 = 12*q; omega)
    (by change 2*q*7 = 14*q; omega)
  let E : ParityExceptionalPacket (pullDirectedPair e e G) A q :=
    ⟨⊤,⟨P₂,P₃,P₄,P₅⟩,P₁,P₆,P₇,K₁,K₂,K₃,K₄,K₅,K₆,K₇⟩
  refine ⟨E,?_,?_⟩
  · have hE : E.original = (((K₃.original ⊔ K₅.original) ⊔ K₄.original) ⊔ K₂.original) ⊔
        (K₆.original ⊔ K₇.original ⊔ K₁.original) := rfl
    rw [hE,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
    ext x y
    change (((((F 2).digraph.Adj _ _ ∨ (F 4).digraph.Adj _ _) ∨ (F 3).digraph.Adj _ _) ∨
      (F 1).digraph.Adj _ _) ∨ (((F 5).digraph.Adj _ _ ∨ (F 6).digraph.Adj _ _) ∨
      (F 0).digraph.Adj _ _)) ↔ (⨆ i, (F i).digraph).Adj (e x) (e y)
    rw [Digraph.iSup_adj]
    constructor
    · rintro ((((h | h) | h) | h) | ((h | h) | h))
      · exact ⟨2,h⟩
      · exact ⟨4,h⟩
      · exact ⟨3,h⟩
      · exact ⟨1,h⟩
      · exact ⟨5,h⟩
      · exact ⟨6,h⟩
      · exact ⟨0,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact .inr (.inr h)
      · exact .inl (.inr h)
      · exact .inl (.inl (.inl (.inl h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr h))
  · intro k
    fin_cases k
    · exact h₃
    · exact h₅
    · exact h₄
    · exact h₂
    · exact h₆
    · exact h₇
    · exact h₁

/-- `project_wound_intervals_to_parity_packet` with the pieces kept: the `k`-th
absorption block is the pullback of the piece `F (0, parityPieceOrder k)`. -/
theorem project_wound_intervals_to_parity_packet_keep {W : Type*} [Fintype W]
    {G : Digraph W} (Z : Finset W) [Nonempty ↥Zᶜ] {q : ℕ}
    (X : Fin (14*q) → Finset ↥Zᶜ) (hq : 0 < q) :
    let hk : 0 < 14*q := by omega
    let A := cyclicCluster X hk
    let emb : ↥Zᶜ ↪ W := Embedding.subtype _
    let q' := 2*q
    let hq' : 0 < q' := by dsimp [q']; omega
    let idx : Fin (7*q') ≃ Fin (14*q) := finCongr (by dsimp [q']; omega)
    let P (i : Fin (7*q')) := (X (idx i)).map emb
    let U (j : Fin 1 × Fin 7) :=
      (univ : Finset (Fin q')).biUnion (fun i => P (intervalPosition j.2 i))
    let S (j : Fin 1 × Fin 7) := P (intervalPosition j.2 ⟨0,hq'⟩)
    let next := (Equiv.refl (Fin 1)).prodCongr (finRotate 7)
    let coord := (exceptionalCoordinates Z).toEmbedding
    let D := pullDirectedPair coord coord G
    ∀ F : ∀ j, OriginalInterval G Z (U j ∪ S (next j)) (S j) (S (next j)),
      ∃ E : ParityExceptionalPacket D A q,
        E.original = pullDirectedPair coord coord (⨆ j, (F j).digraph) ∧
        ∀ k, E.absorptionOrder k = pullDirectedPair coord coord (F (0,parityPieceOrder k)).digraph := by
  intro hk A emb q' hq' idx P U' S' next coord D F
  let Y (i : Fin (7*q')) := X (idx i)
  have hk' : 0 < 7*q' := Nat.mul_pos (by decide) hq'
  have hA (i : ℕ) : cyclicCluster Y hk' i = A i := by
    apply congrArg X
    apply Fin.ext
    change i%(7*q') = i%(14*q)
    congr 1
    dsimp [q']
    omega
  let B (i : Fin 7) := (univ : Finset (Fin q')).biUnion (fun j => Y (intervalPosition i j))
  let S (i : Fin 7) := Y (intervalPosition i ⟨0,hq'⟩)
  have hCells (i : Fin 7) :
      B i ∪ S (finRotate 7 i) = clusterIntervalVertices A (q'*i.val) (q'*(i.val+1)) ∧
        S i = A (q'*i.val) ∧ S (finRotate 7 i) = A (q'*(i.val+1)) := by
    rw [← show cyclicCluster Y hk' = A from funext hA]
    simpa only [B,S] using winding_closed_interval_cells Y hk' hq' i
  have hMap (i : Fin 7) :
      ((univ : Finset (Fin q')).biUnion (fun j => P (intervalPosition i j))) = (B i).map emb := by
    ext x
    simp only [B,P,Y,mem_biUnion,mem_map,mem_univ,true_and]
    exact ⟨fun ⟨j,v,hv,he⟩ => ⟨v,⟨j,hv⟩,he⟩,fun ⟨v,⟨j,hv⟩,he⟩ => ⟨j,v,hv,he⟩⟩
  have hSupport (i : Fin 7) :
      (((univ : Finset (Fin q')).biUnion (fun j => P (intervalPosition i j))) ∪
        (S (finRotate 7 i)).map emb) =
      (clusterIntervalVertices A (q'*i.val) (q'*(i.val+1))).map emb := by
    rw [hMap,← map_union]
    exact congrArg (Finset.map emb) (hCells i).1
  let I (i : Fin 7) : OriginalInterval G Z
      ((clusterIntervalVertices A (2*q*i.val) (2*q*(i.val+1))).map emb)
      ((A (2*q*i.val)).map emb) ((A (2*q*(i.val+1))).map emb) :=
    (F (0,i)).castSets (hSupport i) (congrArg (Finset.map emb) (hCells i).2.1)
      (congrArg (Finset.map emb) (hCells i).2.2)
  have hI (i : Fin 7) : (I i).digraph = (F (0,i)).digraph :=
    OriginalInterval.castSets_digraph _ _ _ _
  obtain ⟨E,hE,hK⟩ := exists_parity_packet_of_original_intervals_keep Z X hq I
  refine ⟨E,hE.trans ?_,fun k => (hK k).trans (by rw [hI])⟩
  ext x y
  change (⨆ i, (I i).digraph).Adj (coord x) (coord y) ↔ (⨆ j, (F j).digraph).Adj (coord x) (coord y)
  simp only [Digraph.iSup_adj,hI]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(0,i),hi⟩
  · rintro ⟨⟨i,j⟩,hj⟩
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨j,hj⟩


/-- `project_wound_interval_family_to_parity_packets` with the pieces kept. -/
theorem project_wound_interval_family_to_parity_packets_keep {W : Type*} [Fintype W]
    {G : Digraph W} (Z : Finset W) [Nonempty ↥Zᶜ] {q r : ℕ}
    (X : Fin (14*q) → Finset ↥Zᶜ) (hq : 0 < q) :
    let hk : 0 < 14*q := by omega
    let A := cyclicCluster X hk
    let emb : ↥Zᶜ ↪ W := Embedding.subtype _
    let q' := 2*q
    let hq' : 0 < q' := by dsimp [q']; omega
    let idx : Fin (7*q') ≃ Fin (14*q) := finCongr (by dsimp [q']; omega)
    let P (i : Fin (7*q')) := (X (idx i)).map emb
    let U (j : Fin 1 × Fin 7) :=
      (univ : Finset (Fin q')).biUnion (fun i => P (intervalPosition j.2 i))
    let S (j : Fin 1 × Fin 7) := P (intervalPosition j.2 ⟨0,hq'⟩)
    let next := (Equiv.refl (Fin 1)).prodCongr (finRotate 7)
    let coord := (exceptionalCoordinates Z).toEmbedding
    let D := pullDirectedPair coord coord G
    ∀ F : Fin r → ∀ j, OriginalInterval G Z (U j ∪ S (next j)) (S j) (S (next j)),
      let C (i : Fin r) := ⨆ j, (F i j).digraph
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      (∀ v, let d := if v ∈ Z then 7*r else r
        inDegree (⨆ i, C i) v = d ∧ outDegree (⨆ i, C i) v = d) →
      ∃ E : Fin r → ParityExceptionalPacket D A q,
        (∀ i, (E i).original = pullDirectedPair coord coord (C i)) ∧
        Pairwise (fun i j => Disjoint (E i).original (E j).original) ∧
        (∀ v : ↥Zᶜ ⊕ ↥Z, let k := match v with | .inl _ => r | .inr _ => 7*r
          inDegree (⨆ i, (E i).original) v = k ∧ outDegree (⨆ i, (E i).original) v = k) ∧
        ∀ i k, (E i).absorptionOrder k =
          pullDirectedPair coord coord (F i (0,parityPieceOrder k)).digraph := by
  intro hk A emb q' hq' idx P U' S' next coord D F C hApart hDegree
  have hGet (t : Fin r) :
      ∃ E : ParityExceptionalPacket D A q,
        E.original = pullDirectedPair coord coord (⨆ j, (F t j).digraph) ∧
        ∀ k, E.absorptionOrder k = pullDirectedPair coord coord (F t (0,parityPieceOrder k)).digraph :=
    project_wound_intervals_to_parity_packet_keep Z X hq (F t)
  choose E hE hK using hGet
  refine ⟨E,hE,?_,?_,hK⟩
  · intro i j hij
    rw [hE i,hE j,disjoint_iff_inf_le]
    rintro x y ⟨hx,hy⟩
    exact (disjoint_iff_inf_le.mp (hApart hij)) ⟨hx,hy⟩
  · let U : Digraph W := ⨆ i, ⨆ j, (F i j).digraph
    let D₀ : Digraph (↥Zᶜ ⊕ ↥Z) := ⨆ i, (E i).original
    have he : liftDirectedPair coord coord D₀ = U := by
      ext x y
      obtain ⟨a,rfl⟩ := (exceptionalCoordinates Z).surjective x
      obtain ⟨b,rfl⟩ := (exceptionalCoordinates Z).surjective y
      change (liftDirectedPair coord coord D₀).Adj (coord a) (coord b) ↔ _
      rw [liftDirectedPair_adj]
      change (⨆ i, (E i).original).Adj a b ↔ (⨆ i, ⨆ j, (F i j).digraph).Adj (coord a) (coord b)
      rw [Digraph.iSup_adj, Digraph.iSup_adj]
      simp only [hE]
      rfl
    intro v k
    have hi : inDegree D₀ v = inDegree U (coord v) :=
      (lift_pair_semidegree coord coord D₀ false v).symm.trans (congrArg (inDegree · (coord v)) he)
    have ho : outDegree D₀ v = outDegree U (coord v) :=
      (lift_pair_semidegree coord coord D₀ true v).symm.trans (congrArg (outDegree · (coord v)) he)
    change inDegree D₀ v = k ∧ outDegree D₀ v = k
    rw [hi,ho]
    cases v with
    | inl v =>
      have hv := mem_compl.mp v.prop
      simpa only [coord,Function.Embedding.coe_subtype,Equiv.coe_toEmbedding,
        exceptionalCoordinates_inl,if_neg hv,k] using hDegree v.val
    | inr v =>
      simpa only [coord,Equiv.coe_toEmbedding,exceptionalCoordinates_inr,if_pos v.prop,
        k] using hDegree v.val


/-- `parity_packets_of_original_winding_factors` with the pieces kept: the `k`-th
absorption block of packet `i` is the pullback of the piece `F i (0, parityPieceOrder k)`. -/
theorem parity_packets_of_original_winding_factors_keep {V : Type*} [Fintype V]
    {G : Digraph V} {q r m : ℕ} (Z : Finset V) [Nonempty ↥Zᶜ]
    (X : Fin (14*q) → Finset ↥Zᶜ) (hq : 0 < q)
    (hCover : ∀ x, ∃ i, x ∈ X i) (hApart : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hSize : ∀ i, (X i).card = m) :
    let hk : 0 < 14*q := by omega
    let A := cyclicCluster X hk
    let emb : ↥Zᶜ ↪ V := Function.Embedding.subtype _
    let idx : Fin (7*(2*q)) ≃ Fin (14*q) := finCongr (by omega)
    let C (i : Fin 1 × Fin (7*(2*q))) := (X (idx i.2)).map emb
    let U (j : Fin 1 × Fin 7) := univ.biUnion (fun i : Fin (2*q) => C (j.1,intervalPosition j.2 i))
    let S (j : Fin 1 × Fin 7) := C (j.1,intervalPosition j.2 ⟨0,by omega⟩)
    let next := (Equiv.refl (Fin 1)).prodCongr (finRotate 7)
    let e := (exceptionalCoordinates Z).toEmbedding
    ∀ F : Fin r → ∀ j, OriginalInterval G Z (U j ∪ S (next j)) (S j) (S (next j)),
      let E (i : Fin r) := ⨆ j, (F i j).digraph
      Pairwise (fun i j => Disjoint (E i) (E j)) →
      ∃ P : Fin r → ParityExceptionalPacket (pullDirectedPair e e G) A q,
        (⨆ i, (P i).original) = pullDirectedPair e e (⨆ i, E i) ∧
        Pairwise (fun i j => Disjoint (P i).original (P j).original) ∧
        (∀ x : ↥Zᶜ ⊕ ↥Z, let d := match x with | .inl _ => r | .inr _ => 7*r
          inDegree (⨆ i, (P i).original) x = d ∧ outDegree (⨆ i, (P i).original) x = d) ∧
        ∀ i k, (P i).absorptionOrder k = pullDirectedPair e e (F i (0,parityPieceOrder k)).digraph := by
  intro hk A emb idx C U S next e F E hF
  have hCSize (j : Fin 1 × Fin (7*(2*q))) : (C j).card = m := by simp only [C,card_map,hSize]
  have hDis (i j : Fin 1 × Fin (7*(2*q))) (hij : i ≠ j) : Disjoint (C i) (C j) := by
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,he⟩ := mem_map.mp hj
    have hne : idx i.2 ≠ idx j.2 := fun h => hij (Prod.ext (Subsingleton.elim _ _) (idx.injective h))
    exact disjoint_left.mp (hApart _ _ hne) hx (emb.injective he ▸ hy)
  have hCCover (v : V) (hv : v ∉ Z) : ∃ i, v ∈ C i := by
    obtain ⟨i,hi⟩ := hCover ⟨v,mem_compl.mpr hv⟩
    exact ⟨(0,idx.symm i),mem_map.mpr ⟨⟨v,mem_compl.mpr hv⟩,by simpa only [idx.apply_symm_apply] using hi,rfl⟩⟩
  have hDegree (v : V) := winding_exceptional_reserve_exact_semidegrees C
    (by omega : 0 < 2*q) (by decide : 2 ≤ 7) m hCSize hDis hCCover F hF v
  have hDegree' (v : V) : let d := if v ∈ Z then 7*r else r
      inDegree (⨆ i, E i) v = d ∧ outDegree (⨆ i, E i) v = d := by
    simpa only [Fintype.card_fin,one_mul] using hDegree v
  obtain ⟨P,hP,hDisjoint,hCount,hK⟩ := project_wound_interval_family_to_parity_packets_keep Z X hq F hF hDegree'
  refine ⟨P,?_,hDisjoint,hCount,hK⟩
  ext x y
  change (⨆ i, (P i).original).Adj x y ↔ (⨆ i, E i).Adj (e x) (e y)
  rw [Digraph.iSup_adj,Digraph.iSup_adj]
  simp only [hP]
  rfl

end OverfullWork.DirectedRobustExpansion
