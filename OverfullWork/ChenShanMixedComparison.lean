module

public import OverfullWork.ChenShanMixedCrossingExterior

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion OddCutDeficit
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem comparison_neighbours_mono (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (W S : Finset V) (hS : S ⊆ W)
    (hGH : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → H.Adj x y) (v : V) (hv : v ∈ W) :
    neighboursIn G S v ≤ neighboursIn H S v := by
  rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
  apply card_le_card
  intro w hw
  obtain ⟨hwS,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hwS,hGH v hv w (hS hwS) he⟩

/-- Minimum degrees and robust expansion of a core survive when all
of its internal edges are kept in the comparison graph. -/
private theorem comparison_expands_mono (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {W : Finset V} {ν τ : ℝ}
    (hGH : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → H.Adj x y)
    (h : ExpandsInside G ν τ W) : ExpandsInside H ν τ W := by
  intro S hS hLo hHi
  apply (h S hS hLo hHi).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨hvW,hvN⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvW,hvN.trans (by
    exact_mod_cast comparison_neighbours_mono G H W S hS hGH v hvW)⟩

set_option maxHeartbeats 950000 in
/-- Apply the ordinary coloring rule to the replacement, auxiliary,
and optional original cores. The restriction colors the actual
exterior of the former bipartite core. -/
theorem exterior_colourable_from_mixed_comparison
    (R : SimpleGraph V) [DecidableRel R.Adj] (A B U T Z : Finset V) (k a a' N : ℕ)
    (α ν τ ε : ℝ) (hRule : ∀ q : ℕ, (q = 2 ∨ q = 3) →
      OrdinaryCoreColouringAt.{u} (· ≤ ·) q α ν τ ε N)
    (hN : N ≤ Fintype.card V) (hk : α*(Fintype.card V:ℝ) ≤ k)
    (hSizes : α*(Fintype.card V:ℝ) ≤ (A ∪ B).card ∧
      α*(Fintype.card V:ℝ) ≤ T.card ∧
      (U = ∅ ∨ α*(Fintype.card V:ℝ) ≤ U.card))
    (hSep : Disjoint (A ∪ B) T ∧ Disjoint (A ∪ B) U ∧ Disjoint T U)
    (hZ : Disjoint (A ∪ B) Z ∧ Disjoint T Z ∧ Disjoint U Z)
    (hCover : ∀ v : V, v ∈ (A ∪ B) ∨ v ∈ T ∨ v ∈ U ∨ v ∈ Z)
    (ha : a ≤ a') (hError : (a':ℝ)+Z.card+1 ≤ ε*(Fintype.card V:ℝ))
    (hU : ∀ v ∈ U, k-a ≤ neighboursIn R U v) (hT : ∀ v ∈ T, k-a ≤ neighboursIn R T v)
    (hExpU : ExpandsInside R ν τ U) (hExpT : ExpandsInside R ν τ T) :
    let J := R.between (A : Set V) (B : Set V)
    let E := R \ J
    let e : ↥(A ∪ B) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    ∀ Q : SimpleGraph ↥(A ∪ B), ∀ [DecidableRel Q.Adj],
    (∀ w, k-a' ≤ Q.degree w) → ExpandsInside Q ν τ univ →
    (∀ v, (E ⊔ Q.map e).degree v ≤ k) →
    (∀ S, internalEdges (E ⊔ Q.map e) S ≤ k*(S.card/2)) →
    E.EdgeColorable k := by
  intro J E e Q _ hQ hExpQ hMax hNo
  let I := Bool ⊕ {j : Unit // U.Nonempty}
  let C : I → Finset V := Sum.elim (fun b => if b then T else A ∪ B) (fun _ => U)
  have hSepPair : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    rcases i with b | i <;> rcases j with c | j
    · cases b <;> cases c
      · exact (hij rfl).elim
      · exact hSep.1
      · exact hSep.1.symm
      · exact (hij rfl).elim
    · cases b
      · exact hSep.2.1
      · exact hSep.2.2
    · cases c
      · exact hSep.2.1.symm
      · exact hSep.2.2.symm
    · exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim
  have he : (univ : Finset ↥(A ∪ B)).map e = A ∪ B := by
    ext v
    exact ⟨fun h => by obtain ⟨w,_,rfl⟩ := mem_map.mp h; exact w.property,
      fun h => mem_map.mpr ⟨⟨v,h⟩,mem_univ _,rfl⟩⟩
  have hAdjMap (x y : ↥(A ∪ B)) : (Q.map e).Adj (e x) (e y) ↔ Q.Adj x y := by simp
  have hLift (W : Finset V) (hW : Disjoint (A ∪ B) W) :
      ∀ x ∈ W, ∀ y ∈ W, R.Adj x y → (E ⊔ Q.map e).Adj x y := by
    intro x hx y _ hxy
    exact Or.inl ⟨hxy,fun hj => Finset.disjoint_left.mp hW
      (mem_union.mpr (hj.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))) hx⟩
  have hMapExp : ExpandsInside (E ⊔ Q.map e) ν τ (A ∪ B) := by
    apply comparison_expands_mono (Q.map e) (E ⊔ Q.map e) (fun _ _ _ _ h => Or.inr h)
    simpa only [he] using expandsInside_induced_image Q (Q.map e) e hAdjMap hExpQ
  have hMapDegree (v : V) (hv : v ∈ A ∪ B) : k-a' ≤ neighboursIn (E ⊔ Q.map e) (A ∪ B) v := by
    let w : ↥(A ∪ B) := ⟨v,hv⟩
    have hEq : neighboursIn (Q.map e) (A ∪ B) v = Q.degree w := by
      calc
        _ = neighboursIn (Q.map e) ((univ : Finset ↥(A ∪ B)).map e) (e w) :=
          congrArg (fun S : Finset V => neighboursIn (Q.map e) S v) he.symm
        _ = Q.degree w := by
          rw [neighboursIn_map_induced Q (Q.map e) e hAdjMap,
            neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
          congr 1
          ext x
          simp
    exact (hQ w).trans (hEq.symm.trans_le
      (comparison_neighbours_mono (Q.map e) (E ⊔ Q.map e) (A ∪ B) (A ∪ B) Subset.rfl
        (fun _ _ _ _ h => Or.inr h) v hv))
  have hP : OrdinaryCorePartition (E ⊔ Q.map e) k a' α ν τ C Z := by
    refine ⟨hSepPair,?_,?_,?_,?_,?_⟩
    · rintro (b | j)
      · cases b
        · exact hZ.1
        · exact hZ.2.1
      · exact hZ.2.2
    · intro v
      rcases hCover v with hv | hv | hv | hv
      · exact Or.inr ⟨Sum.inl false,hv⟩
      · exact Or.inr ⟨Sum.inl true,hv⟩
      · exact Or.inr ⟨Sum.inr ⟨(),⟨v,hv⟩⟩,hv⟩
      · exact Or.inl hv
    · rintro (b | j)
      · cases b
        · exact hSizes.1
        · exact hSizes.2.1
      · exact hSizes.2.2.resolve_left (fun h => j.property.ne_empty h)
    · rintro (b | j) v hv
      · cases b
        · exact hMapDegree v hv
        · exact (Nat.sub_le_sub_left ha k).trans ((hT v hv).trans
            (comparison_neighbours_mono R (E ⊔ Q.map e) T T Subset.rfl (hLift T hSep.1) v hv))
      · exact (Nat.sub_le_sub_left ha k).trans ((hU v hv).trans
          (comparison_neighbours_mono R (E ⊔ Q.map e) U U Subset.rfl (hLift U hSep.2.1) v hv))
    · rintro (b | j)
      · cases b
        · exact hMapExp
        · exact comparison_expands_mono R (E ⊔ Q.map e) (hLift T hSep.1) hExpT
      · exact comparison_expands_mono R (E ⊔ Q.map e) (hLift U hSep.2.1) hExpU
  have hCard : Fintype.card I = 2 ∨ Fintype.card I = 3 := by
    by_cases h : U.Nonempty
    · right
      change Fintype.card (Bool ⊕ {j : Unit // U.Nonempty}) = 3
      simp [h]
    · left
      change Fintype.card (Bool ⊕ {j : Unit // U.Nonempty}) = 2
      simp [h]
  have hNo' : ¬(MultiGraph.ofSimpleGraph (E ⊔ Q.map e)).HasOverfullSubset k := by
    rintro ⟨S,hS⟩
    have hBound := hNo S
    rw [internalEdges_eq_multigraph] at hBound
    exact (not_lt_of_ge hBound) hS
  have hMaxG (v : V) : (E ⊔ Q.map e).degree v ≤ k := by
    simpa only [← ncard_neighborSet] using hMax v
  let L := ULift.{u} I
  let D (i : L) := C i.down
  have hCardL : Fintype.card L = 2 ∨ Fintype.card L = 3 := by simpa [L] using hCard
  have hP' : OrdinaryCorePartition (E ⊔ Q.map e) k a' α ν τ D Z := {
    separated := fun _ _ h => hP.separated (fun h' => h (ULift.down_injective h'))
    exceptional := fun i => hP.exceptional i.down
    covers := fun v => (hP.covers v).imp id (fun ⟨i,hi⟩ => ⟨ULift.up i,hi⟩)
    size := fun i => hP.size i.down
    minDegree := fun i => hP.minDegree i.down
    robust := fun i => hP.robust i.down }
  apply Critical.colourable_of_copy (Copy.ofLE E (E ⊔ Q.map e) le_sup_left)
  refine @hRule (Fintype.card L) hCardL V L _ _ _ (E ⊔ Q.map e)
    inferInstance D Z k a' rfl hN hk ?_ ?_ ?_ hError
  · intro v
    simpa only [← ncard_neighborSet] using hMaxG v
  · exact hNo'
  · exact hP'

end OverfullWork.ChenShan
