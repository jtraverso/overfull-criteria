module

public import OverfullWork.ChenShanPhysicalCrossingPacking
public import OverfullWork.ThinReserveAssembly
public import OverfullWork.InducedDigraphSampling
public import OverfullWork.DirectedPackingUndirectedRemainder

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion InducedDigraphSampling DirectedSpanningConfiguration
open scoped Classical

private theorem lifted_degrees_on_image {U V : Type*} [Fintype U] [Fintype V]
    (e : U ↪ V) (D : Digraph U) (u : U) :
    inDegree (liftDirectedPair e e D) (e u) = inDegree D u ∧
      outDegree (liftDirectedPair e e D) (e u) = outDegree D u := by
  have hCount (P : U → Prop) (Q : V → Prop) (hQ : ∀ x, Q x ↔ ∃ y, e y = x ∧ P y) :
      (univ.filter Q).card = (univ.filter P).card := by
    rw [← card_map e]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_map]
    exact (hQ x).trans ⟨fun ⟨y,he,hp⟩ => ⟨y,hp,he⟩,fun ⟨y,hp,he⟩ => ⟨y,he,hp⟩⟩
  constructor
  · apply hCount
    intro x
    constructor
    · rintro ⟨y,z,hy,hz,h⟩
      exact ⟨y,hy,e.injective hz ▸ h⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨y,u,hy,rfl,h⟩
  · apply hCount
    intro x
    constructor
    · rintro ⟨y,z,hy,hz,h⟩
      exact ⟨z,hz,e.injective hy ▸ h⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨u,y,rfl,hy,h⟩

/-- Return the ordinary orientation to the ambient graph. Its
regularity is preserved on the union of the retained shores and
its physical arcs belong to the residual crossing graph. -/
theorem lift_crossing_ordinary_remainder {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (used : Finset (↥A × ↥B)) (D : Digraph (↥A ⊕ ↥B)) (r : ℕ)
    (hD : IsOrientationOf D (crossingSimpleGraph (crossingPhysicalEdges G A B \ used)))
    (hRegular : ∀ v, inDegree D v = r ∧ outDegree D v = r) :
    let U := A ∪ B
    let emb := (Equiv.Finset.union A B hAB).toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let J := liftDirectedPair emb emb D
    (∀ x y, J.Adj x y → G.Adj x y) ∧
    (∀ x y, J.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧
    (∀ v, inDegree J v ≤ r ∧ outDegree J v ≤ r) ∧
    ∀ v : ↥U, inDegree (induced J U) v = r ∧ outDegree (induced J U) v = r := by
  intro U emb J
  let e := Equiv.Finset.union A B hAB
  have hPhysical : ∀ x y, J.Adj x y →
      G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) := by
    rintro x y ⟨u,v,rfl,rfl,huv⟩
    have h := (hD.1 _ _ huv)
    cases u with
    | inl u =>
      cases v with
      | inl v => exact False.elim h
      | inr v =>
        change (u,v) ∈ crossingPhysicalEdges G A B \ used at h
        exact ⟨(mem_crossingPhysicalEdges G A B u v).mp (mem_sdiff.mp h).1,
          Or.inl ⟨u.property,v.property⟩⟩
    | inr u =>
      cases v with
      | inl v =>
        change (v,u) ∈ crossingPhysicalEdges G A B \ used at h
        exact ⟨((mem_crossingPhysicalEdges G A B v u).mp (mem_sdiff.mp h).1).symm,
          Or.inr ⟨u.property,v.property⟩⟩
      | inr v => exact False.elim h
  refine ⟨fun x y h => (hPhysical x y h).1,fun x y h => (hPhysical x y h).2,?_,?_⟩
  · intro v
    by_cases hv : v ∈ U
    · let u := e.symm ⟨v,hv⟩
      have he : emb u = v := congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
      obtain ⟨hi,ho⟩ := lifted_degrees_on_image emb D u
      rw [he,(hRegular u).1] at hi
      rw [he,(hRegular u).2] at ho
      exact ⟨hi.le,ho.le⟩
    · have hEmpty₁ : (univ.filter (fun x => J.Adj x v)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x hx
        obtain ⟨u,w,_,he,_⟩ := (mem_filter.mp hx).2
        exact hv (he ▸ (e w).property)
      have hEmpty₂ : (univ.filter (fun x => J.Adj v x)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x hx
        obtain ⟨u,w,he,_,_⟩ := (mem_filter.mp hx).2
        exact hv (he ▸ (e u).property)
      simp [inDegree,inNeighbours,outDegree,hEmpty₁,hEmpty₂]
  · intro v
    let u := e.symm v
    have he : e u = v := e.apply_symm_apply v
    have hAdj (a b : ↥A ⊕ ↥B) : (induced J U).Adj (e a) (e b) ↔ D.Adj a b :=
      liftDirectedPair_adj emb emb D a b
    have hi : inDegree (induced J U) (e u) = inDegree D u := by
      unfold inDegree inNeighbours
      apply card_nbij (fun a => e.symm a)
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(hAdj (e.symm a) u).mp (by simpa only [e.apply_symm_apply] using
          (mem_filter.mp ha).2)⟩
      · exact fun _ _ _ _ h => e.symm.injective h
      · intro a ha
        exact ⟨e a,mem_filter.mpr ⟨mem_univ _,(hAdj a u).mpr (mem_filter.mp ha).2⟩,e.symm_apply_apply _⟩
    have ho : outDegree (induced J U) (e u) = outDegree D u := by
      unfold outDegree
      apply card_nbij (fun a => e.symm a)
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(hAdj u (e.symm a)).mp (by simpa only [e.apply_symm_apply] using
          (mem_filter.mp ha).2)⟩
      · exact fun _ _ _ _ h => e.symm.injective h
      · intro a ha
        exact ⟨e a,mem_filter.mpr ⟨mem_univ _,(hAdj u a).mpr (mem_filter.mp ha).2⟩,e.symm_apply_apply _⟩
    exact ⟨(he ▸ hi).trans (hRegular u).1,(he ▸ ho).trans (hRegular u).2⟩

/-- Deleting the physical absorber edges enforces both disjointness
conditions when the ordinary remainder is passed to the absorber. -/
theorem ordinary_arcs_disjoint_from_absorber {V : Type*} [DecidableEq V]
    (H F : SimpleGraph V) (U : Finset V) (CA J : Digraph V) (T : Digraph ↥U)
    (hCore : ∀ x y, CA.Adj x y → x ∈ U ∧ y ∈ U)
    (hSafe : ∀ x y, J.Adj x y → H.Adj x y ∧ ¬ F.Adj x y)
    (hRemoved : (hostEdges (H.induce (U : Set V)) (induced CA U ⊔ T)).map
      (Function.Embedding.subtype (· ∈ U)) ≤ F) :
    Disjoint J CA ∧ Disjoint T (induced J U) := by
  let inc := Function.Embedding.subtype (· ∈ U)
  let Q := hostEdges (H.induce (U : Set V)) (induced CA U ⊔ T)
  have hUsed (x y : ↥U) (hA : (induced CA U ⊔ T).Adj x y) (hJ : J.Adj x.val y.val) : False :=
    (hSafe _ _ hJ).2 (hRemoved ((SimpleGraph.map_adj inc Q _ _).mpr
      ⟨x,y,⟨(hSafe _ _ hJ).1,Or.inl hA⟩,rfl,rfl⟩))
  constructor
  · apply disjoint_iff_inf_le.mpr
    intro x y h
    obtain ⟨hx,hy⟩ := hCore x y h.2
    exact hUsed ⟨x,hx⟩ ⟨y,hy⟩ (Or.inl h.2) h.1
  · exact disjoint_iff_inf_le.mpr fun x y h => hUsed x y (Or.inr h.1) h.2

end OverfullWork.ChenShan
