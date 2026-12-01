module

public import OverfullWork.ChenShanProductRefinementUniformity
public import OverfullWork.InducedRegularPairs

@[expose] public section

namespace OverfullWork.ChenShan

open Finset InducedDigraphSampling DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

variable {V I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- A partition of the retained vertices is a spanning partition on their subtype. -/
theorem spanning_on_retained_support (support : Finset V) (P : I → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hCover : univ.biUnion P = support) :
    Pairwise (fun i j => Disjoint ((P i).subtype (· ∈ support))
      ((P j).subtype (· ∈ support))) ∧
    univ.biUnion (fun i => (P i).subtype (· ∈ support)) = univ ∧
    ∀ i, host support ((P i).subtype (· ∈ support)) = P i := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp (hDis hij) (mem_subtype.mp hx) (mem_subtype.mp hy)
  · ext x
    have hx : x.val ∈ univ.biUnion P := hCover.symm ▸ x.property
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    simp only [mem_univ,iff_true]
    exact mem_biUnion.mpr ⟨i,hi,mem_subtype.mpr hxi⟩
  · intro i
    apply subtype_map_of_mem
    intro x hx
    rw [← hCover]
    exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

namespace ProductRefinement

variable {P : Finset V} {m : ℕ}

/-- Restrict a refinement to a vertex subtype that contains its parent cell. -/
noncomputable def onSupport (F : ProductRefinement (J := J) (K := K) P m)
    (support : Finset V) (hP : P ⊆ support) :
    ProductRefinement (J := J) (K := K) (P.subtype (· ∈ support)) m where
  cells p := (F.cells p).subtype (· ∈ support)
  size p := by
    have hMap : ((F.cells p).subtype (· ∈ support)).map (Function.Embedding.subtype _) =
        F.cells p := subtype_map_of_mem fun x hx =>
      hP (F.cover ▸ mem_biUnion.mpr ⟨p,mem_univ _,hx⟩)
    rw [← card_map (Function.Embedding.subtype _),hMap,F.size]
  disjoint := fun _ _ hij => disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (F.disjoint hij) (mem_subtype.mp hx) (mem_subtype.mp hy)
  cover := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_subtype]
    calc
      (∃ p, x.val ∈ F.cells p) ↔ x.val ∈ univ.biUnion F.cells := by simp
      _ ↔ x.val ∈ P := congrArg (fun S : Finset V => x.val ∈ S) F.cover |>.to_iff

theorem onSupport_host_cell (F : ProductRefinement (J := J) (K := K) P m)
    (support : Finset V) (hP : P ⊆ support) (p : J × K) :
    host support ((F.onSupport support hP).cells p) = F.cells p := by
  apply subtype_map_of_mem
  intro x hx
  exact hP (F.cover ▸ mem_biUnion.mpr ⟨p,mem_univ _,hx⟩)

end ProductRefinement

section Profiles

/-- Restricting a test set to the retained support preserves its count against every
ambient profile restricted to that support. -/
theorem retained_profile_count (support S Q : Finset V) (hS : S ⊆ support) :
    profileCount (S.subtype (· ∈ support)) (Q.subtype (· ∈ support)) = profileCount S Q := by
  let _ : DecidableEq support := Classical.decEq _
  have hMap : ((S.subtype (· ∈ support) ∩ Q.subtype (· ∈ support)).map
      (Function.Embedding.subtype _)) = S ∩ Q := by
    have hInter : S.subtype (· ∈ support) ∩ Q.subtype (· ∈ support) =
        (S ∩ Q).subtype (· ∈ support) := by
      ext x
      simp only [mem_inter,mem_subtype]
    rw [hInter]
    exact subtype_map_of_mem fun _ hx => hS (mem_inter.mp hx).1
  simpa only [profileCount,card_map] using congrArg (fun S : Finset V => (S.card : ℝ)) hMap

omit [Fintype I] in
/-- On a retained support, restricting the ambient profiles leaves the
uniformity condition valid on the restricted cells. -/
theorem uniform_profile_on_support (support P A : Finset V) (hP : P ⊆ support) (hA : A ⊆ support)
    {profiles : I → Finset V} {ℓ : ℕ} {ε : ℝ}
    (h : UniformProfileCell profiles P A ℓ ε) :
    UniformProfileCell (fun i => (profiles i).subtype (· ∈ support))
      (P.subtype (· ∈ support)) (A.subtype (· ∈ support)) ℓ ε := by
  intro i hi
  have hCard : (P.subtype (· ∈ support)).card = P.card := by
    rw [← card_map (Function.Embedding.subtype _),subtype_map_of_mem hP]
  rw [hCard,retained_profile_count support P _ hP] at hi
  rw [retained_profile_count support P _ hP,retained_profile_count support A _ hA]
  exact h i hi

variable [Fintype V]

private theorem retained_outProfile (D : Digraph V) (support : Finset V) (x : support) :
    DirectedRobustExpansion.outProfile (induced D support) x =
      (DirectedRobustExpansion.outProfile D x.val).subtype (· ∈ support) := by
  ext y
  change y ∈ (univ : Finset support).filter (fun v => D.Adj x.val v.val) ↔
    y ∈ ((univ : Finset V).filter (D.Adj x.val)).subtype (· ∈ support)
  simp only [mem_subtype,mem_filter,mem_univ,true_and]

private theorem retained_inProfile (D : Digraph V) (support : Finset V) (y : support) :
    DirectedRobustExpansion.inProfile (induced D support) y =
      (DirectedRobustExpansion.inProfile D y.val).subtype (· ∈ support) := by
  ext x
  change x ∈ (univ : Finset support).filter (fun v => D.Adj v.val y.val) ↔
    x ∈ ((univ : Finset V).filter (fun v => D.Adj v y.val)).subtype (· ∈ support)
  simp only [mem_subtype,mem_filter,mem_univ,true_and]

/-- The density center and both degree tests of a superregular pair stay
the same when viewed in the digraph induced by the retained support. -/
theorem superregular_on_support (D : Digraph V) (support A B : Finset V)
    (hA : A ⊆ support) (hB : B ⊆ support) {ε d : ℝ}
    (h : IsSuperregularPair D ε d A B) :
    IsSuperregularPair (induced D support) ε d
      (A.subtype (· ∈ support)) (B.subtype (· ∈ support)) := by
  have hMapA : host support (A.subtype (· ∈ support)) = A := subtype_map_of_mem hA
  have hMapB : host support (B.subtype (· ∈ support)) = B := subtype_map_of_mem hB
  have hCardA : (A.subtype (· ∈ support)).card = A.card :=
    (host_card support _).symm.trans (congrArg Finset.card hMapA)
  have hCardB : (B.subtype (· ∈ support)).card = B.card :=
    (host_card support _).symm.trans (congrArg Finset.card hMapB)
  refine ⟨uniform_induced _ _ _ _ _ ?_,?_,?_,?_⟩
  · simpa only [hMapA,hMapB] using h.1
  · rw [induced_density,hMapA,hMapB]
    exact h.2.1
  · intro x hx
    rw [retained_outProfile,retained_profile_count support B _ hB,hCardB]
    exact h.2.2.1 x.val (mem_subtype.mp hx)
  · intro y hy
    rw [retained_inProfile,retained_profile_count support A _ hA,hCardA]
    exact h.2.2.2 y.val (mem_subtype.mp hy)

end Profiles

end OverfullWork.ChenShan
