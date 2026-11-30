module

public import OverfullWork.ChenShanCycleDestinationGeometry
public import OverfullWork.OsthusStadenNestedRefinement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion
open scoped Classical

/-- Split each original base cluster into equal cells indexed by
label, interval, expanded visit, walk visit, and block. The tests
include vertices outside the cluster, in particular future arrivals. -/
theorem exists_preclean_labelled_profiles {I L W J T : Type*}
    [Fintype L] [Fintype W] [Fintype J] [Fintype T]
    [Nonempty L] [Nonempty W] [Nonempty J] [Nonempty T]
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    let parts := Fintype.card (L × W × ExpandedCycleVisit × J × T)
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
      (base : I → Finset V) (m : ℕ),
      Pairwise (fun a b => Disjoint (base a) (base b)) →
      (∀ a, N ≤ (base a).card) →
      (∀ a, (base a).card = parts*m) →
      (∀ a, (Fintype.card V:ℝ) ≤ C*(base a).card) →
      ∃ O : L → Copy W I × (J × T) → Finset V,
        (∀ l b q, O l (b,q) ⊆ base b.2.1 ∧ (O l (b,q)).card = m) ∧
        (∀ a, univ.biUnion (fun p : L × W × ExpandedCycleVisit × J × T =>
          O p.1 ((p.2.1,a,p.2.2.1),p.2.2.2)) = base a) ∧
        Pairwise (fun (p q : L × (Copy W I × (J × T))) =>
          Disjoint (O p.1 p.2) (O q.1 q.2)) ∧
        ∀ l b q, UniformProfileCell (outProfile (retainedDigraph G)) (base b.2.1) (O l (b,q)) parts ε := by
  intro parts
  let Slot := L × W × ExpandedCycleVisit × J × T
  have hParts : 0 < parts := Fintype.card_pos_iff.mpr
    ⟨(Classical.choice ‹Nonempty L›,Classical.choice ‹Nonempty W›,
      .forward,Classical.choice ‹Nonempty J›,Classical.choice ‹Nonempty T›)⟩
  obtain ⟨N,hN⟩ := exists_ambient_uniform_refinement C ε hC hε parts hParts
  refine ⟨N,?_⟩
  intro V _ G base m hDis hLarge hSize hCount
  let split (a : I) := (hN (outProfile (retainedDigraph G)) (base a) m
    (hLarge a) (hSize a) (hCount a)).some
  let index : Slot ≃ Fin parts := Fintype.equivFin Slot
  let O (l : L) (p : Copy W I × (J × T)) :=
    (split p.1.2.1).cells (index (l,p.1.1,p.1.2.2,p.2))
  refine ⟨O,fun l b q => ⟨(split b.2.1).subset _,(split b.2.1).size _⟩,?_,?_,?_⟩
  · intro a
    apply le_antisymm
    · intro x hx
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx
      exact (split a).subset _ hp
    · intro x hx
      rw [← (split a).cover] at hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨index.symm j,mem_univ _,by
        change x ∈ (split a).cells (index (index.symm j))
        rwa [index.apply_symm_apply]⟩
  · rintro ⟨l,⟨w,a,z⟩,j,t⟩ ⟨l',⟨w',a',z'⟩,j',t'⟩ h
    by_cases ha : a = a'
    · subst a'
      apply (split a).disjoint
      intro he
      have hslot : (l,w,z,j,t) = (l',w',z',j',t') := index.injective he
      apply h
      exact congrArg (fun p : Slot => (p.1,(p.2.1,a,p.2.2.1),p.2.2.2)) hslot
    · exact (hDis ha).mono ((split a).subset _) ((split a').subset _)
  · intro l b q
    simpa only [Fintype.card_fin] using (split b.2.1).uniform (index (l,b.1,b.2.2,q))

end OverfullWork.ChenShan.ExpandedCycleVisit
