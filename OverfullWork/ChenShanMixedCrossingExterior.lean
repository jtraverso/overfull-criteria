module

public import OverfullWork.ChenShanCoreReplacement
public import OverfullWork.ChenShanMixedAuxiliaryCompletion
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion OddCutDeficit
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges crossing the specified shores are precisely the edges
of their restriction to the core, mapped back into the host. -/
theorem crossing_core_map (R : SimpleGraph V) (A B : Finset V) :
    let e : ↥(A ∪ B) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    ((R.between (A : Set V) (B : Set V)).comap e).map e =
      R.between (A : Set V) (B : Set V) := by
  intro e
  ext v w
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact h
  · intro h
    have hv : v ∈ A ∪ B := mem_union.mpr (h.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    have hw : w ∈ A ∪ B := mem_union.mpr (h.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
    exact ⟨⟨v,hv⟩,⟨w,hw⟩,h,rfl,rfl⟩

/-- At a vertex of the left shore the crossing degree is its actual
number of neighbors in the right shore. -/
theorem crossing_degree_eq_neighbours (R : SimpleGraph V) [DecidableRel R.Adj]
    (A B : Finset V) (hAB : Disjoint A B) (v : V) (hv : v ∈ A) :
    (R.between (A : Set V) (B : Set V)).degree v = neighboursIn R B v := by
  rw [neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_neighborFinset,mem_filter,between_adj,Finset.mem_coe]
  have hNot : v ∉ B := fun h => Finset.disjoint_left.mp hAB hv h
  simp [hv,hNot,and_comm]

/-- Removing the crossing core pays its degree at each incident
vertex. The remaining edges avoid the original core and have degree
at most the tolerance on its vertices. -/
theorem mixed_crossing_exterior_properties
    (R : SimpleGraph V) [DecidableRel R.Adj] (A B : Finset V) (k a : ℕ)
    (hDis : Disjoint A B) (hReg : ∀ v, R.degree v = k)
    (hA : ∀ v ∈ A, k-a ≤ neighboursIn R B v)
    (hB : ∀ v ∈ B, k-a ≤ neighboursIn R A v) :
    let J := R.between (A : Set V) (B : Set V)
    let E := R \ J
    Disjoint E J ∧ E ⊔ J = R ∧ (∀ v, E.degree v ≤ k) ∧
      (∀ v ∈ A ∪ B, E.degree v ≤ a) ∧
      (∀ v ∈ A ∪ B, k-a ≤ J.degree v) := by
  intro J E
  have hJ : J ≤ R := between_le
  have hDJ (v : V) : E.degree v+J.degree v = k :=
    (MaximumMatching.degree_sdiff_add_of_le R J hJ v).trans (hReg v)
  have hMin (v : V) (hv : v ∈ A ∪ B) : k-a ≤ J.degree v := by
    rcases mem_union.mp hv with hv | hv
    · exact (crossing_degree_eq_neighbours R A B hDis v hv).symm ▸ hA v hv
    · have h := crossing_degree_eq_neighbours R B A hDis.symm v hv
      have hEq : (R.between (B : Set V) (A : Set V)).degree v = J.degree v := by
        simp only [← ncard_neighborSet]
        rw [between_comm]
      exact (hEq.symm.trans h).symm ▸ hB v hv
  refine ⟨SimpleGraph.disjoint_left.mpr (fun _ _ he hj => he.2 hj),?_,?_,?_,hMin⟩
  · ext v w
    change ((R.Adj v w ∧ ¬J.Adj v w) ∨ J.Adj v w) ↔ R.Adj v w
    exact ⟨fun h => h.elim And.left (fun h => hJ h),
      fun h => by by_cases hj : J.Adj v w <;> tauto⟩
  · intro v
    have h := hDJ v
    omega
  · intro v hv
    have h := hDJ v
    have h' := hMin v hv
    omega

end OverfullWork.ChenShan
