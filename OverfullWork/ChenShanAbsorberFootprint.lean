module

public import OverfullWork.ChenShanRecutParityCycles
public import OverfullWork.DirectedPackingUndirectedRemainder

@[expose] public section

namespace OverfullWork.ChenShan

open DirectedRobustExpansion DirectedSpanningConfiguration InducedDigraphSampling
open scoped Classical

variable {V : Type*}

/-- Forget the orientation of the two disjoint parts of the absorber.
On the retained core their physical graph has degree
twice the sum of their semidegrees. -/
theorem absorber_physical_edge_degree
    (G : SimpleGraph V) (reserve CA : Digraph V) (core : Finset V) (T : Digraph ↥core)
    (chordDegree parityDegree : ℕ)
    (hHost : ∀ x y, reserve.Adj x y → G.Adj x y)
    (hOneDirection : ∀ x y, ¬ (reserve.Adj x y ∧ reserve.Adj y x))
    (hCA : CA ≤ reserve)
    (hT : T ≤ induced (reserve \ CA) core)
    (hCAd : ∀ v, inDegree (induced CA core) v = chordDegree ∧ outDegree (induced CA core) v = chordDegree)
    (hTd : ∀ v, inDegree T v = parityDegree ∧ outDegree T v = parityDegree) :
    let H := G.induce (core : Set V)
    let F := hostEdges H (induced CA core ⊔ T)
    (F ≤ H) ∧ ∀ v, F.degree v = 2*(chordDegree+parityDegree) := by
  intro H F
  let Q := induced CA core ⊔ T
  have hDis : Disjoint (induced CA core) T :=
    disjoint_iff_inf_le.mpr fun _ _ h => (hT h.2).2 h.1
  have hQ : Q ≤ induced reserve core :=
    sup_le (fun _ _ h => hCA h) (fun _ _ h => (hT h).1)
  have hQH (x y : ↥core) (h : Q.Adj x y) : H.Adj x y := hHost x.val y.val (hQ h)
  have hOrientation : IsOrientationOf Q F := by
    refine ⟨fun x y he => ⟨hQH x y he,Or.inl he⟩,fun x y he => he.2,?_⟩
    exact fun x y h => hOneDirection x.val y.val ⟨hQ h.1,hQ h.2⟩
  refine ⟨fun _ _ h => h.1,?_⟩
  intro v
  have hDegree := degree_partition Q F hOrientation v
  obtain ⟨ho,hi⟩ := degrees_sup_of_disjoint (induced CA core) T (disjoint_iff_inf_le.mp hDis) v
  change inDegree (induced CA core ⊔ T) v+outDegree (induced CA core ⊔ T) v = F.degree v at hDegree
  rw [hi,ho,(hCAd v).1,(hCAd v).2,(hTd v).1,(hTd v).2] at hDegree
  omega

/-- Lift the physical absorber back to the original vertex type
while retaining its reserve membership at the level of edges. -/
theorem absorber_physical_graph [Fintype V]
    (G : SimpleGraph V) (reserve CA : Digraph V) (core : Finset V) (T : Digraph ↥core)
    (chordDegree parityDegree : ℕ)
    (hHost : ∀ x y, reserve.Adj x y → G.Adj x y)
    (hOneDirection : ∀ x y, ¬ (reserve.Adj x y ∧ reserve.Adj y x))
    (hCA : CA ≤ reserve) (hT : T ≤ induced (reserve \ CA) core)
    (hCAd : ∀ v, inDegree (induced CA core) v = chordDegree ∧ outDegree (induced CA core) v = chordDegree)
    (hTd : ∀ v, inDegree T v = parityDegree ∧ outDegree T v = parityDegree) :
    let F := (hostEdges (G.induce (core : Set V)) (induced CA core ⊔ T)).map
      (Function.Embedding.subtype (· ∈ core))
    F ≤ G ∧ F.edgeSet ⊆ unorderedReserveEdges reserve ∧
      ∀ v ∈ core, F.degree v = 2*(chordDegree+parityDegree) := by
  intro F
  let Q := induced CA core ⊔ T
  let G' := hostEdges (G.induce (core : Set V)) Q
  let inc := Function.Embedding.subtype (· ∈ core)
  obtain ⟨_,hDeg⟩ := absorber_physical_edge_degree G reserve CA core T chordDegree parityDegree
    hHost hOneDirection hCA hT hCAd hTd
  have hQ : Q ≤ induced reserve core :=
    sup_le (fun _ _ h => hCA h) (fun _ _ h => (hT h).1)
  refine ⟨?_,?_,?_⟩
  · intro x y hx
    obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj inc G' x y).mp hx
    exact hab.1
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨a,b,hab,rfl,rfl⟩ :=
        (SimpleGraph.map_adj inc G' x y).mp (F.mem_edgeSet.mp he)
      exact hab.2.elim (fun h => ⟨inc a,inc b,hQ h,rfl⟩)
        (fun h => ⟨inc b,inc a,hQ h,Sym2.eq_swap⟩)
  · intro v hv
    exact (G'.degree_map_apply inc ⟨v,hv⟩).trans (hDeg ⟨v,hv⟩)

end OverfullWork.ChenShan
