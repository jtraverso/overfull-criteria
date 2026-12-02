module

public import OverfullWork.ChenShanOrdinaryPhysicalCopyIndex
public import OverfullWork.ChenShanUnmarkedPhysicalCopyIndex
public import OverfullWork.ChenShanSpecialFactorEdges

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion InducedDigraphSampling DirectedSpanningConfiguration
open scoped Classical

variable {V : Type*}

/-- Index the already packed crossing matchings using their left-right keys. -/
def packedCrossingCopyIndex (H G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (S : Finset (↥A × ↥B)) (hS : S ⊆ crossingPhysicalEdges G A B) (hG : G ≤ H) :
    ↥S ↪ H.edgeSet where
  toFun a := ⟨s(a.val.1.val,a.val.2.val),H.mem_edgeSet.mpr
    (hG ((mem_crossingPhysicalEdges G A B _ _).mp (hS a.property)))⟩
  inj' _ _ he := Subtype.ext (crossing_pair_edge_injective A B hAB (congrArg Subtype.val he))

/-- The physical edges of the two absorber pieces have the same
orientation as their common reserve and lie in its unordered support. -/
theorem absorber_physical_support {U : Finset V} {H : SimpleGraph V}
    {reserve Habs CA : Digraph V} {Q : Digraph ↥U}
    (hHost : unorderedReserveEdges reserve ⊆ H.edgeSet) (hAbs : Habs ≤ reserve)
    (hCA : CA ≤ Habs) (hQ : Q ≤ induced (Habs \ CA) U)
    (hDir : ∀ x y, ¬ (reserve.Adj x y ∧ reserve.Adj y x)) :
    let T := induced CA U ⊔ Q
    let F₀ := (hostEdges (H.induce U) T).map (Function.Embedding.subtype (· ∈ U))
    (∀ x y : ↥U, T.Adj x y → F₀.Adj x.val y.val ∧ s(x.val,y.val) ∈ unorderedReserveEdges reserve) ∧
      ∀ x y, ¬ (T.Adj x y ∧ T.Adj y x) := by
  intro T F₀
  have hBelow (x y : ↥U) : T.Adj x y → reserve.Adj x.val y.val := by
    rintro (h | h)
    · exact hAbs (hCA h)
    · exact hAbs (hQ h).1
  constructor
  · intro x y h
    have he : s(x.val,y.val) ∈ unorderedReserveEdges reserve := ⟨_,_,hBelow x y h,rfl⟩
    have hg : H.Adj x.val y.val := H.mem_edgeSet.mp (hHost he)
    exact ⟨SimpleGraph.map_adj_apply.mpr ⟨hg,Or.inl h⟩,he⟩
  · exact fun x y h => hDir x.val y.val ⟨hBelow x y h.1,hBelow y x h.2⟩

/-- Separate the packed matchings, unmarked cycle arcs, and the two
sets of selected paths in the original simple crossing host. -/
theorem exists_recut_physical_copy_index {P Q : Type*} [Fintype V]
    (H Hc : SimpleGraph V) (A B U : Finset V) (hAB : Disjoint A B)
    (S : Finset (↥A × ↥B)) (L R : Set (Sym2 V))
    (left : P ↪ Sym2 V) (right : Q ↪ Sym2 V)
    (hLeft : ∀ p, left p ∈ (fromEdgeSet L).edgeSet)
    (hRight : ∀ q, right q ∈ (fromEdgeSet R).edgeSet)
    (hPaths : Disjoint L R)
    (reserve Habs CA J : Digraph V) (Z X Y : Digraph ↥U)
    (hCov : X ⊔ Y = induced J U ⊔ induced CA U ⊔ Z)
    (hDis : Disjoint X Y)
    (hHost : unorderedReserveEdges reserve ⊆ H.edgeSet)
    (hAbs : Habs ≤ reserve) (hCA : CA ≤ Habs) (hZ : Z ≤ induced (Habs \ CA) U)
    (hAdir : ∀ x y, ¬ (reserve.Adj x y ∧ reserve.Adj y x))
    (hAPaths : Disjoint (L ∪ R) (unorderedReserveEdges reserve)) :
    let F₀ := (hostEdges (H.induce U) (induced CA U ⊔ Z)).map (Function.Embedding.subtype (· ∈ U))
    let F := fromEdgeSet L ⊔ fromEdgeSet R ⊔ F₀
    F ≤ Hc →
    S ⊆ crossingPhysicalEdges (Hc \ F) A B →
    (∀ x y, J.Adj x y → (Hc \ F).Adj x y) →
    (∀ x y, ¬ (J.Adj x y ∧ J.Adj y x)) →
    (∀ x y, J.Adj x y → ∀ e ∈ S, s(x,y) ≠ s(e.1.val,e.2.val)) →
    ∃ f : (↥S ⊕ (({a : ↥U × ↥U // X.Adj a.1 a.2} ⊕ {a : ↥U × ↥U // Y.Adj a.1 a.2}) ⊕
        (P ⊕ Q))) ↪ Hc.edgeSet,
      (∀ a, (f (.inl a)).val = s(a.val.1.val,a.val.2.val)) ∧
      (∀ a, (f (.inr (.inl (.inl a)))).val = s(a.val.1.val,a.val.2.val)) ∧
      (∀ a, (f (.inr (.inl (.inr a)))).val = s(a.val.1.val,a.val.2.val)) ∧
      (∀ p, (f (.inr (.inr (.inl p)))).val = left p) ∧
      (∀ q, (f (.inr (.inr (.inr q)))).val = right q) := by
  intro F₀ F hF hS hJ hJdir hJAvoid
  have hF₀ : F₀ ≤ F := le_sup_right
  have hL : fromEdgeSet L ≤ F := le_sup_left.trans le_sup_left
  have hR : fromEdgeSet R ≤ F := le_sup_right.trans le_sup_left
  let l : P ↪ Hc.edgeSet :=
    ⟨fun a => ⟨left a,edgeSet_mono (hL.trans hF) (hLeft a)⟩,fun _ _ h => left.injective (congrArg Subtype.val h)⟩
  let r : Q ↪ Hc.edgeSet :=
    ⟨fun a => ⟨right a,edgeSet_mono (hR.trans hF) (hRight a)⟩,fun _ _ h => right.injective (congrArg Subtype.val h)⟩
  have hPathSep : Disjoint (Set.range l) (Set.range r) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have he : right q = left p := congrArg Subtype.val hq
    exact Set.disjoint_left.mp hPaths ((edgeSet_fromEdgeSet L ▸ hLeft p).1)
      (he ▸ (edgeSet_fromEdgeSet R ▸ hRight q).1)
  let paths := disjoint_copy_sum l r hPathSep
  let packed := packedCrossingCopyIndex Hc (Hc \ F) A B hAB S hS sdiff_le
  have hPacked (a : ↥S) : (packed a).val ∉ F.edgeSet := by
    exact ((mem_crossingPhysicalEdges (Hc \ F) A B _ _).mp (hS a.property)).2
  have hPath (p : P ⊕ Q) : (paths p).val ∈ F.edgeSet := by
    cases p with
    | inl p => exact edgeSet_mono hL (hLeft p)
    | inr q => exact edgeSet_mono hR (hRight q)
  have hPathSet (p : P ⊕ Q) : (paths p).val ∈ L ∪ R := by
    cases p with
    | inl p => exact Or.inl ((edgeSet_fromEdgeSet L ▸ hLeft p).1)
    | inr q => exact Or.inr ((edgeSet_fromEdgeSet R ▸ hRight q).1)
  obtain ⟨hAbsPhys,hAbsDir⟩ := absorber_physical_support hHost hAbs hCA hZ hAdir
  have hAssoc : X ⊔ Y = induced J U ⊔ (induced CA U ⊔ Z) := hCov.trans (sup_assoc ..)
  obtain ⟨hUnder,hDir⟩ := unmarked_arc_support hF₀ hF hJ (fun x y h => (hAbsPhys x y h).1)
    hJdir hAbsDir
  obtain ⟨arcs,hArcL,hArcR⟩ := exists_unmarked_physical_index Hc X Y _ hDis hAssoc hUnder hDir
  have hArc (a) :
      (∃ x y, J.Adj x y ∧ s(x,y) = (arcs a).val) ∨
        ((arcs a).val ∈ F.edgeSet ∧ (arcs a).val ∈ unorderedReserveEdges reserve) := by
    have hLocal {x y : ↥U} (hc : (X ⊔ Y).Adj x y) (he : (arcs a).val = s(x.val,y.val)) :
        (∃ x y, J.Adj x y ∧ s(x,y) = (arcs a).val) ∨
          ((arcs a).val ∈ F.edgeSet ∧ (arcs a).val ∈ unorderedReserveEdges reserve) := by
      rw [he]
      rcases hAssoc ▸ hc with h | h
      · exact Or.inl ⟨x.val,y.val,h,rfl⟩
      · exact Or.inr ⟨F.mem_edgeSet.mpr (hF₀ (hAbsPhys x y h).1),(hAbsPhys x y h).2⟩
    cases a with
    | inl a => exact hLocal (Or.inl a.property) (hArcL a)
    | inr a => exact hLocal (Or.inr a.property) (hArcR a)
  have hArcPath : Disjoint (Set.range arcs) (Set.range paths) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨p,hp⟩
    rcases hArc a with ⟨x,y,hJxy,he⟩ | h
    · exact (hJ x y hJxy).2 (F.mem_edgeSet.mp (he.symm ▸ hp ▸ hPath p))
    · exact Set.disjoint_left.mp hAPaths (hp ▸ hPathSet p) h.2
  let others := disjoint_copy_sum arcs paths hArcPath
  have hPackedOther : Disjoint (Set.range packed) (Set.range others) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨e,rfl⟩ ⟨a | p,hp⟩
    · have he : arcs a = packed e := hp
      rcases hArc a with ⟨x,y,hJxy,hh⟩ | h
      · exact hJAvoid x y hJxy e.val e.property (hh.trans (congrArg Subtype.val he))
      · exact hPacked e (he ▸ h.1)
    · have he : paths p = packed e := hp
      exact hPacked e (he ▸ hPath p)
  exact ⟨disjoint_copy_sum packed others hPackedOther,fun _ => rfl,hArcL,hArcR,fun _ => rfl,fun _ => rfl⟩

end OverfullWork.ChenShan
