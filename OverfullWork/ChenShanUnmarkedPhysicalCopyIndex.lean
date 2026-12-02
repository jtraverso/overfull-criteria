module

public import OverfullWork.ChenShanCopyIndexAssembly
public import OverfullWork.ChenShanMarkedPermutationOccurrences
public import OverfullWork.InducedDigraphSampling
public import OverfullWork.DirectedPackingUndirectedRemainder

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph DirectedRobustExpansion InducedDigraphSampling DirectedSpanningConfiguration
open scoped Classical

variable {V : Type*}

/-- Distinct physical arc families combine without introducing a
second orientation of any unordered edge. -/
theorem unmarked_arc_support {U : Finset V} {H F F₀ : SimpleGraph V}
    {J : Digraph V} {T : Digraph ↥U}
    (hF₀ : F₀ ≤ F) (hF : F ≤ H)
    (hJ : ∀ x y, J.Adj x y → (H \ F).Adj x y)
    (hA : ∀ x y : ↥U, T.Adj x y → F₀.Adj x.val y.val)
    (hJdir : ∀ x y, ¬ (J.Adj x y ∧ J.Adj y x))
    (hAdir : ∀ x y, ¬ (T.Adj x y ∧ T.Adj y x)) :
    let D := induced J U ⊔ T
    (∀ x y, D.Adj x y → (H.induce (U : Set V)).Adj x y) ∧
      ∀ x y, ¬ (D.Adj x y ∧ D.Adj y x) := by
  intro D
  refine ⟨?_,?_⟩
  · rintro x y (h | h)
    · exact (hJ _ _ h).1
    · exact hF (hF₀ (hA _ _ h))
  · rintro x y ⟨h | h,h' | h'⟩
    · exact hJdir x.val y.val ⟨h,h'⟩
    · exact (hJ _ _ h).2 (hF₀ (hA _ _ h').symm)
    · exact (hJ _ _ h').2 (hF₀ (hA _ _ h).symm)
    · exact hAdir x y ⟨h,h'⟩

/-- Map the two families of unmarked arcs to simple physical edges
without merging a forward and a reverse occurrence. -/
theorem exists_unmarked_physical_index {U : Finset V} (H : SimpleGraph V)
    (X Y D : Digraph ↥U) (hDis : Disjoint X Y) (hSum : X ⊔ Y = D)
    (hHost : ∀ x y, D.Adj x y → H.Adj x.val y.val)
    (hDir : ∀ x y, ¬ (D.Adj x y ∧ D.Adj y x)) :
    ∃ f : ({a : ↥U × ↥U // X.Adj a.1 a.2} ⊕ {a : ↥U × ↥U // Y.Adj a.1 a.2}) ↪ H.edgeSet,
      (∀ a, (f (.inl a)).val = s(a.val.1.val,a.val.2.val)) ∧
        ∀ a, (f (.inr a)).val = s(a.val.1.val,a.val.2.val) := by
  let f (a : {a : ↥U × ↥U // D.Adj a.1 a.2}) : H.edgeSet :=
    ⟨s(a.val.1.val,a.val.2.val),H.mem_edgeSet.mpr (hHost _ _ a.property)⟩
  have hf : Function.Injective f := by
    intro a b he
    have hh : s(a.val.1.val,a.val.2.val) = s(b.val.1.val,b.val.2.val) :=
      congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hh with h | h
    · exact Subtype.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    · have h₁ : a.val.1 = b.val.2 := Subtype.ext h.1
      have h₂ : a.val.2 = b.val.1 := Subtype.ext h.2
      exact (hDir _ _ ⟨a.property,by rw [h₂,h₁]; exact b.property⟩).elim
  let left : {a : ↥U × ↥U // X.Adj a.1 a.2} ↪ H.edgeSet :=
    ⟨fun a => f ⟨a.val,hSum ▸ Or.inl a.property⟩,fun _ _ he => Subtype.ext (congrArg (fun z : {a : ↥U × ↥U // D.Adj a.1 a.2} => z.val) (hf he))⟩
  let right : {a : ↥U × ↥U // Y.Adj a.1 a.2} ↪ H.edgeSet :=
    ⟨fun a => f ⟨a.val,hSum ▸ Or.inr a.property⟩,fun _ _ he => Subtype.ext (congrArg (fun z : {a : ↥U × ↥U // D.Adj a.1 a.2} => z.val) (hf he))⟩
  have hSep : Disjoint (Set.range left) (Set.range right) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a,rfl⟩ ⟨b,he⟩
    have hEq : b.val = a.val := congrArg (fun z : {a : ↥U × ↥U // D.Adj a.1 a.2} => z.val) (hf he)
    exact disjoint_iff_inf_le.mp hDis
      (show (X ⊓ Y).Adj a.val.1 a.val.2 from ⟨a.property,hEq ▸ b.property⟩)
  exact ⟨disjoint_copy_sum left right hSep,fun _ => rfl,fun _ => rfl⟩

end OverfullWork.ChenShan
