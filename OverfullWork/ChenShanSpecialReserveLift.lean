module

public import OverfullWork.ChenShanSpecialReservePairs
public import OverfullWork.OsthusStadenTrimmedCopies
public import OverfullWork.ThinReserveAssembly
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

/-- Move a reserve pair from the retained subtype to its physical
vertices in the ambient graph, retaining the same error and density. -/
theorem lift_lowerSuperregularPair_on_maps {W V : Type*} [Fintype W] [Fintype V]
    (e : W ↪ V) (D : Digraph W) (A B : Finset W) (ε d : ℝ)
    (hPair : IsLowerSuperregularPair D ε d A B) :
    IsLowerSuperregularPair (liftDirectedPair e e D) ε d (A.map e) (B.map e) := by
  let H := liftDirectedPair e e D
  have hPull : pullDirectedPair e e H = D := by
    ext x y
    exact liftDirectedPair_adj e e D x y
  have hDensity (X Y : Finset W) : density H (X.map e) (Y.map e) = density D X Y := by
    rw [← density_pullDirectedPair,hPull]
  have hMap (X : Finset V) (C : Finset W) (hX : X ⊆ C.map e) :
      ∃ Y ⊆ C, Y.map e = X := by
    refine ⟨C.filter (fun y => e y ∈ X),filter_subset _ _,?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hy).2
    · intro hv
      obtain ⟨y,hy,rfl⟩ := mem_map.mp (hX hv)
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,hv⟩,rfl⟩
  obtain ⟨ρ,hρ,hρOne,hUniform,hCentre,hOut,hIn⟩ := hPair
  refine ⟨ρ,hρ,hρOne,?_,?_,?_,?_⟩
  · intro X hX Y hY hLX hLY
    obtain ⟨X,hXC,rfl⟩ := hMap X A hX
    obtain ⟨Y,hYC,rfl⟩ := hMap Y B hY
    change |density H (X.map e) (Y.map e)-density H (A.map e) (B.map e)| < ε
    rw [hDensity,hDensity]
    simp only [card_map] at hLX hLY
    exact hUniform X hXC Y hYC hLX hLY
  · exact (hDensity A B).symm ▸ hCentre
  · intro x hx
    obtain ⟨x,hxA,rfl⟩ := mem_map.mp hx
    simpa only [outProfile,profileCount,inter_filter,inter_univ,filter_map,Function.comp_apply,
      liftDirectedPair_adj,card_map] using hOut x hxA
  · intro y hy
    obtain ⟨y,hyB,rfl⟩ := mem_map.mp hy
    simpa only [inProfile,profileCount,inter_filter,inter_univ,filter_map,Function.comp_apply,
      liftDirectedPair_adj,card_map] using hIn y hyB

/-- The ambient copies of distinct sampled reserves still have no
physical edge in common. Each lifted edge belongs to the host. -/
theorem lift_special_reserve_edges {W V J : Type*}
    (e : W ↪ V) (D : J → Digraph W) (H : SimpleGraph V)
    (hSep : Pairwise fun i j => Disjoint (unorderedReserveEdges (D i)) (unorderedReserveEdges (D j)))
    (hHost : ∀ i x y, (D i).Adj x y → H.Adj (e x) (e y)) :
    (Pairwise fun i j => Disjoint
      (unorderedReserveEdges (liftDirectedPair e e (D i)))
      (unorderedReserveEdges (liftDirectedPair e e (D j)))) ∧
    ∀ i, unorderedReserveEdges (liftDirectedPair e e (D i)) ⊆ H.edgeSet := by
  refine ⟨?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro u ⟨_,_,⟨x,y,rfl,rfl,hxy⟩,rfl⟩ ⟨_,_,⟨z,w,rfl,rfl,hzw⟩,he⟩
    have he' : s(z,w) = s(x,y) := by
      rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective hl,e.injective hr⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective hl,e.injective hr⟩)
    exact Set.disjoint_left.mp (hSep hij) ⟨x,y,hxy,rfl⟩ ⟨z,w,hzw,he'⟩
  · rintro i _ ⟨_,_,⟨x,y,rfl,rfl,hxy⟩,rfl⟩
    exact (H.mem_edgeSet).mpr (hHost i x y hxy)

end OverfullWork.ChenShan
