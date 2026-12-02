module

public import OverfullWork.ChenShanRecutSpecialFactorTargets
public import OverfullWork.ChenShanSpecialReserveLift
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

/-- Assemble a special-factor input from one of the two interval
partitions of the expanded cycle. The input keeps the given colorings
and uses the reserved pairs on the same physical clusters. -/
noncomputable def specialFactorInputOfRecutCycle
    {V I : Type*} [Fintype V] [DecidableEq V]
    {h f r p ℓ rounds n : ℕ}
    (hh : 0 < h) (hf : 0 < f) (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ)
    (base : Fin h ≃ I) (s : I ≃ I) (side : I → Bool)
    (hBase : ∀ i, base (finRotate h i) = s (base i))
    (hAlt : ∀ i, side (s i) = !side i) (hRoot : side (base ⟨0,hh⟩) = false)
    (first : Fin p → Fin f) (width : ℕ)
    (hLength : 2*ℓ = width*(h*3)) (hTotal : p*(2*ℓ) = f*(h*3))
    (hIndex : ∀ c i, finCongr hTotal
        (canonicalSpecialPosition (by omega) (by omega) c i) =
      canonicalSpecialPosition hf (by omega) (first c) i)
    (parts : Fin r → Copy (Fin f) I → Finset V) (core A B : Finset V)
    (hDis : Pairwise (fun x y : Fin r × Copy (Fin f) I =>
      Disjoint (parts x.1 x.2) (parts y.1 y.2)))
    (hSub : ∀ j b, parts j b ⊆ core)
    (hCover : ∀ v ∈ core, ∃ j b, v ∈ parts j b)
    (hSize : ∀ j b, (parts j b).card = n)
    (hSide : ∀ j b, parts j b ⊆ if side b.2.1 then B else A) (hAB : Disjoint A B)
    (graph : Fin r × Fin p → MultiGraph V)
    (colour : ∀ c, (graph c).EdgeColoring (rounds*2))
    (mass : ℕ) (hBounds : ∀ c, PaletteMatchingBounds (colour c) A B mass)
    (hOccupied : ∀ c j v, v ∈ paletteCoveredCore (colour c) A B j →
      ∃ i, 0 < i ∧ i < 2*ℓ ∧ v ∈ parts c.1
        (cycleOrder base s (canonicalSpecialPosition hf (by omega) (first c.2) i)))
    (D G : Digraph V) (ε d : ℝ) (target : ℕ)
    (hd : 0 < d) (hdOne : d ≤ 1) (hε : ε ≤ d/64)
    (hTarget : SpecialFactorTargetBounds ℓ rounds n mass target d)
    (hApart : ∀ x y, D.Adj x y → ¬ G.Adj x y ∧ ¬ G.Adj y x)
    (hAug : ∀ j a b, required s (finRotate f) (base ⟨0,hh⟩) a b →
      IsLowerSuperregularPair D ε d (parts j a) (parts j b))
    (hFill : ∀ j a b, required s (finRotate f) (base ⟨0,hh⟩) a b →
      IsLowerSuperregularPair G ε d (parts j a) (parts j b)) :
    PaletteSpecialFactorInput r p ℓ rounds n core A B D G := by
  let order := (finCongr hTotal).trans (cycleOrder base s)
  let C (c : Fin r × Fin (p*(2*ℓ))) := parts c.1 (order c.2)
  let x (c : Fin p) (i : ℕ) :=
    cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) (first c) i)
  let AInt := canonicalSpecialCluster (by omega : 0 < p) (by omega : 0 < 2*ℓ) C
  have hInterval (c : Fin r × Fin p) (i : ℕ) : AInt c i = parts c.1 (x c.2 i) := by
    change parts c.1 (cycleOrder base s (finCongr hTotal
      (canonicalSpecialPosition (by omega) (by omega) c.2 i))) = _
    rw [hIndex]
  let interior (c : Fin r × Fin p) :=
    ((univ : Finset (Fin (2*ℓ))).filter (fun i => 0 < i.val)).biUnion
      (fun i => AInt c i.val)
  have hParity (c : Fin p) (i : ℕ) (hi : i ≤ 2*ℓ) :
      side (x c i).2.1 = if i%2 = 0 then false else true := by
    have hHead : boundary (base ⟨0,hh⟩) (x c 0) := by
      dsimp only [x]
      rw [cycleOrder_interval_head hh hf]
      exact ⟨rfl,rfl⟩
    have h := side_along_boundary_interval s (finRotate f) (base ⟨0,hh⟩)
      side hAlt (x c) (2*ℓ) (fun j _ => by
        dsimp only [x]
        rw [canonicalSpecialPosition_succ,cycleOrder_succ hh hf base s hBase]) hHead i hi
    simpa only [hRoot,Bool.not_false] using h
  have hPairs (c : Fin p) :=
    cycleOrder_required_on_intervals hh hf (by omega : 0 < ℓ)
      base s hBase (first c) width hLength
  refine {
    hf := hp
    hℓ := hℓ
    hCycle := by
      have he := Nat.mul_le_mul_right (2*ℓ) hp
      omega
    hn := by
      by_contra! h
      have hZero : n = 0 := by omega
      have hLarge := hTarget.large
      norm_num [hZero] at hLarge
    clusters := C
    cluster_disjoint := ?_
    cluster_in_core := fun c => hSub _ _
    cluster_cover := ?_
    cluster_size := fun c => hSize _ _
    graph := graph
    colour := colour
    mass := mass
    interior := interior
    side_disjoint := hAB
    bounds := hBounds
    outside := ?_
    even_side := ?_
    odd_side := ?_
    interior_covered := ?_
    ε := ε
    d := d
    target := target
    d_positive := hd
    d_le_one := hdOne
    n_large := hTarget.large
    epsilon_bound := hε
    rounds_bound := hTarget.rounds
    target_lower := hTarget.lower
    target_upper := hTarget.upper
    target_rounds := hTarget.product
    reserve_disjoint := hApart
    aug_pairs := ?_
    fill_pairs := ?_
  }
  · intro c c' hne
    change Disjoint (parts c.1 (order c.2)) (parts c'.1 (order c'.2))
    exact @hDis (c.1,order c.2) (c'.1,order c'.2)
      (fun he => hne (Prod.ext (congrArg (fun z : Fin r × Copy (Fin f) I => z.1) he)
        (order.injective (congrArg (fun z : Fin r × Copy (Fin f) I => z.2) he))))
  · intro v hv
    obtain ⟨j,b,hb⟩ := hCover v hv
    obtain ⟨i,rfl⟩ := order.surjective b
    exact ⟨(j,i),hb⟩
  · intro c v hv hNot j
    have hOne := (colour c).colourGraph_degree_le_one j v
    by_contra hNonzero
    have hCovered : v ∈ paletteCoveredCore (colour c) A B j :=
      mem_filter.mpr ⟨hv,by omega⟩
    obtain ⟨i,hi,hiLen,hiMem⟩ := hOccupied c j v hCovered
    apply hNot
    exact mem_biUnion.mpr ⟨⟨i,hiLen⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,
      (hInterval c i).symm ▸ hiMem⟩
  · intro _ c i hi
    change AInt c (2*i) ⊆ A
    rw [hInterval]
    have hp := hParity c.2 (2*i) (by omega)
    rw [ite_eq_left (by omega)] at hp
    simpa only [hp,Bool.false_eq_true,ite_false] using hSide c.1 (x c.2 (2*i))
  · intro _ c i hi
    change AInt c (2*i+1) ⊆ B
    rw [hInterval]
    have hp := hParity c.2 (2*i+1) (by omega)
    rw [ite_eq_right (by omega)] at hp
    simpa only [hp,ite_true] using hSide c.1 (x c.2 (2*i+1))
  · intro _ c v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact ⟨i.val,(mem_filter.mp hi).2,i.isLt,hv⟩
  · intro _ c u i j hij
    change IsLowerSuperregularPair D ε d
      (AInt c (2*i.val+if u=0 then 0 else 2)) (AInt c (2*j.val+1))
    rw [hInterval,hInterval]
    exact hAug c.1 _ _ ((hPairs c.2).2 u i j hij)
  · intro _ c i hi
    change IsLowerSuperregularPair G ε d (AInt c i) (AInt c (i+1))
    rw [hInterval,hInterval]
    exact hFill c.1 _ _ ((hPairs c.2).1 i hi)

end OverfullWork.ChenShan.ExpandedCycleVisit
