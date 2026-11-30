module

public import OverfullWork.DirectedEquitableRegularity
public import OverfullWork.DirectedEquitablePureBudget
public import OverfullWork.DirectedLowDensityCleaning

@[expose] public section

/-! The equitable directed regularity iteration can start from the prescribed
bipartition in Chen–Shan Lemma 5.3. This keeps each full block on a single
side, with a separate bound on the total mass of its short remainders. -/

namespace OverfullWork.ChenShan
open Finset Finpartition DirectedPairEnergy DirectedClusterQuotient
  DirectedDegreeTrimming DirectedRobustExpansion
open scoped Classical
universe u

private noncomputable def sidePartition {V : Type u} [Fintype V] (a : V → Bool) :
    Finpartition (univ : Finset V) :=
  Finpartition.ofSetoid (Setoid.ker a)

private theorem sidePartition_card {V : Type u} [Fintype V] (a : V → Bool) :
    (sidePartition a).parts.card ≤ 2 := by
  simp only [sidePartition,Finpartition.ofSetoid,Finpartition.ofSetSetoid]
  have hCell : (fun v => (univ : Finset V).filter (fun w => (Setoid.ker a).r v w)) =
      (fun b => univ.filter (fun w => b = a w)) ∘ a := by
    funext v
    ext w
    simp only [mem_filter,Function.comp_apply,mem_univ,true_and]
    rfl
  rw [hCell, ←image_image]
  exact card_image_le.trans (card_le_univ _)

private theorem eq_side_of_mem_part {V : Type u} [Fintype V] (a : V → Bool)
    {U : Finset V} (hU : U ∈ (sidePartition a).parts) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    a x = a y := by
  change U ∈ (Finpartition.ofSetoid (Setoid.ker a)).parts at hU
  obtain ⟨v,_,rfl⟩ := mem_image.mp hU
  exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

/-- Equal full cells of a directed regular refinement lie entirely on
their prescribed side. The weighted irregular mass is computed on the
whole partition, including its short cells. -/
theorem exists_side_equitable_directed_regular_partition
    (ε ζ : ℝ) (hε : 0 < ε) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1/2) (k : ℕ) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (G : Digraph V) (a : V → Bool),
      N ≤ Fintype.card V →
      ∃ (m : ℕ) (P : Finpartition (univ : Finset V)),
        0 < m ∧ 2*k*m ≤ Fintype.card V ∧ P.parts.card ≤ K ∧
        (∀ U ∈ P.parts, (∀ x ∈ U, ∀ y ∈ U, a x = a y) ∧ U.card ≤ m) ∧
        (∑ U ∈ P.parts, if U.card = m then (0:ℝ) else (U.card:ℝ)) ≤ ζ*(Fintype.card V:ℝ) ∧
        irregularMass G P ε < ε := by
  obtain ⟨N,K,hRefine⟩ := exists_equitable_directed_regular_refinement.{u} ε ζ hε hζ hζ₁ k 2
  refine ⟨N,K,?_⟩
  intro V _ G a hN
  obtain ⟨m,P,hRef,hm,hOrder,hCount,hParts,hRem,hMass⟩ :=
    hRefine G (sidePartition a) hN (sidePartition_card a)
  refine ⟨m,P,hm,hOrder,hCount,fun U hU => ⟨?_, hParts U hU⟩,hRem,hMass⟩
  obtain ⟨W,hW,hUW⟩ := hRef hU
  exact fun x hx y hy => eq_side_of_mem_part a hW (hUW hx) (hUW hy)

/-- Read the full cells of the refinement as a side-preserving cluster map,
retaining their membership in the original partition for purity estimates. -/
theorem exists_side_regular_cluster_data
    (ε ζ : ℝ) (hε : 0 < ε) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1/2) (k : ℕ) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (G : Digraph V) (a : V → Bool),
      N ≤ Fintype.card V →
      ∃ (m : ℕ) (P : Finpartition (univ : Finset V)),
        let I := P.parts.filter (fun U => U.card = m)
        ∃ (f : V → Option I) (p : I → Bool),
          0 < m ∧ 2*k*m ≤ Fintype.card V ∧ k ≤ I.card ∧ P.parts.card ≤ K ∧
          (∀ i, cluster f i = i.val ∧ (cluster f i).card = m) ∧
          (∀ v i, f v = some i → a v = p i) ∧
          ((exceptional f).card:ℝ) ≤ ζ*(Fintype.card V:ℝ) ∧
          (∀ U ∈ P.parts, U.card ≤ m) ∧
          (∑ U ∈ P.parts, if U.card = m then (0:ℝ) else (U.card:ℝ)) ≤ ζ*(Fintype.card V:ℝ) ∧
          irregularMass G P ε < ε := by
  obtain ⟨N,K,hReg⟩ := exists_side_equitable_directed_regular_partition.{u} ε ζ hε hζ hζ₁ k
  refine ⟨max N 1,K,?_⟩
  intro V _ G a hN
  obtain ⟨m,P,hm,hOrder,hCount,hParts,hRem,hMass⟩ := hReg G a ((le_max_left N 1).trans hN)
  have hHalf : (∑ U ∈ P.parts, if U.card = m then (0:ℝ) else (U.card:ℝ)) ≤
      (Fintype.card V:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_right hζ₁ (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    linarith only [hRem,h]
  obtain ⟨f,hLow,_,hCell,hExc⟩ := equitable_partition_cluster_map P m k hm hOrder hHalf
  let I := P.parts.filter (fun U => U.card = m)
  have hMem (i : I) : i.val ∈ P.parts := (mem_filter.mp i.prop).1
  choose v hv using fun i : I => P.nonempty_of_mem_parts (hMem i)
  refine ⟨m,P,f,fun i => a (v i),hm,hOrder,hLow,hCount,hCell,?_,hExc.trans_le hRem,
    fun U hU => (hParts U hU).2,hRem,hMass⟩
  intro x i hxi
  have hx := (mem_cluster f i x).mpr hxi
  rw [(hCell i).1] at hx
  exact (hParts i.val (hMem i)).1 x hx (v i) (hv i)

/-- The total deletion budget for a pure side-respecting partition. -/
theorem exists_side_regular_cluster_map
    (ε ζ d : ℝ) (hε : 0 < ε) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1/2) (hd : 0 ≤ d) (k : ℕ) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (G : Digraph V) (a : V → Bool),
      N ≤ Fintype.card V →
      ∃ (m : ℕ) (P : Finpartition (univ : Finset V)),
        let I := P.parts.filter (fun U => U.card = m)
        ∃ (f : V → Option I) (p : I → Bool),
          0 < m ∧ 2*k*m ≤ Fintype.card V ∧ k ≤ I.card ∧ P.parts.card ≤ K ∧
          (∀ i, cluster f i = i.val ∧ (cluster f i).card = m) ∧
          (∀ v i, f v = some i → a v = p i) ∧
          ((exceptional f).card:ℝ) ≤ ζ*(Fintype.card V:ℝ) ∧
          let H := restrictPairs G f (regularReduced G f ε d)
          (total (G \ H):ℝ) ≤ (2*ζ+ε+d)*(Fintype.card V:ℝ)^2+(m:ℝ)*(Fintype.card V:ℝ) := by
  obtain ⟨N,K,hData⟩ := exists_side_regular_cluster_data.{u} ε ζ hε hζ hζ₁ k
  refine ⟨max N 1,K,?_⟩
  intro V _ G a hN
  obtain ⟨m,P,f,p,hm,hSize,hLow,hCount,hCells,hSide,hE,hParts,hRem,hIrr⟩ :=
    hData G a ((le_max_left N 1).trans hN)
  have hPos : 0 < Fintype.card V := (le_max_right N 1).trans hN
  exact ⟨m,P,f,p,hm,hSize,hLow,hCount,hCells,hSide,hE,
    equitable_pure_deletion_bound G P m ε ζ d hPos hd hParts hRem hIrr.le f (fun i => (hCells i).1)⟩

/-- Separate the low-density deletions from the budget that pays for
exceptional vertices. The density threshold enters only the per-vertex
loss, while the remaining total loss depends on regularity and rounding. -/
theorem exists_separated_side_regular_cluster_map
    (ε ζ d : ℝ) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hζ : 0 < ζ) (hζHalf : ζ ≤ 1/2) (hd : 0 ≤ d) (k : ℕ) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (G : Digraph V) (a : V → Bool),
      N ≤ Fintype.card V →
      ∃ (m : ℕ) (P : Finpartition (univ : Finset V)),
        let I := P.parts.filter (fun U => U.card = m)
        ∃ (f : V → Option I) (p : I → Bool),
          0 < m ∧ 2*k*m ≤ Fintype.card V ∧ k ≤ I.card ∧ P.parts.card ≤ K ∧
          (∀ i, cluster f i = i.val ∧ (cluster f i).card = m) ∧
          (∀ v i, f v = some i → a v = p i) ∧
          ((exceptional f).card:ℝ) ≤ ζ*(Fintype.card V:ℝ) ∧
          let B := typicalLowArcs G f ε d
          let D := G \ B
          let H := restrictPairs G f (regularReduced G f ε d)
          H ≤ D ∧ (total (D \ H):ℝ) ≤ (2*ζ+3*ε)*(Fintype.card V:ℝ)^2+(m:ℝ)*(Fintype.card V:ℝ) ∧
          ∀ v, (inDegree B v:ℝ) ≤ (d+ε)*(Fintype.card V:ℝ) ∧
            (outDegree B v:ℝ) ≤ (d+ε)*(Fintype.card V:ℝ) := by
  obtain ⟨N,K,hData⟩ := exists_side_regular_cluster_data.{u} ε ζ hε hζ hζHalf k
  refine ⟨max N 1,K,?_⟩
  intro V _ G a hN
  obtain ⟨m,P,f,p,hm,hSize,hLow,hCount,hCells,hSide,hE,hParts,hRem,hIrr⟩ :=
    hData G a ((le_max_left N 1).trans hN)
  have hPos : 0 < Fintype.card V := (le_max_right N 1).trans hN
  let B := typicalLowArcs G f ε d
  let D := G \ B
  have hTotal := equitable_pure_deletion_bound_of_low_pairs G D P m ε ζ d (2*ε)
    (fun _ _ h => h.1) hPos (by positivity) hParts hRem hIrr.le f (fun i => (hCells i).1) (by
      intro i j hij hReg hLow
      have hCell z : (cluster f z).Nonempty := card_pos.mp (by rw [(hCells z).2]; exact hm)
      exact typicalLowArcs_remaining_pair G f ε d i j hij (hCell i) (hCell j) hε hεOne hReg hLow)
  refine ⟨m,P,f,p,hm,hSize,hLow,hCount,hCells,hSide,hE,
    regularPure_le_after_typicalLowArcs G f ε d,?_,typicalLowArcs_semidegrees G f ε d (by positivity)⟩
  linarith only [hTotal]

end OverfullWork.ChenShan
