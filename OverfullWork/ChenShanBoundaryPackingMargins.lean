module

public import OverfullWork.ChenShanBoundaryPerfectPacking
public import OverfullWork.MultigraphPartition

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- The degree of a core's simple support counts each supported pair
once and is bounded by the internal degree with multiplicities. -/
theorem boundary_core_support_degree_le_degreeInto (G : MultiGraph V) (S : Finset V) (v : ↥S) :
    (G.supportGraph.induce (S : Set V)).degree v ≤ G.degreeInto S v.val := by
  let P := G.supportGraph.induce (S : Set V)
  have hCard : P.degree v = (univ.filter (fun w : ↥S => P.Adj v w)).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [mem_neighborFinset]
  change P.degree v ≤ _
  rw [hCard,card_filter,MultiGraph.degreeInto,← sum_coe_sort S (fun w => G.mult s(v.val,w))]
  apply sum_le_sum
  intro w _
  split
  · rename_i h
    exact (show 0 < G.mult s(v.val,w.val) from h)
  · exact Nat.zero_le _

/-- A simple spanning subgraph of minimum degree at least `k-a`
controls both the core-support degree and the exterior incidence.
Internal parallel copies are permitted. -/
theorem boundary_core_support_degree_and_exterior (G : MultiGraph V) (S : Finset V)
    (k a : ℕ) (hReg : G.IsRegularOfDegree k)
    (Q : SimpleGraph ↥S) (hQ : Q ≤ G.supportGraph.induce (S : Set V))
    (hMin : ∀ v, k - a ≤ Q.degree v) (v : ↥S) :
    |((G.supportGraph.induce (S : Set V)).degree v : ℝ) - k| ≤ a ∧
      crossingIncidence G S v.val ≤ a := by
  let P := G.supportGraph.induce (S : Set V)
  have hLo : k - a ≤ P.degree v := (hMin v).trans (degree_le_of_le hQ)
  have hInto : P.degree v ≤ G.degreeInto S v.val := boundary_core_support_degree_le_degreeInto G S v
  have hD : G.degreeInto S v.val + crossingIncidence G S v.val = k := by
    have hv := v.property
    rw [crossingIncidence,ite_eq_left hv,← MultiGraph.degreeInto,
      MultiGraph.degreeInto_add_compl,hReg]
  have hHi : P.degree v ≤ k := by omega
  have hErr : k ≤ P.degree v + a := by omega
  refine ⟨?_,by omega⟩
  change |(P.degree v : ℝ) - k| ≤ a
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hHi))]
  have h : (k : ℝ) ≤ (P.degree v : ℝ) + a := by exact_mod_cast hErr
  linarith

/-- Enlarging the simple spanning graph preserves robust expansion at
the same parameters. -/
theorem boundary_core_expands_of_le {W : Type*} [Fintype W] [DecidableEq W]
    (P Q : SimpleGraph W) [DecidableRel P.Adj] [DecidableRel Q.Adj]
    (hPQ : P ≤ Q) {ν τ : ℝ} {U : Finset W} (hP : ExpandsInside P ν τ U) :
    ExpandsInside Q ν τ U := by
  intro X hX hLo hHi
  have hSub : robustNeighbourhoodIn P ν U X ⊆ robustNeighbourhoodIn Q ν U X := by
    intro v hv
    obtain ⟨hvU,hvP⟩ := mem_filter.mp hv
    apply mem_filter.mpr
    refine ⟨hvU,hvP.trans ?_⟩
    have hMono : neighboursIn P X v ≤ neighboursIn Q X v := by
      rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
      exact card_le_card (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,hPQ (mem_filter.mp hw).2⟩)
    exact_mod_cast hMono
  exact (hP X hX hLo hHi).trans (by exact_mod_cast card_le_card hSub)

theorem boundary_color_card_eq_sum {Z : Type*} [Fintype Z] (count : BoundaryPattern Z → ℕ) :
    Fintype.card (BoundaryColor count) = ∑ p, count p := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- The distinguished pattern's reserved integer mass pays for the
fixed degree margin of simultaneous completion. -/
theorem boundary_reserved_mass_le_palette_margin (c : ℝ) (k : ℕ) (mass : ℝ)
    (hLarge : 6 ≤ c * k) (hMass : c * k ≤ mass) :
    c * k / 3 ≤ (⌊mass / 2⌋₊ : ℝ) := by
  have hFloor : mass / 2 < (⌊mass / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem boundary_packing_palette_margin {Z : Type*} [Fintype Z]
    (count : BoundaryPattern Z → ℕ) (k r₀ m : ℕ) (α c : ℝ) (hc : 0 ≤ c)
    (hDensity : α * m ≤ k) (hReserved : c * k / 3 ≤ r₀)
    (hCount : r₀ + (∑ p, count p) ≤ k) :
    (Fintype.card (BoundaryColor count) : ℝ) ≤ k - (c * α / 3) * m := by
  rw [boundary_color_card_eq_sum]
  have hk : (r₀ : ℝ) + ((∑ p, count p) : ℝ) ≤ k := by exact_mod_cast hCount
  have hm : (c * α / 3) * m ≤ c * k / 3 := by
    have h := mul_le_mul_of_nonneg_left hDensity hc
    calc
      _ = c * (α * m) / 3 := by ring
      _ ≤ _ := by linarith
  rw [Nat.cast_sum]
  linarith only [hk,hReserved,hm]

end OverfullWork.ChenShan
