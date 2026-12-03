module

public import OverfullWork.ChenShanOrdinaryPatternCompression

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V I J Z : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype Z]

/-- The total demand of all patterns requesting a bundle is bounded
by the size of the bundle. -/
theorem ordinary_boundary_pattern_demand_le_bundle_card
    (pattern : J → OrdinaryBoundaryPattern I Z) (weight : J → ℝ)
    (G : SimpleGraph V) (M : J → SimpleGraph V)
    (hw : ∀ j, 0 ≤ weight j)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then weight j else 0) = (ofSimpleGraph G).mult e)
    (uses : OrdinaryBoundaryPattern I Z → Prop) (B : Finset (Sym2 V))
    (hWitness : ∀ j, uses (pattern j) → ∃ e ∈ B, e ∈ (M j).edgeFinset) :
    (∑ p, if uses p then ordinaryBoundaryPatternWeight pattern weight p else 0) ≤ B.card := by
  have hPoint (j : J) : (if uses (pattern j) then weight j else 0) ≤
      ∑ e ∈ B, if e ∈ (M j).edgeFinset then weight j else 0 := by
    have hNonneg (e : Sym2 V) : 0 ≤ (if e ∈ (M j).edgeFinset then weight j else 0) := by
      split <;> first | exact hw j | exact le_rfl
    by_cases hj : uses (pattern j)
    · obtain ⟨e,he,hM⟩ := hWitness j hj
      simpa only [ite_eq_left hj,ite_eq_left hM] using single_le_sum (fun e _ => hNonneg e) he
    · rw [ite_eq_right hj]
      exact sum_nonneg (fun e _ => hNonneg e)
  have hWeight := ordinary_boundary_pattern_weighted_statistic pattern weight
    (fun p => if uses p then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at hWeight
  rw [hWeight]
  calc
    _ ≤ ∑ j, ∑ e ∈ B, if e ∈ (M j).edgeFinset then weight j else 0 :=
      sum_le_sum (fun j _ => hPoint j)
    _ = ∑ e ∈ B, ((ofSimpleGraph G).mult e : ℝ) := by rw [sum_comm]; simp only [hMarg]
    _ ≤ ∑ _e ∈ B, (1 : ℝ) := by
      apply sum_le_sum
      intro e _
      change ((if e ∈ G.edgeSet then 1 else 0 : ℕ) : ℝ) ≤ 1
      split <;> norm_num
    _ = _ := by simp

/-- A bundle requested by a fixed pattern has capacity at least its
weight if each realizing matching supplies a witness in the bundle. -/
theorem ordinary_boundary_pattern_weight_le_bundle_card
    (pattern : J → OrdinaryBoundaryPattern I Z) (weight : J → ℝ)
    (G : SimpleGraph V) (M : J → SimpleGraph V)
    (hw : ∀ j, 0 ≤ weight j)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then weight j else 0) = (ofSimpleGraph G).mult e)
    (p : OrdinaryBoundaryPattern I Z) (B : Finset (Sym2 V))
    (hWitness : ∀ j, pattern j = p → ∃ e ∈ B, e ∈ (M j).edgeFinset) :
    ordinaryBoundaryPatternWeight pattern weight p ≤ B.card := by
  simpa only [sum_ite_eq',mem_univ,ite_true] using
    ordinary_boundary_pattern_demand_le_bundle_card pattern weight G M hw hMarg (· = p) B hWitness

/-- Positive support of the scaled perfect-matching law lies in the
original simple graph. -/
theorem ordinary_pattern_support_le (G : SimpleGraph V) (M : J → SimpleGraph V) (w : J → ℝ)
    (hw : ∀ j, 0 < w j)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then w j else 0) = (ofSimpleGraph G).mult e)
    (j : J) : M j ≤ G := by
  intro x y hxy
  have he : s(x,y) ∈ (M j).edgeFinset := mem_edgeFinset.mpr hxy
  have h := single_le_sum (f := fun i => if s(x,y) ∈ (M i).edgeFinset then w i else 0)
    (fun i _ => by split <;> first | exact (hw i).le | exact le_rfl) (mem_univ j)
  rw [hMarg,ite_eq_left he] at h
  by_contra hn
  have hMult : (ofSimpleGraph G).mult s(x,y) = 0 := by simp [ofSimpleGraph,mem_edgeSet,hn]
  rw [hMult,Nat.cast_zero] at h
  exact (not_lt_of_ge h) (hw j)

/-- Every exceptional vertex in the frequent pattern has at least its
reserved degree in the assigned original core. -/
theorem ordinary_boundary_pattern_assignment_capacity [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (M : J → SimpleGraph V)
    (C : ∀ j, CompressedOrdinaryMatching (M j) U) (w : J → ℝ)
    (hw : ∀ j, 0 < w j) (hPerfect : ∀ j v, ∃! x, (M j).Adj v x)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then w j else 0) = (ofSimpleGraph G).mult e)
    (p : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (r₀ : ℕ)
    (hEmpty : p.internalPairs = ∅)
    (hReserve : (r₀ : ℝ) ≤ ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p) :
    ∀ v : ↥((univ.biUnion U)ᶜ : Finset V),
      r₀ ≤ (G.neighborFinset v.val ∩ U (p.assignedCore v)).card := by
  intro v
  let B := (G.neighborFinset v.val ∩ U (p.assignedCore v)).map (Sym2.mkEmbedding v.val)
  have hWitness (j : J) (hj : (C j).pattern = p) : ∃ e ∈ B, e ∈ (M j).edgeFinset := by
    have hNoPair : (C j).pattern.internalPairs = ∅ := hj.symm ▸ hEmpty
    obtain ⟨u,hu,hAdj⟩ := (C j).exception_in_assigned_core (hPerfect j) v
      ((C j).internal_pairs_empty_implies_exception_outside hNoPair v)
    have hG := ordinary_pattern_support_le G M w hw hMarg j hAdj
    have hu' : u ∈ U (p.assignedCore v) := hj ▸ hu
    exact ⟨s(v.val,u),mem_map.mpr ⟨u,mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr hG,hu'⟩,rfl⟩,
      mem_edgeFinset.mpr hAdj⟩
  have h := hReserve.trans (ordinary_boundary_pattern_weight_le_bundle_card
    (fun j => (C j).pattern) w G M (fun j => (hw j).le) hMarg p B hWitness)
  rw [show B.card = (G.neighborFinset v.val ∩ U (p.assignedCore v)).card from by simp [B]] at h
  exact_mod_cast h

/-- The available physical edges for one pair of joined ordinary cores. -/
noncomputable def ordinaryJoiningBundle [Nonempty I] (G : SimpleGraph V) (U : I → Finset V)
    (pair : Sym2 I) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∈ univ.biUnion U) ∧
    Sym2.map (ordinaryQuotient U).part e = pair)

/-- Every joining pair of the frequent forest retains the required
capacity in the original graph. -/
theorem ordinary_boundary_pattern_joining_capacity [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (M : J → SimpleGraph V)
    (C : ∀ j, CompressedOrdinaryMatching (M j) U) (w : J → ℝ)
    (hw : ∀ j, 0 < w j)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then w j else 0) = (ofSimpleGraph G).mult e)
    (p : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V)) (r₀ : ℕ)
    (hReserve : (r₀ : ℝ) ≤ ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p) :
    ∀ pair ∈ p.joiningPairs, r₀ ≤ (ordinaryJoiningBundle G U pair.val).card := by
  intro pair hp
  let B := ordinaryJoiningBundle G U pair.val
  have hWitness (j : J) (hj : (C j).pattern = p) : ∃ e ∈ B, e ∈ (M j).edgeFinset := by
    have hp' : pair ∈ (C j).pattern.joiningPairs := hj.symm ▸ hp
    obtain ⟨copy,⟨hCopy,hPair⟩,_⟩ := (C j).joining_pair_unique_copy pair hp'
    have hNoFixed : copy ∉ ordinaryBoundaryFixedCopies (M j) U := (mem_sdiff.mp hCopy).2
    have heM : copy.1 ∈ (M j).edgeSet := by
      by_contra he
      have h := copy.2.isLt
      change copy.2.val < (ofSimpleGraph (M j)).mult copy.1 at h
      simp [ofSimpleGraph,he] at h
    refine ⟨copy.1,mem_filter.mpr ⟨edgeFinset_mono (ordinary_pattern_support_le G M w hw hMarg j)
      (mem_edgeFinset.mpr heM),?_,?_⟩,mem_edgeFinset.mpr heM⟩
    · intro v hv
      by_contra hn
      apply hNoFixed
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← endpoints_eq copy.1,Sym2.mem_iff] at hv
      exact hv.elim (fun he => Or.inl (he ▸ mem_compl.mpr hn)) (fun he => Or.inr (he ▸ mem_compl.mpr hn))
    · rw [← endpoints_eq copy.1,Sym2.map_mk]
      exact hPair
  have h := hReserve.trans (ordinary_boundary_pattern_weight_le_bundle_card
    (fun j => (C j).pattern) w G M (fun j => (hw j).le) hMarg p B hWitness)
  exact_mod_cast h

omit [Fintype V] [Fintype J] in
/-- Reserving mass for a pattern preserves its weighted cut demand
after the selected colors are removed. This is the numerical
comparison used for the joining forest in (5.23). -/
theorem ordinary_reserved_pattern_residual_cut (weight : OrdinaryBoundaryPattern I Z → ℝ)
    (p₀ : OrdinaryBoundaryPattern I Z) (r₀ : ℕ)
    (count : OrdinaryBoundaryPattern I Z → ℕ) (cross : OrdinaryBoundaryPattern I Z → ℕ)
    (cut : ℝ)
    (hCount : ∀ p, (count p : ℝ) ≤ unreservedPatternWeight weight p₀ r₀ p)
    (hCut : (∑ p, weight p * cross p) ≤ cut) :
    (r₀ : ℝ) * cross p₀ ≤ cut - ∑ p, (count p : ℝ) * cross p := by
  have hSelected : (∑ p, (count p : ℝ) * cross p) ≤
      ∑ p, unreservedPatternWeight weight p₀ r₀ p * cross p :=
    sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hCount p) (Nat.cast_nonneg _))
  have hSplit : (∑ p, unreservedPatternWeight weight p₀ r₀ p * cross p) =
      (∑ p, weight p * cross p) - (r₀ : ℝ) * cross p₀ := by
    simp only [unreservedPatternWeight,sub_mul,sum_sub_distrib]
    congr 1
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [hSplit] at hSelected
  linarith only [hSelected,hCut]

end OverfullWork.ChenShan
