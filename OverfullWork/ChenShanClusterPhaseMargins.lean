module

public import OverfullWork.ChenShanLemma523Adaptive
public import OverfullWork.ChenShanClusterPhaseRun

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies KLOS
open scoped Classical

variable {V I J : Type*} [Fintype V] [Fintype I]

/-- In the simple graph model, a restricted multiplicity sum counts
the same neighbours as the corresponding filter. -/
private theorem cluster_boundary_incidence_eq (G : SimpleGraph V) (label : V → Option J) (v : V) :
    (∑ w ∈ univ.filter (fun w => label w ≠ label v), (ofSimpleGraph G).mult s(v,w)) =
      ((G.neighborFinset v).filter (fun w => label w ≠ label v)).card := by
  let T := univ.filter (fun w => label w ≠ label v)
  have hFilter : (G.neighborFinset v).filter (fun w => label w ≠ label v) = T.filter (G.Adj v) := by
    ext w
    simp [T,and_comm]
  rw [hFilter,card_eq_sum_ones]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro w _
  simp only [ofSimpleGraph,mem_edgeSet]

/-- At an unmarked vertex, its boundary consists of edges to marked
vertices and edges to another unmarked group. -/
theorem cluster_boundary_incidence_le_interdegree_add_marks
    (G : SimpleGraph V) (label : V → Option J) (v : V) (hv : label v ≠ none) :
    (∑ w ∈ univ.filter (fun w => label w ≠ label v), (ofSimpleGraph G).mult s(v,w)) ≤
      (clusterIntergraph G label).degree v + (univ.filter (fun w => label w = none)).card := by
  rw [cluster_boundary_incidence_eq,← card_neighborFinset_eq_degree]
  have hSub : (G.neighborFinset v).filter (fun w => label w ≠ label v) ⊆
      (clusterIntergraph G label).neighborFinset v ∪ univ.filter (fun w => label w = none) := by
    intro w hw
    obtain ⟨he,hDiff⟩ := mem_filter.mp hw
    by_cases hMark : label w = none
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hMark⟩)
    · exact mem_union_left _ ((mem_neighborFinset _ _ _).mpr
        ⟨(mem_neighborFinset G _ _).mp he,hv,hMark,hDiff.symm⟩)
  exact (card_le_card hSub).trans (card_union_le _ _)

/-- The paper's threshold for unmarked exceptional vertices and the
core exterior degree bound imply the boundary margin in Lemma 5.23. -/
theorem cluster_boundary_margin_of_phase_budgets
    (G : SimpleGraph V) (U : I → Finset V) (label : V → Option J) (index : I → J)
    (k₀ h a t₀ : ℕ) (hReserve : k₀ ≤ 256 * h)
    (ha : 20 * a ≤ h) (ht₀ : 40 * t₀ ≤ h)
    (hMark : (univ.filter (fun w => label w = none)).card ≤ t₀)
    (hGroup : ∀ i v, v ∈ U i → label v = some (index i))
    (hCore : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (hExceptional : ∀ v, label v ≠ none → (∀ i, v ∉ U i) →
      1024000 * (clusterIntergraph G label).degree v ≤ k₀) :
    ∀ v, label v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => label w ≠ label v), (ofSimpleGraph G).mult s(v,w)) ≤ h := by
  intro v hv
  by_cases hIn : ∃ i, v ∈ U i
  · obtain ⟨i,hi⟩ := hIn
    rw [cluster_boundary_incidence_eq]
    have hSub : (G.neighborFinset v).filter (fun w => label w ≠ label v) ⊆ G.neighborFinset v \ U i := by
      intro w hw
      obtain ⟨hg,hn⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨hg,fun hiw => hn ((hGroup i w hiw).trans (hGroup i v hi).symm)⟩
    exact (Nat.mul_le_mul_left 20 ((card_le_card hSub).trans (hCore i v hi))).trans ha
  · have hDeg := hExceptional v hv (fun i hi => hIn ⟨i,hi⟩)
    have hCount := cluster_boundary_incidence_le_interdegree_add_marks G label v hv
    omega

/-- The lower bound on the ambient order in Proposition 5.24
supplies the sampling and separation thresholds throughout all
four phases. -/
theorem cluster_phase_natural_margins (k₀ h a t t₀ : ℕ)
    (hReserve : k₀ ≤ 256 * h)
    (hSampling : 256 * (44 * 2^(t₀ + 4)) < k₀)
    (hMarks : 10240 * t₀ ≤ k₀) (hError : 5120 * a ≤ k₀)
    (hCut : 2560 * (2 * (t + t₀ + 4096 * (t₀ + 6) + 30)) ≤ k₀) :
    44 * 2^(t₀ + 4) < h ∧ 10 * a ≤ h - 1 ∧ 20 * a ≤ h ∧ 40 * t₀ ≤ h ∧
      10 * (2 * (t + t₀ + 4096 * (t₀ + 6) + 30)) ≤ h := by
  have hp : 0 < (2 : ℕ) ^ (t₀ + 4) := by positivity
  omega

/-- A linear core order bound and a fixed lower bound on the
retained degree give the two geometric cut thresholds in
Lemma 5.23, uniformly over the current degree. -/
theorem cluster_phase_real_margins (n k₀ h b m : ℕ)
    (κ β ν τ : ℝ) (hβ : 0 < β) (hν : 0 < ν)
    (hκ : κ * n ≤ k₀) (hReserve : k₀ ≤ 256 * h)
    (hh : 2 ≤ h) (hUpper : h ≤ n) (hb : b ≤ h)
    (hCoreLower : β * n ≤ m) (hCoreUpper : m ≤ n)
    (hRange : 5120 * τ ≤ κ) (hτ : 0 ≤ τ)
    (hOrder : 2 * (n : ℝ) < (ν / 2 * (β * n))^2) :
    τ * m ≤ ((h - 1 : ℕ) : ℝ) / 10 ∧ (h : ℝ) + b < (ν / 2 * m)^2 := by
  have hD : (k₀ : ℝ) ≤ 256 * h := by exact_mod_cast hReserve
  have hm : (m : ℝ) ≤ n := by exact_mod_cast hCoreUpper
  have hH : (h : ℝ) ≤ n := by exact_mod_cast hUpper
  have hb' : (b : ℝ) ≤ h := by exact_mod_cast hb
  have hHalf : (h : ℝ) ≤ 2 * ((h - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show h ≤ 2 * (h - 1) by omega)
  refine ⟨?_,?_⟩
  · have hmn := mul_le_mul_of_nonneg_left hm hτ
    have hκn := mul_le_mul_of_nonneg_right hRange (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hmn,hκn,hκ,hD,hHalf]
  · have hSquare := pow_le_pow_left₀ (show 0 ≤ ν / 2 * (β * (n : ℝ)) from by positivity)
      (mul_le_mul_of_nonneg_left hCoreLower (show 0 ≤ ν / 2 by positivity)) 2
    linarith only [hH,hb',hOrder,hSquare]

/-- The degree bound of a nonempty core also verifies its order
margin for the auxiliary cliquified matching. -/
theorem cluster_phase_core_order_margin (Q : SimpleGraph V) [Nonempty V]
    (h a t t₀ : ℕ)
    (hMin : ∀ v, h - a ≤ Q.degree v) (ha : 20 * a ≤ h)
    (hb : 10 * (2 * (t + t₀ + 4096 * (t₀ + 6) + 30)) ≤ h) :
    2 * t + 4 + 2 * (4096 * (t₀ + 6)) < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hD := Q.degree_lt_card_verts v
  have hM := hMin v
  omega

end OverfullWork.ChenShan
