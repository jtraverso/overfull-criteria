module

public import OverfullWork.ChenShanBoundaryCutWeights
public import OverfullWork.SimpleColouringBridge

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- The degree and odd-cut inequalities for the perfect-matching face,
with unordered pairs carrying aggregate mass across parallel copies. -/
structure FractionalPerfectMatching (x : Sym2 V → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  loopless : ∀ e, e.IsDiag → x e = 0
  degree : ∀ v, ∑ w, x s(v,w) = 1
  odd_cut : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ v ∈ S, ∑ w ∈ Sᶜ, x s(v,w)

/-- A regular multigraph satisfying the odd-cut constraints gives
the fractional vector used in the application of Edmonds's theorem. -/
theorem uniform_fractionalPerfectMatching (G : MultiGraph V) (k : ℕ)
    (hk : 0 < k) (hReg : G.IsRegularOfDegree k)
    (hCut : ∀ S : Finset V, Odd S.card → k ≤ G.cutSize S) :
    FractionalPerfectMatching (fun e => (G.mult e:ℝ)/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨fun _ => by positivity,fun e he => by rw [G.loopless e he,Nat.cast_zero,zero_div],?_,?_⟩
  · intro v
    rw [← sum_div,← Nat.cast_sum,← G.degree_eq_sum_mult,hReg v,div_self hk'.ne']
  · intro S hOdd
    simp only [← sum_div,← Nat.cast_sum]
    change 1 ≤ (G.cutSize S:ℝ) / k
    exact (le_div_iff₀ hk').mpr (by simpa only [one_mul] using
      (show (k:ℝ) ≤ G.cutSize S by exact_mod_cast hCut S hOdd))

/-- Sum edge marginals over the incidences of a vertex. This
retains the degree exactly, with every parallel copy counted. -/
theorem matching_marginals_give_degree_sum
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e)
    (v : V) :
    (∑ i, w i * ((M i).degree v:ℝ)) = G.degree v := by
  have hLocal (i : I) : w i * ((M i).degree v:ℝ) =
      ∑ e ∈ (univ : Finset (Sym2 V)).filter (fun e => v ∈ e),
        if e ∈ (M i).edgeFinset then w i else 0 := by
    rw [← card_incidenceFinset_eq_degree,← sum_filter]
    have hEq : ((univ : Finset (Sym2 V)).filter (fun e => v ∈ e)).filter
        (fun e => e ∈ (M i).edgeFinset) = (M i).incidenceFinset v := by
      rw [incidenceFinset_eq_filter]
      ext e
      simp [and_comm]
    rw [hEq,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [hLocal]
  rw [sum_comm]
  simp_rw [hMarg]
  rw [← Nat.cast_sum]
  rfl

/-- In a scaled matching law of total weight `k`, saturation at a
vertex forces every matching of positive weight to cover it. -/
theorem positive_matching_covers_full_degree
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ) (k : ℕ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e)
    (hWeight : ∀ i, 0 ≤ w i) (hTotal : ∑ i, w i = k)
    (hMatch : ∀ i v, (M i).degree v ≤ 1)
    (i : I) (hi : 0 < w i) (v : V) (hv : G.degree v = k) :
    (M i).degree v = 1 := by
  have hMul (j : I) : w j * ((M j).degree v:ℝ) ≤ w j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show ((M j).degree v:ℝ) ≤ 1 by exact_mod_cast hMatch j v) (hWeight j)
  have hs : (∑ j, w j * ((M j).degree v:ℝ)) = ∑ j, w j := by
    rw [matching_marginals_give_degree_sum G M w hMarg v,hv,hTotal]
  have he := (sum_eq_sum_iff_of_le (fun j _ => hMul j)).mp hs i (mem_univ _)
  by_contra hne
  have hz : (M i).degree v = 0 := by have hm := hMatch i v; omega
  simp only [hz,Nat.cast_zero,mul_zero] at he
  exact hi.ne' he.symm

/-- Delete zero-weight matchings from an aggregate scaled law. In the
regular case the remaining family consists of perfect matchings and
has the same multiplicity marginals as the original law. -/
theorem scaled_perfect_matching_support
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ) (k : ℕ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e)
    (hWeight : ∀ i, 0 ≤ w i) (hTotal : ∑ i, w i = k)
    (hMatch : ∀ i v, (M i).degree v ≤ 1) (hReg : G.IsRegularOfDegree k) :
    let S := univ.filter fun i => 0 < w i
    (∀ i : ↥S, ∀ v, ∃! y, (M i.val).Adj v y) ∧
    (∑ i : ↥S, w i.val) = k ∧
    ∀ e : Sym2 V, (∑ i : ↥S, if e ∈ (M i.val).edgeFinset then w i.val else 0) = G.mult e := by
  intro S
  have hZero (i : I) (hi : i ∉ S) : w i = 0 :=
    le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hWeight i)
  refine ⟨?_,?_,?_⟩
  · intro i v
    have hDegree := positive_matching_covers_full_degree G M w k hMarg hWeight hTotal hMatch
      i.val (mem_filter.mp i.property).2 v (hReg v)
    rw [← card_neighborFinset_eq_degree,card_eq_one] at hDegree
    obtain ⟨y,hy⟩ := hDegree
    refine ⟨y,?_,?_⟩
    · have hy' : y ∈ (M i.val).neighborFinset v := by rw [hy]; simp
      simpa only [mem_neighborFinset] using hy'
    · intro z hz
      have hz' : z ∈ (M i.val).neighborFinset v := by simpa only [mem_neighborFinset] using hz
      simpa only [hy,mem_singleton] using hz'
  · rw [← sum_subtype S (fun _ => Iff.rfl),
      sum_subset (subset_univ S) (fun i _ hi => hZero i hi),hTotal]
  · intro e
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun i => if e ∈ (M i).edgeFinset then w i else 0),
      sum_subset (subset_univ S) (fun i _ hi => ?_),hMarg]
    simp [hZero i hi]

/-- Once the uniform vector is decomposed into matchings, scale
the law by the degree and pass to its perfect-matching support. -/
theorem scaled_perfect_matching_marginals_of_uniform_law
    (G : MultiGraph V) (M : I → SimpleGraph V) (p : I → ℝ) (k : ℕ)
    (hk : 0 < k) (hReg : G.IsRegularOfDegree k)
    (hWeight : ∀ i, 0 ≤ p i) (hTotal : ∑ i, p i = 1)
    (hMatch : ∀ i v, (M i).degree v ≤ 1)
    (hMarg : ∀ e : Sym2 V,
      (∑ i, if e ∈ (M i).edgeFinset then p i else 0) = (G.mult e:ℝ)/k) :
    let S := univ.filter (fun i => 0 < p i)
    ∃ w : I → ℝ,
      (∀ i : ↥S, ∀ v, ∃! y, (M i.val).Adj v y) ∧
      (∑ i : ↥S, w i.val) = k ∧
      ∀ e : Sym2 V, (∑ i : ↥S, if e ∈ (M i.val).edgeFinset then w i.val else 0) = G.mult e := by
  intro S
  let w (i : I) := (k:ℝ)*p i
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hScaled (e : Sym2 V) : (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e := by
    calc
      _ = (k:ℝ) * ∑ i, if e ∈ (M i).edgeFinset then p i else 0 := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => by by_cases h : e ∈ (M i).edgeFinset <;> simp [w,h])
      _ = _ := by rw [hMarg]; exact mul_div_cancel₀ _ hk'.ne'
  have hTotal' : (∑ i, w i) = k := by simp only [w,← mul_sum,hTotal,mul_one]
  refine ⟨w,?_⟩
  have hS' : S = univ.filter (fun i => 0 < w i) := by
    dsimp [S]
    ext i
    simp only [mem_filter,mem_univ,true_and,w]
    exact ⟨mul_pos hk',fun hi => pos_of_mul_pos_right hi hk'.le⟩
  rw [hS']
  exact scaled_perfect_matching_support G M w k hScaled
    (fun i => mul_nonneg hk'.le (hWeight i)) hTotal' hMatch hReg

/-- Every perfect matching crosses an odd set at least once. -/
theorem perfect_matching_odd_cut_pos (M : SimpleGraph V)
    (hM : ∀ v, M.degree v = 1) (S : Finset V) (hOdd : Odd S.card) :
    1 ≤ (M.edgeFinset.filter (boundaryCrosses S)).card := by
  let G := ofSimpleGraph M
  have hAt (e : Sym2 V) :
      (∑ _i : Unit, if e ∈ M.edgeFinset then (1:ℝ) else 0) = G.mult e := by
    simp only [Fintype.sum_unique]
    by_cases he : e ∈ M.edgeFinset
    · simp only [he,ite_true]
      have hEdge : e ∈ M.edgeSet := by simpa only [mem_edgeFinset] using he
      simp [G,ofSimpleGraph,hEdge]
    · simp only [he,ite_false]
      have hEdge : e ∉ M.edgeSet := by simpa only [mem_edgeFinset] using he
      simp [G,ofSimpleGraph,hEdge]
  have hCount := matching_marginals_give_cut_sum G (fun _ : Unit => M) (fun _ => 1) hAt S
  simp only [Fintype.sum_unique,one_mul] at hCount
  have hCard : (M.edgeFinset.filter (boundaryCrosses S)).card = G.cutSize S := by exact_mod_cast hCount
  rw [hCard]
  have hReg : G.IsRegularOfDegree 1 := fun v => (degree_ofSimpleGraph M v).trans (hM v)
  have h := G.regular_cut_identity hReg S
  rw [G.twiceInternal_eq,one_mul] at h
  obtain ⟨n,hn⟩ := hOdd
  omega

/-- In the support of a normalized perfect-matching law, every
matching of positive weight crosses a tight odd cut in one edge. -/
theorem positive_perfect_matching_crosses_tight_cut_once
    (G : MultiGraph V) (M : I → SimpleGraph V) (w : I → ℝ) (k : ℕ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then w i else 0) = G.mult e)
    (hWeight : ∀ i, 0 ≤ w i) (hTotal : ∑ i, w i = k)
    (hPerfect : ∀ i, 0 < w i → ∀ v, (M i).degree v = 1)
    (S : Finset V) (hOdd : Odd S.card) (hTight : G.cutSize S = k)
    (i : I) (hi : 0 < w i) :
    ((M i).edgeFinset.filter (boundaryCrosses S)).card = 1 := by
  let c (j : I) := ((M j).edgeFinset.filter (boundaryCrosses S)).card
  have hLower (j : I) : w j ≤ w j * (c j:ℝ) := by
    by_cases h : 0 < w j
    · have hj : (1:ℝ) ≤ c j := by
        exact_mod_cast perfect_matching_odd_cut_pos (M j) (hPerfect j h) S hOdd
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj (hWeight j)
    · have hz : w j = 0 := le_antisymm (le_of_not_gt h) (hWeight j)
      simp [hz]
  have hs : (∑ j, w j) = ∑ j, w j * (c j:ℝ) := by
    rw [matching_marginals_give_cut_sum G M w hMarg S,hTight,hTotal]
  have he := (sum_eq_sum_iff_of_le (fun j _ => hLower j)).mp hs i (mem_univ _)
  exact_mod_cast mul_left_cancel₀ hi.ne' (by simpa only [mul_one] using he.symm :
    w i * (c i:ℝ) = w i * 1)

end OverfullWork.ChenShan
