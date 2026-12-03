module

public import OverfullWork.ChenShanClusterReplacement

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V J : Type*} [Fintype V]

/-- Divide the protected boundary into the edges incident to marked
vertices and the edges joining two unmarked clusters. -/
theorem sampled_cluster_boundary_edgeFinset_card_le (G : SimpleGraph V) (group : V → Option J)
    (h k₀ t₀ : ℕ) (hDegree : ∀ v, G.degree v = h) (hhk : h ≤ k₀)
    (hMarks : (univ.filter fun v => group v = none).card ≤ t₀)
    (hInter : (G.edgeFinset.filter fun e =>
      group (endpoints e).1 ≠ none ∧ group (endpoints e).2 ≠ none ∧
        group (endpoints e).1 ≠ group (endpoints e).2).card ≤ 6 * k₀) :
    (sampledClusterBoundary G group).edgeFinset.card ≤ (t₀ + 6) * k₀ := by
  let P := univ.filter (fun v => group v = none)
  let A := P.biUnion (fun v => G.incidenceFinset v)
  let B := G.edgeFinset.filter (fun e =>
    group (endpoints e).1 ≠ none ∧ group (endpoints e).2 ≠ none ∧
      group (endpoints e).1 ≠ group (endpoints e).2)
  have hSub : (sampledClusterBoundary G group).edgeFinset ⊆ A ∪ B := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hh : (sampledClusterBoundary G group).Adj x y :=
        (mem_edgeSet (G := sampledClusterBoundary G group)).mp (mem_edgeFinset.mp he)
      have hEdge : s(x,y) ∈ G.edgeSet := (mem_edgeSet (G := G)).mpr hh.1
      by_cases hx : group x = none
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,by simp [P,hx],mem_incidenceFinset.mpr ⟨hEdge,by simp⟩⟩)
      by_cases hy : group y = none
      · exact mem_union_left _ (mem_biUnion.mpr ⟨y,by simp [P,hy],mem_incidenceFinset.mpr ⟨hEdge,by simp⟩⟩)
      have hb := (cluster_boundary_pair_endpoints group x y).mpr hh.2
      have hEnd (v : V) (hmem : v ∈ s(x,y)) : group v ≠ none :=
        (Sym2.mem_iff.mp hmem).elim (fun hv => hv.symm ▸ hx) (fun hv => hv.symm ▸ hy)
      have he1 : group (endpoints s(x,y)).1 ≠ none := hEnd _
        (Eq.mp (congrArg (fun e : Sym2 V => (endpoints s(x,y)).1 ∈ e) (endpoints_eq s(x,y))) (by simp))
      have he2 : group (endpoints s(x,y)).2 ≠ none := hEnd _
        (Eq.mp (congrArg (fun e : Sym2 V => (endpoints s(x,y)).2 ∈ e) (endpoints_eq s(x,y))) (by simp))
      have hne := hb.resolve_left he1 |>.resolve_left he2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_edgeFinset.mpr hEdge,he1,he2,hne⟩)
  have hA : A.card ≤ t₀ * k₀ := calc
    _ ≤ ∑ v ∈ P, (G.incidenceFinset v).card := card_biUnion_le
    _ = P.card * h := by simp [card_incidenceFinset_eq_degree,hDegree]
    _ ≤ _ := Nat.mul_le_mul hMarks hhk
  rw [add_mul]
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add hA hInter))

/-- The numerical choices in (5.21) make both bad events smaller
than the probability budget for the sampling step of Lemma 5.23. -/
theorem exists_cluster_sample_with_paper_budget [Fintype J]
    (G : SimpleGraph V) (group : V → Option J) (h k₀ t₀ : ℕ)
    (hLarge : 44 * 2^(t₀ + 4) < h) (hhk : h ≤ k₀) (hReserve : k₀ ≤ 1024 * h)
    (hGroups : Fintype.card J ≤ 4) (hDegree : (ofSimpleGraph G).IsRegularOfDegree h)
    (hNo : (ofSimpleGraph G).NoOddOverfull h)
    (hMarks : (univ.filter fun v => group v = none).card ≤ t₀)
    (hInter : (G.edgeFinset.filter fun e =>
      group (endpoints e).1 ≠ none ∧ group (endpoints e).2 ≠ none ∧
        group (endpoints e).1 ≠ group (endpoints e).2).card ≤ 6 * k₀) :
    ∃ M : SimpleGraph V, (∀ v, ∃! w, M.Adj v w) ∧ M ≤ G ∧
      (sampledClusterBoundary M group).edgeFinset.card ≤ 4096 * (t₀ + 6) ∧
      ∀ S ∈ clusterCutTests group,
        (Odd S.card → h - 1 ≤ ((ofSimpleGraph G).subtractCopies (ofSimpleGraph M)).cutSize S) ∧
        (Even S.card → ∀ v, h - 1 ≤ ((ofSimpleGraph G).subtractCopies (ofSimpleGraph M)).cutSize
          (toggleCutVertex S v)) := by
  let P (e : Sym2 V) := clusterBoundaryPair group (endpoints e).1 (endpoints e).2
  let q₀ := 4096 * (t₀ + 6)
  have hEdges (K : SimpleGraph V) : K.edgeFinset.filter P = (sampledClusterBoundary K group).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [mem_filter,mem_edgeFinset,mem_edgeSet,P,cluster_boundary_pair_endpoints]
      rfl
  have hUpper : (clusterCutTests group).card ≤ 2^(t₀ + 4) :=
    (cluster_cut_tests_card group).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hMassEq : (∑ e ∈ univ.filter P, ((ofSimpleGraph G).mult e : ℝ)) =
      ((sampledClusterBoundary G group).edgeFinset.card : ℝ) := by
    rw [← hEdges G]
    have hFilter : (univ.filter P).filter (fun e => e ∈ G.edgeSet) = G.edgeFinset.filter P := by
      ext e
      simp [mem_edgeFinset,and_comm]
    calc
      _ = ∑ e ∈ (univ.filter P).filter (fun e => e ∈ G.edgeSet), (1 : ℝ) := by
        simp only [sum_filter]
        apply sum_congr rfl
        intro e _
        by_cases he : P e <;> by_cases hG : e ∈ G.edgeSet <;> simp [ofSimpleGraph,he,hG]
      _ = _ := by rw [hFilter]; simp
  have hBoundary := sampled_cluster_boundary_edgeFinset_card_le G group h k₀ t₀
    (fun v => (degree_ofSimpleGraph G v).symm.trans (hDegree v)) hhk hMarks hInter
  have hOdd (S : Finset V) (hS : Odd S.card) : h ≤ (ofSimpleGraph G).cutSize S :=
    not_lt.mp (fun hlt => (not_lt_of_ge (hNo S hS))
      (((ofSimpleGraph G).odd_overfull_iff_small_cut hDegree S hS).mpr hlt))
  have hBudget : 11 * ((clusterCutTests group).card : ℝ) +
      (∑ e ∈ univ.filter P, ((ofSimpleGraph G).mult e : ℝ)) / (q₀ + 1) < h := by
    have ho : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h from by omega)
    have ht : 11 * ((clusterCutTests group).card : ℝ) < (h : ℝ)/4 := by
      have hh : 44 * ((clusterCutTests group).card) < h :=
        (Nat.mul_le_mul_left _ hUpper).trans_lt hLarge
      exact (lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show 11 * (clusterCutTests group).card * 4 < h by omega))
    have hb : (((sampledClusterBoundary G group).edgeFinset.card : ℝ)) ≤ (t₀ + 6) * k₀ := by
      exact_mod_cast hBoundary
    have hr : (k₀ : ℝ) ≤ 1024 * h := by exact_mod_cast hReserve
    have hPos : 0 < (q₀ : ℝ) + 1 := by positivity
    have hf : (((sampledClusterBoundary G group).edgeFinset.card : ℝ)) / (q₀ + 1) ≤ (h : ℝ)/4 := by
      apply (div_le_iff₀ hPos).mpr
      have he := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ t₀ + 6 by positivity)
      dsimp [q₀]
      push_cast
      nlinarith only [hb,he,ho]
    rw [hMassEq]
    linarith only [ht,hf,ho]
  obtain ⟨M,hM,hSub,hBoundary,hSafe⟩ := exists_matching_preserves_cut_tests_and_limits_boundary
    (ofSimpleGraph G) h (by omega) hDegree hOdd (clusterCutTests group) P q₀ hBudget
  refine ⟨M,hM,?_,by simpa only [hEdges] using hBoundary,hSafe⟩
  intro x y hxy
  have hm := hSub s(x,y)
  simp only [ofSimpleGraph,mem_edgeSet,ite_eq_left hxy] at hm
  by_contra hn
  simp [hn] at hm

end OverfullWork.ChenShan
