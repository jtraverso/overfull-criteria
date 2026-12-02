module

public import OverfullWork.KahnKayllDeletion

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges of a matching internal to a set is at most half
the set size, rounded down. -/
theorem internal_matching_card_le (G : SimpleGraph V) (U M : Finset G.edgeSet)
    (hM : M ∈ matchings (edgeConflict G) U) (X : Finset V) :
    (M.filter fun e => ∀ v ∈ e.val, v ∈ X).card ≤ X.card/2 := by
  let N := M.filter fun e => ∀ v ∈ e.val, v ∈ X
  let ends (e : G.edgeSet) := e.val.toFinset
  have hPair : (N : Set G.edgeSet).PairwiseDisjoint ends := by
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (mem_matchings.mp hM).2 (mem_filter.mp he).1 (mem_filter.mp hf).1 hne
      ⟨v,Sym2.mem_toFinset.mp hv,Sym2.mem_toFinset.mp hw⟩
  have hX : N.biUnion ends ⊆ X := by
    intro v hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp he).2 v (Sym2.mem_toFinset.mp hve)
  have hCard := card_le_card hX
  rw [card_biUnion hPair] at hCard
  have hEnd (e : G.edgeSet) : (ends e).card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  simp only [hEnd,sum_const,nsmul_eq_mul] at hCard
  have hN : N.card*2 ≤ X.card := by simpa using hCard
  change N.card ≤ X.card/2
  omega

/-- Uniform marginals below the Vizing threshold with a fixed factor of
slack admit a matching law with all marginals scaled up by that factor. -/
theorem uniform_matching_slack (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset G.edgeSet) (t η : ℝ) (hη : 0 < η)
    (ht : (1+η)*((G.maxDegree : ℝ)+1) ≤ t) :
    ∃ (M : Option (Fin (G.maxDegree+1) ⊕ ↥U) → Finset G.edgeSet)
      (p : Option (Fin (G.maxDegree+1) ⊕ ↥U) → ℝ),
      (∀ i, M i ∈ matchings (edgeConflict G) U) ∧ (∀ i, 0 < p i) ∧
      ∑ i, p i = 1 ∧
      ∀ e ∈ U, ∑ i, (if e ∈ M i then p i else 0) = (1+η/2)/t := by
  have hη' : 0 < 1+η/2 := by positivity
  have hBase : 0 < (G.maxDegree : ℝ)+1 := by positivity
  have hThresh : (G.maxDegree : ℝ)+1 < t/(1+η/2) := by
    apply (lt_div_iff₀ hη').mpr
    exact (show ((G.maxDegree : ℝ)+1)*(1+η/2) < (1+η)*((G.maxDegree:ℝ)+1) by
      nlinarith only [mul_pos hη hBase]).trans_le ht
  obtain ⟨M,p,hM,hp,hNorm,_,_,hMarg⟩ := exists_initial_simple_matching_law G U _ hThresh
  exact ⟨M,p,hM,hp,hNorm,fun e he => by rw [hMarg e he,div_div_eq_mul_div,one_mul]⟩

private theorem sum_inclusion_mass_le {E I : Type*} [DecidableEq E] [Fintype I]
    (M : I → Finset E) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1)
    (B : Finset E) (k : ℕ) (hB : ∀ i, (B.filter fun e => e ∈ M i).card ≤ k) :
    (∑ e ∈ B, ∑ i, if e ∈ M i then p i else 0) ≤ (k : ℝ) := by
  rw [sum_comm]
  calc
    _ = ∑ i, ((B.filter fun e => e ∈ M i).card : ℝ) * p i := by
      apply sum_congr rfl
      intro i _
      simp only [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ i, (k : ℝ) * p i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB i)) (hp i)
    _ = _ := by rw [← mul_sum,hNorm,mul_one]

/-- The degree and odd-set constraints have slack for the simple-graph
uniform marginals needed by Kahn. The proof uses a matching law obtained
from Vizing's theorem. -/
theorem uniform_edmonds_slack (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset G.edgeSet) (a : G.edgeSet → ℝ) (t η : ℝ) (hη : 0 < η)
    (ht : (1+η)*((G.maxDegree : ℝ)+1) ≤ t)
    (hp : ∀ e ∈ U, marginal (edgeConflict G) a U e = 1/t) :
    let q := (1+η/2)⁻¹
    (∀ v, (∑ e ∈ incidentEdges G U v, marginal (edgeConflict G) a U e) ≤ q) ∧
    (∀ W : Finset V, (∑ e ∈ U.filter (fun e => ∀ v ∈ e.val, v ∈ W),
      marginal (edgeConflict G) a U e) ≤ q * ((W.card/2 : ℕ) : ℝ)) := by
  intro q
  obtain ⟨M,p,hM,hp',hNorm,hMarg⟩ := uniform_matching_slack G U t η hη ht
  have hFactor : 0 < 1+η/2 := by positivity
  have hBounds (B : Finset G.edgeSet) (hBU : B ⊆ U) (k : ℕ)
      (hB : ∀ i, (B.filter fun e => e ∈ M i).card ≤ k) :
      (∑ e ∈ B, marginal (edgeConflict G) a U e) ≤ q * (k : ℝ) := by
    have h := sum_inclusion_mass_le M p (fun i => (hp' i).le) hNorm B k hB
    have hPer (e : G.edgeSet) (he : e ∈ B) :
        (∑ i, if e ∈ M i then p i else 0) = (1+η/2)*marginal (edgeConflict G) a U e := by
      rw [hMarg e (hBU he),hp e (hBU he),mul_one_div]
    rw [sum_congr rfl hPer,← mul_sum] at h
    exact (le_div_iff₀ hFactor).mpr (by simpa only [mul_comm] using h) |>.trans_eq
      (by simp only [q,div_eq_mul_inv,mul_comm])
  constructor
  · intro v
    simpa only [Nat.cast_one,mul_one] using hBounds (incidentEdges G U v) (filter_subset _ _) 1
      (fun i => card_le_one.mpr (fun e he f hf => by
        by_contra hne
        exact (mem_matchings.mp (hM i)).2 (mem_filter.mp he).2 (mem_filter.mp hf).2 hne
          ⟨v,(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp (mem_filter.mp hf).1).2⟩))
  · intro W
    apply hBounds _ (filter_subset _ _) (W.card/2)
    intro i
    have heq : ((U.filter fun e => ∀ v ∈ e.val, v ∈ W).filter fun e => e ∈ M i) =
        (M i).filter (fun e => ∀ v ∈ e.val, v ∈ W) := by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(mem_matchings.mp (hM i)).1 h.1,h.2⟩,h.1⟩⟩
    rw [heq]
    exact internal_matching_card_le G U (M i) (hM i) W

/-- The uniform marginals give a fixed lower bound for every single
vacancy and a constant-size set of candidates for small joint vacancy. -/
theorem uniform_small_joint_vacancy_set (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset G.edgeSet) (a : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e)
    (t η : ℝ) (hη : 0 < η) (ht : (1+η)*((G.maxDegree : ℝ)+1) ≤ t)
    (hp : ∀ e ∈ U, marginal (edgeConflict G) a U e = 1/t) :
    let δ := 1-(1+η/2)⁻¹
    0 < δ ∧ (∀ x, δ ≤ vacancy G a U x) ∧
      ∀ x, ((insert x (univ.filter fun y => jointVacancy G a U x y < δ^2/2)).card : ℝ) < 2/δ := by
  intro δ
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [← one_div]
    exact sub_pos.mpr ((div_lt_one (by positivity : 0 < 1+η/2)).mpr (by linarith))
  have hEd := uniform_edmonds_slack G U a t η hη ht hp
  have hVac (x : V) : δ ≤ vacancy G a U x := by
    have h := vacancy_add_incident_marginals G a ha U x
    dsimp [δ]
    linarith only [h,hEd.1 x]
  exact ⟨hδ,hVac,card_small_joint_vacancy G a ha U δ hδ hVac⟩

end OverfullWork.Kahn
