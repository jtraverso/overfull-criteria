module

public import OverfullWork.CaoChenCriticalAverageProof

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph SparseDeficitCore
open scoped Classical

universe u

/-- The low-degree deletion of (2.7), using the formalized Cao–Chen
average-degree estimate. The order and degree losses are measured
against the original order, before the robust partition is applied. -/
theorem exists_quarter_critical_trim (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → Overfull.IsDeltaCritical G → ((Fintype.card V:ℝ)/4) ≤ G.maxDegree →
      let n := (Fintype.card V:ℝ)
      let Δ := G.maxDegree
      let U := (univ : Finset V).filter (fun v => (G.degree v:ℝ)+ζ*n < Δ)
      let F := G.induce ((U : Set V)ᶜ)
      (U.card:ℝ) ≤ ζ^2*n ∧
      (1-ζ^2)*n ≤ (Fintype.card ↥((U : Set V)ᶜ):ℝ) ∧
      ∀ v : ↥((U : Set V)ᶜ), (Δ:ℝ)-(ζ+ζ^2)*n ≤ F.degree v ∧ F.degree v ≤ Δ := by
  obtain ⟨D₀,hD⟩ := CaoChenCriticalAverage.deficit_bound.{u} (ζ^3) (by positivity)
  refine ⟨max 1 (4*D₀),?_⟩
  intro V _ _ G _ hn hc hd n Δ U F
  have hn₁ : 0 < Fintype.card V := (le_max_left _ _).trans hn
  have hnPos : 0 < n := by dsimp only [n]; exact_mod_cast hn₁
  have hΔ : D₀ ≤ Δ := by
    have hh : (4:ℝ)*D₀ ≤ n := by
      dsimp only [n]
      exact_mod_cast (le_max_right 1 (4*D₀)).trans hn
    exact_mod_cast (show (D₀:ℝ) ≤ Δ by linarith only [hh,hd])
  have hDef := hD G hc hΔ
  have hMax : (Δ:ℝ) ≤ n := by
    dsimp only [Δ,n]
    exact_mod_cast G.maxDegree_le_of_forall_degree_le (Fintype.card V)
      (fun v => (G.degree_lt_card_verts v).le)
  have hMass : (totalDeficit G Δ:ℝ) ≤ ζ^3*n^2 := by
    calc
      _ ≤ ζ^3*(Δ:ℝ)*n := hDef
      _ ≤ ζ^3*n*n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMax (by positivity)) hnPos.le
      _ = _ := by ring
  have hTail : (U.card:ℝ)*(ζ*n) ≤ (totalDeficit G Δ:ℝ) := by
    calc
      _ = ∑ _ ∈ U, ζ*n := by simp
      _ ≤ ∑ v ∈ U, ((Δ-G.degree v:ℕ):ℝ) := by
        apply sum_le_sum
        intro v hv
        have hGood : (G.degree v:ℝ)+ζ*n < Δ := (mem_filter.mp hv).2
        rw [Nat.cast_sub (G.degree_le_maxDegree v)]
        linarith only [hGood]
      _ ≤ _ := by
        simp only [totalDeficit,Nat.cast_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => Nat.cast_nonneg _)
  have hSize : (U.card:ℝ) ≤ ζ^2*n := by
    have hh : (U.card:ℝ)*(ζ*n) ≤ (ζ^2*n)*(ζ*n) := by
      calc
        _ ≤ ζ^3*n^2 := hTail.trans hMass
        _ = _ := by ring
    exact le_of_mul_le_mul_right hh (mul_pos hζ hnPos)
  have hOrder : Fintype.card ↥((U : Set V)ᶜ) + U.card = Fintype.card V := by
    let e : ↥(Uᶜ : Finset V) ≃ ↥((U : Set V)ᶜ) :=
      Equiv.subtypeEquivRight (by intro v; simp)
    rw [← Fintype.card_congr e,Fintype.card_coe,card_compl_add_card]
  refine ⟨hSize,?_,?_⟩
  · have hh : (Fintype.card ↥((U : Set V)ᶜ):ℝ) + U.card = n := by
      dsimp only [n]
      exact_mod_cast hOrder
    nlinarith only [hh,hSize]
  · intro v
    have hGood : (Δ:ℝ) ≤ (G.degree v.val:ℝ)+ζ*n := by
      apply le_of_not_gt
      exact fun hh => v.property (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have hLoss : (G.degree v.val:ℝ) ≤ (F.degree v:ℝ)+U.card := by
      exact_mod_cast degree_le_induce_compl_add_card G U v
    have hUp : F.degree v ≤ G.degree v.val := by
      have h := congrArg Finset.card (G.map_neighborFinset_induce (s := ((U : Set V)ᶜ)) v)
      rw [card_map,card_neighborFinset_eq_degree] at h
      change F.degree v = _ at h
      rw [h,← G.card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
    exact ⟨by nlinarith only [hGood,hLoss,hSize],hUp.trans (G.degree_le_maxDegree _)⟩

/-- The order loss in the reduction at the start of the proof of
Theorem 1.1. A quarter-density critical counterexample has at least
one quarter of the original vertices and retains the same degree. -/
theorem quarter_criterion_of_critical {η : ℝ} (hη : 0 ≤ η) (N : ℕ)
    (hCritical : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → Overfull.IsDeltaCritical G →
      (1/4+η)*(Fintype.card V:ℝ) ≤ G.maxDegree → G.HasOverfullSubgraph) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      4*N ≤ Fintype.card V → (1/4+η)*(Fintype.card V:ℝ) ≤ G.maxDegree →
      ¬G.HasOverfullSubgraph → G.EdgeColorable G.maxDegree := by
  intro V _ _ G _ hn hd hNo
  by_contra hBad
  obtain ⟨C⟩ := Critical.exists_criticalWitness G hBad hNo
  let _ : Nonempty C.vertices := C.critical.1.nonempty
  have hLen : G.maxDegree < Fintype.card C.vertices := by
    rw [← C.maxDegree_eq]
    exact C.graph.maxDegree_lt_card_verts
  have hQuarter : Fintype.card V ≤ 4*G.maxDegree := by
    have hp : 0 ≤ η*(Fintype.card V:ℝ) := by positivity
    exact_mod_cast (show (Fintype.card V:ℝ) ≤ 4*(G.maxDegree:ℝ) by nlinarith only [hp,hd])
  have hRetained : N ≤ Fintype.card C.vertices := by omega
  have hDensity : (1/4+η)*(Fintype.card C.vertices:ℝ) ≤ C.graph.maxDegree := by
    rw [C.maxDegree_eq]
    have hOrd : (Fintype.card C.vertices:ℝ) ≤ Fintype.card V := by exact_mod_cast C.order_le
    exact (mul_le_mul_of_nonneg_left hOrd (by positivity)).trans hd
  exact C.no_overfull (hCritical C.graph hRetained C.critical hDensity)

end OverfullWork.ChenShan
