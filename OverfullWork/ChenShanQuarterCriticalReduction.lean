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

/-- The trimmed critical graph meets the density and degree-gap inputs
of the almost-regular partition, while retaining the ambient density
normalization for the subsequent core count. -/
theorem exists_quarter_almost_regular_trim_with_losses (θ γ : ℝ) (N₀ : ℕ)
    (hθ : 0 < θ) (hγ : 0 < γ) :
    ∃ (ζ : ℝ) (N : ℕ), 0 < ζ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V → Overfull.IsDeltaCritical G →
        (1/4+2*θ)*(Fintype.card V:ℝ) ≤ G.maxDegree →
        let n := Fintype.card V
        let U := (univ : Finset V).filter (fun v => (G.degree v:ℝ)+ζ*n < G.maxDegree)
        let F := G.induce ((U : Set V)ᶜ)
        let n' := Fintype.card ↥((U : Set V)ᶜ)
        N₀ ≤ n' ∧ n' ≤ n ∧ (1/4+θ)*(n:ℝ) ≤ F.minDegree ∧
          (F.maxDegree:ℝ) ≤ F.minDegree+γ*n' ∧
          (U.card:ℝ) ≤ γ*n ∧ (G.maxDegree:ℝ)-γ*n ≤ F.minDegree := by
  let ζ := min (θ/2) (min (γ/4) (1/4))
  have hζ : 0 < ζ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hζ₁ : ζ ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hζθ : ζ ≤ θ/2 := min_le_left _ _
  have hζγ : ζ ≤ γ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hSmall : ζ^2 ≤ ζ := by
    have h := mul_le_mul_of_nonneg_left hζ₁ hζ.le
    nlinarith only [h,hζ.le]
  obtain ⟨N,hTrim⟩ := exists_quarter_critical_trim.{u} ζ hζ
  refine ⟨ζ,max N (2*max 1 N₀),hζ,?_⟩
  intro V _ _ G _ hN hc hDense n U F n'
  have hn : 2*max 1 N₀ ≤ n := (le_max_right _ _).trans hN
  have hnR : (2:ℝ)*(max 1 N₀:ℕ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hDensity₀ : (n:ℝ)/4 ≤ G.maxDegree := by
    nlinarith only [hDense,mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨hDeleted,hRetained,hDegrees⟩ := hTrim G ((le_max_left _ _).trans hN) hc hDensity₀
  have hnHalf : (n:ℝ)/2 ≤ (n':ℝ) := by
    have h := mul_le_mul_of_nonneg_right (hSmall.trans hζ₁) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [h,hRetained,Nat.cast_nonneg (α := ℝ) n]
  have hnOrder : max 1 N₀ ≤ n' := by
    exact_mod_cast (show ((max 1 N₀:ℕ):ℝ) ≤ n' by linarith only [hnR,hnHalf])
  let _ : Nonempty ↥((U : Set V)ᶜ) := Fintype.card_pos_iff.mp ((le_max_left 1 N₀).trans hnOrder)
  have hnLe : n' ≤ n := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨v,hv⟩ := F.exists_minimal_degree_vertex
  have hMin : (G.maxDegree:ℝ)-(ζ+ζ^2)*(n:ℝ) ≤ F.minDegree := by
    rw [hv]
    exact (hDegrees v).1
  have hMax : F.maxDegree ≤ G.maxDegree :=
    F.maxDegree_le_of_forall_degree_le _ (fun x => (hDegrees x).2)
  have hθLoss : (ζ+ζ^2)*(n:ℝ) ≤ θ*n :=
    mul_le_mul_of_nonneg_right (by linarith only [hSmall,hζθ]) (Nat.cast_nonneg _)
  have hγLoss : (ζ+ζ^2)*(n:ℝ) ≤ γ*n' := by
    calc
      _ ≤ (γ/2)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hSmall,hζγ]) (Nat.cast_nonneg _)
      _ = γ*((n:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnHalf hγ.le
  have hLoss : (ζ+ζ^2)*(n:ℝ) ≤ γ*n := hγLoss.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hnLe) hγ.le)
  refine ⟨(le_max_right _ _).trans hnOrder,hnLe,?_,?_,?_,?_⟩
  · nlinarith only [hMin,hθLoss,hDense]
  · have hMaxR : (F.maxDegree:ℝ) ≤ G.maxDegree := by exact_mod_cast hMax
    linarith only [hMaxR,hMin,hγLoss]
  · have h := mul_le_mul_of_nonneg_right (show ζ^2 ≤ ζ+ζ^2 by linarith only [hζ]) (Nat.cast_nonneg (α := ℝ) n)
    exact hDeleted.trans (h.trans hLoss)
  · linarith only [hMin,hLoss]

theorem exists_quarter_almost_regular_trim (θ γ : ℝ) (N₀ : ℕ)
    (hθ : 0 < θ) (hγ : 0 < γ) :
    ∃ (ζ : ℝ) (N : ℕ), 0 < ζ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V → Overfull.IsDeltaCritical G →
        (1/4+2*θ)*(Fintype.card V:ℝ) ≤ G.maxDegree →
        let n := Fintype.card V
        let U := (univ : Finset V).filter (fun v => (G.degree v:ℝ)+ζ*n < G.maxDegree)
        let F := G.induce ((U : Set V)ᶜ)
        let n' := Fintype.card ↥((U : Set V)ᶜ)
        N₀ ≤ n' ∧ n' ≤ n ∧ (1/4+θ)*(n:ℝ) ≤ F.minDegree ∧
          (F.maxDegree:ℝ) ≤ F.minDegree+γ*n' := by
  obtain ⟨ζ,N,hζ,hTrim⟩ := exists_quarter_almost_regular_trim_with_losses.{u} θ γ N₀ hθ hγ
  refine ⟨ζ,N,hζ,?_⟩
  intro V _ _ G _ hn hc hd
  obtain ⟨hOrder,hLe,hMin,hGap,_,_⟩ := hTrim G hn hc hd
  exact ⟨hOrder,hLe,hMin,hGap⟩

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
