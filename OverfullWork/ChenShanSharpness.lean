module

public import OverfullWork.ChenShanSharpnessColourContraction

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph
open scoped Classical

/-- Proposition 6.1 in the explicit vertex type. The two coloring
claims express that the chromatic index is exactly (k+1). -/
theorem proposition61_sharpness (k : ℕ) (hk : 3 ≤ k) (hOdd : Odd k) :
    Fintype.card (SharpnessVertex k) = 4*k+5 ∧
    (sharpnessGraph k).Connected ∧ (sharpnessGraph k).maxDegree = k ∧
    (sharpnessGraph k).edgeFinset.card = 2*k*(k+1) ∧
    ¬ (sharpnessGraph k).HasOverfullSubgraph ∧
    ¬ (sharpnessGraph k).EdgeColorable k ∧ (sharpnessGraph k).EdgeColorable (k+1) := by
  refine ⟨sharpnessGraph_order k,sharpnessGraph_connected hk,sharpnessGraph_maxDegree hk,
    sharpnessGraph_size hk,sharpnessGraph_no_overfull hk hOdd,sharpnessGraph_not_edgeColorable hk hOdd,?_⟩
  have h := LeanPool.Vizing.lineGraph_colorable (sharpnessGraph k)
  rw [sharpnessGraph_maxDegree hk] at h
  exact h

/-- Corollary 6.2. For any density below one quarter and any order
threshold, this construction gives a connected Class 2 graph with
no overfull subgraph. -/
theorem corollary62_sharpness (c : ℝ) (hc : c < 1/4) (N : ℕ) :
    ∃ (k : ℕ) (G : SimpleGraph (SharpnessVertex k)) (_ : DecidableRel G.Adj),
      N ≤ Fintype.card (SharpnessVertex k) ∧ c*(Fintype.card (SharpnessVertex k):ℝ) ≤ k ∧
      G.Connected ∧ G.maxDegree = k ∧ ¬G.HasOverfullSubgraph ∧
      ¬G.EdgeColorable k ∧ G.EdgeColorable (k+1) := by
  let b := ⌈5*c/(1-4*c)⌉₊
  let k := 2*(max 1 N+b)+1
  have hk : 3 ≤ k := by
    have hh := le_max_left 1 N
    dsimp only [k]
    omega
  have hOdd : Odd k := ⟨max 1 N+b,rfl⟩
  have hNk : N ≤ k := by
    have hh := le_max_right 1 N
    dsimp only [k]
    omega
  have hBk : b ≤ k := by dsimp only [k]; omega
  have hDen : 0 < 1-4*c := by linarith only [hc]
  have hR : 5*c/(1-4*c) ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hBk)
  have hD : 5*c ≤ (k:ℝ)*(1-4*c) := (div_le_iff₀ hDen).mp hR
  obtain ⟨hn,hconn,hDelta,_,hNo,hNot,hPlus⟩ := proposition61_sharpness k hk hOdd
  refine ⟨k,sharpnessGraph k,inferInstance,?_,?_,hconn,hDelta,hNo,hNot,hPlus⟩
  · rw [hn]
    omega
  · rw [hn]
    push_cast
    nlinarith only [hD]

end OverfullWork.ChenShan.PetersenSharpness
