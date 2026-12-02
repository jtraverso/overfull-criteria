module

public import OverfullWork.ChenShanQuarterMixedTransfer
public import OverfullWork.Critical
public import OverfullWork.Gate8D

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- The coloring rule of Theorem 2.1 on the mixed partitions
produced by the critical-graph reduction. -/
def MixedCoreColouringAt (ν τ η ε : ℝ) (N : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k a : ℕ) (A B U Z : Finset V),
    N ≤ Fintype.card V → (1/4:ℝ)*(Fintype.card V:ℝ) ≤ k → G.maxDegree ≤ k → k < Fintype.card V →
    ¬(MultiGraph.ofSimpleGraph G).HasOverfullSubset k →
    MixedCorePartition G k a ν τ η A B U Z →
    (a:ℝ)+Z.card+1 ≤ ε*(Fintype.card V:ℝ) →
    G.EdgeColorable k

/-- The deduction of Theorem 1.1 from the coloring rules in
Theorems 2.1 and 2.2 at the dyadic scales of the robust partition. -/
theorem quarter_overfull_of_core_colourings
    (θ τ : ℝ) (ξ : ℕ → ℝ) (n₀ : ℕ → ℕ)
    (hθ : 0 < θ) (hθOne : θ ≤ 1) (hτ : 0 < τ) (hτCap : τ ≤ 1/2)
    (hξ : ∀ j, 0 < ξ j) (hn₀ : ∀ j, 0 < n₀ j)
    (hOrdinary : ∀ j q : ℕ, (q = 1 ∨ q = 2 ∨ q = 3) →
      OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/4) (quarterDyadic τ (j+1)/2)
        (2*τ) (ξ j) (n₀ j))
    (hMixed : ∀ j, MixedCoreColouringAt.{u} (quarterDyadic τ (j+1)/2)
      (2*τ) (θ/4) (ξ j) (n₀ j)) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V →
      (1/4+2*θ)*(Fintype.card V:ℝ) ≤ G.maxDegree →
      (G.EdgeColorable G.maxDegree ↔ ¬ G.HasOverfullSubgraph) := by
  obtain ⟨ζ,N,_,hReduce⟩ := exists_quarter_critical_mixed_reduction.{u}
    θ τ ξ n₀ hθ hθOne hτ hτCap hξ hn₀ hOrdinary
  refine ⟨4*max N 1,?_⟩
  intro V _ _ G _ hn hDense
  refine ⟨Gate8D.no_overfull_of_colourable G,?_⟩
  intro hNo
  by_contra hColor
  obtain ⟨w⟩ := Critical.exists_criticalWitness G hColor hNo
  let H := w.graph
  haveI : Nonempty w.vertices := w.critical.1.nonempty
  have hN : (4:ℝ)*(max N 1:ℕ) ≤ Fintype.card V := by exact_mod_cast hn
  have hD : ((max N 1:ℕ):ℝ) ≤ G.maxDegree := by
    nlinarith only [hN,hDense,mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  have hSize : max N 1 ≤ Fintype.card w.vertices := by
    have h := H.maxDegree_lt_card_verts
    rw [show H.maxDegree = G.maxDegree from w.maxDegree_eq] at h
    exact (by exact_mod_cast hD : max N 1 ≤ G.maxDegree).trans h.le
  have hDenseH : (1/4+2*θ)*(Fintype.card w.vertices:ℝ) ≤ H.maxDegree := by
    have hO : (Fintype.card w.vertices:ℝ) ≤ Fintype.card V := by exact_mod_cast w.order_le
    exact (mul_le_mul_of_nonneg_left hO (by positivity)).trans (w.maxDegree_eq ▸ hDense)
  obtain ⟨ρ,ν,j,P,hOne,hTwo,hX,hDegree,hMass,hρ,hCap,hρν,hντ,hBand,hBudget,hOrder⟩ :=
    hReduce H hSize w.critical hDenseH w.no_overfull
  let X := univ.filter (fun v : w.vertices => (H.degree v:ℝ)+ζ*Fintype.card w.vertices < H.maxDegree)
  have hF : Nonempty ↥((X : Set w.vertices)ᶜ) :=
    Fintype.card_pos_iff.mp ((hn₀ j).trans_le hOrder)
  obtain ⟨A,B,U,Z,a,hP,hE⟩ := quarter_transfer_mixed_partition H X H.maxDegree
    hθ hθOne hρ hCap hρν hντ hτCap hDenseH hX hMass hBudget hF hDegree P hOne hTwo
  have hP' : MixedCorePartition H H.maxDegree a (quarterDyadic τ (j+1)/2) (2*τ) (θ/4) A B U Z :=
    { hP with
      ordinary_robust := expandsInside_mono_margin H (by linarith only [hBand]) hP.ordinary_robust
      left_degree := fun v hv => ⟨(hP.left_degree v hv).1,
        (mul_le_mul_of_nonneg_right (show 1/2+θ/4 ≤ 1/2+2*θ by linarith only [hθ])
          (Nat.cast_nonneg _)).trans (hP.left_degree v hv).2⟩
      right_degree := fun v hv => ⟨(hP.right_degree v hv).1,
        (mul_le_mul_of_nonneg_right (show 1/2+θ/4 ≤ 1/2+2*θ by linarith only [hθ])
          (Nat.cast_nonneg _)).trans (hP.right_degree v hv).2⟩ }
  have hAmbient : n₀ j ≤ Fintype.card w.vertices :=
    hOrder.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have hDensity₀ : (1/4:ℝ)*(Fintype.card w.vertices:ℝ) ≤ H.maxDegree := by
    nlinarith only [hDenseH,mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card w.vertices))]
  have hNo' : ¬(MultiGraph.ofSimpleGraph H).HasOverfullSubset H.maxDegree := by
    rintro ⟨S,hS⟩
    rw [← OddCutDeficit.internalEdges_eq_multigraph] at hS
    exact w.no_overfull ⟨S,hS⟩
  exact w.critical.2.1 (hMixed j H H.maxDegree a A B U Z hAmbient hDensity₀ le_rfl H.maxDegree_lt_card_verts hNo' hP' hE)

end OverfullWork.ChenShan
