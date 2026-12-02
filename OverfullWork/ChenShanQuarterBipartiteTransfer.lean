module

public import OverfullWork.ChenShanQuarterBipartiteTrim
public import OverfullWork.ChenShanQuarterStructuralTrim
public import OverfullWork.KLOSPartitionRestriction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore
open scoped Classical

universe u

/-- Transfer a cleaned bipartite part to the original graph, where
its two equal shores satisfy both degree thresholds of (2.3). -/
theorem quarter_transfer_bipartite_part {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    {ρ ν τ θ : ℝ} (k : ℕ)
    (hρ : 0 < ρ) (hρOne : ρ ≤ 1) (hθ : 0 < θ) (hScale : 8*Real.sqrt ρ ≤ θ)
    (hD : (1/4+2*θ)*(Fintype.card V:ℝ) ≤ k)
    (hF : Nonempty ↥((X : Set V)ᶜ))
    (hDegree : let F := G.induce ((X : Set V)ᶜ)
      (k:ℝ)-ρ*Fintype.card V ≤ F.minDegree)
    (P : let F := G.induce ((X : Set V)ᶜ)
      RobustPartition F F.minDegree ρ ν τ) (i : ↥P.labels) (hi : i ∈ P.bipartite) :
    let n := Fintype.card V
    let e : ↥((X : Set V)ᶜ) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    let T := (assignmentPart P.assign i).map e
    let a := ⌊8*Real.sqrt ρ*(n:ℝ)⌋₊
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B ⊆ T ∧
      A.card = B.card ∧ (n:ℝ)/4 ≤ A.card ∧
      ((T \ (A ∪ B)).card:ℝ) ≤ 5*Real.sqrt ρ*n ∧
      (∀ v ∈ A, k-a ≤ neighboursIn G B v ∧
        (1/2+2*θ)*(A.card:ℝ) ≤ neighboursIn G B v) ∧
      (∀ v ∈ B, k-a ≤ neighboursIn G A v ∧
        (1/2+2*θ)*(A.card:ℝ) ≤ neighboursIn G A v) := by
  let F := G.induce ((X : Set V)ᶜ)
  let _ : Nonempty ↥((X : Set V)ᶜ) := hF
  intro n e T a
  obtain ⟨A₀,B₀,hAB,hClose,_,_,_⟩ := P.bipartite_component i hi
  have hMin (v : ↥((X : Set V)ᶜ)) : (k:ℝ)-ρ*(n:ℝ) ≤ F.degree v :=
    hDegree.trans (by exact_mod_cast F.minDegree_le_degree v)
  obtain ⟨A',hA',B',hB',hSize,hLost,_,hQuarter,hAEdges,hBEdges⟩ :=
    quarter_trim_bipartite_part F A₀ B₀ ρ θ k n hρ hρOne hθ hScale hD
      (Fintype.card_le_of_injective e e.injective) hMin hClose
  let A := A'.map e
  let B := B'.map e
  have hDis₀ : Disjoint A' B' := hClose.1.mono hA' hB'
  have hDis : Disjoint A B := (disjoint_map e).mpr hDis₀
  have hSize' : A.card = B.card := by simpa [A,B] using hSize
  have hHalf : (A.card:ℝ) ≤ (n:ℝ)/2 := by
    have hN := (A ∪ B).card_le_univ
    rw [card_union_of_disjoint hDis,← hSize'] at hN
    have h := (show (A.card:ℝ)+(A.card:ℝ) ≤ n by exact_mod_cast hN)
    linarith only [h]
  have hAdj (v w : ↥((X : Set V)ᶜ)) : G.Adj (e v) (e w) ↔ F.Adj v w := Iff.rfl
  have hEdges (d : ℕ) (hd : (k:ℝ)-7*Real.sqrt ρ*n ≤ d) :
      k-a ≤ d ∧ (1/2+2*θ)*(A.card:ℝ) ≤ d := by
    have hRoot := mul_nonneg (Real.sqrt_nonneg ρ) (Nat.cast_nonneg (α := ℝ) n)
    constructor
    · by_cases hdk : d ≤ k
      · have hDef : k-d ≤ a := by
          apply Nat.le_floor
          rw [Nat.cast_sub hdk]
          nlinarith only [hd,hRoot]
        omega
      · omega
    · have hScale' := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg (α := ℝ) n)
      have hHalf' := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 1/2+2*θ by positivity)
      nlinarith only [hd,hD,hScale',hHalf',hRoot]
  refine ⟨A,B,hDis,?_,hSize',?_,?_,?_,?_⟩
  · change (A'.map e) ∪ (B'.map e) ⊆ (assignmentPart P.assign i).map e
    rw [← map_union,← hAB]
    exact map_subset_map.mpr (union_subset_union hA' hB')
  · simpa [A] using hQuarter
  · change ((((assignmentPart P.assign i).map e) \ (A'.map e ∪ B'.map e)).card:ℝ) ≤ _
    rw [← map_union,← map_sdiff,card_map,← hAB]
    have he : (A₀ ∪ B₀) \ (A' ∪ B') ⊆ (A₀ \ A') ∪ (B₀ \ B') := by
      intro w hw
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
      rcases mem_union.mp hw with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun h' => hn (mem_union_left _ h')⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun h' => hn (mem_union_right _ h')⟩)
    have hCard : (((A₀ ∪ B₀) \ (A' ∪ B')).card:ℝ) ≤
        ((A₀ \ A').card:ℝ)+((B₀ \ B').card:ℝ) := by
      exact_mod_cast (card_le_card he).trans (card_union_le _ _)
    exact hCard.trans hLost
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    rw [show B = B'.map e from rfl,neighboursIn_map_induced F G e hAdj]
    exact hEdges _ (hAEdges w hw)
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    rw [show A = A'.map e from rfl,neighboursIn_map_induced F G e hAdj]
    exact hEdges _ (hBEdges w hw)

end OverfullWork.ChenShan
