module

public import OverfullWork.ChenShanQuarterBipartiteTransfer
public import OverfullWork.ChenShanQuarterMixedReduction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore
open scoped Classical

universe u

/-- The mixed coloring input of Theorem 2.1, expressed using
crossing degrees in the original simple graph. -/
structure MixedCorePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k a : ℕ) (ν τ η : ℝ)
    (A B U Z : Finset V) : Prop where
  shores_disjoint : Disjoint A B
  ordinary_disjoint : Disjoint U (A ∪ B)
  exceptions : Z = (A ∪ B ∪ U)ᶜ
  balanced : A.card = B.card
  shore_order : (Fintype.card V:ℝ)/4 ≤ A.card
  ordinary_order : U = ∅ ∨ (Fintype.card V:ℝ)/4 ≤ U.card
  ordinary_degree : ∀ v ∈ U, k-a ≤ neighboursIn G U v
  ordinary_robust : ExpandsInside G ν τ U
  left_degree : ∀ v ∈ A, k-a ≤ neighboursIn G B v ∧
    (1/2+η)*(A.card:ℝ) ≤ neighboursIn G B v
  right_degree : ∀ v ∈ B, k-a ≤ neighboursIn G A v ∧
    (1/2+η)*(A.card:ℝ) ≤ neighboursIn G A v

set_option maxHeartbeats 650000 in
/-- Transfer the one-bipartite-part configurations to the original
graph, keeping their degree, expansion and exception budgets. -/
theorem quarter_transfer_mixed_partition {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    {ρ ν τ θ ξ : ℝ} (k : ℕ)
    (hθ : 0 < θ) (hθOne : θ ≤ 1) (hρ : 0 < ρ) (hCap : ρ ≤ (θ/100)^3)
    (hρν : ρ < ν/100) (hντ : ν ≤ τ) (hτ : τ ≤ 1/2)
    (hD : (1/4+2*θ)*(Fintype.card V:ℝ) ≤ k)
    (hX : (X.card:ℝ) ≤ ρ*Fintype.card V) (hMass : 1 ≤ ρ*Fintype.card V)
    (hBudget : 16*Real.sqrt ρ ≤ ξ)
    (hF : Nonempty ↥((X : Set V)ᶜ))
    (hDegree : let F := G.induce ((X : Set V)ᶜ)
      (k:ℝ)-ρ*Fintype.card V ≤ F.minDegree)
    (P : let F := G.induce ((X : Set V)ᶜ)
      RobustPartition F F.minDegree ρ ν τ)
    (hOne : P.bipartite.card = 1) (hTwo : P.labels.card ≤ 2) :
    ∃ (A B U Z : Finset V) (a : ℕ),
      MixedCorePartition G k a (ν/2) (2*τ) (2*θ) A B U Z ∧
      (a:ℝ)+Z.card+1 ≤ ξ*Fintype.card V := by
  let F := G.induce ((X : Set V)ᶜ)
  let _ : Nonempty ↥((X : Set V)ᶜ) := hF
  let e : ↥((X : Set V)ᶜ) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let n := Fintype.card V
  let a := ⌊8*Real.sqrt ρ*(n:ℝ)⌋₊
  let T (j : ↥P.labels) := (assignmentPart P.assign j).map e
  have hAdj (v w : ↥((X : Set V)ᶜ)) : G.Adj (e v) (e w) ↔ F.Adj v w := Iff.rfl
  have hOrder : Fintype.card ↥((X : Set V)ᶜ) ≤ n :=
    Fintype.card_le_of_injective e e.injective
  obtain ⟨hρOne,hScale,hScaleB⟩ := quarter_partition_error_for_core_trim hθ hθOne hρ.le hCap
  obtain ⟨i,hi⟩ := card_eq_one.mp hOne
  have hiMem : i ∈ P.bipartite := by simp [hi]
  obtain ⟨A,B,hDis,hAB,hBal,hShore,hLostB,hLeft,hRight⟩ :=
    quarter_transfer_bipartite_part G X k hρ hρOne hθ hScaleB hD hF hDegree P i hiMem
  let J := (univ : Finset ↥P.labels).erase i
  have hJCard : J.card ≤ 1 := by
    have h := card_erase_of_mem (mem_univ i)
    have h' : (univ : Finset ↥P.labels).card = P.labels.card := by simp
    change (univ.erase i).card ≤ 1
    omega
  have hOrd (j : ↥J) : j.val ∉ P.bipartite := by
    rw [hi]
    exact fun h => (mem_erase.mp j.property).1 (mem_singleton.mp h)
  have hPart (j : ↥J) := quarter_trim_ordinary_part F (k:ℝ) P j.val (hOrd j)
    hθ hρ hρν hντ hτ hScale hD hDegree hOrder
  choose W hW hLost _ hQuarter hCore hExpand using hPart
  let O (j : ↥J) := (W j).map e
  let U := univ.biUnion O
  let Z := (A ∪ B ∪ U)ᶜ
  have hOT (j : ↥J) : O j ⊆ T j.val := map_subset_map.mpr (hW j)
  have hSingle (j : ↥J) : U = O j := by
    have hE (j' : ↥J) : j' = j :=
      Subtype.ext (card_le_one.mp hJCard _ j'.property _ j.property)
    ext v
    rw [mem_biUnion]
    exact ⟨fun ⟨j',_,hv⟩ => hE j' ▸ hv,fun hv => ⟨j,mem_univ _,hv⟩⟩
  have hDel (j : ↥J) : ((T j.val \ O j).card:ℝ) ≤ ρ*n := by
    change ((((assignmentPart P.assign j.val).map e) \ (W j).map e).card:ℝ) ≤ ρ*n
    rw [← map_sdiff,card_map]
    exact hLost j
  have hCover : Z ⊆ X ∪ (T i \ (A ∪ B)) ∪ univ.biUnion (fun j : ↥J => T j.val \ O j) := by
    intro v hv
    by_cases hx : v ∈ X
    · exact mem_union_left _ (mem_union_left _ hx)
    · let w : ↥((X : Set V)ᶜ) := ⟨v,hx⟩
      let j := P.assign w
      have hw : w ∈ assignmentPart P.assign j := by simp [assignmentPart,j]
      have hV : v ∈ T j := mem_map.mpr ⟨w,hw,rfl⟩
      have hvOut := mem_compl.mp hv
      by_cases hj : j = i
      · exact mem_union_left _ (mem_union_right _
          (mem_sdiff.mpr ⟨hj ▸ hV,fun h => hvOut (mem_union_left _ h)⟩))
      · let j' : ↥J := ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨j',mem_univ _,mem_sdiff.mpr
          ⟨hV,fun h => hvOut (mem_union_right _ (mem_biUnion.mpr ⟨j',mem_univ _,h⟩))⟩⟩)
  have hZ : (Z.card:ℝ) ≤ 2*ρ*n+5*Real.sqrt ρ*n := by
    have hC := (card_le_card hCover).trans (card_union_le _ _)
    have hCB := card_union_le X (T i \ (A ∪ B))
    have hCU : (univ.biUnion (fun j : ↥J => T j.val \ O j)).card ≤
        ∑ j : ↥J, (T j.val \ O j).card := card_biUnion_le
    have hCt : (Z.card:ℝ) ≤ (X.card:ℝ)+((T i \ (A ∪ B)).card:ℝ)+
        ∑ j : ↥J, ((T j.val \ O j).card:ℝ) := by
      exact_mod_cast (show Z.card ≤ X.card+(T i \ (A ∪ B)).card+
        ∑ j : ↥J, (T j.val \ O j).card by omega)
    have hOU : (∑ j : ↥J, ((T j.val \ O j).card:ℝ)) ≤ ρ*n := by
      calc
        _ ≤ ∑ _j : ↥J, ρ*n := sum_le_sum (fun j _ => hDel j)
        _ = (J.card:ℝ)*(ρ*n) := by simp
        _ ≤ _ := by
          have hJ : (J.card:ℝ) ≤ 1 := by exact_mod_cast hJCard
          simpa using mul_le_mul_of_nonneg_right hJ (show 0 ≤ ρ*(n:ℝ) by positivity)
    linarith only [hCt,hOU,hLostB,hX]
  obtain ⟨_,hTotal⟩ := quarter_exception_budget (q := 1) (l := 1) (z := Z.card) hρ.le hρOne
    hMass (by decide) hBudget (by norm_num; linarith only [hZ])
  have ha : (a:ℝ) ≤ 8*Real.sqrt ρ*(n:ℝ) := Nat.floor_le (by positivity)
  refine ⟨A,B,U,Z,a,?_,by linarith only [ha,hTotal]⟩
  refine ⟨hDis,?_,rfl,hBal,hShore,?_,?_,?_,hLeft,hRight⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hABv
    obtain ⟨j,_,hvO⟩ := mem_biUnion.mp hv
    have hDisPart : Disjoint (T j.val) (T i) :=
      (disjoint_map e).mpr (P.disjoint_parts F (mem_erase.mp j.property).1)
    exact Finset.disjoint_left.mp hDisPart (hOT j hvO) (hAB hABv)
  · by_cases hU : U = ∅
    · exact Or.inl hU
    · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hU
      obtain ⟨j,_,_⟩ := mem_biUnion.mp hv
      exact Or.inr (by simpa only [hSingle j,O,card_map] using hQuarter j)
  · intro v hv
    obtain ⟨j,_,hv'⟩ := mem_biUnion.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv'
    rw [hSingle j,show O j = (W j).map e from rfl,neighboursIn_map_induced F G e hAdj]
    have hRoot := mul_le_mul_of_nonneg_right (Real.le_sqrt_self_iff.mpr hρOne)
      (Nat.cast_nonneg (α := ℝ) n)
    by_cases hd : neighboursIn F (W j) w ≤ k
    · have hh : k-neighboursIn F (W j) w ≤ a := by
        apply Nat.le_floor
        rw [Nat.cast_sub hd]
        nlinarith only [hCore j w hw,hRoot,mul_nonneg (Real.sqrt_nonneg ρ) (Nat.cast_nonneg (α := ℝ) n)]
      omega
    · omega
  · intro S hS hLower hUpper
    by_cases hU : U = ∅
    · have hS₀ : S = ∅ := subset_empty.mp (by simpa only [hU] using hS)
      simp [hS₀,hU]
    · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hU
      obtain ⟨j,_,_⟩ := mem_biUnion.mp hv
      rw [hSingle j] at hS hLower hUpper ⊢
      let S₀ := (W j).filter (fun w => e w ∈ S)
      have hMap : S₀.map e = S := by
        ext x
        constructor
        · intro hx
          obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
          exact (mem_filter.mp hw).2
        · intro hx
          obtain ⟨w,hw,rfl⟩ := mem_map.mp (hS hx)
          exact mem_map.mpr ⟨w,mem_filter.mpr ⟨hw,hx⟩,rfl⟩
      rw [← hMap] at hLower hUpper ⊢
      have h := hExpand j S₀ (filter_subset _ _) (by simpa only [O,card_map] using hLower)
        (by simpa only [O,card_map] using hUpper)
      simpa only [O,card_map,robustNeighbourhoodIn_map_induced F G e hAdj] using h

end OverfullWork.ChenShan
