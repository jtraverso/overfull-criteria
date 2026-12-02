module

public import OverfullWork.ChenShanQuarterOrdinaryCoreTrim
public import OverfullWork.ChenShanQuarterCoreBudget
public import OverfullWork.ChenShanOrdinaryCoreReduction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore
open scoped Classical

universe u

/-- Transport the purely ordinary configurations back to the original
graph. The output is an input to the ordinary-core coloring theorem,
including the exception and degree tolerances for its palette. -/
theorem quarter_transfer_ordinary_partition {V : Type u} [Fintype V] [DecidableEq V]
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
    (hPure : P.bipartite = ∅) (hCount : P.labels.card ≤ 3) :
    ∃ (U : ↥P.labels → Finset V) (Z : Finset V) (a : ℕ),
      OrdinaryCorePartition G k a (1/4) (ν/2) (2*τ) U Z ∧
      (a:ℝ)+Z.card+1 ≤ ξ*Fintype.card V := by
  let F := G.induce ((X : Set V)ᶜ)
  let _ : Nonempty ↥((X : Set V)ᶜ) := hF
  let e : ↥((X : Set V)ᶜ) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let n := Fintype.card V
  have hOrder : Fintype.card ↥((X : Set V)ᶜ) ≤ n :=
    Fintype.card_le_of_injective e e.injective
  obtain ⟨hρOne,hScale,_⟩ := quarter_partition_error_for_core_trim hθ hθOne hρ.le hCap
  have hPart (i : ↥P.labels) := quarter_trim_ordinary_part F (k:ℝ) P i
    (by rw [hPure]; exact notMem_empty _) hθ hρ hρν hντ hτ hScale hD hDegree hOrder
  choose W hWT hLost hSize hQuarter hMin hExpand using hPart
  let U (i : ↥P.labels) := (W i).map e
  let T (i : ↥P.labels) := (assignmentPart P.assign i).map e
  let Z := (univ.biUnion U)ᶜ
  let a := ⌊8*Real.sqrt ρ*(n:ℝ)⌋₊
  have hAdj (x y : ↥((X : Set V)ᶜ)) : G.Adj (e x) (e y) ↔ F.Adj x y := Iff.rfl
  have hCover : Z ⊆ X ∪ univ.biUnion (fun i => T i \ U i) := by
    intro v hv
    by_cases hx : v ∈ X
    · exact mem_union_left _ hx
    · let w : ↥((X : Set V)ᶜ) := ⟨v,hx⟩
      let i := P.assign w
      have hw : w ∈ assignmentPart P.assign i := by simp [assignmentPart,i]
      have hvT : v ∈ T i := mem_map.mpr ⟨w,hw,rfl⟩
      have hvU : v ∉ U i := fun he => (mem_compl.mp hv) (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hvT,hvU⟩⟩)
  have hDel (i : ↥P.labels) : ((T i \ U i).card:ℝ) ≤ ρ*n := by
    change ((((assignmentPart P.assign i).map e) \ (W i).map e).card:ℝ) ≤ ρ*n
    rw [← map_sdiff,card_map]
    exact hLost i
  have hZ : (Z.card:ℝ) ≤ ((P.labels.card:ℝ)+1)*ρ*n := by
    have h₁ := (card_le_card hCover).trans (card_union_le _ _)
    have h₂ : (univ.biUnion (fun i => T i \ U i)).card ≤
        ∑ i : ↥P.labels, (T i \ U i).card := card_biUnion_le
    have h₃ : (Z.card:ℝ) ≤ (X.card:ℝ) + ∑ i : ↥P.labels, ((T i \ U i).card:ℝ) := by
      exact_mod_cast (show Z.card ≤ X.card + ∑ i : ↥P.labels, (T i \ U i).card by omega)
    have h₄ : (∑ i : ↥P.labels, ((T i \ U i).card:ℝ)) ≤
        (P.labels.card:ℝ)*(ρ*n) := by
      calc
        _ ≤ ∑ _i : ↥P.labels, ρ*n := sum_le_sum (fun i _ => hDel i)
        _ = _ := by simp
    nlinarith only [h₃,h₄,hX]
  obtain ⟨_,hTotal⟩ := quarter_exception_budget (q := P.labels.card) (l := 0) hρ.le hρOne
    hMass (by simpa using hCount) hBudget (by simpa using hZ)
  have ha : (a:ℝ) ≤ 8*Real.sqrt ρ*(n:ℝ) := Nat.floor_le (by positivity)
  refine ⟨U,Z,a,?_,by linarith only [ha,hTotal]⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    have h := (P.disjoint_parts F hij).mono (hWT i) (hWT j)
    exact (disjoint_map e).mpr h
  · intro i
    apply Finset.disjoint_left.mpr
    intro v hv hz
    exact (mem_compl.mp hz) (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
  · intro v
    by_cases hv : v ∈ Z
    · exact Or.inl hv
    · exact Or.inr (by simpa [Z,mem_biUnion] using hv)
  · intro i
    show (1/4:ℝ)*(Fintype.card V:ℝ) ≤ ((W i).map e).card
    rw [card_map]
    linarith only [hQuarter i]
  · intro i v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    rw [show U i = (W i).map e from rfl, neighboursIn_map_induced F G e hAdj]
    have hRoot : ρ ≤ Real.sqrt ρ := Real.le_sqrt_self_iff.mpr hρOne
    have hρt := mul_le_mul_of_nonneg_right hRoot (Nat.cast_nonneg (α := ℝ) n)
    have hNat : k-neighboursIn F (W i) w ≤ a := by
      by_cases hle : neighboursIn F (W i) w ≤ k
      · apply Nat.le_floor
        rw [Nat.cast_sub hle]
        nlinarith only [hMin i w hw,hρt,mul_nonneg (Real.sqrt_nonneg ρ) (Nat.cast_nonneg (α := ℝ) n)]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]
        exact Nat.zero_le _
    omega
  · intro i S hSU hLower hUpper
    let S₀ := (W i).filter (fun w => e w ∈ S)
    have hS₀ : S₀ ⊆ W i := filter_subset _ _
    have hMap : S₀.map e = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hw).2
      · intro hx
        obtain ⟨w,hw,rfl⟩ := mem_map.mp (hSU hx)
        exact mem_map.mpr ⟨w,mem_filter.mpr ⟨hw,hx⟩,rfl⟩
    rw [← hMap] at hLower hUpper ⊢
    have h := hExpand i S₀ hS₀ (by simpa only [U,card_map] using hLower)
      (by simpa only [U,card_map] using hUpper)
    simpa only [U,card_map,robustNeighbourhoodIn_map_induced F G e hAdj] using h

end OverfullWork.ChenShan
