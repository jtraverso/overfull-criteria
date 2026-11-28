module

public import OverfullWork.ChenShanPaletteSpecialFactors
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

variable {V : Type*}

/-- The four nonabsorber reserves have symmetric adjacency in the
paper. The centered superregularity test can be used in either
orientation, with the same error and density. -/
theorem lowerSuperregularPair_swap_of_symmetric [Fintype V]
    (D : Digraph V) (hSymm : ∀ x y, D.Adj x y → D.Adj y x)
    (A B : Finset V) (ε d : ℝ) (hPair : IsLowerSuperregularPair D ε d A B) :
    IsLowerSuperregularPair D ε d B A := by
  obtain ⟨c,hc,hc₁,hU,hD,hOut,hIn⟩ := hPair
  have hReverse : reverseArcs D = D := by
    ext x y
    exact ⟨hSymm y x,hSymm x y⟩
  have hDensity (S T : Finset V) : density D T S = density D S T := by
    unfold density
    rw [← incidences_reverseArcs D S T, hReverse, mul_comm (T.card:ℝ)]
  have hProf (x : V) : outProfile D x = inProfile D x := by
    ext y
    simp only [outProfile,inProfile,mem_filter,mem_univ,true_and]
    exact ⟨hSymm x y,hSymm y x⟩
  refine ⟨c,hc,hc₁,?_,?_,?_,?_⟩
  · intro T hT S hS hTSize hSSize
    rw [hDensity S T,hDensity A B]
    exact hU S hS T hT hSSize hTSize
  · rwa [hDensity A B]
  · intro x hx
    rw [hProf x]
    exact hIn x hx
  · intro y hy
    rw [← hProf y]
    exact hOut y hy

private theorem augmentation_rotate_val {ℓ : ℕ} (x : Fin ℓ) :
    (finRotate ℓ x).val = (x.val+1)%ℓ := by
  have := x.neZero
  rw [finRotate_apply,Fin.val_add]
  change (x.val+1%ℓ)%ℓ = _
  exact Nat.add_mod_mod _ _ _

/-- The augmentation pairs of §5.1.5 are consecutive cycle pairs
apart from two substitutions. The first substitutes the opening
boundary for the closing boundary, and the second does the
opposite substitution at the opening pair. -/
theorem augmentation_pairs_of_successors_and_boundary_replacements
    {A : Type*} {ℓ : ℕ} (L : ℕ → A) (P : A → A → Prop)
    (hSymm : ∀ a b, P a b → P b a)
    (hSucc : ∀ i < 2*ℓ, P (L i) (L (i+1)))
    (hClosing : P (L (2*ℓ-1)) (L 0))
    (hOpening : P (L (2*ℓ)) (L 1)) :
    ∀ (u : Fin 2) (x y : Fin ℓ), y = x ∨ y = paletteAugmentationNext ℓ u x →
      P (L (2*x.val+if u=0 then 0 else 2)) (L (2*y.val+1)) := by
  intro u x y h
  have hx := x.isLt
  have hy := y.isLt
  by_cases hu : u = 0
  · simp only [hu, ite_true, add_zero]
    rcases h with rfl | hPrevious
    · exact hSucc _ (by omega)
    · have hRotate : finRotate ℓ y = x := by
        rw [paletteAugmentationNext, ite_eq_left hu] at hPrevious
        change y = (finRotate ℓ).symm x at hPrevious
        rw [hPrevious]
        exact (finRotate ℓ).apply_symm_apply x
      have hVal : x.val = (y.val+1)%ℓ := (congrArg Fin.val hRotate).symm.trans (augmentation_rotate_val y)
      by_cases hy' : y.val+1 < ℓ
      · rw [Nat.mod_eq_of_lt hy'] at hVal
        have hEq : 2*x.val = 2*y.val+1+1 := by omega
        rw [hEq]
        exact hSymm _ _ (hSucc _ (by omega))
      · have hLast : y.val+1 = ℓ := by omega
        rw [hLast, Nat.mod_self] at hVal
        have hEq : 2*y.val+1 = 2*ℓ-1 := by omega
        rw [hVal, Nat.mul_zero, hEq]
        exact hSymm _ _ hClosing
  · simp only [ite_eq_right hu]
    rcases h with rfl | hNext
    · have hEq : 2*y.val+2 = 2*y.val+1+1 := by omega
      rw [hEq]
      exact hSymm _ _ (hSucc _ (by omega))
    · have hRotate : y = finRotate ℓ x := by simpa [paletteAugmentationNext, hu] using hNext
      have hVal : y.val = (x.val+1)%ℓ := (congrArg Fin.val hRotate).trans (augmentation_rotate_val x)
      by_cases hx' : x.val+1 < ℓ
      · rw [Nat.mod_eq_of_lt hx'] at hVal
        have hEq : 2*x.val+2 = 2*y.val := by omega
        rw [hEq]
        exact hSucc _ (by omega)
      · have hLast : x.val+1 = ℓ := by omega
        rw [hLast, Nat.mod_self] at hVal
        have hEq : 2*x.val+2 = 2*ℓ := by omega
        rw [hVal, Nat.mul_zero, zero_add, hEq]
        exact hOpening

/-- Transfer the §5.1.3 reserve guarantees to the two augmentation
cycles and the consecutive filling pairs. The replacement
hypotheses are stated using the first cluster of either canonical
interval, so they include the boundary shared by the last and first
intervals as well. -/
theorem canonical_special_reserve_pairs [Fintype V] {h f ℓ : ℕ}
    (hf : 0 < f) (hℓ : 0 < ℓ) (C : Fin h × Fin (f*(2*ℓ)) → Finset V)
    (D G : Digraph V) (ε d : ℝ) (hDSymm : ∀ x y, D.Adj x y → D.Adj y x) :
    let L := canonicalSpecialCluster hf (by omega : 0 < 2*ℓ) C
    (∀ c i, i < 2*ℓ → IsLowerSuperregularPair D ε d (L c i) (L c (i+1))) →
    (∀ c c' : Fin h × Fin f, c.1 = c'.1 →
      IsLowerSuperregularPair D ε d (L c (2*ℓ-1)) (L c' 0)) →
    (∀ c c' : Fin h × Fin f, c.1 = c'.1 →
      IsLowerSuperregularPair D ε d (L c' 0) (L c 1)) →
    (∀ c i, i < 2*ℓ → IsLowerSuperregularPair G ε d (L c i) (L c (i+1))) →
    (∀ c (u : Fin 2) (x y : Fin ℓ), y = x ∨ y = paletteAugmentationNext ℓ u x →
      IsLowerSuperregularPair D ε d (L c (2*x.val+if u=0 then 0 else 2)) (L c (2*y.val+1))) ∧
    (∀ c i, i < 2*ℓ → IsLowerSuperregularPair G ε d (L c i) (L c (i+1))) := by
  intro L hAug hClosing hOpening hFill
  refine ⟨?_,hFill⟩
  intro c
  have hTerm : L c (2*ℓ) = L (c.1,finRotate f c.2) 0 := by
    change C (c.1,canonicalSpecialPosition hf (by omega) c.2 (2*ℓ)) =
      C (c.1,canonicalSpecialPosition hf (by omega) (finRotate f c.2) 0)
    rw [canonicalSpecialPosition_terminal]
  apply augmentation_pairs_of_successors_and_boundary_replacements (L c)
    (IsLowerSuperregularPair D ε d)
    (fun A B => lowerSuperregularPair_swap_of_symmetric D hDSymm A B ε d)
    (hAug c) (hClosing c c rfl)
  rw [hTerm]
  exact hOpening c (c.1,finRotate f c.2) rfl

/-- Split the retained undirected edges by their physical labels.
The absorber uses the separately oriented arcs of label zero.
The other labels have symmetric adjacency. -/
def specialReservesFromLabels (retained : SimpleGraph V) (label : Sym2 V → Fin 5)
    (absorber : Digraph V) (i : Fin 5) : Digraph V :=
  if i=0 then absorber else ⟨fun x y => retained.Adj x y ∧ label s(x,y)=i⟩

theorem specialReservesFromLabels_properties
    (retained host : SimpleGraph V) (hRetained : retained ≤ host)
    (label : Sym2 V → Fin 5) (absorber : Digraph V)
    (hAbs : ∀ x y, absorber.Adj x y → retained.Adj x y ∧ label s(x,y)=0) :
    let reserve := specialReservesFromLabels retained label absorber
    reserve 0 = absorber ∧
      (∀ i, i ≠ 0 → ∀ x y, (reserve i).Adj x y → (reserve i).Adj y x) ∧
      Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i)) (unorderedReserveEdges (reserve j))) ∧
      ∀ i, unorderedReserveEdges (reserve i) ⊆ host.edgeSet := by
  intro reserve
  have hZero : reserve 0 = absorber := by simp [reserve,specialReservesFromLabels]
  have hOther (i : Fin 5) (hi : i ≠ 0) (x y : V) :
      (reserve i).Adj x y ↔ retained.Adj x y ∧ label s(x,y)=i := by
    simp [reserve,specialReservesFromLabels,hi]
  have hOwner (i : Fin 5) (x y : V) (hxy : (reserve i).Adj x y) :
      retained.Adj x y ∧ label s(x,y)=i := by
    by_cases hi : i=0
    · subst i
      exact hAbs x y (by rwa [← hZero])
    · exact (hOther i hi x y).mp hxy
  refine ⟨hZero,?_,unorderedReserveEdges_disjoint_of_labels reserve label
    (fun i x y h => (hOwner i x y h).2),?_⟩
  · intro i hi x y hxy
    obtain ⟨hEdge,hLabel⟩ := hOwner i x y hxy
    exact (hOther i hi y x).mpr ⟨hEdge.symm,by simpa only [Sym2.eq_swap] using hLabel⟩
  · intro i e he
    obtain ⟨x,y,hxy,rfl⟩ := he
    exact hRetained (hOwner i x y hxy).1

private theorem abs_sub_scaled_center (x y c p δ ε : ℝ)
    (hp : 0 ≤ p) (hSample : |x-p*y| ≤ δ) (hBase : |y-c| ≤ ε) :
    |x-p*c| ≤ δ+p*ε := by
  calc
    _ = |(x-p*y)+p*(y-c)| := by congr 1; ring
    _ ≤ |x-p*y|+|p*(y-c)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hp]
      exact add_le_add hSample (mul_le_mul_of_nonneg_left hBase hp)

/-- Deterministic part of the normalization and label sampling in
§5.1.3. Apply the discrepancy tests to a reserve obtained at rate
p. Rectangle tests and degree tests together certify the centered
superregularity required by the path constructions. -/
theorem lowerSuperregularPair_of_scaled_discrepancies [Fintype V]
    (D R : Digraph V) (A B : Finset V) (ε₀ ε δ d p d₀ : ℝ)
    (hp : 0 < p) (hδ : 0 ≤ δ) (hε₀ : ε₀ ≤ ε) (hεOne : ε ≤ 1)
    (hTol : 2*δ+p*ε₀ ≤ ε) (hDensityFloor : d₀ ≤ p*d) (hDensityOne : p*d ≤ 1)
    (hBase : IsSuperregularPair D ε₀ d A B)
    (hRect : ∀ X ⊆ A, ∀ Y ⊆ B, (A.card:ℝ)*ε ≤ (X.card:ℝ) →
      (B.card:ℝ)*ε ≤ (Y.card:ℝ) →
        |density R X Y-p*density D X Y| ≤ δ)
    (hOut : ∀ x ∈ A, |profileCount B (outProfile R x)-p*profileCount B (outProfile D x)| ≤
      δ*(B.card:ℝ))
    (hIn : ∀ y ∈ B, |profileCount A (inProfile R y)-p*profileCount A (inProfile D y)| ≤
      δ*(A.card:ℝ)) :
    IsLowerSuperregularPair R ε d₀ A B := by
  obtain ⟨hUniform,hCenter,hBaseOut,hBaseIn⟩ := hBase
  have hCenterSample := hRect A Subset.rfl B Subset.rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
  have hOneError : δ+p*ε₀ ≤ ε := by linarith only [hδ,hTol]
  refine ⟨p*d,hDensityFloor,hDensityOne,?_,?_,?_,?_⟩
  · intro X hX Y hY hx hy
    have hSmall := hUniform X hX Y hY
      ((mul_le_mul_of_nonneg_left hε₀ (Nat.cast_nonneg _)).trans hx)
      ((mul_le_mul_of_nonneg_left hε₀ (Nat.cast_nonneg _)).trans hy)
    have hScaled : |p*(density D X Y-density D A B)| < p*ε₀ := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_lt_mul_of_pos_left hSmall hp
    have hXY := hRect X hX Y hY hx hy
    calc
      _ = |(density R X Y-p*density D X Y)+
          p*(density D X Y-density D A B) - (density R A B-p*density D A B)| := by congr 1; ring
      _ ≤ |(density R X Y-p*density D X Y)+p*(density D X Y-density D A B)| +
          |density R A B-p*density D A B| := abs_sub _ _
      _ ≤ |density R X Y-p*density D X Y| + |p*(density D X Y-density D A B)| +
          |density R A B-p*density D A B| := add_le_add_left (abs_add_le _ _) _
      _ < ε := by linarith only [hXY,hScaled,hCenterSample,hTol]
  · exact (abs_sub_scaled_center _ _ _ p δ ε₀ hp.le hCenterSample hCenter).trans hOneError
  · intro x hx
    have h := abs_sub_scaled_center _ _ (d*(B.card:ℝ)) p (δ*(B.card:ℝ)) (ε₀*(B.card:ℝ))
      hp.le (hOut x hx) (hBaseOut x hx)
    rw [← mul_assoc p d (B.card:ℝ), ← mul_assoc p ε₀ (B.card:ℝ), ← add_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hOneError (Nat.cast_nonneg _))
  · intro y hy
    have h := abs_sub_scaled_center _ _ (d*(A.card:ℝ)) p (δ*(A.card:ℝ)) (ε₀*(A.card:ℝ))
      hp.le (hIn y hy) (hBaseIn y hy)
    rw [← mul_assoc p d (A.card:ℝ), ← mul_assoc p ε₀ (A.card:ℝ), ← add_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hOneError (Nat.cast_nonneg _))

end OverfullWork.ChenShan
