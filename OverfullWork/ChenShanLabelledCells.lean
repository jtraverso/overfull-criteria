module

public import OverfullWork.ChenShanCommonRefinementTransferTests
public import OverfullWork.ChenShanRetainedNormalization
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

variable {I L V : Type*} [Fintype L]

/-- Assemble the pieces of a physical cell over the label classes. -/
noncomputable def labelledCell (pieces : L → I → Finset V) (i : I) : Finset V :=
  univ.biUnion (fun l => pieces l i)

private theorem labelwise_disjoint {labels : L → Finset V}
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    {S : L → Finset V} (hS : ∀ l, S l ⊆ labels l) :
    (↑(univ : Finset L) : Set L).PairwiseDisjoint S :=
  fun l _ k _ h => (hLabels h).mono (hS l) (hS k)

/-- The global cells remain disjoint after the independent adjustments
inside each label class. -/
theorem labelledCell_pairwise_disjoint (labels : L → Finset V)
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (C : L → I → Finset V) (hC : ∀ l i, C l i ⊆ labels l)
    (hDis : ∀ l, Pairwise (fun i j => Disjoint (C l i) (C l j))) :
    Pairwise (fun i j => Disjoint (labelledCell C i) (labelledCell C j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hvi
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hvj
  by_cases h : l = k
  · subst k
    exact disjoint_left.mp (hDis l hij) hl hk
  · exact disjoint_left.mp (hLabels h) (hC l i hl) (hC k j hk)

theorem labelledCell_card (labels : L → Finset V)
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (C : L → I → Finset V) (hC : ∀ l i, C l i ⊆ labels l) (i : I) :
    (labelledCell C i).card = ∑ l, (C l i).card :=
  card_biUnion (labelwise_disjoint hLabels (fun l => hC l i))

/-- No vertex can cancel a change in a different label. Thus the
cardinality of a loss or gain is the sum of its per-label counts. -/
theorem labelledCell_sdiff_card (labels : L → Finset V)
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (B C : L → I → Finset V) (hB : ∀ l i, B l i ⊆ labels l)
    (hC : ∀ l i, C l i ⊆ labels l) (i : I) :
    (labelledCell B i \ labelledCell C i).card = ∑ l, (B l i \ C l i).card := by
  have he : labelledCell B i \ labelledCell C i =
      labelledCell (fun l j => B l j \ C l j) i := by
    ext v
    constructor
    · intro hv
      obtain ⟨hl,hn⟩ := mem_sdiff.mp hv
      obtain ⟨l,_,hvl⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨l,mem_univ _,mem_sdiff.mpr
        ⟨hvl,fun h => hn (mem_biUnion.mpr ⟨l,mem_univ _,h⟩)⟩⟩
    · intro hv
      obtain ⟨l,_,hvl⟩ := mem_biUnion.mp hv
      obtain ⟨hl,hn⟩ := mem_sdiff.mp hvl
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,mem_univ _,hl⟩,?_⟩
      intro h
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
      by_cases he : l = k
      · subst k
        exact hn hk
      · exact disjoint_left.mp (hLabels he) (hB l i hl) (hC k i hk)
  rw [he]
  exact labelledCell_card labels hLabels _ (fun l j => sdiff_subset.trans (hB l j)) i

theorem labelledCell_profileCount (labels : L → Finset V)
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (C : L → I → Finset V) (hC : ∀ l i, C l i ⊆ labels l) (i : I) (Q : Finset V) :
    profileCount (labelledCell C i) Q = ∑ l, profileCount (C l i) Q := by
  unfold profileCount
  have hEq : labelledCell C i ∩ Q = labelledCell (fun l j => C l j ∩ Q) i :=
    biUnion_inter _ _ _
  rw [hEq,labelledCell_card labels hLabels _ (fun l j => inter_subset_left.trans (hC l j))]
  push_cast
  rfl

/-- Combine the spanning partitions obtained independently in the
label classes. Membership in an original label is preserved. -/
theorem labelledCell_biUnion_eq [Fintype I] (B C : L → I → Finset V)
    (hCover : ∀ l, univ.biUnion (C l) = univ.biUnion (B l)) :
    univ.biUnion (labelledCell C) = univ.biUnion (labelledCell B) := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hi
    have h : v ∈ univ.biUnion (B l) := hCover l ▸ mem_biUnion.mpr ⟨i,mem_univ _,hl⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hj⟩⟩
  · intro hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hi
    have h : v ∈ univ.biUnion (C l) := (hCover l).symm ▸ mem_biUnion.mpr ⟨i,mem_univ _,hl⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hj⟩⟩

/-- The transfer budgets add across labels. In particular, the cells
of the two siblings still have no losses after assembling the labels. -/
theorem labelled_three_cell_adjustment {K : Type*}
    (labels : L → Finset V) (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (B C : L → K × Fin 3 → Finset V) (hB : ∀ l p, B l p ⊆ labels l)
    (hC : ∀ l p, C l p ⊆ labels l) (c u : L → ℕ)
    (hChange : ∀ l, ThreeCellAdjustmentBounds (B l) (C l) (c l) (u l)) :
    ThreeCellAdjustmentBounds (labelledCell B) (labelledCell C) (∑ l, c l) (∑ l, u l) := by
  constructor
  · intro p
    rw [labelledCell_sdiff_card labels hLabels B C hB hC]
    have h := sum_le_sum (s := (univ : Finset L)) (fun l _ => (hChange l).removed p)
    by_cases hp : p.2 = 0 <;> simpa only [hp,ite_true,ite_false,sum_const_zero] using h
  · intro p
    rw [labelledCell_sdiff_card labels hLabels C B hC hB]
    have h := sum_le_sum (s := (univ : Finset L)) (fun l _ => (hChange l).inserted p)
    by_cases hp : p.2 = 0 <;> simpa only [hp,ite_true,ite_false,sum_add_distrib] using h


/-- The complete cell contains the old original vertices that survived
the moves in their respective labels. All other vertices are added. -/
noncomputable def labelledOriginal (O C : L → I → Finset V) (i : I) : Finset V :=
  labelledCell (fun l j => O l j ∩ C l j) i

noncomputable def labelledAdded [Fintype I] (O C : L → I → Finset V) : Finset V :=
  univ.biUnion (fun i => labelledCell C i \ labelledOriginal O C i)

theorem labelledCell_inter_added [Fintype I] (O C : L → I → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (labelledCell C i) (labelledCell C j))) (i : I) :
    labelledCell C i ∩ labelledAdded O C = labelledCell C i \ labelledOriginal O C i := by
  ext v
  constructor
  · rintro hv
    obtain ⟨hC, hU⟩ := mem_inter.mp hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hU
    have he : j = i := by
      by_contra h
      exact disjoint_left.mp (hDis h) (mem_sdiff.mp hj).1 hC
    simpa only [he] using hj
  · intro hv
    exact mem_inter.mpr ⟨(mem_sdiff.mp hv).1,mem_biUnion.mpr ⟨i,mem_univ _,hv⟩⟩

theorem labelledCell_sdiff_added [Fintype I] (O C : L → I → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (labelledCell C i) (labelledCell C j))) (i : I) :
    labelledCell C i \ labelledAdded O C = labelledOriginal O C i := by
  have hOC : labelledOriginal O C i ⊆ labelledCell C i := by
    intro v hv
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨l,mem_univ _,(mem_inter.mp hl).2⟩
  have h := labelledCell_inter_added O C hDis i
  ext v
  have hv : (v ∈ labelledCell C i ∧ v ∈ labelledAdded O C) ↔
      v ∈ labelledCell C i ∧ v ∉ labelledOriginal O C i := by
    have hh := congrArg (fun S : Finset V => v ∈ S) h
    simpa only [mem_inter,mem_sdiff] using Iff.of_eq hh
  simp only [mem_sdiff]
  have hImp : v ∈ labelledOriginal O C i → v ∈ labelledCell C i := fun hv => hOC hv
  tauto

/-- Exact sizes, few added vertices, and the two assertions on original
neighbors required by retained normalization. The loss allowances and
the degree budgets are checked per label; the added fraction is paid
by their sum on the complete cell. -/
theorem labelled_normalization_data [Fintype I]
    (labels : L → Finset V)
    (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (B C O : L → I → Finset V)
    (hC : ∀ l i, C l i ⊆ labels l) (hO : ∀ l i, O l i ⊆ B l i)
    (hDis : ∀ l, Pairwise (fun i j => Disjoint (C l i) (C l j)))
    (m u : L → ℕ) (loss : L → I → ℕ)
    (hOriginalSize : ∀ l i, (O l i).card = m l)
    (hFinalSize : ∀ l i, (C l i).card = m l+u l)
    (hLoss : ∀ l i, (B l i \ C l i).card ≤ loss l i)
    (Q : V → Finset V) (request : V → I → Prop) (ρ : V → I → ℝ)
    (d ε₀ α γ : ℝ) (hρ₀ : ∀ x i, 0 ≤ ρ x i) (hρ₁ : ∀ x i, ρ x i ≤ 1)
    (hAddedBudget : ∀ i, (∑ l, ((loss l i:ℝ)+u l)) ≤ γ*(∑ l, ((m l:ℝ)+u l)))
    (hError : ∀ l i, ε₀*(m l:ℝ)+loss l i+u l ≤ α*((m l:ℝ)+u l))
    (hOldCap : ∀ x ∈ labelledAdded O C, ∀ i, request x i → ∀ l,
      d*((m l:ℝ)+u l)+loss l i ≤ profileCount (O l i) (Q x))
    (hOldDegree : ∀ x ∉ labelledAdded O C, ∀ i, request x i → ∀ l,
      |profileCount (O l i) (Q x)-ρ x i*(m l:ℝ)| ≤ ε₀*(m l:ℝ)) :
    let A := labelledCell C
    let U := labelledAdded O C
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    (∀ i, (A i).card = ∑ l, (m l+u l)) ∧
    (∀ i, (((A i) ∩ U).card:ℝ) ≤ γ*(A i).card) ∧
    (∀ x ∈ U, ∀ i, request x i → d*(A i).card ≤ profileCount (A i \ U) (Q x)) ∧
    (∀ x ∉ U, ∀ i, request x i →
      |profileCount (A i \ U) (Q x)-ρ x i*(A i).card| ≤ α*(A i).card) := by
  intro A U
  let P (l : L) (i : I) := O l i ∩ C l i
  have hP (l : L) (i : I) : P l i ⊆ labels l := inter_subset_right.trans (hC l i)
  have hPair := labelledCell_pairwise_disjoint labels hLabels C hC hDis
  have hSize (i : I) : (A i).card = ∑ l, (m l+u l) := by
    rw [show A i = labelledCell C i from rfl,labelledCell_card labels hLabels C hC]
    simp only [hFinalSize]
  have hSizeR (i : I) : ((A i).card:ℝ) = ∑ l, ((m l:ℝ)+u l) := by exact_mod_cast hSize i
  have hProfile (i : I) (x : V) :
      profileCount (A i \ U) (Q x) = ∑ l, profileCount (P l i) (Q x) := by
    change profileCount (labelledCell C i \ labelledAdded O C) (Q x) = _
    rw [labelledCell_sdiff_added O C hPair]
    exact labelledCell_profileCount labels hLabels P hP i (Q x)
  have hRemain (l : L) (i : I) := surviving_original_cell_bounds
    (B l i) (C l i) (O l i) (hO l i) (hOriginalSize l i).ge (hFinalSize l i) (hLoss l i)
  have hTransport (l : L) (i : I) (x : V) := degree_bounds_after_cell_transfers
    (B l i) (C l i) (O l i) (Q x) (hO l i) (hOriginalSize l i).ge (hFinalSize l i)
    (hLoss l i) (ε := ε₀) (d := d) (hρ₀ x i) (hρ₁ x i) (t := u l) (by
      rw [hOriginalSize,hFinalSize,Nat.cast_add]
      rw [show (m l:ℝ)-((m l:ℝ)+u l) = -(u l:ℝ) by ring,abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)])
  refine ⟨hPair,hSize,?_,?_,?_⟩
  · intro i
    have hCard := labelledCell_sdiff_card labels hLabels C P hC hP i
    change (labelledCell C i \ labelledOriginal O C i).card = _ at hCard
    change (((labelledCell C i ∩ labelledAdded O C).card:ℝ)) ≤ _
    rw [labelledCell_inter_added O C hPair,hCard,hSizeR]
    push_cast
    refine (sum_le_sum fun l _ => ?_).trans (hAddedBudget i)
    have h := (hRemain l i).2.2.2
    exact_mod_cast h
  · intro x hx i hi
    rw [hProfile,hSizeR,mul_sum]
    apply sum_le_sum
    intro l _
    have h := (hTransport l i x).2 (by
      simpa only [hFinalSize,Nat.cast_add] using hOldCap x hx i hi l)
    rw [(hRemain l i).1] at h
    simpa only [hFinalSize,Nat.cast_add] using h
  · intro x hx i hi
    rw [hProfile,hSizeR,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    have h := (hTransport l i x).1 (by
      simpa only [hOriginalSize] using hOldDegree x hx i hi l)
    rw [(hRemain l i).1,hOriginalSize,hFinalSize,Nat.cast_add] at h
    exact h.trans (hError l i)


/-- Put the assembled, equalized label classes directly into the
undirected normalization. The clean profiles are measured in the
original host. The retained graph contains exactly the prescribed
quota at each added vertex on every requested opposite cell. -/
theorem exists_retained_normalization_from_labelled_cells {K : Type*} [Fintype I]
    (τ ε δ : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (labels : L → Finset V) (B C O : L → I → Finset V)
        (m u : L → ℕ) (loss : L → I → ℕ) (owner : V → K) (parent : I → K)
        (request : V → I → Prop) (ρ : K → K → ℝ) (d ε₀ α γ : ℝ),
      Pairwise (fun l k => Disjoint (labels l) (labels k)) →
      (∀ l i, B l i ⊆ labels l) → (∀ l, univ.biUnion (C l) = univ.biUnion (B l)) →
      (∀ l i, O l i ⊆ B l i) →
      (∀ l, Pairwise (fun i j => Disjoint (C l i) (C l j))) →
      (∀ l i, (O l i).card = m l) → (∀ l i, (C l i).card = m l+u l) →
      (∀ l i, (B l i \ C l i).card ≤ loss l i) →
      (∀ i x, x ∈ labelledCell C i → owner x = parent i) →
      (∀ x i, request x i → x ∉ labelledCell C i) →
      τ*Fintype.card V ≤ (∑ l, ((m l:ℝ)+u l)) →
      (∀ a b, ρ a b = ρ b a) → (∀ a b, 0 < ρ a b) → (∀ a b, ρ a b ≤ 1) →
      0 ≤ d → (∀ a b, d ≤ ρ a b) → 0 ≤ α → 0 ≤ γ →
      (∀ i, (∑ l, ((loss l i:ℝ)+u l)) ≤ γ*(∑ l, ((m l:ℝ)+u l))) →
      (∀ l i, ε₀*(m l:ℝ)+loss l i+u l ≤ α*((m l:ℝ)+u l)) →
      (∀ x ∈ labelledAdded O C, ∀ i, request x i → ∀ l,
        ⌈d*((m l:ℝ)+u l)+loss l i⌉₊ ≤ ((O l i).filter (G.Adj x)).card) →
      (∀ x ∉ labelledAdded O C, ∀ i, request x i → ∀ l,
        |profileCount (O l i) (outProfile (retainedDigraph G) x) -
          ρ (owner x) (parent i)*(m l:ℝ)| ≤ ε₀*(m l:ℝ)) →
      let A := labelledCell C
      let U := labelledAdded O C
      univ.biUnion A = univ.biUnion (labelledCell B) ∧
      ∃ R : SimpleGraph V, R ≤ G ∧
        (∀ x ∈ U, ∀ y ∈ U, ¬R.Adj x y) ∧
        (∀ x ∈ U, ∀ i, request x i →
          ((A i).filter (R.Adj x)).card = ⌊d*(A i).card⌋₊) ∧
        (∀ x i, request x i →
          |(((A i).filter (R.Adj x)).card : ℝ)-d*(A i).card| ≤
            max 1 ((α+δ+γ)*(A i).card)) ∧
        (∀ i j, i ≠ j → ∀ X ⊆ A i, ∀ Y ⊆ A j,
          ε*((A i).card:ℝ) ≤ X.card → ε*((A j).card:ℝ) ≤ Y.card →
          |density (retainedDigraph R) X Y -
            (d/ρ (parent i) (parent j))*density (retainedDigraph G) X Y| ≤ δ+2*γ/ε) := by
  refine ⟨coarseSamplingOrder (Fintype.card I) τ ε δ,?_⟩
  intro V _ hn G labels B C O m u loss owner parent request ρ d ε₀ α γ
    hLabels hB hCover hO hDis hOriginal hFinal hLoss hParent hOpp hMin
    hSym hρ hρ₁ hd hdρ hα hγ hAddedBudget hError hOldCap hOldDegree A U
  have hN := exists_retained_normalization (I := I) (K := K) τ ε δ hτ hε hδ (V := V)
  have hC (l : L) (i : I) : C l i ⊆ labels l := by
    intro v hv
    have h : v ∈ univ.biUnion (C l) := mem_biUnion.mpr ⟨i,mem_univ _,hv⟩
    rw [hCover l] at h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact hB l j hj
  have hProfile (T : Finset V) (x : V) :
      profileCount T (outProfile (retainedDigraph G) x) = (T.filter (G.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ T ∩ (univ.filter (G.Adj x)) ↔ y ∈ T.filter (G.Adj x)
    simp
  obtain ⟨hPair,hSize,hAdded,hCap,hDegree⟩ := labelled_normalization_data
    labels hLabels B C O hC hO hDis m u loss hOriginal hFinal hLoss
    (outProfile (retainedDigraph G)) request (fun x i => ρ (owner x) (parent i))
    d ε₀ α γ (fun x i => (hρ (owner x) (parent i)).le) (fun x i => hρ₁ (owner x) (parent i))
    hAddedBudget hError (fun x hx i hi l => by
      rw [hProfile]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hOldCap x hx i hi l)) hOldDegree
  have hSizeR (i : I) : ((A i).card:ℝ) = ∑ l, ((m l:ℝ)+u l) := by exact_mod_cast hSize i
  refine ⟨labelledCell_biUnion_eq B C hCover,?_⟩
  exact hN hn G U A owner parent request ρ d α γ hPair hParent hOpp
    (fun i => hMin.trans_eq (hSizeR i).symm) hAdded hSym hρ hd hdρ hα hγ
    (fun x hx i hi => by simpa only [hProfile] using hCap x hx i hi)
    (fun x hx i hi => by simpa only [hProfile] using hDegree x hx i hi)

end OverfullWork.ChenShan
