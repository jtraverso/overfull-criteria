module

public import OverfullWork.ChenShanLabelledCells
public import OverfullWork.OsthusStadenNestedRefinement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

/-- One cell for each walk visit and second-refinement index. -/
structure ProductRefinement {V J K : Type*} [Fintype J] [Fintype K]
    (P : Finset V) (m : ℕ) where
  cells : J × K → Finset V
  size : ∀ p, (cells p).card = m
  disjoint : Pairwise (fun a b => Disjoint (cells a) (cells b))
  cover : univ.biUnion cells = P

namespace ProductRefinement

variable {V J K : Type*} [Fintype J] [Fintype K] {P : Finset V} {m : ℕ}

noncomputable def row (R : ProductRefinement (J := J) (K := K) P m) (j : J) : Finset V :=
  univ.biUnion (fun k : K => R.cells (j,k))

noncomputable def column (R : ProductRefinement (J := J) (K := K) P m) (k : K) : Finset V :=
  univ.biUnion (fun j : J => R.cells (j,k))

theorem row_card (R : ProductRefinement (J := J) (K := K) P m) (j : J) :
    (R.row j).card = Fintype.card K*m := by
  unfold row
  rw [card_biUnion (fun a _ b _ h => R.disjoint (fun e => h (congrArg Prod.snd e)))]
  simp [R.size]

theorem column_card (R : ProductRefinement (J := J) (K := K) P m) (k : K) :
    (R.column k).card = Fintype.card J*m := by
  unfold column
  rw [card_biUnion (fun a _ b _ h => R.disjoint (fun e => h (congrArg Prod.fst e)))]
  simp [R.size]

theorem parent_card (R : ProductRefinement (J := J) (K := K) P m) :
    P.card = Fintype.card J*Fintype.card K*m := by
  rw [← R.cover,card_biUnion (fun a _ b _ h => R.disjoint h)]
  simp [R.size]

theorem rows_cover (R : ProductRefinement (J := J) (K := K) P m) :
    univ.biUnion R.row = P := by
  calc
    _ = univ.biUnion R.cells := by
      ext x
      simp only [row,mem_biUnion,mem_univ,true_and]
      exact ⟨fun ⟨j,k,h⟩ => ⟨(j,k),h⟩,fun ⟨⟨j,k⟩,h⟩ => ⟨j,k,h⟩⟩
    _ = _ := R.cover

theorem columns_cover (R : ProductRefinement (J := J) (K := K) P m) :
    univ.biUnion R.column = P := by
  calc
    _ = univ.biUnion R.cells := by
      ext x
      simp only [column,mem_biUnion,mem_univ,true_and]
      exact ⟨fun ⟨k,j,h⟩ => ⟨(j,k),h⟩,fun ⟨⟨j,k⟩,h⟩ => ⟨k,j,h⟩⟩
    _ = _ := R.cover

theorem rows_disjoint (R : ProductRefinement (J := J) (K := K) P m) :
    Pairwise (fun j k => Disjoint (R.row j) (R.row k)) := by
  intro j k hjk
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (R.disjoint (fun e => hjk (congrArg Prod.fst e))) ha hb

theorem columns_disjoint (R : ProductRefinement (J := J) (K := K) P m) :
    Pairwise (fun j k => Disjoint (R.column j) (R.column k)) := by
  intro j k hjk
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (R.disjoint (fun e => hjk (congrArg Prod.snd e))) ha hb

private theorem centred_profile_biUnion {V X : Type*} [Fintype X]
    (S : X → Finset V) (hDis : Pairwise (fun j k => Disjoint (S j) (S k)))
    (Q : Finset V) {d η : ℝ}
    (hDegree : ∀ j, |profileCount (S j) Q-d*(S j).card| ≤ η*(S j).card) :
    |profileCount (univ.biUnion S) Q-d*(univ.biUnion S).card| ≤ η*(univ.biUnion S).card := by
  have hCard : ((univ.biUnion S).card:ℝ) = ∑ j, ((S j).card:ℝ) := by
    rw [card_biUnion (fun j _ k _ h => hDis h),Nat.cast_sum]
  have hCount : profileCount (univ.biUnion S) Q = ∑ j, profileCount (S j) Q := by
    unfold profileCount
    rw [biUnion_inter,card_biUnion (fun j _ k _ h =>
      (hDis h).mono inter_subset_left inter_subset_left),Nat.cast_sum]
  rw [hCount,hCard,mul_sum,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hDegree j)

private theorem relative_profile_of_centered_counts {V : Type*} (P A Q : Finset V)
    {l : ℕ} {d η ε : ℝ} (hl : 0 < l) (hSize : P.card = l*A.card)
    (hε : 0 ≤ ε) (hTolerance : 2*η ≤ ε^2)
    (hP : |profileCount P Q-d*P.card| ≤ η*P.card)
    (hA : |profileCount A Q-d*A.card| ≤ η*A.card)
    (hLarge : ε*P.card ≤ profileCount P Q) :
    |profileCount A Q-profileCount P Q/(l:ℝ)| ≤ ε*(profileCount P Q/(l:ℝ)) := by
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hsR : (P.card:ℝ) = (l:ℝ)*A.card := by exact_mod_cast hSize
  have hRatio : (P.card:ℝ)/(l:ℝ) = A.card := by
    rw [hsR,mul_comm,mul_div_cancel_right₀ _ hlR.ne']
  have hD : d*(P.card:ℝ)/(l:ℝ) = d*A.card := by rw [mul_div_assoc,hRatio]
  have hScaled := div_le_div_of_nonneg_right hP hlR.le
  rw [← abs_of_pos hlR,← abs_div,sub_div,hD,abs_of_pos hlR,mul_div_assoc] at hScaled
  rw [hRatio] at hScaled
  have hLower := div_le_div_of_nonneg_right hLarge hlR.le
  rw [mul_div_assoc,hRatio] at hLower
  have hg := mul_le_mul_of_nonneg_left hLower hε
  calc
    _ = |(profileCount A Q-d*A.card)-(profileCount P Q/(l:ℝ)-d*A.card)| := by congr 1; ring
    _ ≤ |profileCount A Q-d*A.card| + |profileCount P Q/(l:ℝ)-d*A.card| := abs_sub _ _
    _ ≤ η*A.card+η*A.card := add_le_add hA hScaled
    _ = (2*η)*A.card := by ring
    _ ≤ ε^2*A.card := mul_le_mul_of_nonneg_right hTolerance (Nat.cast_nonneg _)
    _ ≤ _ := by nlinarith only [hg]

/-- Centered degree bounds on the product cells imply relative
uniformity in both projections. This is the required-pair branch
of (BST5) and (BST8). The other branch supplies the uniformity from
ordinary thinning. -/
theorem uniform_marginals {X : Type*}
    (R : ProductRefinement (J := J) (K := K) P m)
    (profiles : X → Finset V) (required : X → Prop) (d : X → ℝ)
    {η ε : ℝ} (hε : 0 ≤ ε) (hTol : 2*η ≤ ε^2)
    (hCentred : ∀ x, required x → ∀ p,
      |profileCount (R.cells p) (profiles x)-d x*(R.cells p).card| ≤ η*(R.cells p).card)
    (hOrdRow : ∀ x, ¬required x → ∀ j, ε*P.card ≤ profileCount P (profiles x) →
      |profileCount (R.row j) (profiles x)-profileCount P (profiles x)/(Fintype.card J:ℝ)| ≤
        ε*(profileCount P (profiles x)/(Fintype.card J:ℝ)))
    (hOrdColumn : ∀ x, ¬required x → ∀ k, ε*P.card ≤ profileCount P (profiles x) →
      |profileCount (R.column k) (profiles x)-profileCount P (profiles x)/(Fintype.card K:ℝ)| ≤
        ε*(profileCount P (profiles x)/(Fintype.card K:ℝ))) :
    (∀ j, UniformProfileCell profiles P (R.row j) (Fintype.card J) ε) ∧
    (∀ k, UniformProfileCell profiles P (R.column k) (Fintype.card K) ε) := by
  have hP (x : X) (hx : required x) :
      |profileCount P (profiles x)-d x*P.card| ≤ η*P.card := by
    rw [← R.cover]
    exact centred_profile_biUnion R.cells R.disjoint _ (hCentred x hx)
  constructor
  · intro j x hx
    by_cases hr : required x
    · have hPos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
      exact relative_profile_of_centered_counts P (R.row j) (profiles x) hPos
        (by rw [R.parent_card,R.row_card,Nat.mul_assoc]) hε hTol (hP x hr)
        (centred_profile_biUnion _ (fun a b h => R.disjoint (fun e => h (congrArg Prod.snd e)))
          _ (fun k => hCentred x hr (j,k))) hx
    · exact hOrdRow x hr j hx
  · intro k x hx
    by_cases hr : required x
    · have hPos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨k⟩
      exact relative_profile_of_centered_counts P (R.column k) (profiles x) hPos
        (by rw [R.parent_card,R.column_card,Nat.mul_comm (Fintype.card J),Nat.mul_assoc])
        hε hTol (hP x hr)
        (centred_profile_biUnion _ (fun a b h => R.disjoint (fun e => h (congrArg Prod.fst e)))
          _ (fun j => hCentred x hr (j,k))) hx
    · exact hOrdColumn x hr k hx


/-- Assemble the required and ordinary coarse-pair branches using the
actual discrepancies of the retained graph. Each ordinary source can
have a different rate, which is constant across the parent and each
of its projected cells. -/
theorem uniform_marginals_after_pairwise_thinning {X : Type*}
    (R : ProductRefinement (J := J) (K := K) P m)
    (before after : X → Finset V) (required : X → Prop) (d rate : X → ℝ)
    {η ε₀ ε δ : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) (hTol : 2*η ≤ ε^2)
    (hError : (2+ε₀)*δ ≤ (ε-ε₀)*ε)
    (hCentred : ∀ x, required x → ∀ p,
      |profileCount (R.cells p) (after x)-d x*(R.cells p).card| ≤ η*(R.cells p).card)
    (hRate : ∀ x, ¬required x → 0 < rate x ∧ rate x*ε₀+δ ≤ ε)
    (hParent : ∀ x, ¬required x →
      |profileCount P (after x)-rate x*profileCount P (before x)| ≤ δ*P.card)
    (hBaseRows : ∀ j, UniformProfileCell before P (R.row j) (Fintype.card J) ε₀)
    (hBaseCols : ∀ k, UniformProfileCell before P (R.column k) (Fintype.card K) ε₀)
    (hRows : ∀ x, ¬required x → ∀ j,
      |profileCount (R.row j) (after x)-rate x*profileCount (R.row j) (before x)| ≤ δ*(R.row j).card)
    (hCols : ∀ x, ¬required x → ∀ k,
      |profileCount (R.column k) (after x)-rate x*profileCount (R.column k) (before x)| ≤
        δ*(R.column k).card) :
    (∀ j, UniformProfileCell after P (R.row j) (Fintype.card J) ε) ∧
    (∀ k, UniformProfileCell after P (R.column k) (Fintype.card K) ε) := by
  have hOrd (x : X) (hx : ¬required x) (A : Finset V) {l : ℕ} (hl : 0 < l)
      (hSize : P.card = l*A.card) (hBase : UniformProfileCell before P A l ε₀)
      (hCell : |profileCount A (after x)-rate x*profileCount A (before x)| ≤ δ*A.card) :
      UniformProfileCell (fun _ : Unit => after x) P A l ε :=
    uniformProfileCell_of_scaled_discrepancies (fun _ : Unit => before x) (fun _ : Unit => after x)
      P A hl hSize (hRate x hx).1 hε₀ hε (hRate x hx).2 hError
      (fun _ => hBase x) (fun _ => hParent x hx) (fun _ => hCell)
  apply R.uniform_marginals after required d (hε₀.trans hε) hTol hCentred
  · intro x hx j
    exact hOrd x hx (R.row j) (Fintype.card_pos_iff.mpr ⟨j⟩)
      (by rw [R.parent_card,R.row_card,Nat.mul_assoc]) (hBaseRows j) (hRows x hx j) ()
  · intro x hx k
    exact hOrd x hx (R.column k) (Fintype.card_pos_iff.mpr ⟨k⟩)
      (by rw [R.parent_card,R.column_card,Nat.mul_comm (Fintype.card J),Nat.mul_assoc])
      (hBaseCols k) (hCols x hx k) ()

/-- Use the degree estimates of retained normalization, with the
rounding allowance absorbed at the scale of a product cell. For an
undirected retained graph both neighborhood directions agree. -/
theorem uniform_marginals_from_normalized_degrees [Fintype V]
    (R : ProductRefinement (J := J) (K := K) P m)
    (G : SimpleGraph V) (required : V → Prop) (d ξ η ε : ℝ)
    (hξ : ξ ≤ η) (hRound : 1 ≤ η*(m:ℝ)) (hε : 0 ≤ ε) (hTol : 2*η ≤ ε^2)
    (hDegree : ∀ x, required x → ∀ p,
      |(((R.cells p).filter (G.Adj x)).card:ℝ)-d*(R.cells p).card| ≤
        max 1 (ξ*(R.cells p).card))
    (hOrdRow : ∀ x, ¬required x → ∀ j, ε*P.card ≤ profileCount P (outProfile (retainedDigraph G) x) →
      |profileCount (R.row j) (outProfile (retainedDigraph G) x)-
        profileCount P (outProfile (retainedDigraph G) x)/(Fintype.card J:ℝ)| ≤
        ε*(profileCount P (outProfile (retainedDigraph G) x)/(Fintype.card J:ℝ)))
    (hOrdColumn : ∀ x, ¬required x → ∀ k, ε*P.card ≤ profileCount P (outProfile (retainedDigraph G) x) →
      |profileCount (R.column k) (outProfile (retainedDigraph G) x)-
        profileCount P (outProfile (retainedDigraph G) x)/(Fintype.card K:ℝ)| ≤
        ε*(profileCount P (outProfile (retainedDigraph G) x)/(Fintype.card K:ℝ))) :
    (∀ j, UniformProfileCell (outProfile (retainedDigraph G)) P (R.row j) (Fintype.card J) ε ∧
          UniformProfileCell (inProfile (retainedDigraph G)) P (R.row j) (Fintype.card J) ε) ∧
    (∀ k, UniformProfileCell (outProfile (retainedDigraph G)) P (R.column k) (Fintype.card K) ε ∧
          UniformProfileCell (inProfile (retainedDigraph G)) P (R.column k) (Fintype.card K) ε) := by
  have hProfile (A : Finset V) (x : V) :
      profileCount A (outProfile (retainedDigraph G) x) = (A.filter (G.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ A ∩ (univ.filter (G.Adj x)) ↔ y ∈ A.filter (G.Adj x)
    simp
  have hCentered (x : V) (hx : required x) (p : J × K) :
      |profileCount (R.cells p) (outProfile (retainedDigraph G) x)-d*(R.cells p).card| ≤
        η*(R.cells p).card := by
    rw [hProfile]
    exact (hDegree x hx p).trans (max_le (by simpa only [R.size] using hRound)
      (mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg _)))
  obtain ⟨hRow,hCol⟩ := R.uniform_marginals (outProfile (retainedDigraph G))
    required (fun _ => d) hε hTol hCentered hOrdRow hOrdColumn
  have hEq : inProfile (retainedDigraph G) = outProfile (retainedDigraph G) := by
    funext x
    ext v
    change v ∈ univ.filter (fun z => G.Adj z x) ↔ v ∈ univ.filter (G.Adj x)
    simp only [mem_filter,mem_univ,true_and]
    exact G.adj_comm _ _
  rw [hEq]
  exact ⟨fun j => ⟨hRow j,hRow j⟩,fun k => ⟨hCol k,hCol k⟩⟩

end ProductRefinement

/-- The product refinement formed by combining the label pieces of
each pair of refinement indices within a coarse cluster. -/
noncomputable def labelledProductRefinement {I L V J K : Type*}
    [Fintype L] [Fintype J] [Fintype K]
    (labels : L → Finset V) (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (C : L → I × (J × K) → Finset V) (hLabel : ∀ l p, C l p ⊆ labels l)
    (hDis : ∀ l, Pairwise (fun p q => Disjoint (C l p) (C l q)))
    (P : I → Finset V) (size : L → ℕ)
    (hSize : ∀ l p, (C l p).card = size l)
    (hCover : ∀ i, univ.biUnion (fun p : J × K => labelledCell C (i,p)) = P i)
    (i : I) : ProductRefinement (J := J) (K := K) (P i) (∑ l, size l) where
  cells p := labelledCell C (i,p)
  size p := by rw [labelledCell_card labels hLabels C hLabel]; simp only [hSize]
  disjoint := fun p q hp => labelledCell_pairwise_disjoint labels hLabels C hLabel hDis
    (fun he : (i,p) = (i,q) => hp (congrArg Prod.snd he))
  cover := hCover i

end OverfullWork.ChenShan
