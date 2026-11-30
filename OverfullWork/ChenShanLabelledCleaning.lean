module

public import OverfullWork.ChenShanAdjustedPairRegularity
public import OverfullWork.ChenShanWalkCleaningBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs DirectedClusterQuotient DirectedPairEnergy
open scoped Classical

/-- Choose equally sized cleaned cells without changing any label.
The deleted vertices of a coarse cluster can all be charged to each
one of its cells, with the explicit resulting loss on the union. -/
theorem exists_equal_labelled_cleaning {V K J : Type*} [Fintype J]
    (A : K → J → Finset V) (good : K → Finset V) (m lost : ℕ) (hlost : lost ≤ m)
    (hSize : ∀ k j, (A k j).card = m)
    (hDis : ∀ k, Pairwise (fun i j => Disjoint (A k i) (A k j)))
    (hLost : ∀ k, (univ.biUnion (A k) \ good k).card ≤ lost) :
    ∃ C : K → J → Finset V,
      (∀ k j, C k j ⊆ A k j ∩ good k ∧ (C k j).card = m-lost) ∧
      (∀ k, univ.biUnion (C k) ⊆ good k) ∧
      (∀ k j, (A k j \ C k j).card = lost) ∧
      ∀ k, (univ.biUnion (A k) \ univ.biUnion (C k)).card = Fintype.card J*lost := by
  have available (k : K) (j : J) : m-lost ≤ (A k j ∩ good k).card := by
    have hSub : A k j \ good k ⊆ univ.biUnion (A k) \ good k :=
      sdiff_subset_sdiff (subset_biUnion_of_mem _ (mem_univ j)) Subset.rfl
    have hCap := (card_le_card hSub).trans (hLost k)
    have hC := card_sdiff_add_card_inter (A k j) (good k)
    rw [hSize] at hC
    omega
  choose C hSub hCard using fun k j => exists_subset_card_eq (available k j)
  have hUnion (k : K) : univ.biUnion (C k) ⊆ univ.biUnion (A k) := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,mem_univ _,(mem_inter.mp (hSub k j hj)).1⟩
  have hCD (k : K) : Pairwise (fun i j => Disjoint (C k i) (C k j)) :=
    fun i j h => (hDis k h).mono ((hSub k i).trans inter_subset_left) ((hSub k j).trans inter_subset_left)
  refine ⟨C,fun k j => ⟨hSub k j,hCard k j⟩,?_,?_,?_⟩
  · intro k x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp (hSub k j hj)).2
  · intro k j
    rw [card_sdiff_of_subset ((hSub k j).trans inter_subset_left),hSize,hCard]
    omega
  · intro k
    rw [card_sdiff_of_subset (hUnion k),card_biUnion (fun _ _ _ _ h => hDis k h),
      card_biUnion (fun _ _ _ _ h => hCD k h)]
    simp only [hSize,hCard,sum_const,card_univ,nsmul_eq_mul,← Nat.mul_sub_left_distrib]
    rw [Nat.sub_sub_self hlost]
    rfl

/-- Additional trimming of a cleaned pair keeps its original density
as a center. The error accounts for the actual number of deletions
on each side. -/
theorem centered_superregular_after_labelled_trim {V : Type*} [Fintype V]
    (G : Digraph V) {A B C D : Finset V} (hC : C ⊆ A) (hD : D ⊆ B)
    {ε η ρ : ℝ} (hη : η ≤ 1) (hTol : 2*ε ≤ η)
    (hρ : 0 ≤ ρ) (hρOne : ρ ≤ 1)
    (hPayC : ε*(A.card:ℝ)+2*((A \ C).card:ℝ) ≤ η*C.card)
    (hPayD : ε*(B.card:ℝ)+2*((B \ D).card:ℝ) ≤ η*D.card)
    (hPair : IsSuperregularPair G ε ρ A B) :
    IsSuperregularPair G η ρ C D := by
  have hScale (X Y : Finset V)
      (hPay : ε*(X.card:ℝ)+2*((X \ Y).card:ℝ) ≤ η*Y.card) :
      (X.card:ℝ)*ε ≤ η*Y.card ∧ (X.card:ℝ)*ε ≤ Y.card := by
    have h₀ : (0:ℝ) ≤ (X \ Y).card := Nat.cast_nonneg _
    have h₁ : (X.card:ℝ)*ε ≤ η*Y.card := by linarith only [h₀,hPay]
    exact ⟨h₁,h₁.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hη)⟩
  have hCenter := hPair.1 C hC D hD (hScale A C hPayC).2 (hScale B D hPayD).2
  have hTrim (X Y Q : Finset V) (hYX : Y ⊆ X)
      (hPay : ε*(X.card:ℝ)+2*((X \ Y).card:ℝ) ≤ η*Y.card)
      (hDeg : |profileCount X Q-ρ*X.card| ≤ ε*X.card) :
      |profileCount Y Q-ρ*Y.card| ≤ η*Y.card := by
    have hGap : |(X.card:ℝ)-Y.card| = ((X \ Y).card:ℝ) := by
      have hLe : (Y.card:ℝ) ≤ X.card := by exact_mod_cast card_le_card hYX
      rw [abs_of_nonneg (sub_nonneg.mpr hLe),card_sdiff_of_subset hYX,Nat.cast_sub (card_le_card hYX)]
    have hChange : ((max (X \ (Y \ ∅)).card ((Y \ ∅) \ X).card : ℕ):ℝ) ≤ (X \ Y).card := by
      simp [sdiff_eq_empty_iff_subset.mpr hYX]
    have h := cleaned_profile_after_walk_adjustment X Y ∅ Q hρ hρOne hDeg hChange hGap.le
    simp only [sdiff_empty] at h
    linarith only [h,hPay]
  exact ⟨uniform_on_subcells G hPair.1 hC hD (hScale A C hPayC).2 (hScale B D hPayD).2
      (by simpa only [mul_comm η] using (hScale A C hPayC).1)
      (by simpa only [mul_comm η] using (hScale B D hPayD).1) hTol,
    (abs_sub_le _ _ _).trans (by linarith only [hCenter.le,hPair.2.1,hTol]),
    fun x hx => hTrim B D _ hD hPayD (hPair.2.2.1 x (hC hx)),
    fun y hy => hTrim A C _ hC hPayC (hPair.2.2.2 y (hD hy))⟩

/-- Clean all tested pairs and then choose the same retained size
in each preassigned label cell. The test graph, host, and density
centers are unchanged throughout the two selections. -/
theorem exists_cleaned_labelled_walk_pairs
    {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (G : Digraph V) (owner : V → Option I) (R H : Digraph I)
    (A : I → J → Finset V) (m lost n b Δ : ℕ) (ε η κ d : ℝ)
    (hCover : ∀ a, univ.biUnion (A a) = cluster owner a)
    (hCell : ∀ a j, (A a j).card = m)
    (hDis : ∀ a, Pairwise (fun i j => Disjoint (A a i) (A a j)))
    (hLost : lost ≤ m) (hR : H ≤ R) (hSize : ∀ a, (cluster owner a).card = n)
    (hb : 0 < b) (hε : 0 < ε) (hεOne : ε ≤ 1) (hη : 0 ≤ η) (hηOne : η ≤ 1)
    (hκOne : κ ≤ 1) (hTol : 2*η ≤ κ)
    (hDegree : ∀ i, inDegree H i + outDegree H i ≤ Δ)
    (hMargin : 2*(2*ε*n+(Δ:ℝ)*(2*ε*n)+b+1) ≤ η*n)
    (hDrop : (Δ:ℝ)*(2*ε*n)+b+1 ≤ lost)
    (hPay : η*n+2*((Fintype.card J*lost:ℕ):ℝ) ≤ κ*(Fintype.card J*(m-lost):ℕ))
    (hReg : ∀ a b, R.Adj a b → IsUniform G ε (cluster owner a) (cluster owner b) ∧
      d+ε ≤ density G (cluster owner a) (cluster owner b)) :
    ∃ C : I → J → Finset V,
      (∀ a j, C a j ⊆ A a j ∧ (C a j).card = m-lost ∧ (A a j \ C a j).card = lost) ∧
      (∀ a b, H.Adj a b → IsSuperregularPair G κ
        (density G (cluster owner a) (cluster owner b)) (univ.biUnion (C a)) (univ.biUnion (C b))) := by
  obtain ⟨clean,p,hSub,_,hp,hLoss,_,hSuper⟩ :=
    exists_cleaned_walk_partition_with_centers G owner R H n b Δ ε η d
      hR hSize hb hε hεOne hη hηOne hDegree hMargin hReg
  have hCleanLoss (a) : (univ.biUnion (A a) \ cluster clean a).card ≤ lost := by
    rw [hCover,card_sdiff_of_subset (hSub a).1,hSize,(hSub a).2]
    exact_mod_cast hLoss.trans hDrop
  obtain ⟨C,hCells,hContained,hCellLoss,hTotalLoss⟩ :=
    exists_equal_labelled_cleaning A (cluster clean) m lost hLost hCell hDis hCleanLoss
  have hFinalCard (a) : (univ.biUnion (C a)).card = Fintype.card J*(m-lost) := by
    rw [card_biUnion (fun i _ j _ h => (hDis a h).mono
      ((hCells a i).1.trans inter_subset_left) ((hCells a j).1.trans inter_subset_left))]
    simp only [fun j => (hCells a j).2,sum_const,card_univ,nsmul_eq_mul]
    rfl
  have hBound (a) :
      η*((cluster clean a).card:ℝ)+2*((cluster clean a \ univ.biUnion (C a)).card:ℝ) ≤
        κ*(univ.biUnion (C a)).card := by
    rw [(hSub a).2,hFinalCard]
    have hIn : (cluster clean a \ univ.biUnion (C a)).card ≤ Fintype.card J*lost := by
      rw [← hTotalLoss a]
      exact card_le_card (sdiff_subset_sdiff (by rw [hCover]; exact (hSub a).1) Subset.rfl)
    exact (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) hη)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hIn) (by norm_num))).trans hPay
  refine ⟨C,fun a j => ⟨(hCells a j).1.trans inter_subset_left,(hCells a j).2,hCellLoss a j⟩,?_⟩
  intro a b hab
  exact centered_superregular_after_labelled_trim G (hContained a) (hContained b) hκOne hTol
    (density_nonneg _ _ _) (density_le_one _ _ _) (hBound a) (hBound b) (hSuper a b hab)

/-- A cleaned parent assembled from equally sized labelled cells
inherits uniform neighborhood profiles from the original base profile.
The proof compares each cell with the mean over the surviving cells. -/
theorem uniform_profiles_in_cleaned_labelled_parent {V X J : Type*}
    [Fintype J] [Nonempty J]
    (profiles : X → Finset V) (P : Finset V) (A C : J → Finset V)
    (parts m lost : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hParent : ∀ j, A j ⊆ P) (hTrim : ∀ j, C j ⊆ A j)
    (hDis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hSize : ∀ j, (C j).card = m) (hLost : ∀ j, (A j \ C j).card ≤ lost)
    (hInitial : ∀ j, UniformProfileCell profiles P (A j) parts ε)
    (hThreshold : ε*(P.card:ℝ) ≤ η*(univ.biUnion C).card)
    (hPay : 2*(ε*((P.card:ℝ)/parts)+lost) ≤ η*(η*m)) :
    ∀ j, UniformProfileCell profiles (univ.biUnion C) (C j) (Fintype.card J) η := by
  intro j x hx
  let U := univ.biUnion C
  let Q := profiles x
  let mean : ℝ := profileCount P Q / parts
  let err : ℝ := ε*((P.card:ℝ)/parts)+lost
  have hUP : U ⊆ P := by
    intro v hv
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hv
    exact hParent k (hTrim k hk)
  have hProfileLe {B D : Finset V} (h : B ⊆ D) : profileCount B Q ≤ profileCount D Q := by
    unfold profileCount
    exact_mod_cast card_le_card (inter_subset_inter h Subset.rfl : B ∩ Q ⊆ D ∩ Q)
  have hLarge : ε*(P.card:ℝ) ≤ profileCount P Q :=
    hThreshold.trans (hx.trans (hProfileLe hUP))
  have hMean : mean ≤ (P.card:ℝ)/parts := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold profileCount
    exact_mod_cast card_le_card (inter_subset_left : P ∩ Q ⊆ P)
  have hClose (k) : |profileCount (C k) Q-mean| ≤ err := by
    have hOld : |profileCount (A k) Q-mean| ≤ ε*mean := hInitial k x hLarge
    have hDiff := profile_count_dist_le (A k) (C k) Q
    rw [sdiff_eq_empty_iff_subset.mpr (hTrim k),card_empty,max_eq_left (Nat.zero_le _)] at hDiff
    have hDiff' := hDiff.trans (show (((A k \ C k).card:ℕ):ℝ) ≤ lost by exact_mod_cast hLost k)
    change |profileCount (A k) Q-profileCount (C k) Q| ≤ (lost:ℝ) at hDiff'
    have hDist := abs_sub_le (profileCount (C k) Q) (profileCount (A k) Q) mean
    rw [abs_sub_comm (profileCount (C k) Q) (profileCount (A k) Q)] at hDist
    have hMean' := mul_le_mul_of_nonneg_left hMean hε
    dsimp [err]
    linarith only [hOld,hDiff',hDist,hMean']
  have hCount : profileCount U Q = ∑ k, profileCount (C k) Q := by
    change profileCount (univ.biUnion C) Q = _
    unfold profileCount
    rw [biUnion_inter,card_biUnion (fun i _ j _ hij =>
      (hDis hij).mono inter_subset_left inter_subset_left),Nat.cast_sum]
  have hUCard : U.card = Fintype.card J*m := by
    rw [show U = univ.biUnion C from rfl,card_biUnion (fun _ _ _ _ h => hDis h)]
    simp [hSize]
  have hCardPos : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  let avg := profileCount U Q / (Fintype.card J:ℝ)
  have hAvg : |avg-mean| ≤ err := by
    apply abs_le.mpr
    constructor
    · have hL : (∑ k : J, (mean-err)) ≤ ∑ k, profileCount (C k) Q :=
        sum_le_sum fun k _ => by have h := (abs_le.mp (hClose k)).1; linarith only [h]
      simp only [sum_const,card_univ,nsmul_eq_mul] at hL
      have h := (le_div_iff₀ hCardPos).mpr (show
        (mean-err)*(Fintype.card J:ℝ) ≤ profileCount U Q by
          rw [hCount,mul_comm]; exact hL)
      change mean-err ≤ avg at h
      linarith only [h]
    · have hR : (∑ k : J, profileCount (C k) Q) ≤ ∑ k : J, (mean+err) :=
        sum_le_sum fun k _ => by have h := (abs_le.mp (hClose k)).2; linarith only [h]
      simp only [sum_const,card_univ,nsmul_eq_mul] at hR
      have h := (div_le_iff₀ hCardPos).mpr (show
        profileCount U Q ≤ (mean+err)*(Fintype.card J:ℝ) by
          rw [hCount,mul_comm]; exact hR)
      change avg ≤ mean+err at h
      linarith only [h]
  have hLow : η*m ≤ avg := by
    apply (le_div_iff₀ hCardPos).mpr
    have h := hx
    change η*(U.card:ℝ) ≤ profileCount U Q at h
    rw [hUCard,Nat.cast_mul] at h
    nlinarith only [h]
  have hSum := abs_sub_le (profileCount (C j) Q) mean avg
  rw [abs_sub_comm mean avg] at hSum
  have hBound := mul_le_mul_of_nonneg_left hLow hη
  change |profileCount (C j) Q-avg| ≤ η*avg
  dsimp [err] at hClose hAvg hSum
  linarith only [hSum,hClose j,hAvg,hPay,hBound]

end OverfullWork.ChenShan
