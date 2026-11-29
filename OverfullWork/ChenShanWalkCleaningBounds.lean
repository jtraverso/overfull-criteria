module

public import OverfullWork.KuhnOsthusDivisibleSuperregularization
public import OverfullWork.OsthusStadenCloseRefinement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs DirectedClusterQuotient
open scoped Classical

/-- The common deficit of §5.1.3 is the exceptional-set contribution
plus the loss from cleaning and rounding. The bound uses the
exceptional fraction and the number of deletions per cell. -/
theorem walk_cell_deficit_bound (n a m k e t b : ℕ)
    (γ : ℝ) (hk : 0 < k) (han : a ≤ n)
    (hTotal : k*m = k*n+e) (hTrim : n-a ≤ t+b)
    (hE : (e:ℝ) ≤ γ*(k:ℝ)*n) :
    a ≤ m ∧ (m-a : ℕ)*k = e+(n-a : ℕ)*k ∧
      ((m-a : ℕ):ℝ) ≤ γ*n+t+b := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hTotalR : (k:ℝ)*m = (k:ℝ)*n+e := by exact_mod_cast hTotal
  have hnmR : (n:ℝ) ≤ m := by
    apply le_of_mul_le_mul_left _ hkR
    linarith only [hTotalR,Nat.cast_nonneg (α := ℝ) e]
  have hnm : n ≤ m := by exact_mod_cast hnmR
  have ham := han.trans hnm
  have hExact : (m-a : ℕ)*k = e+(n-a : ℕ)*k := by
    have hR : (((m-a : ℕ):ℝ)*k) = (e:ℝ)+((n-a : ℕ):ℝ)*k := by
      rw [Nat.cast_sub ham,Nat.cast_sub han]
      linarith only [hTotalR,show ((m:ℝ)-a)*k = (k:ℝ)*m-k*a by ring,
        show ((n:ℝ)-a)*k = (k:ℝ)*n-k*a by ring]
    exact_mod_cast hR
  refine ⟨ham,hExact,?_⟩
  have hCut : ((n-a : ℕ):ℝ) ≤ (t:ℝ)+b := by exact_mod_cast hTrim
  have hR : ((m-a : ℕ):ℝ)*k = (e:ℝ)+((n-a : ℕ):ℝ)*k := by exact_mod_cast hExact
  apply le_of_mul_le_mul_right _ hkR
  have hTerm := mul_le_mul_of_nonneg_right hCut hkR.le
  nlinarith only [hR,hE,hTerm]

/-- Clean all selected walk and cycle pairs simultaneously and choose
the same divisible size in each cluster. The loss estimate is paid
by the number of tested partners at one cluster. -/
theorem exists_cleaned_walk_partition_with_centers {V I : Type*} [Fintype V] [Fintype I]
    (G : Digraph V) (f : V → Option I) (R H : Digraph I)
    (n b Δ : ℕ) (ε η d : ℝ)
    (hR : H ≤ R) (hSize : ∀ i, (cluster f i).card = n)
    (hb : 0 < b) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hDegree : ∀ i, inDegree H i + outDegree H i ≤ Δ)
    (hMargin : 2*(2*ε*n+(Δ:ℝ)*(2*ε*n)+b+1) ≤ η*n)
    (hReg : ∀ i j, R.Adj i j → IsUniform G ε (cluster f i) (cluster f j) ∧
      d+ε ≤ density G (cluster f i) (cluster f j)) :
    ∃ (g : V → Option I) (a : ℕ),
      (∀ i, cluster g i ⊆ cluster f i ∧ (cluster g i).card = a) ∧ b ∣ a ∧ a ≤ n ∧
      ((n-a:ℕ):ℝ) ≤ (Δ:ℝ)*(2*ε*n)+b+1 ∧
      (∀ i j, R.Adj i j → IsUniform G η (cluster g i) (cluster g j) ∧
        d ≤ density G (cluster g i) (cluster g j)) ∧
      (∀ i j, H.Adj i j →
        IsSuperregularPair G η (density G (cluster f i) (cluster f j)) (cluster g i) (cluster g j)) := by
  let w : ℝ := Δ*(2*ε*n)
  let t := ⌈w⌉₊
  let a := ((n-t)/b)*b
  have hcn : t+b ≤ n ∧ w ≤ t ∧ 2*ε ≤ η ∧
      2*ε*(n:ℝ)+((n-a:ℕ):ℝ) ≤ η*(a:ℝ) :=
    kuhn_osthus_integral_superregularity_budget n b Δ ε η hb hε.le hη hη₁ hMargin
  obtain ⟨g,hG,_,_,_,hRegular,hSuper⟩ :=
    kuhn_osthus_divisible_superregularization_with_centers G f R H n t b Δ ε η d
      hR hSize hb hcn.1 hε hε₁ hη₁ hcn.2.2.1 hDegree hcn.2.1 hReg hcn.2.2.2
  obtain ⟨hDiv,hA,_,hLoss⟩ := round_down_cluster_size n t b hb (by omega)
  have hRounding : (t:ℝ) < w+1 := Nat.ceil_lt_add_one (by dsimp [w]; positivity)
  have hLossR : ((n-a:ℕ):ℝ) < (t:ℝ)+b := by exact_mod_cast hLoss
  refine ⟨g,a,hG,hDiv,hA.trans (Nat.sub_le _ _),?_,hRegular,hSuper⟩
  change ((n-a:ℕ):ℝ) ≤ w+b+1
  linarith only [hRounding,hLossR]

/-- The cleaned walk partition with a common density floor. -/
theorem exists_cleaned_walk_partition {V I : Type*} [Fintype V] [Fintype I]
    (G : Digraph V) (f : V → Option I) (R H : Digraph I)
    (n b Δ : ℕ) (ε η d : ℝ)
    (hR : H ≤ R) (hSize : ∀ i, (cluster f i).card = n)
    (hb : 0 < b) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hDegree : ∀ i, inDegree H i + outDegree H i ≤ Δ)
    (hMargin : 2*(2*ε*n+(Δ:ℝ)*(2*ε*n)+b+1) ≤ η*n)
    (hReg : ∀ i j, R.Adj i j → IsUniform G ε (cluster f i) (cluster f j) ∧
      d+ε ≤ density G (cluster f i) (cluster f j)) :
    ∃ (g : V → Option I) (a : ℕ),
      (∀ i, cluster g i ⊆ cluster f i ∧ (cluster g i).card = a) ∧ b ∣ a ∧ a ≤ n ∧
      ((n-a:ℕ):ℝ) ≤ (Δ:ℝ)*(2*ε*n)+b+1 ∧
      (∀ i j, R.Adj i j → IsUniform G η (cluster g i) (cluster g j) ∧
        d ≤ density G (cluster g i) (cluster g j)) ∧
      (∀ i j, H.Adj i j → IsLowerSuperregularPair G η d (cluster g i) (cluster g j)) := by
  obtain ⟨g,a,hG,hDiv,hSize',hLoss,hUniform,hSuper⟩ :=
    exists_cleaned_walk_partition_with_centers G f R H n b Δ ε η d hR hSize hb
      hε hε₁ hη hη₁ hDegree hMargin hReg
  refine ⟨g,a,hG,hDiv,hSize',hLoss,hUniform,?_⟩
  intro i j hij
  refine ⟨density G (cluster f i) (cluster f j),?_,DirectedPairEnergy.density_le_one G _ _,?_⟩
  · linarith only [(hReg i j (hR hij)).2,hε]
  · exact hSuper i j hij

/-- A cleaned degree estimate transfers from the initial refinement
cell to the original vertices of the adjusted cell. The first error
counts changed vertices, and the second accounts for the changed
size at which the target density is measured. -/
theorem cleaned_profile_after_walk_adjustment {V : Type*}
    (B A U Q : Finset V) {ρ ε s t : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hClean : |profileCount B Q-ρ*B.card| ≤ ε*B.card)
    (hChange : (max (B \ (A \ U)).card ((A \ U) \ B).card : ℕ) ≤ s)
    (hSize : |(B.card:ℝ)-A.card| ≤ t) :
    |profileCount (A \ U) Q-ρ*A.card| ≤ ε*B.card+s+t := by
  have hDist : |profileCount (A \ U) Q-profileCount B Q| ≤ s := by
    rw [abs_sub_comm]
    exact (profile_count_dist_le B (A \ U) Q).trans hChange
  have hCenter : |ρ*(B.card:ℝ)-ρ*A.card| ≤ t := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hρ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ₁).trans hSize
  calc
    _ = |(profileCount (A \ U) Q-profileCount B Q)+(profileCount B Q-ρ*B.card)+
        (ρ*B.card-ρ*A.card)| := by congr 1; ring
    _ ≤ |(profileCount (A \ U) Q-profileCount B Q)+(profileCount B Q-ρ*B.card)| +
        |ρ*B.card-ρ*A.card| := abs_add_le _ _
    _ ≤ _ := by
      have h := abs_add_le (profileCount (A \ U) Q-profileCount B Q)
        (profileCount B Q-ρ*B.card)
      linarith only [h,hDist,hClean,hCenter]

/-- Only deletions from the old cell reduce its guaranteed original
neighborhood. Arrivals do not need to be charged to this quota. -/
theorem walk_added_profile_capacity_of_losses {V : Type*}
    (B A U Q : Finset V) {d s : ℝ}
    (hChange : ((B \ (A \ U)).card:ℝ) ≤ s)
    (hGood : d*A.card+s ≤ profileCount B Q) :
    d*A.card ≤ profileCount (A \ U) Q := by
  let W := A \ U
  have hCover : (B ∩ Q) \ (W ∩ Q) ⊆ B \ W := by
    intro x hx
    obtain ⟨hB,hW⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hB).1,fun h => hW (mem_inter.mpr ⟨h,(mem_inter.mp hB).2⟩)⟩
  have hCount : profileCount B Q ≤ ((B \ W).card:ℝ)+profileCount W Q := by
    unfold profileCount
    exact_mod_cast (card_le_card_sdiff_add_card (s := B ∩ Q) (t := W ∩ Q)).trans
      (Nat.add_le_add_right (card_le_card hCover) _)
  change ((B \ W).card:ℝ) ≤ s at hChange
  change d*A.card ≤ profileCount W Q
  linarith only [hCount,hChange,hGood]

/-- The margins on the neighborhoods of an inserted or transferred
vertex survive changes to the target cell. This supplies the capacity
for the exact quotas of original neighbors. -/
theorem walk_added_profile_capacity {V : Type*}
    (B A U Q : Finset V) {d s : ℝ}
    (hChange : (max (B \ (A \ U)).card ((A \ U) \ B).card : ℕ) ≤ s)
    (hGood : d*A.card+s ≤ profileCount B Q) :
    d*A.card ≤ profileCount (A \ U) Q := by
  apply walk_added_profile_capacity_of_losses B A U Q _ hGood
  exact (by exact_mod_cast (le_max_left (B \ (A \ U)).card ((A \ U) \ B).card) :
    ((B \ (A \ U)).card:ℝ) ≤ (max (B \ (A \ U)).card ((A \ U) \ B).card:ℕ)).trans hChange

end OverfullWork.ChenShan
