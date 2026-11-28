module

public import OverfullWork.ChenShanSpecialReserveGeometry
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

variable {V I : Type*}

private def withAddedSelections (S : SimpleGraph V) (T : V → Finset V)
    (hOff : ∀ x, x ∉ T x) : SimpleGraph V where
  Adj x y := S.Adj x y ∨ y ∈ T x ∨ x ∈ T y
  symm := ⟨by
    intro x y h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by intro x; simp [hOff]⟩

/-- Complete the mixed edges in the normalization step of §5.1.3.
Each added vertex chooses its own quota in each requested opposite
cell, and the same undirected edge is used in both directions. The
sample on original vertices can be any subgraph of the host. -/
theorem exists_add_exact_opposite_cell_degrees [Fintype I]
    (G S : SimpleGraph V) (hS : S ≤ G) (U : Finset V)
    (hOriginal : ∀ x y, S.Adj x y → x ∉ U ∧ y ∉ U)
    (A : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (request : V → I → Prop) (quota : V → I → ℕ)
    (hCapacity : ∀ x ∈ U, ∀ i, request x i →
      quota x i ≤ (((A i) \ U).filter (G.Adj x)).card) :
    ∃ R : SimpleGraph V, S ≤ R ∧ R ≤ G ∧
      (∀ x ∈ U, ∀ i, ((A i).filter (R.Adj x)).card =
        if request x i then quota x i else 0) ∧
      (∀ x ∈ U, ∀ y ∈ U, ¬R.Adj x y) ∧
      (∀ x ∉ U, ∀ y ∉ U, R.Adj x y ↔ S.Adj x y) := by
  have hChoice (x : V) (i : I) :
      ∃ T : Finset V, T ⊆ ((A i \ U).filter (G.Adj x)) ∧
        T.card = (if x ∈ U ∧ request x i then quota x i else 0) := by
    split_ifs with h
    · exact exists_subset_card_eq (hCapacity x h.1 i h.2)
    · exact ⟨∅,empty_subset _,rfl⟩
  choose T hSub hCard using hChoice
  let N (x : V) := univ.biUnion (T x)
  have hSel (x y : V) (hy : y ∈ N x) : x ∈ U ∧ y ∉ U ∧ G.Adj x y := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    have hq := mem_filter.mp (hSub x i hi)
    refine ⟨?_,(mem_sdiff.mp hq.1).2,hq.2⟩
    by_contra hx
    have hc := hCard x i
    simp [hx] at hc
    rw [hc] at hi
    exact notMem_empty _ hi
  let R := withAddedSelections S N (fun x hx => (hSel x x hx).2.1 (hSel x x hx).1)
  refine ⟨R,fun _ _ h => Or.inl h,?_,?_,?_,?_⟩
  · intro x y h
    rcases h with h | h | h
    · exact hS h
    · exact (hSel x y h).2.2
    · exact (hSel y x h).2.2.symm
  · intro x hx i
    have hEq : (A i).filter (R.Adj x) = T x i := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyA,hyR⟩ := mem_filter.mp hy
        rcases hyR with h | h | h
        · exact ((hOriginal x y h).1 hx).elim
        · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
          have hyj := (mem_sdiff.mp (mem_filter.mp (hSub x j hj)).1).1
          by_cases hij : i = j
          · simpa only [hij] using hj
          · exact (Finset.disjoint_left.mp (hDis hij) hyA hyj).elim
        · exact ((hSel y x h).2.1 hx).elim
      · intro hy
        refine mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (hSub x i hy)).1).1,?_⟩
        exact Or.inr (Or.inl (mem_biUnion.mpr ⟨i,mem_univ i,hy⟩))
    rw [hEq,hCard]
    simp [hx]
  · intro x hx y hy h
    rcases h with h | h | h
    · exact (hOriginal x y h).1 hx
    · exact (hSel x y h).2.1 hy
    · exact (hSel y x h).2.1 hx
  · intro x hx y hy
    refine ⟨fun h => ?_,Or.inl⟩
    rcases h with h | h | h
    · exact h
    · exact (hx (hSel x y h).1).elim
    · exact (hy (hSel y x h).1).elim

/-- For an original vertex, mixed edges can increase the degree into
a cell by at most the number of added vertices of that cell. -/
theorem original_degree_change_le_added (S R : SimpleGraph V)
    (hSR : S ≤ R) (U A : Finset V) {x : V} (hx : x ∉ U)
    (hAgree : ∀ x ∉ U, ∀ y ∉ U, R.Adj x y ↔ S.Adj x y) :
    ((A.filter (S.Adj x)).card ≤ (A.filter (R.Adj x)).card) ∧
    (A.filter (R.Adj x)).card ≤ (A.filter (S.Adj x)).card+(A ∩ U).card := by
  have hSub : A.filter (S.Adj x) ⊆ A.filter (R.Adj x) := by
    intro y hy
    obtain ⟨hyA,hyS⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyA,hSR hyS⟩
  refine ⟨card_le_card hSub,?_⟩
  have hDiff : (A.filter (R.Adj x)) \ (A.filter (S.Adj x)) ⊆ A ∩ U := by
    intro y hy
    obtain ⟨hR,hS⟩ := mem_sdiff.mp hy
    obtain ⟨hyA,hyR⟩ := mem_filter.mp hR
    refine mem_inter.mpr ⟨hyA,?_⟩
    by_contra hyU
    exact hS (mem_filter.mpr ⟨hyA,(hAgree x hx y hyU).mp hyR⟩)
  rw [← card_sdiff_add_card_eq_card hSub,add_comm]
  exact add_le_add_right (card_le_card hDiff) _


/-- The cut error contributed by mixed edges is bounded by the number
of possible incidences with an added endpoint. -/
theorem incidence_change_le_added (S R : SimpleGraph V)
    (hSR : S ≤ R) (U X Y : Finset V)
    (hAgree : ∀ x ∉ U, ∀ y ∉ U, R.Adj x y ↔ S.Adj x y) :
    incidences (retainedDigraph S) X Y ≤ incidences (retainedDigraph R) X Y ∧
    incidences (retainedDigraph R) X Y ≤ incidences (retainedDigraph S) X Y +
      (X ∩ U).card*Y.card + X.card*(Y ∩ U).card := by
  let T := (X ×ˢ Y).filter (fun p : V × V => S.Adj p.1 p.2)
  let W := (X ×ˢ Y).filter (fun p : V × V => R.Adj p.1 p.2)
  have hT : T.card = incidences (retainedDigraph S) X Y :=
    card_filter_product_adj (retainedDigraph S) X Y
  have hW : W.card = incidences (retainedDigraph R) X Y :=
    card_filter_product_adj (retainedDigraph R) X Y
  have hSub : T ⊆ W := by
    intro p hp
    obtain ⟨hXY,hAdj⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hXY,hSR hAdj⟩
  rw [← hW,← hT]
  refine ⟨card_le_card hSub,?_⟩
  have hDiff : W \ T ⊆ ((X ∩ U) ×ˢ Y) ∪ (X ×ˢ (Y ∩ U)) := by
    intro p hp
    obtain ⟨hWR,hTS⟩ := mem_sdiff.mp hp
    obtain ⟨hXY,hR⟩ := mem_filter.mp hWR
    obtain ⟨hX,hY⟩ := mem_product.mp hXY
    by_cases hx : p.1 ∈ U
    · exact mem_union_left _ (mem_product.mpr ⟨mem_inter.mpr ⟨hX,hx⟩,hY⟩)
    by_cases hy : p.2 ∈ U
    · exact mem_union_right _ (mem_product.mpr ⟨hX,mem_inter.mpr ⟨hY,hy⟩⟩)
    exact (hTS (mem_filter.mpr ⟨hXY,(hAgree p.1 hx p.2 hy).mp hR⟩)).elim
  have hBound := (card_le_card hDiff).trans (card_union_le _ _)
  rw [card_product,card_product] at hBound
  have hEq := card_sdiff_add_card_eq_card hSub
  omega

/-- With added-vertex fraction at most γ in each cell, the change
in density on subrectangles of relative size at least ε is at
most 2γ/ε. The original sample is kept fixed in this comparison. -/
theorem density_change_le_added_fraction (S R : SimpleGraph V)
    (hSR : S ≤ R) (U A B X Y : Finset V)
    (hAgree : ∀ x ∉ U, ∀ y ∉ U, R.Adj x y ↔ S.Adj x y)
    {γ ε : ℝ} (hε : 0 < ε) (hγ : 0 ≤ γ)
    (hX : X ⊆ A) (hY : Y ⊆ B)
    (hA : ((A ∩ U).card : ℝ) ≤ γ*A.card)
    (hB : ((B ∩ U).card : ℝ) ≤ γ*B.card)
    (hx : ε*(A.card:ℝ) ≤ X.card) (hy : ε*(B.card:ℝ) ≤ Y.card) :
    |DirectedRegularPairs.density (retainedDigraph R) X Y -
      DirectedRegularPairs.density (retainedDigraph S) X Y| ≤ 2*γ/ε := by
  have hXU : ((X ∩ U).card : ℝ) ≤ (γ/ε)*X.card := by
    have hCard : ((X ∩ U).card : ℝ) ≤ (A ∩ U).card := by
      exact_mod_cast card_le_card (inter_subset_inter hX Subset.rfl)
    have hScale := mul_le_mul_of_nonneg_left hx (div_nonneg hγ hε.le)
    have hCancel : (γ/ε)*(ε*A.card) = γ*A.card := by field_simp
    rw [hCancel] at hScale
    exact hCard.trans (hA.trans hScale)
  have hYU : ((Y ∩ U).card : ℝ) ≤ (γ/ε)*Y.card := by
    have hCard : ((Y ∩ U).card : ℝ) ≤ (B ∩ U).card := by
      exact_mod_cast card_le_card (inter_subset_inter hY Subset.rfl)
    have hScale := mul_le_mul_of_nonneg_left hy (div_nonneg hγ hε.le)
    have hCancel : (γ/ε)*(ε*B.card) = γ*B.card := by field_simp
    rw [hCancel] at hScale
    exact hCard.trans (hB.trans hScale)
  obtain ⟨hMono,hBound⟩ := incidence_change_le_added S R hSR U X Y hAgree
  have hMonoR : (incidences (retainedDigraph S) X Y : ℝ) ≤
      incidences (retainedDigraph R) X Y := by exact_mod_cast hMono
  have hBoundR : (incidences (retainedDigraph R) X Y : ℝ) ≤
      (incidences (retainedDigraph S) X Y : ℝ) + ((X ∩ U).card : ℝ)*Y.card +
        (X.card : ℝ)*(Y ∩ U).card := by exact_mod_cast hBound
  have hLeft := mul_le_mul_of_nonneg_right hXU (Nat.cast_nonneg Y.card)
  have hRight := mul_le_mul_of_nonneg_left hYU (Nat.cast_nonneg X.card)
  have hδ : 0 ≤ 2*γ/ε := by positivity
  simpa only [one_mul] using scaled_density_of_incidence_discrepancy
    (retainedDigraph S) (retainedDigraph R) X Y (p := 1) hδ (by
      rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hMonoR)]
      have hFactor : 2*γ/ε = 2*(γ/ε) := by ring
      rw [hFactor]
      linarith only [hBoundR,hLeft,hRight])


/-- The floor quotas give the degree estimate of §5.1.3. At an added
vertex the rounding error is below one. At an original vertex the
additional error is at most the number of added vertices in the cell. -/
theorem exists_normalized_product_cell_degrees [Fintype I]
    (G S : SimpleGraph V) (hS : S ≤ G) (U : Finset V)
    (hOriginal : ∀ x y, S.Adj x y → x ∉ U ∧ y ∉ U)
    (A : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (request : V → I → Prop) (d ξ : ℝ) (hd : 0 ≤ d)
    (hCapacity : ∀ x ∈ U, ∀ i, request x i →
      d*(A i).card ≤ ((((A i) \ U).filter (G.Adj x)).card : ℝ))
    (hSample : ∀ x ∉ U, ∀ i, request x i →
      |(((A i).filter (S.Adj x)).card : ℝ)-d*(A i).card| ≤ ξ*(A i).card) :
    ∃ R : SimpleGraph V, S ≤ R ∧ R ≤ G ∧
      (∀ x ∈ U, ∀ i, request x i →
        ((A i).filter (R.Adj x)).card = ⌊d*(A i).card⌋₊) ∧
      (∀ x, ∀ i, request x i →
        |(((A i).filter (R.Adj x)).card : ℝ)-d*(A i).card| ≤
          max 1 (ξ*(A i).card + ((A i) ∩ U).card)) ∧
      (∀ x ∈ U, ∀ y ∈ U, ¬R.Adj x y) ∧
      (∀ x ∉ U, ∀ y ∉ U, R.Adj x y ↔ S.Adj x y) := by
  obtain ⟨R,hSR,hRG,hQuota,hAdded,hAgree⟩ := exists_add_exact_opposite_cell_degrees
    G S hS U hOriginal A hDis request (fun _ i => ⌊d*(A i).card⌋₊) (by
      intro x hx i hi
      have h := (Nat.floor_le (show 0 ≤ d*(A i).card by positivity)).trans
        (hCapacity x hx i hi)
      exact_mod_cast h)
  have hExact (x : V) (hx : x ∈ U) (i : I) (hi : request x i) :
      ((A i).filter (R.Adj x)).card = ⌊d*(A i).card⌋₊ := by
    simpa [hi] using hQuota x hx i
  refine ⟨R,hSR,hRG,hExact,?_,hAdded,hAgree⟩
  intro x i hi
  by_cases hx : x ∈ U
  · rw [hExact x hx i hi,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity)))]
    have h := Nat.lt_floor_add_one (d*(A i).card)
    exact (show _ ≤ (1:ℝ) by linarith only [h]).trans (le_max_left _ _)
  · obtain ⟨hMono,hUpper⟩ := original_degree_change_le_added S R hSR U (A i) hx hAgree
    let r : ℝ := ((A i).filter (R.Adj x)).card
    let s : ℝ := ((A i).filter (S.Adj x)).card
    have hMonoR : s ≤ r := by dsimp [r,s]; exact_mod_cast hMono
    have hUpperR : r ≤ s + (((A i) ∩ U).card : ℝ) := by dsimp [r,s]; exact_mod_cast hUpper
    calc
      |r-d*(A i).card| = |(r-s)+(s-d*(A i).card)| := by congr 1; ring
      _ ≤ |r-s|+|s-d*(A i).card| := abs_add_le _ _
      _ ≤ ξ*(A i).card + ((A i) ∩ U).card := by
        rw [abs_of_nonneg (sub_nonneg.mpr hMonoR)]
        have h := hSample x hx i hi
        change |s-d*(A i).card| ≤ _ at h
        linarith only [hUpperR,h]
      _ ≤ _ := le_max_right _ _


/-- Combine the sampling discrepancy on original vertices with the
effect of deleting or restoring mixed edges. The two mixed-edge
comparisons have the same sign, so only one of their bounds is paid. -/
theorem density_discrepancy_after_adding_vertices (G O S R : SimpleGraph V)
    (hOG : O ≤ G) (hSR : S ≤ R) (U A B X Y : Finset V)
    (hHost : ∀ x ∉ U, ∀ y ∉ U, G.Adj x y ↔ O.Adj x y)
    (hReserve : ∀ x ∉ U, ∀ y ∉ U, R.Adj x y ↔ S.Adj x y)
    {p γ ε δ : ℝ} (hp : 0 ≤ p) (hpOne : p ≤ 1) (hε : 0 < ε) (hγ : 0 ≤ γ)
    (hX : X ⊆ A) (hY : Y ⊆ B)
    (hA : ((A ∩ U).card : ℝ) ≤ γ*A.card)
    (hB : ((B ∩ U).card : ℝ) ≤ γ*B.card)
    (hx : ε*(A.card:ℝ) ≤ X.card) (hy : ε*(B.card:ℝ) ≤ Y.card)
    (hSample : |DirectedRegularPairs.density (retainedDigraph S) X Y -
      p*DirectedRegularPairs.density (retainedDigraph O) X Y| ≤ δ) :
    |DirectedRegularPairs.density (retainedDigraph R) X Y -
      p*DirectedRegularPairs.density (retainedDigraph G) X Y| ≤ δ+2*γ/ε := by
  let dens (H : SimpleGraph V) := DirectedRegularPairs.density (retainedDigraph H) X Y
  have hMono (H K : SimpleGraph V) (hHK : H ≤ K)
      (hAgree : ∀ x ∉ U, ∀ y ∉ U, K.Adj x y ↔ H.Adj x y) : dens H ≤ dens K := by
    have h := (incidence_change_le_added H K hHK U X Y hAgree).1
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hG₀ : 0 ≤ dens G - dens O := sub_nonneg.mpr (hMono O G hOG hHost)
  have hR₀ : 0 ≤ dens R - dens S := sub_nonneg.mpr (hMono S R hSR hReserve)
  have hG : dens G-dens O ≤ 2*γ/ε :=
    le_abs_self _ |>.trans (density_change_le_added_fraction O G hOG U A B X Y hHost
      hε hγ hX hY hA hB hx hy)
  have hR : dens R-dens S ≤ 2*γ/ε :=
    le_abs_self _ |>.trans (density_change_le_added_fraction S R hSR U A B X Y hReserve
      hε hγ hX hY hA hB hx hy)
  have hGap : |(dens R-dens S)-p*(dens G-dens O)| ≤ 2*γ/ε := by
    have hUpper := (mul_le_of_le_one_left hG₀ hpOne).trans hG
    have hLower := mul_nonneg hp hG₀
    apply abs_le.mpr
    constructor <;> linarith only [hR₀,hR,hUpper,hLower]
  change |dens S-p*dens O| ≤ δ at hSample
  change |dens R-p*dens G| ≤ _
  calc
    _ = |(dens S-p*dens O)+((dens R-dens S)-p*(dens G-dens O))| := by congr 1; ring
    _ ≤ |dens S-p*dens O|+|(dens R-dens S)-p*(dens G-dens O)| := abs_add_le _ _
    _ ≤ _ := add_le_add hSample hGap

end OverfullWork.ChenShan
