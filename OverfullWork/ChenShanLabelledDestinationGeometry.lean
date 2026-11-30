module

public import OverfullWork.ChenShanFinalDestinationTests
public import OverfullWork.ChenShanCommonRefinementTransferTests
public import OverfullWork.ChenShanDesignatedVisitPlacement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

/-- Use the capped assignment on the actual extra vertices. The resulting
cells retain a destination certificate for every inserted vertex. -/
theorem exists_cells_with_tested_insertions {V I K : Type*} [Fintype I]
    (O : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (O i) (O j)))
    (extra : Finset V) (hExtra : ∀ i, Disjoint (O i) extra)
    (designated : K → I) (parent : I → K) (hParent : ∀ a, parent (designated a) = a)
    (eligible : extra → Finset K) (avoid : K) (g : ℝ)
    (hg : 2 ≤ g) (hEligible : ∀ x, g ≤ ((eligible x).card:ℝ))
    (tested : V → K → Prop) (hTest : ∀ x a, a ∈ eligible x → tested x.val a) :
    ∃ B : I → Finset V,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      univ.biUnion B = (univ.biUnion O) ∪ extra ∧
      (∀ i, O i ⊆ B i) ∧
      (∀ i, (B i \ O i).card ≤ ⌈4*(extra.card:ℝ)/g⌉₊ + 1) ∧
      (∀ i x, x ∈ B i \ O i → tested x (parent i)) ∧
      (∀ i, (¬ ∃ a, a ≠ avoid ∧ designated a = i) → B i = O i) := by
  obtain ⟨f,hf,hCap⟩ := chenShan_designated_placement_capacity eligible avoid g hg hEligible
  let ins (i : I) : Finset V :=
    ((univ : Finset extra).filter (fun x => designated (f x) = i)).map (Function.Embedding.subtype _)
  have hMem (i : I) (x : V) :
      x ∈ ins i ↔ ∃ hx : x ∈ extra, designated (f ⟨x,hx⟩) = i := by
    simp only [ins,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨⟨y,hy⟩,h,rfl⟩
      exact ⟨hy,h⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,h,rfl⟩
  have hExtraIns (i : I) : ins i ⊆ extra := fun x hx => ((hMem i x).mp hx).choose
  have hCross (i j : I) : Disjoint (O i) (ins j) := (hExtra i).mono_right (hExtraIns j)
  have hInsDis (i j : I) (hij : i ≠ j) : Disjoint (ins i) (ins j) := by
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨_,hi'⟩ := (hMem i x).mp hi
    obtain ⟨_,hj'⟩ := (hMem j x).mp hj
    exact hij (hi'.symm.trans hj')
  refine ⟨fun i => O i ∪ ins i,?_,?_,fun _ => subset_union_left,?_,?_,?_⟩
  · intro i j hij
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨hDis hij,(hCross j i).symm⟩,⟨hCross i j,hInsDis i j hij⟩⟩
  · ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hi | hi⟩
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr (hExtraIns i hi)
    · rintro (⟨i,hi⟩ | hx)
      · exact ⟨i,Or.inl hi⟩
      · exact ⟨designated (f ⟨x,hx⟩),Or.inr ((hMem _ x).mpr ⟨hx,rfl⟩)⟩
  · intro i
    have hEq : (O i ∪ ins i) \ O i = ins i := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨Or.inr h,fun hx => disjoint_left.mp (hCross i i) hx h⟩⟩
    rw [hEq]
    unfold ins
    rw [card_map]
    refine (card_le_card (s := univ.filter (fun x : extra => designated (f x) = i))
      (t := univ.filter (fun x : extra => f x = parent i)) ?_).trans ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← (mem_filter.mp hx).2,hParent]
    · simpa only [Fintype.card_coe] using hCap (parent i)
  · intro i x hx
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hx
    obtain ⟨he,hi⟩ := (hMem i x).mp ((mem_union.mp hu).resolve_left ho)
    rw [← hi,hParent]
    exact hTest ⟨x,he⟩ _ (hf ⟨x,he⟩).1
  · intro i hi
    have hZero : ins i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨he,hh⟩ := (hMem i x).mp hx
      exact hi ⟨f ⟨x,he⟩,(hf ⟨x,he⟩).2,hh⟩
    simp only [hZero,union_empty]

/-- A large neighborhood in a union of equal disjoint clusters
meets many clusters in a prescribed positive fraction of their size. -/
theorem many_clusters_with_large_profile {V K : Type*} [Fintype K]
    (P : K → Finset V) (hDis : Pairwise (fun a b => Disjoint (P a) (P b)))
    (Q : Finset V) (m : ℕ) (hm : 0 < m) (hSize : ∀ a, (P a).card = m)
    {θ δ : ℝ} (hθ : 0 ≤ θ)
    (hTotal : δ*(Fintype.card K:ℝ)*m ≤ profileCount (univ.biUnion P) Q) :
    (δ-θ)*(Fintype.card K:ℝ) ≤
      ((univ.filter (fun a => θ*m ≤ profileCount (P a) Q)).card:ℝ) := by
  let S := univ.filter (fun a => θ*m ≤ profileCount (P a) Q)
  have hCount : profileCount (univ.biUnion P) Q = ∑ a, profileCount (P a) Q := by
    unfold profileCount
    rw [biUnion_inter,card_biUnion (fun i _ j _ hij =>
      (hDis hij).mono inter_subset_left inter_subset_left),Nat.cast_sum]
  have hSizeR : (0:ℝ) < m := by exact_mod_cast hm
  have hBound (a : K) : profileCount (P a) Q ≤ (if a ∈ S then (m:ℝ) else 0)+θ*m := by
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha]
      have hCard : profileCount (P a) Q ≤ (P a).card := by
        unfold profileCount
        exact_mod_cast card_le_card (inter_subset_left : P a ∩ Q ⊆ P a)
      rw [hSize] at hCard
      exact hCard.trans (le_add_of_nonneg_right (mul_nonneg hθ hSizeR.le))
    · rw [ite_eq_right ha,zero_add]
      exact (lt_of_not_ge (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  have hSum : (∑ a, profileCount (P a) Q) ≤ (S.card:ℝ)*m+(Fintype.card K:ℝ)*(θ*m) := by
    have h := sum_le_sum (s := (univ : Finset K)) (fun a _ => hBound a)
    have hS : univ.filter (fun a => a ∈ S) = S := by ext a; simp
    rw [sum_add_distrib,← sum_filter,hS] at h
    simpa using h
  have h := (hTotal.trans_eq hCount).trans hSum
  apply (mul_le_mul_iff_right₀ hSizeR).mp
  linarith only [h,show (δ-θ)*(Fintype.card K:ℝ)*m =
    δ*(Fintype.card K:ℝ)*m-(Fintype.card K:ℝ)*(θ*m) by ring]

/-- Insertion can use the opposite parent clusters as its eligibility
test. Only the tested large neighborhoods are needed for the caps,
and the designated cell of the protected cluster stays unchanged. -/
theorem exists_tested_insertions_from_large_profiles {V I K : Type*} [Fintype I] [Fintype K]
    (O : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (O i) (O j)))
    (extra : Finset V) (hExtra : ∀ i, Disjoint (O i) extra)
    (designated : K → I) (parent : I → K) (hParent : ∀ a, parent (designated a) = a)
    (P : K → Finset V) (hPDis : Pairwise (fun a b => Disjoint (P a) (P b)))
    (m : ℕ) (hm : 0 < m) (hSize : ∀ a, (P a).card = m)
    (profiles : V → Finset V) (avoid : K) (θ δ : ℝ) (hθ : 0 ≤ θ)
    (hg : 2 ≤ (δ-θ)*(Fintype.card K:ℝ))
    (hTotal : ∀ x ∈ extra, δ*(Fintype.card K:ℝ)*m ≤ profileCount (univ.biUnion P) (profiles x))
    (tested : V → K → Prop)
    (hTest : ∀ x ∈ extra, ∀ a, θ*m ≤ profileCount (P a) (profiles x) → tested x a) :
    ∃ B : I → Finset V,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      univ.biUnion B = (univ.biUnion O) ∪ extra ∧
      (∀ i, O i ⊆ B i) ∧
      (∀ i, (B i \ O i).card ≤ ⌈4*(extra.card:ℝ)/((δ-θ)*(Fintype.card K:ℝ))⌉₊ + 1) ∧
      (∀ i x, x ∈ B i \ O i → tested x (parent i)) ∧
      (∀ i, (¬ ∃ a, a ≠ avoid ∧ designated a = i) → B i = O i) := by
  let eligible (x : extra) := univ.filter (fun a => θ*m ≤ profileCount (P a) (profiles x.val))
  exact exists_cells_with_tested_insertions O hDis extra hExtra designated parent hParent eligible
    avoid ((δ-θ)*(Fintype.card K:ℝ)) hg
    (fun x => many_clusters_with_large_profile P hPDis (profiles x.val) m hm hSize hθ
      (hTotal x.val x.property))
    tested (fun x a ha => hTest x.val x.property a (mem_filter.mp ha).2)

/-- A common lower bound on the available degree pays for the quota,
one-sided losses, and rounding at every destination. -/
theorem rounded_destination_margin_of_relative_sizes {d μ ρ ε : ℝ} {m n loss : ℕ}
    (hd : 0 ≤ d) (hHalf : d ≤ μ/4) (hScale : n ≤ 2*m)
    (hLoss : (loss:ℝ)+1 ≤ (μ/2)*m) (hDensity : μ ≤ ρ-ε) :
    d*n+loss+1 ≤ (ρ-ε)*m := by
  have hSize : (n:ℝ) ≤ 2*m := by exact_mod_cast hScale
  have hQuota := mul_le_mul_of_nonneg_left hSize hd
  have hDensity' := mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg (α := ℝ) m)
  have hd' := mul_le_mul_of_nonneg_right hHalf (Nat.cast_nonneg (α := ℝ) m)
  nlinarith only [hQuota,hDensity',hd',hLoss]

/-- Test exactly the label and product cells of the required opposite
clusters. The degree margin includes the future size and loss of each
cell, including one unit for rounding. -/
theorem exists_required_product_destination_tests
    {V K L Q : Type*} [Fintype K] [Fintype L] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (a : K) (required : K → K → Prop)
    (O : L → K × Q → Finset V) (support : L → K × Q → Finset V)
    (size : L → ℕ) (loss : L → K × Q → ℕ) (density : L → K × Q → ℝ)
    (d ε μ : ℝ) (hd : 0 ≤ d) (hε : 0 < ε) (hHalf : d ≤ μ/4)
    (hBudget : (Fintype.card L:ℝ)*((univ.filter (required a)).card:ℝ)*Fintype.card Q*ε ≤ 1/2)
    (hParent : ∀ l b q, required a b → (support l (b,q)).Nonempty)
    (hSub : ∀ l b q, required a b → O l (b,q) ⊆ support l (b,q))
    (hSize : ∀ l b q, required a b →
      ((support l (b,q)).card:ℝ)*ε ≤ (O l (b,q)).card)
    (hRegular : ∀ l b q, required a b → G.IsUniform ε (support l (b,q)) A)
    (hDensity : ∀ l b q, required a b →
      density l (b,q) ≤ (G.edgeDensity (support l (b,q)) A:ℝ))
    (hFloor : ∀ l b q, required a b → μ ≤ density l (b,q)-ε)
    (hGrowth : ∀ l b q, required a b → size l ≤ 2*(O l (b,q)).card)
    (hLoss : ∀ l b q, required a b → (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card) :
    ∃ tests : TransferDestinationTests (J := L × (K × Q)) G A,
      ∀ b q, required a b → ∀ l,
        (l,(b,q)) ∈ tests.indices ∧ tests.target (l,(b,q)) = O l (b,q) ∧
        ⌈d*size l+loss l (b,q)⌉₊ ≤ tests.threshold (l,(b,q)) := by
  let indices : Finset (L × (K × Q)) := univ.filter (fun j => required a j.2.1)
  have hIndexEq : indices =
      (univ : Finset L) ×ˢ ((univ.filter (required a)) ×ˢ (univ : Finset Q)) := by
    ext ⟨l,b,q⟩
    simp [indices]
  have hCount : (indices.card:ℝ) =
      (Fintype.card L:ℝ)*((univ.filter (required a)).card:ℝ)*Fintype.card Q := by
    rw [hIndexEq,card_product,card_product,card_univ,card_univ]
    push_cast
    ring
  let tests : TransferDestinationTests (J := L × (K × Q)) G A := {
    indices := indices
    parent j := support j.1 j.2
    target j := O j.1 j.2
    threshold j := ⌈d*size j.1+loss j.1 j.2⌉₊
    density j := density j.1 j.2
    error := ε
    error_pos := hε
    budget := by rwa [hCount]
    parent_nonempty j hj := hParent j.1 j.2.1 j.2.2 (mem_filter.mp hj).2
    target_subset j hj := hSub j.1 j.2.1 j.2.2 (mem_filter.mp hj).2
    target_size j hj := hSize j.1 j.2.1 j.2.2 (mem_filter.mp hj).2
    regular j hj := hRegular j.1 j.2.1 j.2.2 (mem_filter.mp hj).2
    density_lower j hj := hDensity j.1 j.2.1 j.2.2 (mem_filter.mp hj).2
    degree_margin j hj := by
      have hr := (mem_filter.mp hj).2
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ d*size j.1+loss j.1 j.2)).le.trans
        (rounded_destination_margin_of_relative_sizes hd hHalf (hGrowth j.1 j.2.1 j.2.2 hr)
          (hLoss j.1 j.2.1 j.2.2 hr) (hFloor j.1 j.2.1 j.2.2 hr)) }
  exact ⟨tests,fun b q hr l => ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,rfl,le_rfl⟩⟩

/-- Read the local rounded tests from the selected transfer vertices.
The same extraction works for insertion eligibility if its tests
are given with matching target cells and thresholds. -/
theorem rounded_tests_of_selected_destination
    {V K L Q : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} (tests : TransferDestinationTests (J := L × (K × Q)) G A)
    (a : K) (required : K → K → Prop) (O : L → K × Q → Finset V)
    (size : L → ℕ) (loss : L → K × Q → ℕ) (d : ℝ) (x : V)
    (hPass : ∀ j ∈ tests.indices, tests.threshold j ≤ PrunedCore.neighboursIn G (tests.target j) x)
    (hTests : ∀ b q, required a b → ∀ l,
      (l,(b,q)) ∈ tests.indices ∧ tests.target (l,(b,q)) = O l (b,q) ∧
      ⌈d*size l+loss l (b,q)⌉₊ ≤ tests.threshold (l,(b,q))) :
    ∀ b q, required a b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card := by
  intro b q hr l
  obtain ⟨hIndex,hTarget,hThreshold⟩ := hTests b q hr l
  have h := hThreshold.trans (hPass _ hIndex)
  rw [hTarget,RobustExpansion.neighboursIn_eq_filter_card] at h
  exact h

/-- A lower bound on a neighborhood in an initial parent gives the
rounded test in any one of its uniformly chosen product cells. -/
theorem rounded_insertion_test_of_uniform_cell
    {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V)
    (P A : Finset V) {l n loss : ℕ} {d ε μ θ : ℝ}
    (hl : 0 < l) (hRatio : P.card = l*A.card)
    (hεOne : ε ≤ 1) (hThreshold : ε ≤ θ)
    (hUniform : UniformProfileCell (outProfile (retainedDigraph G)) P A l ε)
    (hDegree : θ*(P.card:ℝ) ≤ ((P.filter (G.Adj x)).card:ℝ))
    (hd : 0 ≤ d) (hHalf : d ≤ μ/4) (hScale : n ≤ 2*A.card)
    (hLoss : (loss:ℝ)+1 ≤ (μ/2)*A.card) (hFloor : μ ≤ (1-ε)*θ) :
    ⌈d*n+loss⌉₊ ≤ (A.filter (G.Adj x)).card := by
  have hProfile (S : Finset V) :
      profileCount S (outProfile (retainedDigraph G) x) = (S.filter (G.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ S ∩ (univ.filter (G.Adj x)) ↔ y ∈ S.filter (G.Adj x)
    simp
  have hLarge : ε*(P.card:ℝ) ≤ profileCount P (outProfile (retainedDigraph G) x) := by
    rw [hProfile]
    exact (mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg _)).trans hDegree
  have hTest := (abs_le.mp (hUniform x hLarge)).1
  rw [hProfile,hProfile] at hTest
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hRatioR : (P.card:ℝ) = l*A.card := by exact_mod_cast hRatio
  have hDegreeA : θ*(A.card:ℝ) ≤ ((P.filter (G.Adj x)).card:ℝ)/(l:ℝ) := by
    apply (le_div_iff₀ hlR).mpr
    calc
      _ = θ*P.card := by rw [hRatioR]; ring
      _ ≤ _ := hDegree
  have hLower : (1-ε)*θ*(A.card:ℝ) ≤ ((A.filter (G.Adj x)).card:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hDegreeA (sub_nonneg.mpr hεOne)
    nlinarith only [h,hTest]
  have hBudget : d*n+loss+1 ≤ (1-ε)*θ*(A.card:ℝ) := by
    simpa only [sub_zero] using rounded_destination_margin_of_relative_sizes
      (ε := 0) hd hHalf hScale hLoss (by simpa only [sub_zero] using hFloor)
  apply Nat.ceil_le.mpr
  linarith only [hBudget,hLower]

/-- Consume the actual insertion and transfer certificates. The
destination test objects only need to include the required label and
product cells of each move. -/
theorem added_vertices_pass_matched_destination_tests
    {V K I M L Q : Type*} [Fintype K] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (clean final : K → Finset V)
    (Oinitial B C : I → Finset V) (parent : I → K) (dst : M → I) (moved : M → V)
    (owner : V → K) (hOwner : ∀ a x, x ∈ final a → owner x = a)
    (required : K → K → Prop) (O : L → K × Q → Finset V)
    (size : L → ℕ) (loss : L → K × Q → ℕ) (d : ℝ)
    (hCover : ∀ a x, x ∈ final a → ∃ i, parent i = a ∧ x ∈ C i)
    (hArrivals : ∀ i x, x ∈ C i \ B i → ∃ e, dst e = i ∧ moved e = x)
    (hInitial : ∀ i, Oinitial i ⊆ clean (parent i))
    (hInserted : ∀ i x, x ∈ B i \ Oinitial i →
      ∀ b q, required (parent i) b → ∀ l,
        ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card)
    (source : M → Finset V)
    (tests : ∀ e, TransferDestinationTests (J := L × (K × Q)) G (source e))
    (hPassed : ∀ e j, j ∈ (tests e).indices →
      (tests e).threshold j ≤ PrunedCore.neighboursIn G ((tests e).target j) (moved e))
    (hTargets : ∀ e b q, required (parent (dst e)) b → ∀ l,
      (l,(b,q)) ∈ (tests e).indices ∧ (tests e).target (l,(b,q)) = O l (b,q) ∧
      ⌈d*size l+loss l (b,q)⌉₊ ≤ (tests e).threshold (l,(b,q))) :
    ∀ x ∈ coarseAdded clean final, ∀ b q, required (owner x) b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card := by
  apply added_vertices_pass_destination_tests clean final B C parent dst moved
    (fun x a => ∀ b q, required a b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card)
    hCover hArrivals _ _ owner hOwner
  · intro i x hx hxForeign
    exact hInserted i x (mem_sdiff.mpr ⟨hx,fun h => hxForeign (hInitial i h)⟩)
  · intro e
    exact rounded_tests_of_selected_destination G (tests e) (parent (dst e)) required O
      size loss d (moved e) (hPassed e) (hTargets e)

/-- Recover the rounded tests for a final added vertex from the label
and block that contain it. A vertex still in its pre-transfer cell
uses its insertion test. Every other vertex uses the test of the
physical transfer into its final cell. -/
theorem rounded_tests_of_labelled_arrivals
    {V K L T Q : Type*} [Fintype V] [Fintype K] [Fintype L] [Fintype T] [Fintype Q]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : L → K × Q → Finset V) (initial B P : L → K × T → Finset V)
    (hOriginal : ∀ l k t, initial l (k,t) ⊆ univ.biUnion (fun q => labelledCell O (k,q)))
    (hDis : Pairwise (fun k k' => Disjoint
      (univ.biUnion (fun t => labelledCell P (k,t)))
      (univ.biUnion (fun t => labelledCell P (k',t)))))
    (required : K → K → Prop) (size : L → ℕ) (loss : L → K × Q → ℕ) (d : ℝ)
    (hInserted : ∀ l k t x, x ∈ B l (k,t) \ initial l (k,t) →
      ∀ b q, required k b → ∀ j,
        ⌈d*size j+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card)
    {M : L → T → Type*}
    (dest : ∀ l t, M l t → K) (moved : ∀ l t, M l t → V)
    (hArrivals : ∀ l k t x, x ∈ P l (k,t) \ B l (k,t) →
      ∃ e, dest l t e = k ∧ moved l t e = x)
    (source : ∀ l t, M l t → Finset V)
    (tests : ∀ l t e, TransferDestinationTests (J := L × (K × Q)) G (source l t e))
    (hPassed : ∀ l t e i, i ∈ (tests l t e).indices →
      (tests l t e).threshold i ≤
        PrunedCore.neighboursIn G ((tests l t e).target i) (moved l t e))
    (hTargets : ∀ l t e b q, required (dest l t e) b → ∀ j,
      (j,(b,q)) ∈ (tests l t e).indices ∧ (tests l t e).target (j,(b,q)) = O j (b,q) ∧
      ⌈d*size j+loss j (b,q)⌉₊ ≤ (tests l t e).threshold (j,(b,q))) :
    let clean k := univ.biUnion (fun q => labelledCell O (k,q))
    let final k := univ.biUnion (fun t => labelledCell P (k,t))
    ∀ x ∈ coarseAdded clean final, ∀ k b q, x ∈ final k → required k b → ∀ j,
      ⌈d*size j+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card := by
  intro clean final x hx k b q hxFinal hb j
  have hForeign := (mem_coarseAdded_iff clean final hDis hxFinal).mp hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hxFinal
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
  by_cases hBefore : x ∈ B l (k,t)
  · exact hInserted l k t x
      (mem_sdiff.mpr ⟨hBefore,fun h => hForeign (hOriginal l k t h)⟩) b q hb j
  · obtain ⟨e,he,hxMove⟩ := hArrivals l k t x (mem_sdiff.mpr ⟨hl,hBefore⟩)
    have hRequired : required (dest l t e) b := by rwa [he]
    have hTest := rounded_tests_of_selected_destination G (tests l t e) (dest l t e)
      required O size loss d (moved l t e) (hPassed l t e) (hTargets l t e) b q hRequired j
    rwa [hxMove] at hTest

/-- Feed the centered output of walk cleaning into the initial
product-cell degree estimates. The original vertices are selected
using the final coarse-cluster owner. -/
theorem original_product_degrees_of_cleaned_pairs
    {V K Q : Type*} [Fintype V] [Fintype K] [Fintype Q] [Nonempty Q] (G : SimpleGraph V)
    (old : K → Q → Finset V) (m : K → ℕ)
    (hDis : ∀ b, Pairwise (fun q r => Disjoint (old b q) (old b r)))
    (hSize : ∀ b q, (old b q).card = m b)
    (final : K → Finset V) (owner : V → K) (required : K → K → Prop)
    (ρ : K → K → ℝ) (η κ εProduct : ℝ) (hη : 0 ≤ η)
    (hMargin : ∀ a b, required a b → η+κ ≤ ρ a b)
    (hBudget : ∀ a b, required a b → η*(ρ a b+κ)+κ ≤ εProduct)
    (hOwner : ∀ x, x ∈ final (owner x)) :
    let clean := fun a => univ.biUnion (old a)
    let U := coarseAdded clean final
    (∀ b q, UniformProfileCell (outProfile (retainedDigraph G))
      (clean b) (old b q) (Fintype.card Q) η) →
    (∀ a b, required a b →
      IsSuperregularPair (retainedDigraph G) κ (ρ a b) (clean a) (clean b)) →
    ∀ x ∉ U, ∀ b q, required (owner x) b →
      |(((old b q).filter (G.Adj x)).card:ℝ)-ρ (owner x) b*(old b q).card| ≤
        εProduct*(old b q).card := by
  intro clean U hUniform hClean
  refine original_product_cell_degrees_of_coarse_tests G old m hDis hSize U owner required ρ
    η κ εProduct hη hMargin hBudget hUniform ?_
  intro x hx b hr
  have hs : x ∈ clean (owner x) := by
    by_contra h
    exact hx (mem_biUnion.mpr ⟨owner x,mem_univ _,mem_sdiff.mpr ⟨hOwner x,h⟩⟩)
  have hProfile : profileCount (clean b) (outProfile (retainedDigraph G) x) =
      ((clean b).filter (G.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ clean b ∩ (univ.filter (G.Adj x)) ↔ y ∈ (clean b).filter (G.Adj x)
    simp
  have h := (hClean (owner x) b hr).2.2.1 x hs
  rwa [hProfile] at h


end OverfullWork.ChenShan
