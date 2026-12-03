module

public import OverfullWork.ChenShanBoundaryCutWeights

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped BigOperators Classical

variable {P J X : Type*} [Fintype P]

/-- Subtract the reserved mass of the distinguished boundary pattern. -/
noncomputable def unreservedPatternWeight (weight : P → ℝ) (p₀ : P) (r₀ : ℕ) (p : P) : ℝ :=
  weight p - if p = p₀ then (r₀ : ℝ) else 0

theorem sum_unreservedPatternWeight (weight : P → ℝ) (p₀ : P) (r₀ : ℕ) :
    (∑ p, unreservedPatternWeight weight p₀ r₀ p) = (∑ p, weight p) - r₀ := by
  simp [unreservedPatternWeight, sum_sub_distrib]

/-- Weighted demand for one endpoint bundle, internal pair, or joining copy. -/
def patternDemand (uses : J → P → Bool) (weight : P → ℝ) (j : J) : ℝ :=
  ∑ p, if uses j p then weight p else 0

/-- A bundle meets its weighted demand if each matching requesting the
bundle uses an edge of it and the edge marginals count the available copies. -/
theorem boundary_pattern_demand_le_of_marginals {I E Z : Type*} [Fintype I] [Fintype Z]
    (pat : I → BoundaryPattern Z) (weight : I → ℝ) (edgeSets : I → Finset E)
    (multiplicity : E → ℕ) (bundle : Finset E) (uses : BoundaryPattern Z → Bool)
    (hWeight : ∀ i, 0 ≤ weight i)
    (hMarg : ∀ e ∈ bundle, (∑ i, if e ∈ edgeSets i then weight i else 0) = multiplicity e)
    (hWitness : ∀ i, uses (pat i) = true → ∃ e ∈ bundle, e ∈ edgeSets i) :
    (∑ p, if uses p then boundaryPatternWeight pat weight p else 0) ≤
      ∑ e ∈ bundle, (multiplicity e : ℝ) := by
  have hGroup := sum_weighted_boundaryPattern_statistic pat weight
    (fun p => if uses p then (1 : ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at hGroup
  rw [hGroup]
  calc
    _ ≤ ∑ i, ∑ e ∈ bundle, if e ∈ edgeSets i then weight i else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : uses (pat i) = true
      · obtain ⟨e,he,hEdge⟩ := hWitness i hi
        have h := single_le_sum (f := fun e => if e ∈ edgeSets i then weight i else 0)
          (fun e _ => by split <;> simp [hWeight i]) he
        simpa [hi,hEdge] using h
      · simp only [ite_eq_right hi]
        apply sum_nonneg
        intro e _
        split <;> simp [hWeight i]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl hMarg

/-- Cut size after taking the prescribed number of copies of each pattern. -/
def patternResidualCut (cross : X → P → ℕ) (cut : X → ℝ) (count : P → ℕ) (x : X) : ℝ :=
  cut x - ∑ p, (count p : ℝ) * cross x p

private theorem sum_cut_charge_le (count : P → ℕ) (cross : X → P → ℕ) (x : X) :
    (∑ p, if 0 < cross x p then (count p : ℝ) else 0) ≤
      ∑ p, (count p : ℝ) * cross x p := by
  apply sum_le_sum
  intro p _
  by_cases hp : 0 < cross x p
  · rw [ite_eq_left hp]
    have h : (1 : ℝ) ≤ cross x p := by exact_mod_cast hp
    simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (count p))
  · rw [ite_eq_right hp]
    positivity

/-- Step 1 of Lemma 5.18. Reserve the distinguished mass, round down,
and discard all patterns that use a small bundle or cross a thin
proposed even cut. All discard tests use the same proposed selection. -/
theorem exists_boundary_pattern_selection (weight : P → ℝ) (p₀ : P) (k r₀ : ℕ)
    (hWeight : ∀ p, 0 ≤ weight p) (hTotal : (∑ p, weight p) = k)
    (hReserve : (r₀ : ℝ) ≤ weight p₀)
    (η bundleThreshold cutThreshold : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hBundle : 0 ≤ bundleThreshold) (hCut : 0 ≤ cutThreshold)
    (bundles : Finset J) (evenCuts : Finset X) (uses : J → P → Bool) (capacity : J → ℝ)
    (cross : X → P → ℕ) (cut : X → ℝ)
    (hCapacity : ∀ j, patternDemand uses weight j ≤ capacity j)
    (hCross : ∀ x, (∑ p, weight p * cross x p) ≤ cut x) :
    ∃ count : P → ℕ,
      (∀ p, (count p : ℝ) ≤ (1 - η) * unreservedPatternWeight weight p₀ r₀ p) ∧
      (∀ j, patternDemand uses (fun p => count p) j ≤ (1 - η) * capacity j) ∧
      (∀ j, uses j p₀ = true →
        (r₀ : ℝ) + patternDemand uses (fun p => count p) j ≤ capacity j) ∧
      (∀ j ∈ bundles, ∀ p, 0 < count p → uses j p = true → bundleThreshold ≤ η * capacity j) ∧
      (∀ x ∈ evenCuts, cutThreshold ≤ patternResidualCut cross cut count x ∨
        ∀ p, 0 < count p → cross x p = 0) ∧
      r₀ + (∑ p, count p) ≤ k ∧
      (k : ℝ) - (∑ p, (count p : ℝ)) ≤
        r₀ + (η * k + Fintype.card P +
          (bundles.card * bundleThreshold + evenCuts.card * cutThreshold) / η) := by
  let w := unreservedPatternWeight weight p₀ r₀
  let m (p : P) := ⌊(1 - η) * w p⌋₊
  let lowBundles := bundles.filter (fun j => η * capacity j < bundleThreshold)
  let lowCuts := evenCuts.filter (fun x => patternResidualCut cross cut m x < cutThreshold)
  let drop (p : P) := (∃ j ∈ lowBundles, uses j p = true) ∨ (∃ x ∈ lowCuts, 0 < cross x p)
  let count (p : P) := if drop p then 0 else m p
  have hη' : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  have hw₀ (p : P) : 0 ≤ w p := by
    by_cases h : p = p₀
    · subst p
      simpa [w,unreservedPatternWeight] using sub_nonneg.mpr hReserve
    · simp [w,unreservedPatternWeight,h,hWeight p]
  have hw (p : P) : w p ≤ weight p := by
    unfold w unreservedPatternWeight
    exact sub_le_self _ (by split <;> positivity)
  have hm (p : P) : (m p : ℝ) ≤ (1 - η) * w p :=
    Nat.floor_le (mul_nonneg hη' (hw₀ p))
  have hmWeight (p : P) : (m p : ℝ) ≤ weight p :=
    (hm p).trans ((mul_le_mul_of_nonneg_left (hw p) hη').trans (by nlinarith [hWeight p]))
  have hc (p : P) : count p ≤ m p := by simp [count]; split <;> simp
  have hcReal (p : P) : (count p : ℝ) ≤ m p := by exact_mod_cast hc p
  have hDrop (p : P) (hp : 0 < count p) : ¬ drop p := by
    intro h
    simp [count,h] at hp
  have hResidual (x : X) : η * cut x ≤ patternResidualCut cross cut m x := by
    have h : (∑ p, (m p : ℝ) * cross x p) ≤ (1 - η) * cut x := by
      calc
        _ ≤ ∑ p, ((1 - η) * weight p) * cross x p :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
            ((hm p).trans (mul_le_mul_of_nonneg_left (hw p) hη')) (Nat.cast_nonneg _)
        _ = (1 - η) * ∑ p, weight p * cross x p := by simp only [mul_sum, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hCross x) hη'
    unfold patternResidualCut
    linarith
  have hBCharge (j : J) (hj : j ∈ lowBundles) :
      (∑ p, if uses j p then (m p : ℝ) else 0) ≤ bundleThreshold / η := by
    have hLow := (mem_filter.mp hj).2
    calc
      _ ≤ patternDemand uses weight j := by
        apply sum_le_sum
        intro p _
        split <;> simp_all [hmWeight]
      _ ≤ capacity j := hCapacity j
      _ ≤ bundleThreshold / η := (le_div_iff₀ hη).mpr (by linarith)
  have hXCharge (x : X) (hx : x ∈ lowCuts) :
      (∑ p, if 0 < cross x p then (m p : ℝ) else 0) ≤ cutThreshold / η := by
    have hLow := (mem_filter.mp hx).2
    calc
      _ ≤ ∑ p, (m p : ℝ) * cross x p := sum_cut_charge_le m cross x
      _ ≤ ∑ p, weight p * cross x p := sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (hmWeight p) (Nat.cast_nonneg _)
      _ ≤ cut x := hCross x
      _ ≤ cutThreshold / η := (le_div_iff₀ hη).mpr (by linarith [hResidual x])
  have hPointCharge (p : P) : (m p : ℝ) - count p ≤
      (∑ j ∈ lowBundles, if uses j p then (m p : ℝ) else 0) +
        ∑ x ∈ lowCuts, if 0 < cross x p then (m p : ℝ) else 0 := by
    have hB₀ : 0 ≤ ∑ j ∈ lowBundles, if uses j p then (m p : ℝ) else 0 := by positivity
    have hX₀ : 0 ≤ ∑ x ∈ lowCuts, if 0 < cross x p then (m p : ℝ) else 0 := by positivity
    by_cases hd : drop p
    · rw [show count p = 0 by simp [count,hd], Nat.cast_zero, sub_zero]
      rcases hd with ⟨j,hj,hu⟩ | ⟨x,hx,hpos⟩
      · have h := single_le_sum (f := fun j => if uses j p then (m p : ℝ) else 0)
          (fun i _ => by positivity) hj
        rw [ite_eq_left hu] at h
        linarith
      · have h := single_le_sum (f := fun x => if 0 < cross x p then (m p : ℝ) else 0)
          (fun i _ => by positivity) hx
        rw [ite_eq_left hpos] at h
        linarith
    · simp only [count,ite_eq_right hd,sub_self]
      positivity
  have hLoss : (∑ p, (m p : ℝ)) - ∑ p, (count p : ℝ) ≤
      (bundles.card * bundleThreshold + evenCuts.card * cutThreshold) / η := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p, ((∑ j ∈ lowBundles, if uses j p then (m p : ℝ) else 0) +
          ∑ x ∈ lowCuts, if 0 < cross x p then (m p : ℝ) else 0) :=
        sum_le_sum fun p _ => hPointCharge p
      _ = (∑ j ∈ lowBundles, ∑ p, if uses j p then (m p : ℝ) else 0) +
          ∑ x ∈ lowCuts, ∑ p, if 0 < cross x p then (m p : ℝ) else 0 := by
        rw [sum_add_distrib,sum_comm (s := univ) (t := lowBundles), sum_comm (s := univ) (t := lowCuts)]
      _ ≤ ((lowBundles.card : ℝ) * (bundleThreshold / η)) +
          (lowCuts.card : ℝ) * (cutThreshold / η) := by
        simpa using add_le_add (sum_le_sum hBCharge) (sum_le_sum hXCharge)
      _ ≤ _ := by
        rw [add_div, mul_div_assoc, mul_div_assoc]
        have hb : (lowBundles.card : ℝ) ≤ bundles.card := by
          exact_mod_cast card_le_card (filter_subset _ _ : lowBundles ⊆ bundles)
        have hx : (lowCuts.card : ℝ) ≤ evenCuts.card := by
          exact_mod_cast card_le_card (filter_subset _ _ : lowCuts ⊆ evenCuts)
        exact add_le_add (mul_le_mul_of_nonneg_right hb (div_nonneg hBundle hη.le))
          (mul_le_mul_of_nonneg_right hx (div_nonneg hCut hη.le))
  have hSumW : (∑ p, w p) = (k : ℝ) - r₀ :=
    (sum_unreservedPatternWeight weight p₀ r₀).trans (by rw [hTotal])
  have hFloors : (1 - η) * ((k : ℝ) - r₀) ≤ (∑ p, (m p : ℝ)) + Fintype.card P := by
    have h := sum_le_sum (s := (univ : Finset P))
      (fun p _ => (Nat.lt_floor_add_one ((1 - η) * w p)).le)
    rw [← mul_sum,hSumW,sum_add_distrib] at h
    simpa using h
  have hCountW (p : P) : (count p : ℝ) ≤ w p :=
    (hcReal p).trans ((hm p).trans (by nlinarith [hw₀ p]))
  refine ⟨count,fun p => (hcReal p).trans (hm p),?_,?_,?_,?_,?_,?_⟩
  · intro j
    apply le_trans _ (mul_le_mul_of_nonneg_left (hCapacity j) hη')
    unfold patternDemand
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    by_cases hu : uses j p = true
    · simp only [hu,ite_true]
      exact (hcReal p).trans ((hm p).trans (mul_le_mul_of_nonneg_left (hw p) hη'))
    · simp [hu]
  · intro j hUse
    have hSum : patternDemand uses (fun p => count p) j ≤ patternDemand uses w j := by
      unfold patternDemand
      apply sum_le_sum
      intro p _
      split <;> simp_all [hCountW]
    have hWeightSum : patternDemand uses w j = patternDemand uses weight j - r₀ := by
      have hTerms (p : P) : (if uses j p then w p else 0) =
          (if uses j p then weight p else 0) - if p = p₀ then (r₀ : ℝ) else 0 := by
        by_cases hp : p = p₀
        · subst p
          simp [w,unreservedPatternWeight,hUse]
        · simp [w,unreservedPatternWeight,hp]
      unfold patternDemand
      simp [hTerms, sum_sub_distrib]
    linarith [hCapacity j]
  · intro j hj p hp hu
    by_contra! hn
    exact hDrop p hp (Or.inl ⟨j,mem_filter.mpr ⟨hj,hn⟩,hu⟩)
  · intro x hx
    by_cases hl : x ∈ lowCuts
    · exact Or.inr (fun p hp => Nat.eq_zero_of_not_pos (fun h =>
        hDrop p hp (Or.inr ⟨x,hl,h⟩)))
    · apply Or.inl
      have h := not_lt.mp (fun h => hl (mem_filter.mpr ⟨hx,h⟩))
      have hLe := sum_le_sum (s := univ) (fun p _ =>
        mul_le_mul_of_nonneg_right (hcReal p) (Nat.cast_nonneg (cross x p)))
      unfold patternResidualCut at *
      linarith
  · have h := sum_le_sum (s := univ) (fun p _ => hCountW p)
    rw [hSumW] at h
    have hh : (r₀ : ℝ) + ∑ p, (count p : ℝ) ≤ k := by linarith
    exact_mod_cast hh
  · have hηr : 0 ≤ η * (r₀ : ℝ) := by positivity
    nlinarith only [hFloors,hLoss,hηr]

/-- For a distinguished pattern of weight at least `c * k`, the
reserved half, rounded down, is at least `c * k / 3` when `c * k ≥ 6`. -/
theorem boundary_pattern_reserve_floor (weight c : ℝ) (k : ℕ)
    (hLarge : 6 ≤ c * k) (hWeight : c * k ≤ weight) :
    c * k / 3 ≤ (⌊weight / 2⌋₊ : ℝ) ∧ (⌊weight / 2⌋₊ : ℝ) ≤ weight := by
  have hFloor := Nat.lt_floor_add_one (weight / 2)
  refine ⟨by linarith, (Nat.floor_le (by linarith : 0 ≤ weight / 2)).trans ?_⟩
  linarith

/-- If each boundary pattern crosses an odd whole union, its residual
cut is at least the total residual weight. -/
theorem residual_odd_whole_cut_of_patterns (weight : P → ℝ) (count : P → ℕ)
    (cross : X → P → ℕ) (cut : X → ℝ) (x : X)
    (hCount : ∀ p, (count p : ℝ) ≤ weight p)
    (hCross : ∀ p, 0 < weight p → 1 ≤ cross x p)
    (hCut : (∑ p, weight p * cross x p) ≤ cut x) :
    (∑ p, weight p) - (∑ p, (count p : ℝ)) ≤ patternResidualCut cross cut count x := by
  unfold patternResidualCut
  rw [← sum_sub_distrib]
  calc
    _ = ∑ p, (weight p - count p) * 1 := by simp
    _ ≤ ∑ p, (weight p - count p) * cross x p := by
      apply sum_le_sum
      intro p _
      by_cases hp : 0 < weight p
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCross p hp)
          (sub_nonneg.mpr (hCount p))
      · have hw : weight p = count p := le_antisymm
          ((le_of_not_gt hp).trans (Nat.cast_nonneg _)) (hCount p)
        simp [hw]
    _ ≤ _ := by simp only [sub_mul,sum_sub_distrib]; linarith

/-- Every positive-weight pattern crosses an odd whole union. Together
with (5.18), this gives the residual odd-cut bound of Step 2. -/
theorem boundary_pattern_residual_odd_cut_le {V I : Type*} [Fintype V] [Fintype I]
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i x, ∃! y, (M i).Adj x y)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true)
    (hOdd : Odd X.card) :
    let Z := (A ∪ B)ᶜ
    let T := (univ : Finset ↥Z).filter fun z => z.val ∈ X
    let pat := fun i => boundaryPatternOfMatching (M i) A B Z
    let patternWeight := boundaryPatternWeight pat weight
    ∀ count : BoundaryPattern ↥Z → ℕ, (∀ p, (count p : ℝ) ≤ patternWeight p) →
      (∑ i, weight i) - ∑ p, (count p : ℝ) ≤
        (G.cutSize X : ℝ) - ∑ p, (count p : ℝ) * boundaryPatternCut p T a b := by
  intro Z T pat patternWeight count hCount
  rw [← sum_boundaryPatternWeight pat weight]
  apply residual_odd_whole_cut_of_patterns patternWeight count
    (fun (_ : Unit) p => boundaryPatternCut p T a b) (fun _ => G.cutSize X) ()
  · exact hCount
  · intro p hp
    have hNon : (univ.filter (fun i => pat i = p)).Nonempty := by
      by_contra hn
      have hEmpty := not_nonempty_iff_eq_empty.mp hn
      change 0 < ∑ i ∈ univ.filter (fun i => pat i = p), weight i at hp
      simp [hEmpty] at hp
    obtain ⟨i,hi⟩ := hNon
    rw [← (mem_filter.mp hi).2]
    exact (boundaryPatternCut_odd_of_perfect_matching (M i) A B X a b hAB hA hB
      (hPerfect i) hOdd).pos
  · exact boundary_pattern_weighted_cut_le G M weight hWeight hMarg hPerfect A B X a b hAB hA hB

/-- A choice of whole cores and exceptional singletons for the cut tests
in Step 1. The encoding also covers the one-core case by taking the
second core to be empty. -/
abbrev BoundaryWholeCut (Z : Type*) := Bool × Bool × Finset Z

noncomputable def boundaryWholeShore {V : Type*} [Fintype V] (A B : Finset V)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V)) : Finset V :=
  ((if x.1 then A else ∅) ∪ (if x.2.1 then B else ∅)) ∪
    x.2.2.map (Function.Embedding.subtype _)

theorem boundary_whole_cut_count {Z : Type*} [Fintype Z] :
    Fintype.card (BoundaryWholeCut Z) = 2 ^ (Fintype.card Z + 2) := by
  simp [BoundaryWholeCut,pow_add]
  omega

/-- Membership in a whole shore reads off the two core bits and the
exceptional subset. -/
theorem boundary_whole_shore_membership {V : Type*} [Fintype V]
    (A B : Finset V) (hAB : Disjoint A B)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V)) :
    let S := boundaryWholeShore A B x
    (∀ v ∈ A, v ∈ S ↔ x.1 = true) ∧
    (∀ v ∈ B, v ∈ S ↔ x.2.1 = true) ∧
    (univ.filter (fun z : ↥((A ∪ B)ᶜ : Finset V) => z.val ∈ S)) = x.2.2 := by
  intro S
  have hMap (v : V) : v ∈ x.2.2.map (Function.Embedding.subtype _) →
      v ∉ A ∪ B := by
    intro hv
    obtain ⟨z,_,rfl⟩ := mem_map.mp hv
    exact mem_compl.mp z.property
  have hA (v : V) (hv : v ∈ A) : v ∈ S ↔ x.1 = true := by
    have hNotB : v ∉ B := fun h => Finset.disjoint_left.mp hAB hv h
    have hNotM : v ∉ x.2.2.map (Function.Embedding.subtype _) :=
      fun h => hMap v h (mem_union_left _ hv)
    cases h : x.1 <;> cases h' : x.2.1 <;> simp [S,boundaryWholeShore,h,h',hv,hNotB,hNotM]
  have hB (v : V) (hv : v ∈ B) : v ∈ S ↔ x.2.1 = true := by
    have hNotA : v ∉ A := fun h => Finset.disjoint_left.mp hAB h hv
    have hNotM : v ∉ x.2.2.map (Function.Embedding.subtype _) :=
      fun h => hMap v h (mem_union_right _ hv)
    cases h : x.1 <;> cases h' : x.2.1 <;> simp [S,boundaryWholeShore,h,h',hv,hNotA,hNotM]
  have hT : (univ : Finset ↥((A ∪ B)ᶜ : Finset V)).filter (fun z => z.val ∈ S) = x.2.2 := by
    ext z
    have hOutside := mem_compl.mp z.property
    have hNotA := fun h => hOutside (mem_union_left _ h)
    have hNotB := fun h => hOutside (mem_union_right _ h)
    have hM : z.val ∈ x.2.2.map (Function.Embedding.subtype _) ↔ z ∈ x.2.2 := by
      constructor
      · intro h
        obtain ⟨w,hw,heq⟩ := mem_map.mp h
        have h : w = z := Subtype.ext heq
        exact h ▸ hw
      · intro h
        exact mem_map.mpr ⟨z,h,rfl⟩
    have hSubset (C : Finset V) (b : Bool) : (if b then C else ∅) ⊆ C := by
      cases b <;> simp
    simp only [mem_filter,mem_univ,true_and,S,boundaryWholeShore,mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (hNotA (hSubset A x.1 h)).elim
      · exact (hNotB (hSubset B x.2.1 h)).elim
      · exact hM.mp h
    · intro h
      exact Or.inr (hM.mpr h)
  exact ⟨hA,hB,hT⟩

/-- The encoded whole-cut family supplies the domination hypothesis
of the selection theorem directly from the scaled matching law. -/
theorem boundary_whole_cut_weighted_le {V I : Type*} [Fintype V] [Fintype I]
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i v, ∃! u, (M i).Adj v u)
    (A B : Finset V) (hAB : Disjoint A B)
    (x : BoundaryWholeCut ↥((A ∪ B)ᶜ : Finset V)) :
    let pat := fun i => boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ
    (∑ p, boundaryPatternWeight pat weight p * (boundaryPatternCut p x.2.2 x.1 x.2.1 : ℝ)) ≤
      G.cutSize (boundaryWholeShore A B x) := by
  intro pat
  let S := boundaryWholeShore A B x
  obtain ⟨hA,hB,hT⟩ := boundary_whole_shore_membership A B hAB x
  have h := boundary_pattern_weighted_cut_le G M weight hWeight hMarg hPerfect
    A B S x.1 x.2.1 hAB hA hB
  change (∑ p, boundaryPatternWeight pat weight p *
    (boundaryPatternCut p ((univ : Finset ↥((A ∪ B)ᶜ : Finset V)).filter
      (fun z => z.val ∈ S)) x.1 x.2.1 : ℝ)) ≤ G.cutSize S at h
  rwa [hT] at h

set_option maxHeartbeats 1000000 in
/-- Instantiate the pattern selection on the whole shores of a scaled
matching law. The bundles supplied by the caller include all resources
whose demand must be respected. The tested bundles are the exceptional
vertex-to-core assignments subject to the small-bundle exclusion. -/
theorem select_boundary_patterns_in_multigraph {V I J : Type*} [Fintype V] [Fintype I]
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ) (k a t : ℕ)
    (hWeight : ∀ i, 0 ≤ weight i) (hTotal : (∑ i, weight i) = k)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i v, ∃! u, (M i).Adj v u)
    (A B : Finset V) (hAB : Disjoint A B)
    (p₀ : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (bundles : Finset J) (bundleEdges : J → Finset (Sym2 V))
    (uses : J → BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → Bool)
    (hWitness : ∀ j i, uses j (boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ) = true →
      ∃ e ∈ bundleEdges j, e ∈ (M i).edgeFinset)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let Z := (A ∪ B)ᶜ
    let pat := fun i => boundaryPatternOfMatching (M i) A B Z
    let mass := boundaryPatternWeight pat weight
    let r₀ := ⌊mass p₀ / 2⌋₊
    let cap := fun j => ∑ e ∈ bundleEdges j, (G.mult e : ℝ)
    let test : Finset (BoundaryWholeCut ↥Z) :=
      univ.filter (fun x => Even (boundaryWholeShore A B x).card)
    let cross := fun (x : BoundaryWholeCut ↥Z) p => boundaryPatternCut p x.2.2 x.1 x.2.1
    let cut := fun x => (G.cutSize (boundaryWholeShore A B x) : ℝ)
    ∃ count : BoundaryPattern ↥Z → ℕ,
      (∀ p, (count p : ℝ) ≤ (1 - η) * unreservedPatternWeight mass p₀ r₀ p) ∧
      (∀ j, patternDemand uses (fun p => count p) j ≤ (1 - η) * cap j) ∧
      (∀ j, uses j p₀ = true →
        (r₀ : ℝ) + patternDemand uses (fun p => count p) j ≤ cap j) ∧
      (∀ j ∈ bundles, ∀ p, 0 < count p → uses j p = true →
        ((t : ℝ) + 2) * a ≤ η * cap j) ∧
      (∀ x ∈ test, (2 : ℝ) * a ≤ patternResidualCut cross cut count x ∨
        ∀ p, 0 < count p → cross x p = 0) ∧
      r₀ + (∑ p, count p) ≤ k ∧
      (k : ℝ) - (∑ p, (count p : ℝ)) ≤
        r₀ + (η * k + boundaryPatternBound Z.card +
          (bundles.card * (((t : ℝ) + 2) * a) + (2 : ℝ) ^ (Z.card + 2) * (2 * a)) / η) := by
  intro Z pat mass r₀ cap test cross cut
  have hMass (p : BoundaryPattern ↥Z) : 0 ≤ mass p := sum_nonneg (fun i _ => hWeight i)
  have hSum : (∑ p, mass p) = k := (sum_boundaryPatternWeight pat weight).trans hTotal
  have hReserve : (r₀ : ℝ) ≤ mass p₀ :=
    (Nat.floor_le (div_nonneg (hMass p₀) (by norm_num))).trans (by linarith [hMass p₀])
  have hCap (j : J) : patternDemand uses mass j ≤ cap j := by
    refine boundary_pattern_demand_le_of_marginals pat weight (fun i => (M i).edgeFinset)
      G.mult (bundleEdges j) (uses j) hWeight ?_ (hWitness j)
    intro e _
    convert hMarg e using 2 <;> congr!
  have hCut (x : BoundaryWholeCut ↥Z) : (∑ p, mass p * cross x p) ≤ cut x :=
    boundary_whole_cut_weighted_le G M weight hWeight hMarg hPerfect A B hAB x
  obtain ⟨m,hM,hDemand,hStay,hBundles,hTests,hK,hFinal⟩ :=
    exists_boundary_pattern_selection mass p₀ k r₀ hMass hSum hReserve η
      (((t : ℝ) + 2) * a) (2 * a) hη hη₁ (by positivity) (by positivity)
      bundles test uses cap cross cut hCap hCut
  refine ⟨m,hM,hDemand,hStay,hBundles,hTests,hK,hFinal.trans ?_⟩
  have hCard : Fintype.card (BoundaryPattern ↥Z) = boundaryPatternBound Z.card := by
    rw [boundaryPattern_card,Fintype.card_coe]
  have hTest : test.card ≤ 2 ^ (Z.card + 2) := (card_le_univ _).trans (by
    rw [boundary_whole_cut_count,Fintype.card_coe])
  have hTestReal : (test.card : ℝ) ≤ 2 ^ (Z.card + 2) := by exact_mod_cast hTest
  rw [hCard]
  gcongr

end OverfullWork.ChenShan
