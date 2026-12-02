module

public import OverfullWork.ChenShanBlockedColourBalance
public import OverfullWork.SimpleColouringBridge
public import OverfullWork.MissingPairs
public import OverfullWork.KahnAsymptoticSimple

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The list for an internal edge is the selected palette with the
fixed exterior colors at its two endpoints deleted. -/
def ordinaryCoreList (palette : Finset (Fin k)) (forbidden : V → Finset (Fin k))
    (e : Sym2 V) : Finset (Fin k) :=
  palette \ e.toFinset.biUnion forbidden

theorem ordinaryCoreList_card_lower (palette : Finset (Fin k))
    (forbidden : V → Finset (Fin k)) (a : ℕ) (hForbidden : ∀ v, (forbidden v).card ≤ a)
    (e : Sym2 V) : palette.card-2*a ≤ (ordinaryCoreList palette forbidden e).card := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have he : s(x,y).toFinset.biUnion forbidden = forbidden x ∪ forbidden y := by
      simp [Sym2.toFinset_mk_eq,biUnion_insert]
    have hUnion : (forbidden x ∪ forbidden y).card ≤ 2*a :=
      (card_union_le _ _).trans (by have hx := hForbidden x; have hy := hForbidden y; omega)
    unfold ordinaryCoreList
    rw [he]
    have hCard : palette.card ≤ (palette \ (forbidden x ∪ forbidden y)).card +
        (forbidden x ∪ forbidden y).card := card_le_card_sdiff_add_card
    omega

private def colourFromLists (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.lineGraph.Coloring (Fin k)) : (ofSimpleGraph G).EdgeColoring k where
  col e i := if he : e ∈ G.edgeSet then if C ⟨e,he⟩ = i then 1 else 0 else 0
  sum_col e := by
    by_cases he : e ∈ G.edgeSet <;> simp [he,ofSimpleGraph]
  proper v i := by
    apply Finset.sum_le_one_iff.mpr
    intro e f he hf hPosE hPosF
    have heG : e ∈ G.edgeSet := by by_contra hn; exact hPosE (dite_eq_right hn)
    have hfG : f ∈ G.edgeSet := by by_contra hn; exact hPosF (dite_eq_right hn)
    have heColour : C ⟨e,heG⟩ = i := by
      by_contra hn
      exact hPosE (by simp [heG,hn])
    have hfColour : C ⟨f,hfG⟩ = i := by
      by_contra hn
      exact hPosF (by simp [hfG,hn])
    refine ⟨?_,by simp [heG,heColour]⟩
    by_contra hne
    apply C.valid (v := ⟨e,heG⟩) (w := ⟨f,hfG⟩) ?_ (heColour.trans hfColour.symm)
    exact lineGraph_adj_iff_exists.mpr ⟨fun he => hne (congrArg Subtype.val he),
      v,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩

/-- The output of the list-coloring step is a proper internal
coloring that leaves all fixed exterior colors untouched. -/
theorem colouring_avoids_exterior_of_ordinaryCoreLists (G : SimpleGraph V)
    [DecidableRel G.Adj] (palette : Finset (Fin k)) (forbidden : V → Finset (Fin k))
    (C : G.lineGraph.Coloring (Fin k))
    (hList : ∀ e : G.edgeSet, C e ∈ ordinaryCoreList palette forbidden e.val) :
    ∃ B : (ofSimpleGraph G).EdgeColoring k,
      AvoidsColourBlocks B (fun i => univ.filter (fun v => i ∈ forbidden v)) ∧
      ∀ i ∉ palette, B.colourMass i = 0 := by
  let B := colourFromLists G C
  have hZero (i : Fin k) (e : Sym2 V)
      (hBad : i ∉ palette ∨ ∃ v ∈ e, i ∈ forbidden v) : B.col e i = 0 := by
    change (if he : e ∈ G.edgeSet then if C ⟨e,he⟩ = i then 1 else 0 else 0) = 0
    split
    next he =>
      apply ite_eq_right
      intro hi
      have hh := hList ⟨e,he⟩
      rw [hi] at hh
      rcases hBad with hn | ⟨v,hv,hForbid⟩
      · exact hn (mem_sdiff.mp hh).1
      · exact (mem_sdiff.mp hh).2 (mem_biUnion.mpr ⟨v,by simpa using hv,hForbid⟩)
    next => rfl
  refine ⟨B,?_,?_⟩
  · intro i v hv
    unfold MultiGraph.degree
    apply sum_eq_zero
    intro e he
    exact hZero i e (Or.inr ⟨v,(mem_filter.mp he).2,(mem_filter.mp hv).2⟩)
  · intro i hi
    unfold EdgeColoring.colourMass MultiGraph.edgeCount
    apply sum_eq_zero
    intro e _
    exact hZero i e (Or.inl hi)

/-- Apply the simple-graph list-coloring input of Lemma 5.14 to the
palette in (5.16), while keeping the prescribed exterior colors. -/
theorem ordinary_core_colouring_of_list_theorem (G : SimpleGraph V) [DecidableRel G.Adj]
    (palette : Finset (Fin k)) (forbidden : V → Finset (Fin k))
    (a : ℕ) (η : ℝ) (hη : 0 ≤ η) (hForbidden : ∀ v, (forbidden v).card ≤ a)
    (hSize : (1+η)*((G.maxDegree:ℝ)+1) ≤ (palette.card:ℝ)-2*a)
    (hList : ∀ L : G.edgeSet → Finset (Fin k),
      (∀ e, (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ)) →
      ∃ C : G.lineGraph.Coloring (Fin k), ∀ e, C e ∈ L e) :
    ∃ B : (ofSimpleGraph G).EdgeColoring k,
      AvoidsColourBlocks B (fun i => univ.filter (fun v => i ∈ forbidden v)) ∧
      ∀ i ∉ palette, B.colourMass i = 0 := by
  have hNat : 2*a ≤ palette.card := by
    exact_mod_cast (show (2:ℝ)*(a:ℝ) ≤ palette.card by
      linarith only [hSize,mul_nonneg (show 0 ≤ 1+η by positivity)
        (show 0 ≤ (G.maxDegree:ℝ)+1 by positivity)])
  let L (e : G.edgeSet) := ordinaryCoreList palette forbidden e.val
  have hBound (e : G.edgeSet) : (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ) := by
    have h : ((palette.card-2*a:ℕ):ℝ) ≤ (L e).card := by
      exact_mod_cast ordinaryCoreList_card_lower palette forbidden a hForbidden e.val
    rw [Nat.cast_sub hNat,Nat.cast_mul,Nat.cast_ofNat] at h
    exact hSize.trans h
  obtain ⟨C,hC⟩ := hList L hBound
  exact colouring_avoids_exterior_of_ordinaryCoreLists G palette forbidden C hC

/-- The colors used by the exterior at a core vertex are counted
exactly by the exterior degree. -/
theorem exterior_forbidden_colours_card {M : MultiGraph V} (C : M.EdgeColoring k) (v : V) :
    ((univ : Finset (Fin k)).filter (fun i => (C.colourGraph i).degree v = 1)).card = M.degree v := by
  rw [card_filter,← C.sum_colour_degree]
  apply sum_congr rfl
  intro i _
  have h := C.colourGraph_degree_le_one i v
  split <;> omega

/-- The bound on the number of core vertices covered by each exterior
color in Lemma 5.15. The integer form avoids rounding the average. -/
theorem exterior_block_budget_of_equitable {M : MultiGraph V}
    (C : M.EdgeColoring k) (hEq : C.IsEquitable) (U : Finset V) (a : ℕ)
    (hCore : ∀ v ∈ U, M.degree v ≤ a) (hExterior : ∀ v ∈ Uᶜ, M.degree v = k)
    (i : Fin k) :
    k*(U.filter (fun v => (C.colourGraph i).degree v = 1)).card ≤ U.card*a+2*k := by
  let d (j : Fin k) := (U.filter (fun v => (C.colourGraph j).degree v = 1)).card
  have hCoreSum (j : Fin k) : d j = ∑ v ∈ U, (C.colourGraph j).degree v := by
    unfold d
    rw [card_filter]
    apply sum_congr rfl
    intro v _
    have h := C.colourGraph_degree_le_one j v
    split <;> omega
  have hFull (v : V) (hv : v ∈ Uᶜ) (j : Fin k) : (C.colourGraph j).degree v = 1 := by
    have hSum : (∑ i : Fin k, (C.colourGraph i).degree v) = ∑ _i : Fin k, (1:ℕ) := by
      rw [C.sum_colour_degree,hExterior v hv]
      simp
    exact (sum_eq_sum_iff_of_le (fun i _ => C.colourGraph_degree_le_one i v)).mp hSum j (mem_univ _)
  have hClass (j : Fin k) : d j+Uᶜ.card = 2*C.colourMass j := by
    rw [hCoreSum]
    have h := sum_add_sum_compl U (fun v => (C.colourGraph j).degree v)
    rw [(C.colourGraph j).sum_degrees_eq_twice_edgeCount] at h
    have hh : (∑ v ∈ Uᶜ, (C.colourGraph j).degree v) = Uᶜ.card := by
      rw [sum_congr rfl (fun v hv => hFull v hv j)]
      simp
    rw [hh] at h
    exact h
  have hLocal (j : Fin k) : d i ≤ d j+2 := by
    have h := hEq i j
    have hi := hClass i
    have hj := hClass j
    omega
  have hBound : (∑ j : Fin k, d j) ≤ U.card*a := by
    simp_rw [hCoreSum]
    rw [sum_comm]
    simp_rw [C.sum_colour_degree]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum (s := U) hCore
  have hWhole := sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ => hLocal j)
  rw [sum_add_distrib] at hWhole
  simp only [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at hWhole
  have hTwo : k*2 = 2*k := Nat.mul_comm _ _
  rw [hTwo] at hWhole
  exact hWhole.trans (Nat.add_le_add_right hBound _)

/-- Step 1 of Lemma 5.15, with the two remaining probabilistic
inputs to Kahn's simple-graph list theorem stated explicitly. -/
theorem ordinary_core_colouring_of_kahn_inputs {W : Type u}
    (hAvoidance : Kahn.UniformSimpleAvoidance.{u}) (hRound : Kahn.SimpleListRound.{u,0})
    (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
        (palette : Finset (Fin k)) (forbidden : W → Finset (Fin k)) (a : ℕ),
        Δ₀ ≤ G.maxDegree →
        (∀ v, (forbidden v).card ≤ a) →
        (1+η)*((G.maxDegree:ℝ)+1) ≤ (palette.card:ℝ)-2*a →
        ∃ B : (ofSimpleGraph G).EdgeColoring k,
          AvoidsColourBlocks B (fun i => univ.filter (fun v => i ∈ forbidden v)) ∧
          ∀ i ∉ palette, B.colourMass i = 0 := by
  obtain ⟨Δ₀,hΔ₀,hList⟩ := Kahn.asymptotic_simple_list_colouring hAvoidance hRound η hη
  refine ⟨Δ₀,hΔ₀,?_⟩
  intro _ _ G _ palette forbidden a hΔ hForbidden hSize
  exact ordinary_core_colouring_of_list_theorem G palette forbidden a η hη.le hForbidden hSize
    (fun L => hList W (Fin k) G L hΔ)

/-- Step 1 of Lemma 5.15 using the proved stochastic iteration. -/
theorem ordinary_core_colouring_of_kahn_avoidance {W : Type u}
    (hAvoidance : Kahn.UniformSimpleAvoidance.{u}) (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
        (palette : Finset (Fin k)) (forbidden : W → Finset (Fin k)) (a : ℕ),
        Δ₀ ≤ G.maxDegree →
        (∀ v, (forbidden v).card ≤ a) →
        (1+η)*((G.maxDegree:ℝ)+1) ≤ (palette.card:ℝ)-2*a →
        ∃ B : (ofSimpleGraph G).EdgeColoring k,
          AvoidsColourBlocks B (fun i => univ.filter (fun v => i ∈ forbidden v)) ∧
          ∀ i ∉ palette, B.colourMass i = 0 := by
  obtain ⟨Δ₀,hΔ₀,hList⟩ := Kahn.asymptotic_simple_list_colouring_of_avoidance hAvoidance η hη
  refine ⟨Δ₀,hΔ₀,?_⟩
  intro _ _ G _ palette forbidden a hΔ hForbidden hSize
  exact ordinary_core_colouring_of_list_theorem G palette forbidden a η hη.le hForbidden hSize
    (fun L => hList W (Fin k) G L hΔ)

/-- Step 1 of Lemma 5.15 with the simple-list-coloring input proved. -/
theorem ordinary_core_colouring_verified
    (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W] {k : ℕ} (G : SimpleGraph W) [DecidableRel G.Adj]
        (palette : Finset (Fin k)) (forbidden : W → Finset (Fin k)) (a : ℕ),
        Δ₀ ≤ G.maxDegree →
        (∀ v, (forbidden v).card ≤ a) →
        (1+η)*((G.maxDegree:ℝ)+1) ≤ (palette.card:ℝ)-2*a →
        ∃ B : (ofSimpleGraph G).EdgeColoring k,
          AvoidsColourBlocks B (fun i => univ.filter (fun v => i ∈ forbidden v)) ∧
          ∀ i ∉ palette, B.colourMass i = 0 := by
  obtain ⟨Δ₀,hΔ₀,hList⟩ := Kahn.asymptotic_simple_list_colouring_verified η hη
  refine ⟨Δ₀,hΔ₀,?_⟩
  intro W _ _ k G _ palette forbidden a hΔ hForbidden hSize
  exact ordinary_core_colouring_of_list_theorem G palette forbidden a η hη.le hForbidden hSize
    (fun L => hList W (Fin k) G L hΔ)

/-- The first two steps of Lemma 5.15 produce a single internal
coloring, balanced on the selected palette and compatible with the
fixed exterior colors. -/
theorem ordinary_core_balanced_colouring_verified
    (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W] {k : ℕ} (G : SimpleGraph W) [DecidableRel G.Adj]
        (palette : Finset (Fin k)) (forbidden : W → Finset (Fin k)) (a : ℕ),
        Δ₀ ≤ G.maxDegree →
        (∀ v, (forbidden v).card ≤ a) →
        (1+η)*((G.maxDegree:ℝ)+1) ≤ (palette.card:ℝ)-2*a →
        ∃ B : (ofSimpleGraph G).EdgeColoring k,
          AvoidsColourBlocks B (fun i => univ.filter (fun v => i ∈ forbidden v)) ∧
          (∀ i ∉ palette, B.colourMass i = 0) ∧
          ∀ i ∈ palette, ∀ j ∈ palette,
            B.colourMass i ≤ B.colourMass j + (univ.filter (fun v => j ∈ forbidden v)).card + 1 := by
  obtain ⟨Δ₀,hΔ₀,hColour⟩ := ordinary_core_colouring_verified.{u} η hη
  refine ⟨Δ₀,hΔ₀,?_⟩
  intro W _ _ k G _ palette forbidden a hΔ hForbidden hSize
  obtain ⟨C,hAvoid,hZero⟩ := hColour G palette forbidden a hΔ hForbidden hSize
  let blocked (i : Fin k) : Finset W :=
    if i ∈ palette then univ.filter (fun v => i ∈ forbidden v) else univ
  have hBlocked : AvoidsColourBlocks C blocked := by
    intro i v hv
    by_cases hi : i ∈ palette
    · exact hAvoid i v (by simpa [blocked,hi] using hv)
    · have h : ∑ w : W, (C.colourGraph i).degree w = 0 := by
        rw [(C.colourGraph i).sum_degrees_eq_twice_edgeCount]
        change 2*C.colourMass i = 0
        rw [hZero i hi,mul_zero]
      exact Finset.sum_eq_zero_iff.mp h v (mem_univ v)
  obtain ⟨B,hB,hBalance⟩ := exists_balanced_colouring_avoiding_blocks C blocked hBlocked
  refine ⟨B,?_,?_,?_⟩
  · intro i v hv
    apply hB i v
    by_cases hi : i ∈ palette <;> simp_all [blocked]
  · intro i hi
    have h : ∑ v : W, (B.colourGraph i).degree v = 0 :=
      sum_eq_zero (fun v _ => hB i v (by simp [blocked,hi]))
    rw [(B.colourGraph i).sum_degrees_eq_twice_edgeCount] at h
    change 2*B.colourMass i = 0 at h
    omega
  · intro i _ j hj
    simpa [blocked,hj] using hBalance i j

/-- The degree and color-class deficit estimates at the end of
Step 2 of Lemma 5.15. Here `d` bounds the internal degree deficit
and `f` bounds the number of blocked vertices per selected color. -/
theorem ordinary_core_balanced_deficits {M : MultiGraph V} (B : M.EdgeColoring k)
    (palette : Finset (Fin k)) (d f : ℕ)
    (hZero : ∀ i ∉ palette, B.colourMass i = 0)
    (hDegree : ∀ v, palette.card ≤ M.degree v + d)
    (hBalance : ∀ i ∈ palette, ∀ j ∈ palette,
      B.colourMass i ≤ B.colourMass j + f + 1) :
    (∀ i ∈ palette,
      palette.card*(univ.filter (fun v => (B.colourGraph i).degree v = 0)).card ≤
        Fintype.card V*d + palette.card*(2*(f+1))) ∧
    (∀ v, (palette.filter (fun i => (B.colourGraph i).degree v = 0)).card ≤ d) := by
  have hDegZero (i : Fin k) (hi : i ∉ palette) (v : V) : (B.colourGraph i).degree v = 0 := by
    have h : ∑ w : V, (B.colourGraph i).degree w = 0 := by
      rw [(B.colourGraph i).sum_degrees_eq_twice_edgeCount]
      change 2*B.colourMass i = 0
      rw [hZero i hi,mul_zero]
    exact Finset.sum_eq_zero_iff.mp h v (mem_univ v)
  constructor
  · intro i hi
    have hSum := sum_le_sum (s := palette) (fun j hj => hBalance j hj i hi)
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at hSum
    have hMass : (∑ j ∈ palette, B.colourMass j) = M.edgeCount := by
      rw [sum_subset (subset_univ palette) (fun j _ hj => hZero j hj), B.sum_colourMass]
    rw [hMass] at hSum
    have hLower := sum_le_sum (s := (univ : Finset V)) (fun v _ => hDegree v)
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ] at hLower
    rw [M.sum_degrees_eq_twice_edgeCount] at hLower
    have hMiss := B.missing_card_add_degree_sum univ i
    rw [(B.colourGraph i).sum_degrees_eq_twice_edgeCount, card_univ] at hMiss
    change (univ.filter (fun v => (B.colourGraph i).degree v = 0)).card +
      2*B.colourMass i = Fintype.card V at hMiss
    nlinarith only [hSum, hLower,
      congrArg (fun x : ℕ => palette.card*x) hMiss]
  · intro v
    have hCovered : (∑ i ∈ palette, (B.colourGraph i).degree v) = M.degree v := by
      rw [sum_subset (subset_univ palette) (fun i _ hi => hDegZero i hi v), B.sum_colour_degree]
    have hSplit : ∑ i ∈ palette, ((if (B.colourGraph i).degree v = 0 then 1 else 0) +
        (B.colourGraph i).degree v) = ∑ _i ∈ palette, (1 : ℕ) := by
      apply sum_congr rfl
      intro i _
      have hi := B.colourGraph_degree_le_one i v
      split_ifs <;> omega
    rw [sum_add_distrib, hCovered, ← card_filter] at hSplit
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at hSplit
    have h := hDegree v
    omega

end OverfullWork.ChenShan
