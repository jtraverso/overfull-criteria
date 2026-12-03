module

public import OverfullWork.ChenShanDiamondTightHub

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring

/-- A square uses both arms incident at each hub. A common label on
all those copies therefore prevents a compatible square. -/
theorem diamond_no_compatible_square_of_constant_hub_arms
    {E L : Type*} (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F C : Finset E) (h : Bool) (l : L) (hSub : C ⊆ F)
    (hMono : ∀ u e, e ∈ diamondBundle ends F (some (u,h)) → label (diamondHub h) e = l)
    (hArms : ∀ u, (diamondBundle ends C (some (u,h))).Nonempty) :
    ¬ RespectsIncidenceClasses ends label C := by
  classical
  intro hc
  obtain ⟨x,hx⟩ := hArms false
  obtain ⟨y,hy⟩ := hArms true
  have hIn (u : Bool) (e : E) (he : e ∈ diamondBundle ends C (some (u,h))) :
      e ∈ quotientIncidences ends C (diamondHub h) ∧
        e ∈ diamondBundle ends F (some (u,h)) := by
    have hm := (mem_parallelBundle ends C (diamondHub h) (diamondTip u) e).mp he
    refine ⟨mem_filter.mpr ⟨hm.1,?_⟩, (mem_parallelBundle ends F _ _ e).mpr ⟨hSub hm.1,hm.2⟩⟩
    rcases hm.2 with heq | heq
    · exact Or.inl (congrArg Prod.fst heq)
    · exact Or.inr (congrArg Prod.snd heq)
  obtain ⟨hxI,hxF⟩ := hIn false x hx
  obtain ⟨hyI,hyF⟩ := hIn true y hy
  have heq := hc (diamondHub h) x y hxI hyI ((hMono false x hxF).trans (hMono true y hyF).symm)
  exact (Finset.disjoint_left.mp (diamondBundle_disjoint ends C _ _ (by simp))) hx (heq.symm ▸ hy)

/-- If both arms at a hub carry one label, admissibility forces the
diagonal to have the sum of their sizes. Each of these arms is a
minimum at its tip, and the diagonal avoids their common label. -/
theorem diamond_constant_hub_arms_profile
    {E L : Type*} (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (l : L)
    (hMono : ∀ u e, e ∈ diamondBundle ends F (some (u,h)) → label (diamondHub h) e = l) :
    let A (u : Bool) := diamondBundle ends F (some (u,h))
    let J (u : Bool) := diamondBundle ends F (some (u,!h))
    (diamondBundle ends F none).card = (A false).card + (A true).card ∧
    (∀ u, (A u).card ≤ (J u).card) ∧
    (∀ e ∈ diamondBundle ends F none, label (diamondHub h) e ≠ l) := by
  classical
  intro A J
  let B := diamondBundle ends F none
  let P := diamondFiber ends label F none (diamondHub h) l
  have hArm (u : Bool) : diamondFiber ends label F (some (u,h)) (diamondHub h) l = A u := by
    rw [diamondFiber_eq_filter_of_endpoint ends label F (some (u,h)) (diamondHub h) l (Or.inl rfl)]
    exact filter_eq_self.mpr (hMono u)
  have hc := hAdm (diamondShore h h) (diamondHub h) l
  rw [diamond_classCutCopies_card ends label F hS,diamond_crossingCopies_card ends F hS,hArm,hArm] at hc
  change 2*(P.card + (A false).card + (A true).card) ≤ B.card + (A false).card + (A true).card at hc
  have hMin : diamondArmMinTotal ends F =
      min (A false).card (J false).card + min (A true).card (J true).card := by
    cases h
    · rfl
    · simp only [diamondArmMinTotal, A, J, Bool.not_true, min_comm]
  rw [hMin] at hBound
  change B.card ≤ _ at hBound
  have h0 := min_le_left (A false).card (J false).card
  have h1 := min_le_left (A true).card (J true).card
  have hSize : B.card = (A false).card + (A true).card := by omega
  refine ⟨hSize, ?_, ?_⟩
  · intro u
    cases u <;> omega
  · intro e he hl
    have heP : e ∈ P := by
      rw [show P = B.filter (fun d => label (diamondHub h) d = l) from
        diamondFiber_eq_filter_of_endpoint ends label F _ _ _ (diamond_hub_endpoint h)]
      exact mem_filter.mpr ⟨he,hl⟩
    have hp := card_pos.mpr ⟨e,heP⟩
    omega

/-- The one-arm cut inequalities control the total number of diagonal
copies that cannot be assigned to that arm. If two labels exceed capacity,
their combined capacity already accounts for the entire smaller arm. -/
theorem diamond_sum_diagonal_excess_le
    {L : Type*} [Fintype L] (d f : L → ℕ) (small large other half : ℕ)
    (hHalf : 2 * half = small + large)
    (hD : ∑ l, d l = small + other) (hF : ∑ l, f l = large)
    (hArm : ∀ l, f l ≤ half)
    (hMixed : ∀ l, d l + f l ≤ half + other) :
    ∑ l, (d l - (half - f l)) ≤ other := by
  classical
  let c (l : L) := half - f l
  let S := univ.filter (fun l => c l < d l)
  have hsum : ∑ l, (d l - c l) = ∑ l ∈ S, (d l - c l) := by
    rw [sum_filter]
    exact sum_congr rfl (fun l _ => by
      by_cases hlt : c l < d l
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt, Nat.sub_eq_zero_of_le (le_of_not_gt hlt)])
  change ∑ l, (d l - c l) ≤ other
  rw [hsum]
  by_cases hTwo : 1 < S.card
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hTwo
    have hPair : {a,b} ⊆ S := by simpa [insert_subset_iff] using And.intro ha hb
    have hFab : f a + f b ≤ large := by
      have h := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ ({a,b} : Finset L))
        (fun l _ _ => Nat.zero_le (f l))
      simpa [hF,hab,sum_insert] using h
    have hC : small ≤ ∑ l ∈ S, c l := by
      have h := sum_le_sum_of_subset_of_nonneg (f := c) hPair (fun l _ _ => Nat.zero_le (c l))
      have h' : c a + c b ≤ ∑ l ∈ S, c l := by simpa [hab,sum_insert] using h
      have ha' := hArm a
      have hb' := hArm b
      have h'' : small ≤ (half - f a) + (half - f b) := by omega
      exact h''.trans h'
    have hDS : ∑ l ∈ S, d l ≤ small + other := hD ▸
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun l _ _ => Nat.zero_le (d l))
    have hDiff : (∑ l ∈ S, (d l - c l)) + ∑ l ∈ S, c l = ∑ l ∈ S, d l := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun l hl => Nat.sub_add_cancel (le_of_lt (mem_filter.mp hl).2))
    omega
  · obtain hEmpty | ⟨l,hl⟩ : S = ∅ ∨ ∃ l, S = {l} := by
      by_cases h : S.card = 0
      · exact Or.inl (card_eq_zero.mp h)
      · exact Or.inr (card_eq_one.mp (by omega))
    · simp [hEmpty]
    · rw [hl,sum_singleton]
      have h := hMixed l
      have h' := hArm l
      dsimp only [c]
      omega

private theorem exists_nat_allocation_between
    {L : Type*} (lower upper : L → ℕ) (hle : ∀ l, lower l ≤ upper l)
    (S : Finset L) (n : ℕ) (hlo : ∑ l ∈ S, lower l ≤ n) (hhi : n ≤ ∑ l ∈ S, upper l) :
    ∃ g : L → ℕ, (∀ l ∈ S, lower l ≤ g l ∧ g l ≤ upper l) ∧ ∑ l ∈ S, g l = n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    exact ⟨lower,by simp,by simpa using hhi.antisymm (Nat.zero_le n) |>.symm⟩
  | @insert l S hl ih =>
    rw [sum_insert hl] at hlo hhi
    let x := max (lower l) (n - ∑ j ∈ S, upper j)
    have hx0 : lower l ≤ x := le_max_left _ _
    have hx1 : x ≤ upper l := max_le (hle l) (by omega)
    have hx2 : x ≤ n := max_le (by omega) (Nat.sub_le _ _)
    have hSU : ∑ j ∈ S, lower j ≤ ∑ j ∈ S, upper j := sum_le_sum (fun j _ => hle j)
    have hrem0 : ∑ j ∈ S, lower j ≤ n - x := by dsimp [x]; omega
    have hrem1 : n - x ≤ ∑ j ∈ S, upper j := by have := le_max_right (lower l) (n - ∑ j ∈ S, upper j); omega
    obtain ⟨g,hg,hSum⟩ := ih (n-x) hrem0 hrem1
    let g' (j : L) := if j = l then x else g j
    have hEq : ∑ j ∈ S, g' j = ∑ j ∈ S, g j :=
      sum_congr rfl (fun j hj => show g' j = g j from
        ite_eq_right (fun hj' : j = l => hl (hj' ▸ hj)))
    refine ⟨g', ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [g'] using And.intro hx0 hx1
      · have hne : j ≠ l := fun hj' => hl (hj' ▸ hj)
        simpa [g',hne] using hg j hj
    · rw [sum_insert hl,hEq,hSum,show g' l = x from ite_eq_left rfl]
      omega

/-- Per-label bounds for the two larger arms permit allocating every
diagonal copy without exceeding either arm's available capacity. -/
theorem exists_diamond_diagonal_allocation
    {L : Type*} [Fintype L] (d f₀ f₁ : L → ℕ) (a₀ a₁ j₀ j₁ b₀ b₁ : ℕ)
    (hB₀ : 2*b₀ = a₀+j₀) (hB₁ : 2*b₁ = a₁+j₁)
    (hD : ∑ l, d l = a₀+a₁) (hF₀ : ∑ l, f₀ l = j₀) (hF₁ : ∑ l, f₁ l = j₁)
    (hArm₀ : ∀ l, f₀ l ≤ b₀) (hArm₁ : ∀ l, f₁ l ≤ b₁)
    (hMixed₀ : ∀ l, d l + f₀ l ≤ b₀+a₁) (hMixed₁ : ∀ l, d l + f₁ l ≤ b₁+a₀)
    (hBoth : ∀ l, d l + f₀ l + f₁ l ≤ b₀+b₁) :
    ∃ d₀ d₁ : L → ℕ, (∑ l, d₀ l = a₀) ∧ (∑ l, d₁ l = a₁) ∧
      ∀ l, d₀ l + d₁ l = d l ∧ f₀ l + d₀ l ≤ b₀ ∧ f₁ l + d₁ l ≤ b₁ := by
  classical
  let lower (l : L) := d l - (b₁-f₁ l)
  let upper (l : L) := min (d l) (b₀-f₀ l)
  have hle (l : L) : lower l ≤ upper l := by
    have := hBoth l
    have := hArm₀ l
    have := hArm₁ l
    dsimp [lower,upper]
    omega
  have hLo : ∑ l, lower l ≤ a₀ := diamond_sum_diagonal_excess_le d f₁ a₁ j₁ a₀ b₁
    hB₁ (by rw [hD,Nat.add_comm]) hF₁ hArm₁ hMixed₁
  have hHi : a₀ ≤ ∑ l, upper l := by
    have h := diamond_sum_diagonal_excess_le d f₀ a₀ j₀ a₁ b₀ hB₀ hD hF₀ hArm₀ hMixed₀
    have hSum : (∑ l, (d l-(b₀-f₀ l))) + ∑ l, upper l = ∑ l, d l := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun l _ => by dsimp [upper]; omega)
    omega
  obtain ⟨g,hg,hSum⟩ := exists_nat_allocation_between lower upper hle univ a₀ hLo hHi
  let g' (l : L) := d l-g l
  have hParts (l : L) : g l + g' l = d l ∧ f₀ l + g l ≤ b₀ ∧ f₁ l + g' l ≤ b₁ := by
    obtain ⟨h1,h2⟩ := hg l (mem_univ l)
    have := hArm₀ l
    have := hArm₁ l
    dsimp [lower,upper] at h1 h2
    dsimp [g']
    omega
  refine ⟨g,g',hSum,?_,hParts⟩
  have hMass : (∑ l, g l) + ∑ l, g' l = ∑ l, d l := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun l _ => (hParts l).1)
  omega

/-- At a hub with one label on its arms, the diamond cut bounds
give an allocation of diagonal labels to the two tips. The allocated
counts fit the opposite hub's capacity at each tip. -/
theorem exists_diamond_diagonal_allocation_of_constant_hub
    {E L : Type*} [Fintype L] (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (F : Finset E) (hS : IsDiamondSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hBound : (diamondBundle ends F none).card ≤ diamondArmMinTotal ends F)
    (h : Bool) (r : L)
    (hMono : ∀ u e, e ∈ diamondBundle ends F (some (u,h)) → label (diamondHub h) e = r) :
    let a (u : Bool) := (diamondBundle ends F (some (u,h))).card
    let j (u : Bool) := (diamondBundle ends F (some (u,!h))).card
    let d (l : L) := (diamondFiber ends label F none (diamondHub (!h)) l).card
    let f (u : Bool) (l : L) := (diamondFiber ends label F (some (u,!h)) (diamondHub (!h)) l).card
    ∃ g : Bool → L → ℕ, (∀ u, ∑ l, g u l = a u) ∧
      (∀ l, g false l + g true l = d l) ∧ ∀ u l, 2 * (f u l + g u l) ≤ a u + j u := by
  classical
  intro a j d f
  let q := !h
  let m := (diamondBundle ends F none).card
  have hh : h ≠ q := by cases h <;> decide
  obtain ⟨hm,_,_⟩ := diamond_constant_hub_arms_profile ends label F hS hAdm hBound h r hMono
  change m = a false + a true at hm
  have hTipSize (u : Bool) :
      (crossingCopies ends F {diamondTip u}).card = a u + j u := by
    rw [(diamond_tipCut_counts ends label F hS u (diamondHub q) r).1]
    cases h <;> simp [a,j,Nat.add_comm]
  let b (u : Bool) := (a u + j u) / 2
  have hHalf (u : Bool) : 2 * b u = a u + j u := by
    have he := Nat.even_iff.mp (even_crossingCopies ends F {diamondTip u} (diamond_no_loops ends F hS) hEven)
    rw [hTipSize] at he
    dsimp only [b]
    omega
  have hDSum : ∑ l, d l = a false + a true := by
    rw [← hm]
    unfold d m
    simp only [diamondFiber_eq_filter_of_endpoint ends label F none (diamondHub (!h)) _
      (diamond_hub_endpoint (!h))]
    exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
  have hFSum (u : Bool) : ∑ l, f u l = j u := by
    unfold f j
    simp only [diamondFiber_eq_filter_of_endpoint ends label F (some (u,!h)) (diamondHub (!h)) _
      (Or.inl rfl)]
    exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
  have hArm (u : Bool) (l : L) : f u l ≤ b u := by
    have hc := diamond_arm_fiber_bound ends label F hS hAdm u q (diamondHub q) l
    have he : (diamondBundle ends F (some (u,false))).card +
        (diamondBundle ends F (some (u,true))).card = a u+j u := by
      cases h <;> simp [a,j,Nat.add_comm]
    rw [he,← hHalf u] at hc
    change 2 * f u l ≤ 2 * b u at hc
    omega
  have hMixed₀ (l : L) : d l + f false l ≤ b false + a true := by
    have hc := hAdm (diamondShore q h) (diamondHub q) l
    rw [diamond_classCutCopies_card ends label F hS,diamond_crossingCopies_card ends F hS,
      diamond_arm_fiber_empty_at_other_hub ends label F true h q hh,card_empty,add_zero] at hc
    change 2*(d l+f false l) ≤ m+j false+a true at hc
    have := hHalf false
    omega
  have hMixed₁ (l : L) : d l + f true l ≤ b true + a false := by
    have hc := hAdm (diamondShore h q) (diamondHub q) l
    rw [diamond_classCutCopies_card ends label F hS,diamond_crossingCopies_card ends F hS,
      diamond_arm_fiber_empty_at_other_hub ends label F false h q hh,card_empty,add_zero] at hc
    change 2*(d l+f true l) ≤ m+a false+j true at hc
    have := hHalf true
    omega
  have hBoth (l : L) : d l + f false l + f true l ≤ b false + b true := by
    have hc := hAdm (diamondShore q q) (diamondHub q) l
    rw [diamond_classCutCopies_card ends label F hS,diamond_crossingCopies_card ends F hS] at hc
    change 2*(d l+f false l+f true l) ≤ m+j false+j true at hc
    have := hHalf false
    have := hHalf true
    omega
  obtain ⟨g₀,g₁,hg₀,hg₁,hg⟩ := exists_diamond_diagonal_allocation d (f false) (f true)
    (a false) (a true) (j false) (j true) (b false) (b true) (hHalf false) (hHalf true)
    hDSum (hFSum false) (hFSum true) (hArm false) (hArm true) hMixed₀ hMixed₁ hBoth
  refine ⟨fun u => if u then g₁ else g₀, ?_, fun l => (hg l).1, ?_⟩
  · intro u
    cases u
    · exact hg₀
    · exact hg₁
  · intro u l
    rw [← hHalf u]
    cases u
    · exact Nat.mul_le_mul_left 2 (hg l).2.1
    · exact Nat.mul_le_mul_left 2 (hg l).2.2

namespace DiamondSquareObstruction

private def ends (e : Fin 10) : Fin 4 × Fin 4 :=
  if e.val < 2 then (0,2)
  else if e.val = 2 then (0,1)
  else if e.val = 3 then (0,3)
  else if e.val < 7 then (2,1)
  else (2,3)

private def label (v : Fin 4) (e : Fin 10) : Fin 10 :=
  if v = 0 ∧ (e.val = 2 ∨ e.val = 3) then 2 else e

private abbrev copies : Finset (Fin 10) := univ

private def cut (F : Finset (Fin 10)) (S : Finset (Fin 4)) : Finset (Fin 10) :=
  F.filter (fun e => ((ends e).1 ∈ S ∧ (ends e).2 ∉ S) ∨ ((ends e).2 ∈ S ∧ (ends e).1 ∉ S))

private def incidences (F : Finset (Fin 10)) (v : Fin 4) : Finset (Fin 10) :=
  F.filter (fun e => (ends e).1 = v ∨ (ends e).2 = v)

private def classCut (F : Finset (Fin 10)) (S : Finset (Fin 4)) (v : Fin 4) (l : Fin 10) :=
  (incidences (cut F S) v).filter (fun e => label v e = l)

private def shore (s t : Bool) : Finset (Fin 4) :=
  univ.filter (fun q => q = 0 ∨ (q = 1 ∧ s = true) ∨ (q = 3 ∧ t = true))

private def bundle (i : DiamondBundleIndex) : Finset (Fin 10) :=
  copies.filter (fun e => ends e = diamondBundleEnds i ∨ ends e = (diamondBundleEnds i).swap)

private theorem cut_eq (F : Finset (Fin 10)) (S : Finset (Fin 4)) :
    crossingCopies ends F S = cut F S := by
  ext e
  unfold crossingCopies cut
  exact Iff.trans (by classical exact mem_filter) (Iff.symm (by exact mem_filter))

private theorem incidences_eq (F : Finset (Fin 10)) (v : Fin 4) :
    quotientIncidences ends F v = incidences F v := by
  ext e
  unfold quotientIncidences incidences
  exact Iff.trans (by classical exact mem_filter) (Iff.symm (by exact mem_filter))

private theorem classCut_eq (F : Finset (Fin 10)) (S : Finset (Fin 4)) (v : Fin 4) (l : Fin 10) :
    classCutCopies ends label F S v l = classCut F S v l := by
  simp only [classCutCopies,classCut,cut_eq,incidences_eq]
  ext e
  simp

private theorem shore_eq (s t : Bool) : diamondShore s t = shore s t := by
  ext q
  simp [diamondShore,shore]

private theorem bundle_eq (i : DiamondBundleIndex) :
    diamondBundle ends copies i = bundle i := by
  ext e
  rcases hi : diamondBundleEnds i with ⟨v,w⟩
  simp [diamondBundle,parallelBundle,bundle,hi]

private theorem cut_admissible (F : Finset (Fin 10))
    (h : ∀ S v l, 2 * (classCut F S v l).card ≤ (cut F S).card) :
    CutAdmissible ends label F := by
  intro S v l
  rw [cut_eq,classCut_eq]
  exact h S v l

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Strictness on the two-tip cut, at both tips on diagonal cuts, and
on the diagonal-only shores of the hubs does not guarantee a compatible
square. The two arms at hub 0 have one copy each with the same label.
Hub 2 has three copies per arm, and the diagonal has two copies.
This example nevertheless has a removable compatible triangle. -/
theorem exists_strict_diamond_without_compatible_square :
    let copies : Finset (Fin 10) := univ
    ∃ (ends : Fin 10 → Fin 4 × Fin 4) (label : Fin 4 → Fin 10 → Fin 10),
      IsDiamondSupport ends copies ∧ CutAdmissible ends label copies ∧
      (∀ v, Even (quotientIncidences ends copies v).card) ∧
      0 < (diamondBundle ends copies none).card ∧
      (diamondBundle ends copies none).card ≤ diamondArmMinTotal ends copies ∧
      (∀ u h : Bool, (diamondBundle ends copies (some (u,h))).Nonempty) ∧
      (∀ u : Bool, 4 ≤ (quotientIncidences ends copies (diamondTip u)).card) ∧
      (∀ u s t : Bool, ∀ l,
        2 * (classCutCopies ends label copies (diamondShore s t) (diamondTip u) l).card <
          (crossingCopies ends copies (diamondShore s t)).card) ∧
      (∀ v l, 2 * (classCutCopies ends label copies {1,3} v l).card <
        (crossingCopies ends copies {1,3}).card) ∧
      (∀ h : Bool, ∀ l,
        2 * (classCutCopies ends label copies (diamondShore (!h) (!h)) (diamondHub h) l).card <
          (crossingCopies ends copies (diamondShore (!h) (!h))).card) ∧
      (∀ C ⊆ copies, (∀ u h : Bool, (diamondBundle ends C (some (u,h))).Nonempty) →
        ¬ RespectsIncidenceClasses ends label C) ∧
      (∃ T ⊆ copies, T.card = 3 ∧ IsQuotientCircuit ends T ∧
        RespectsIncidenceClasses ends label T ∧ CutAdmissible ends label (copies \ T)) := by
  dsimp only
  refine ⟨ends,label,?_,cut_admissible _ (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e _
    have hs : ∀ i : Fin 10, ∃ a : DiamondBundleIndex, ends i = diamondBundleEnds a := by decide
    obtain ⟨a,ha⟩ := hs e
    exact ⟨a,Or.inl ha⟩
  · simp only [incidences_eq, Nat.even_iff]
    decide
  · simp only [bundle_eq]
    decide
  · simp only [diamondArmMinTotal,bundle_eq]
    decide
  · simp only [bundle_eq]
    decide
  · simp only [incidences_eq]
    decide
  · simp only [shore_eq,classCut_eq,cut_eq]
    decide
  · simp only [classCut_eq,cut_eq]
    decide
  · simp only [shore_eq,classCut_eq,cut_eq]
    decide
  · intro C hSub hArm
    apply diamond_no_compatible_square_of_constant_hub_arms ends label copies C false 2 hSub
    · simp only [bundle_eq]
      decide
    · exact fun u => hArm u false
  · let T : Finset (Fin 10) := {0,2,4}
    have hd : (0 : Fin 10) ∈ parallelBundle ends copies 0 2 :=
      (mem_parallelBundle ends copies 0 2 0).mpr ⟨mem_univ _,Or.inl (by decide)⟩
    have hx : (2 : Fin 10) ∈ parallelBundle ends copies 0 1 :=
      (mem_parallelBundle ends copies 0 1 2).mpr ⟨mem_univ _,Or.inl (by decide)⟩
    have hy : (4 : Fin 10) ∈ parallelBundle ends copies 2 1 :=
      (mem_parallelBundle ends copies 2 1 4).mpr ⟨mem_univ _,Or.inl (by decide)⟩
    obtain ⟨hCircuit,hCompat⟩ := triangle_is_compatible_circuit ends label copies 0 2 1
      (by decide) (by decide) (by decide) 0 2 4 hd hx hy (by decide) (by decide) (by decide)
    refine ⟨T,subset_univ T,by decide,?_,?_,cut_admissible _ (by decide)⟩
    · convert hCircuit using 1
      ext e
      simp [T]
    · convert hCompat using 1
      ext e
      simp [T]

end DiamondSquareObstruction
end OverfullWork.ChenShan
