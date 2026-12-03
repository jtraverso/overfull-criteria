module

public import OverfullWork.ChenShanBoundaryPackingMargins
public import OverfullWork.ChenShanBoundaryResidualCoreDegree
public import OverfullWork.ChenShanBoundaryResidualResources
public import OverfullWork.ChenShanBoundaryCutGeometry

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u

noncomputable local instance boundaryFirstDeletionCopyDecidableEq {V : Type*}
    (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 1500000 in
/-- The first deletion of Lemma 5.18 selects and realizes the
boundary patterns, packs their perfect matchings, and produces a
regular residual with a spanning robust reserve in every nonempty
core. The original simple spanning graphs may be proper subgraphs
of the multigraph support. -/
theorem exists_boundary_first_deletion (α c ν τ σ₀ : ℝ) (t : ℕ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hc : 0 < c) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) (hσsmall : σ₀ ≤ c * α / 30) (hσhalf : σ₀ ≤ 1/2) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {I : Type*} [Fintype I]
        (G : MultiGraph V) (k a : ℕ) (M : I → SimpleGraph V) (weight : I → ℝ)
        (A B : Finset V) (_hAB : Disjoint A B)
        (p₀ : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (η : ℝ),
      let Z := (A ∪ B)ᶜ
      let pWeight := boundaryPatternWeight (fun i => boundaryPatternOfMatching (M i) A B Z) weight
      let r₀ := ⌊pWeight p₀ / 2⌋₊
      N ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ k →
      G.IsRegularOfDegree k → (∀ X : Finset V, Odd X.card → k ≤ G.cutSize X) →
      (∀ i, 0 ≤ weight i) → (∑ i, weight i) = k →
      (∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e) →
      (∀ i v, ∃! w, (M i).Adj v w) →
      Z.card ≤ t → (a : ℝ) + 1 ≤ ε * Fintype.card V → c * k ≤ pWeight p₀ →
      0 < η → η ≤ 1 →
      (∀ d : Bool, let S := if d then B else A
        S.Nonempty → α * (Fintype.card V : ℝ) ≤ S.card ∧
          ∃ Q : SimpleGraph ↥S, Q ≤ G.supportGraph.induce (S : Set V) ∧
            (∀ v, k - a ≤ Q.degree v) ∧ ExpandsInside Q ν τ univ) →
      ∃ (count : BoundaryPattern ↥Z → ℕ)
        (F H : BoundaryColor count → Finset (Copies G)),
        let h := k - Fintype.card (BoundaryColor count)
        let R := boundaryGraphOfCopies G (univ \ univ.biUnion H)
        (∀ color, F color ⊆ H color) ∧
        (∀ color v, (quotientIncidences (ends G) (H color) v).card = 1) ∧
        (∀ color color', color ≠ color' → Disjoint (H color) (H color')) ∧
        R.IsRegularOfDegree h ∧ R.NoOddOverfull h ∧
        (c * k / 3 ≤ (r₀ : ℝ)) ∧ r₀ ≤ h ∧
        ((h : ℝ) ≤ r₀ + (η * k + boundaryPatternBound Z.card +
          (((2 * Z.card : ℕ) : ℝ) * (((t : ℝ) + 2) * a) + (2 : ℝ) ^ (Z.card + 2) * (2 * a)) / η)) ∧
        (∀ j, boundaryResourceUsed j p₀ = true →
          r₀ ≤ (boundaryResourceCopies R A B j).card) ∧
        (∀ d : Bool, let S := if d then B else A
          let Q := R.supportGraph.induce (S : Set V)
          S.Nonempty → (∀ v, h - a ≤ Q.degree v) ∧ ExpandsInside Q ν' σ₀ univ) ∧
        (∀ x : BoundaryWholeCut ↥Z,
          let X := boundaryWholeShore A B x
          (Odd X.card → h ≤ R.cutSize X) ∧
          (Even X.card → ∀ v ∈ A ∪ B, h ≤ R.cutSize (if v ∈ X then X.erase v else insert v X))) := by
  let γ := c * α / 3
  have hγ : 0 < γ := div_pos (mul_pos hc hα) (by norm_num)
  obtain ⟨δ,ν',N₁,hδ,hν',hPack⟩ := exists_concrete_boundary_perfect_packing.{u,u}
    α γ ν τ σ₀ hα hα₁ hγ hν hντ hτ hσ₀
  let ε := min (δ * α) (min 1 (c * α / 30))
  have hε : 0 < ε := lt_min (mul_pos hδ hα) (lt_min zero_lt_one (by positivity))
  have hεPack : ε ≤ δ * α := min_le_left _ _
  have hεOne : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεCut : ε ≤ c * α / 30 := (min_le_right _ _).trans (min_le_right _ _)
  let large := max ((N₁ : ℝ) / α) (max (6 / (c * α)) (((t : ℝ) + 1) / ε))
  obtain ⟨N,hN⟩ := exists_nat_ge (max large (3 / (ν' * α)^2))
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ I _ G k a M weight A B hAB p₀ η Z pWeight r₀ hn hk hReg hOdd
    hWeight hTotal hMarg hPerfect hZ ha hp₀ hη hη₁ hCore
  have hNat : (N : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hAmbient : large ≤ Fintype.card V := ((le_max_left _ _).trans hN).trans hNat
  have hSize₁ : (N₁ : ℝ) ≤ α * Fintype.card V := by
    have h := (div_le_iff₀ hα).mp ((le_max_left _ _).trans hAmbient)
    rwa [mul_comm] at h
  have hLarge : 6 ≤ c * k := by
    have h := (div_le_iff₀ (mul_pos hc hα)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hAmbient))
    calc
      (6 : ℝ) ≤ (Fintype.card V : ℝ) * (c * α) := h
      _ = c * (α * Fintype.card V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hc.le
  have hSize₂ : (t : ℝ) + 1 ≤ ε * Fintype.card V := by
    have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hAmbient))
    rwa [mul_comm] at h
  have hReserved : c * k / 3 ≤ (r₀ : ℝ) := boundary_reserved_mass_le_palette_margin c k _ hLarge hp₀
  obtain ⟨count,hM,hDemand,hStay,hBundles,hTests,hK,hUpper⟩ :=
    select_boundary_patterns_with_copy_budgets G M weight k a t hWeight hTotal hMarg hPerfect
      A B hAB p₀ η hη hη₁
  have hOutside (d : Bool) (v : V) (hv : v ∈ (if d then B else A)) :
      crossingIncidence G (if d then B else A) v ≤ a := by
    obtain ⟨_,Q,hQ,hMin,_⟩ := hCore d ⟨v,hv⟩
    exact (boundary_core_support_degree_and_exterior G _ k a hReg Q hQ hMin ⟨v,hv⟩).2
  have hReal (p : BoundaryPattern ↥Z) (hp : 0 < count p) :
      ∃ i, boundaryPatternOfMatching (M i) A B Z = p :=
    boundary_pattern_realized_of_count _ weight p p₀ r₀ (count p) η hη₁ hp (hM p)
  obtain ⟨F,hSub,hMatch,hDis,hCount⟩ :=
    exists_concrete_boundary_matchings G A B hAB M hPerfect count t a hZ η hη.le
      hReal hDemand hBundles hOutside
  have hCore' (d : Bool) :
      let S := if d then B else A
      let P := G.supportGraph.induce (S : Set V)
      S.Nonempty → N₁ ≤ S.card ∧ α * (S.card : ℝ) ≤ k ∧
        (Fintype.card (BoundaryColor count) : ℝ) ≤ k - γ * S.card ∧
        (∀ v : ↥S, |(P.degree v : ℝ) - k| ≤ δ * S.card) ∧ ExpandsInside P ν τ univ ∧
        (Z.card : ℝ) + 1 ≤ δ * S.card ∧
        (∀ v : ↥S, (crossingIncidence G S v.val : ℝ) ≤ δ * S.card) := by
    intro S P hs
    obtain ⟨hSize,Q,hQ,hMin,hExp⟩ := hCore d hs
    have hN' : N₁ ≤ S.card := by exact_mod_cast hSize₁.trans hSize
    have hm : α * (S.card : ℝ) ≤ k := by
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ S) hα.le).trans hk
    have hS : ε * (Fintype.card V : ℝ) ≤ δ * S.card := by
      calc
        _ ≤ (δ * α) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hεPack (Nat.cast_nonneg _)
        _ = δ * (α * Fintype.card V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSize hδ.le
    have ha' : (a : ℝ) ≤ δ * S.card := (le_add_of_nonneg_right zero_le_one).trans (ha.trans hS)
    have hZ' : (Z.card : ℝ) + 1 ≤ (t : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hZ 1
    refine ⟨hN',hm,boundary_packing_palette_margin count k r₀ S.card α c hc.le hm hReserved hK,?_,
      boundary_core_expands_of_le Q P hQ hExp,hZ'.trans (hSize₂.trans hS),?_⟩
    · intro v
      exact (boundary_core_support_degree_and_exterior G S k a hReg Q hQ hMin v).1.trans ha'
    · intro v
      exact (show (crossingIncidence G S v.val : ℝ) ≤ a from
        by exact_mod_cast hOutside d v.val v.property).trans ha'
  obtain ⟨H,hContain,hInside,hHDeg,hHDis,hReserve⟩ := hPack G A B hAB (fun _ => (k : ℝ))
    M hPerfect F (fun c => c.1) (fun c => hReal c.1 (Nat.zero_lt_of_lt c.2.isLt))
    hSub hCount hMatch hDis hCore'
  let h := k - Fintype.card (BoundaryColor count)
  let R := boundaryGraphOfCopies G (univ \ univ.biUnion H)
  have hR : R.IsRegularOfDegree h := boundary_residual_regular G k hReg H hHDeg hHDis
  have hCard : Fintype.card (BoundaryColor count) = ∑ p, count p := boundary_color_card_eq_sum count
  have hCardLe : Fintype.card (BoundaryColor count) ≤ k := by omega
  have hDegree : (h : ℝ) = (k : ℝ) - ∑ p, (count p : ℝ) := by
    rw [show h = k - Fintype.card (BoundaryColor count) from rfl,Nat.cast_sub hCardLe,hCard,Nat.cast_sum]
  have hLower : r₀ ≤ h := by
    change r₀ ≤ k - Fintype.card (BoundaryColor count)
    rw [hCard]
    exact Nat.le_sub_of_add_le hK
  have hRCore (d : Bool) :
      let S := if d then B else A
      let Q := R.supportGraph.induce (S : Set V)
      S.Nonempty → (∀ v, h - a ≤ Q.degree v) ∧ ExpandsInside Q ν' σ₀ univ := by
    intro S Q hs
    obtain ⟨_,P,hP,hMin,_⟩ := hCore d hs
    obtain ⟨U,hU,hExp,hUDis⟩ := hReserve d hs
    refine ⟨?_,boundary_core_expands_of_le U Q
      (boundary_residual_support_contains_unused_core G S U hU H hUDis) hExp⟩
    intro v
    have hOriginal := (hMin v).trans (degree_le_of_le hP)
    change k - a ≤ (G.supportGraph.induce (S : Set V)).degree v at hOriginal
    have hLost : (G.supportGraph.induce (S : Set V)).degree v ≤
        Q.degree v + Fintype.card (BoundaryColor count) :=
      boundary_residual_core_support_degree G S H hHDeg hHDis v
    change k - Fintype.card (BoundaryColor count) - a ≤ Q.degree v
    omega
  have hStandard (x : BoundaryWholeCut ↥Z) :
      let X := boundaryWholeShore A B x
      (Odd X.card → h ≤ R.cutSize X) ∧
      (Even X.card → ∀ v ∈ A ∪ B, h ≤ R.cutSize (if v ∈ X then X.erase v else insert v X)) := by
    have hDom (p : BoundaryPattern ↥Z) : (count p : ℝ) ≤ pWeight p := by
      have hWeight' : 0 ≤ pWeight p := sum_nonneg (fun i _ => hWeight i)
      have hLe : unreservedPatternWeight pWeight p₀ r₀ p ≤ pWeight p := by
        unfold unreservedPatternWeight
        exact sub_le_self _ (by split <;> positivity)
      by_cases he : η = 1
      · have hh := hM p
        rw [he,sub_self,zero_mul] at hh
        exact hh.trans hWeight'
      · have hn : 0 ≤ unreservedPatternWeight pWeight p₀ r₀ p :=
          nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (hM p))
            (sub_pos.mpr (lt_of_le_of_ne hη₁ he))
        exact (hM p).trans ((mul_le_of_le_one_left hn (by linarith)).trans hLe)
    exact boundary_residual_standard_odd_cuts G R k h a hReg hR
      (boundary_graph_of_copies_mult_le G _) hOdd M weight hWeight hTotal hMarg hPerfect A B hAB
      count hDom hDegree hOutside x
      (concrete_boundary_residual_whole_cut G A B hAB x count F H hSub hCount hDis hContain hInside)
      (hTests x)
  have hDegreeDensity : γ * (Fintype.card V : ℝ) ≤ h := by
    have hScaled := mul_le_mul_of_nonneg_left hk hc.le
    have hr : (r₀ : ℝ) ≤ h := by exact_mod_cast hLower
    dsimp only [γ]
    nlinarith only [hScaled,hReserved,hr]
  have hBig : (3 : ℝ) ≤ (ν' * α)^2 * (Fintype.card V : ℝ) := by
    have h := (div_le_iff₀ (sq_pos_of_pos (mul_pos hν' hα))).mp
      (((le_max_right _ _).trans hN).trans hNat)
    simpa only [mul_comm] using h
  have hnPos : (0 : ℝ) < Fintype.card V := by
    by_contra! hh
    have he : (Fintype.card V : ℝ) = 0 := le_antisymm hh (Nat.cast_nonneg _)
    rw [he,mul_zero] at hBig
    norm_num at hBig
  have hPos : 0 < h := by
    have hh := (mul_pos hγ hnPos).trans_le hDegreeDensity
    exact_mod_cast hh
  have hSmallA : 10 * a ≤ h := by
    have hBudget := mul_le_mul_of_nonneg_right hεCut (Nat.cast_nonneg (Fintype.card V))
    have hc' := hDegreeDensity
    dsimp only [γ] at hc'
    have hReal : (10 : ℝ) * a ≤ h := by nlinarith only [ha,hBudget,hc']
    exact_mod_cast hReal
  have hNoOdd : R.NoOddOverfull h := by
    apply boundary_no_odd_overfull_of_standard_cuts R A B hAB h a hPos hSmallA hR ν' σ₀ hν'.le
      hσhalf _ hStandard
    intro d S Q hs
    obtain ⟨hSize,P,_,hMin,_⟩ := hCore d hs
    obtain ⟨hMin',hExp'⟩ := hRCore d hs
    have hRange : σ₀ * S.card ≤ (h : ℝ)/10 := by
      have hn : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
      have h1 := mul_le_mul_of_nonneg_left hn hσ₀.le
      have h2 := mul_le_mul_of_nonneg_right hσsmall (Nat.cast_nonneg (Fintype.card V))
      have h3 := hDegreeDensity
      dsimp only [γ] at h3
      linarith only [h1,h2,h3]
    have haN : a ≤ Fintype.card V := by
      have hh := mul_le_mul_of_nonneg_right hεOne (Nat.cast_nonneg (Fintype.card V))
      have hReal : (a : ℝ) ≤ Fintype.card V := by linarith only [ha,hh]
      exact_mod_cast hReal
    obtain ⟨v,hv⟩ := hs
    have hNat₁ := hMin ⟨v,hv⟩
    have hNat₂ : P.degree ⟨v,hv⟩ < S.card := by
      simpa only [Fintype.card_coe] using P.degree_lt_card_verts ⟨v,hv⟩
    have hNat₃ := card_le_univ S
    have hk₂ : k ≤ 2 * Fintype.card V := by omega
    have hUpper : (h : ℝ) ≤ 2 * Fintype.card V := by
      exact_mod_cast (show h ≤ 2 * Fintype.card V from (Nat.sub_le _ _).trans hk₂)
    have hLow : ν' * α * (Fintype.card V : ℝ) ≤ ν' * S.card := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSize hν'.le
    have hSquare : (3 : ℝ) * Fintype.card V ≤ (ν' * α * (Fintype.card V : ℝ))^2 := by
      have hmul := mul_le_mul_of_nonneg_right hBig (Nat.cast_nonneg (Fintype.card V))
      convert hmul using 1; ring
    have hScale : (h : ℝ) < (ν' * S.card)^2 := by
      have hMid : (h : ℝ) < 3 * Fintype.card V := by linarith only [hUpper,hnPos]
      exact hMid.trans_le (hSquare.trans (pow_le_pow_left₀ (by positivity) hLow _))
    exact ⟨hMin',hExp',hRange,hScale⟩
  refine ⟨count,F,H,hContain,hHDeg,hHDis,hR,hNoOdd,hReserved,hLower,?_,?_,hRCore,hStandard⟩
  · change (h : ℝ) ≤ _
    rw [hDegree]
    exact hUpper
  · intro j hj
    exact boundary_residual_reserved_copies G A B hAB count F H hContain hInside hDis hCount j r₀
      (hStay j hj)

end OverfullWork.ChenShan
