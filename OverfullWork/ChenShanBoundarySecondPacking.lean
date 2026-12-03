module

public import OverfullWork.ChenShanBoundarySecondCoreInput
public import OverfullWork.ChenShanBoundaryPerfectPacking
public import OverfullWork.ChenShanBoundaryResidualCoreDegree

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u w

set_option maxHeartbeats 700000 in
/-- Complete the second palette inside the old ordinary cores
using its quotient parity, exterior load, and endpoint size.
Both nonempty cores retain robust reserves in the residual. -/
theorem exists_boundary_second_perfect_packing (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {C : Type w} [Fintype C] {Q : Type*}
        (P : QuotientParts V Q) (G : MultiGraph V) (A B : Finset V)
        (_hAB : Disjoint A B) (label : Bool → Q) (Δ : Bool → ℝ)
        (F : C → Finset (Copies G)) (f a : ℕ),
      (∀ c v, v ∈ ((A ∪ B)ᶜ : Finset V) → (quotientIncidences (ends G) (F c) v).card = 1) →
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
      (∀ c c', c ≠ c' → Disjoint (F c) (F c')) →
      (∀ c, (boundaryColorVertices G (F c)).card ≤ f) →
      (∀ (d : Bool) c e, e ∈ F c →
        ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A))) →
      (∀ d : Bool,
        let S := if d then B else A
        let T := P.shore {label d}
        let R := G.supportGraph.induce (S : Set V)
        S.Nonempty →
        S ⊆ T ∧ T \ S ⊆ ((A ∪ B)ᶜ : Finset V) ∧
        N ≤ S.card ∧ α * (S.card : ℝ) ≤ Δ d ∧ (Fintype.card C : ℝ) ≤ Δ d - γ * S.card ∧
        (∀ v : ↥S, |(R.degree v : ℝ) - Δ d| ≤ ε * S.card) ∧ ExpandsInside R ν τ univ ∧
        (f : ℝ) ≤ ε * S.card ∧ (a : ℝ) ≤ ε * S.card ∧
        (∀ v ∈ S, crossingIncidence G S v ≤ a) ∧
        (∀ c, (quotientIncidences
          (fun e => (P.part (ends G e).1,P.part (ends G e).2))
          (F c ∩ P.real G) (label d)).card % 2 = T.card % 2)) →
      ∃ H : C → Finset (Copies G),
        (∀ c, F c ⊆ H c) ∧
        (∀ c e, e ∈ H c → e ∉ F c →
          ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨
          ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B)) ∧
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (∀ c c', c ≠ c' → Disjoint (H c) (H c')) ∧
        ∀ d : Bool, let S := if d then B else A
          S.Nonempty → ∃ (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V)),
            ExpandsInside R ν' σ₀ univ ∧
            ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_boundary_perfect_packing_of_covered.{u,w}
    α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ C _ Q P G A B hAB label Δ F f a hExceptional hMatch hDis hSmall hExterior hCore
  refine hPack G A B hAB Δ F hExterior hExceptional hMatch hDis ?_
  intro d S R hS
  obtain ⟨hST,hTZ,hN,hDense,hPalette,hDegree,hExp,hSize,ha,hOut,hParity⟩ := hCore d hS
  have hDone (c : C) (_ : c ∈ (univ : Finset C)) (v : V) (hv : v ∈ P.shore {label d}) (hn : v ∉ S) :
      v ∈ boundaryColorVertices G (F c) := by
    apply (mem_boundaryColorVertices G (F c) v).mpr
    apply card_pos.mp
    rw [hExceptional c v (hTZ (mem_sdiff.mpr ⟨hv,hn⟩))]
    decide
  have hPart (c : C) :
      (S ∩ boundaryColorVertices G (F c)).card = (concreteBoundaryCoreCovered G S (F c)).card := by
    have hEq : S ∩ boundaryColorVertices G (F c) = S.filter (fun v => ∃ e ∈ F c, Incident (ends G) e v) := by
      ext v
      simp [mem_boundaryColorVertices,quotientIncidences,Finset.nonempty_def]
    rw [hEq,concrete_boundary_core_covered_card]
  obtain ⟨hEven,hLoad⟩ := boundary_second_core_parity_and_load P G univ F S (label d) a
    hST hDone (fun c _ => hMatch c) (fun c _ => hParity c)
    (fun c _ => hExterior d c) (fun c _ c' _ => hDis c c') hOut
  refine ⟨hN,hDense,hPalette,hDegree,hExp,?_,?_,?_⟩
  · intro c
    rw [← hPart]
    exact (show ((S ∩ boundaryColorVertices G (F c)).card : ℝ) ≤ f by
      exact_mod_cast (card_le_card inter_subset_right).trans (hSmall c)).trans hSize
  · intro c
    have hs := card_sdiff_add_card_inter S (boundaryColorVertices G (F c))
    have he := (Nat.even_iff.mp (hEven c (mem_univ _)))
    rw [hPart] at hs
    have hp : (concreteBoundaryCoreCovered G S (F c)).card % 2 = Fintype.card ↥S % 2 := by
      rw [Fintype.card_coe]
      omega
    exact boundary_even_card_transport (even_uncovered_of_covered_parity (concreteBoundaryCoreCovered G S (F c)) hp)
  · intro v
    have hEq : (univ.filter (fun c => v ∈ concreteBoundaryCoreCovered G S (F c))) =
        univ.filter (fun c => v.val ∈ boundaryColorVertices G (F c)) := by
      ext c
      simp [concreteBoundaryCoreCovered,mem_boundaryColorVertices,quotientIncidences,Finset.nonempty_def]
    rw [hEq]
    exact (show ((univ.filter (fun c => v.val ∈ boundaryColorVertices G (F c))).card : ℝ) ≤ a by
      exact_mod_cast hLoad v.val v.property).trans ha

/-- The paper's two-edge count and linear extra palette give a
uniform size tolerance for Lemma 3.22. A separate bound of half
the residual degree on the selected palette retains a linear reserve. -/
theorem exists_boundary_second_core_parameters (α δ κ ε : ℝ) (t : ℕ)
    (hα : 0 < α) (hδ : 0 < δ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ (ε₀ : ℝ) (N : ℕ), 0 < ε₀ ∧
      ∀ (n s h a r m l : ℕ), N ≤ n → α * (n : ℝ) ≤ s → s ≤ n →
        δ * (n : ℝ) ≤ h → κ * (h : ℝ) ≤ r → 2 * m ≤ n * a → 2 * l ≤ h →
        (a : ℝ) + 1 ≤ ε₀ * n →
        (δ * (s : ℝ) ≤ h) ∧ ((l : ℝ) ≤ h - (δ / 2) * s) ∧
        (a : ℝ) ≤ ε * s ∧ ((16 + 2 * t + 4 * (2 * (m / r + 1)) : ℕ) : ℝ) ≤ ε * s := by
  let L : ℝ := 4 / (κ * δ) + 1
  let ε₀ := ε * α / (2 * L)
  have hFrac : 0 < 4 / (κ * δ) := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge ((2 * (25 + 2 * (t : ℝ))) / (ε * α))
  refine ⟨ε₀,N,hε₀,?_⟩
  intro n s h a r m l hn hs hsn hh hr hCount hl ha
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hLarge := (div_le_iff₀ (mul_pos hε hα)).mp (hN.trans hn')
  have hnPos : 0 < n := by
    by_contra! hn0
    have he : (n : ℝ) = 0 := by exact_mod_cast le_antisymm hn0 (Nat.zero_le n)
    rw [he] at hLarge
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hLε : L * ε₀ = ε * α / 2 := by dsimp [ε₀]; field_simp
  have hA : L * (a : ℝ) ≤ ε * α * n / 2 := by
    have h := mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ ε₀ * n by linarith) hL.le
    calc
      _ ≤ L * (ε₀ * n) := h
      _ = _ := by rw [← mul_assoc,hLε]; ring
  have hS : ε * α * n ≤ ε * s := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hε.le
  have hDense : δ * (s : ℝ) ≤ h :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsn) hδ.le).trans hh
  have hl' : (2 : ℝ) * l ≤ h := by exact_mod_cast hl
  have hIncrease := boundary_surplus_endpoint_increase_le δ κ n h r a m hδ hκ hnPos hh hr hCount
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hA' : (a : ℝ) ≤ L * a := by
    have hp := mul_nonneg hFrac.le ha0
    dsimp [L]
    nlinarith only [hp]
  refine ⟨hDense,by linarith,by linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) s)],?_⟩
  push_cast at hIncrease ⊢
  dsimp [L] at hA
  have heq : (4 : ℝ) * a / (κ * δ) = (4 / (κ * δ)) * a := by ring
  rw [heq] at hIncrease
  nlinarith only [hA,hIncrease,hS,hLarge,ha0]

set_option maxHeartbeats 650000 in
/-- In a regular residual with linearly large ordinary cores, the
numeric estimates for the second palette give uniform thresholds
for completing all its colors. -/
theorem exists_boundary_second_perfect_packing_regular (α δ κ ν τ σ₀ : ℝ) (t : ℕ)
    (hα : 0 < α) (hδ : 0 < δ) (hδOne : δ ≤ 1) (hκ : 0 < κ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ δ/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε₀ ν' : ℝ) (N : ℕ), 0 < ε₀ ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {C : Type w} [Fintype C] {Q : Type*}
        (P : QuotientParts V Q) (G : MultiGraph V) (A B : Finset V)
        (_hAB : Disjoint A B) (label : Bool → Q) (F : C → Finset (Copies G)) (h a r m : ℕ),
      N ≤ Fintype.card V → δ * (Fintype.card V : ℝ) ≤ h → G.IsRegularOfDegree h →
      κ * (h : ℝ) ≤ r → 2 * m ≤ Fintype.card V * a → 2 * Fintype.card C ≤ h →
      (a : ℝ) + 1 ≤ ε₀ * Fintype.card V →
      (∀ c v, v ∈ ((A ∪ B)ᶜ : Finset V) → (quotientIncidences (ends G) (F c) v).card = 1) →
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
      (∀ c c', c ≠ c' → Disjoint (F c) (F c')) →
      (∀ c, (boundaryColorVertices G (F c)).card ≤ 16 + 2 * t + 4 * (2 * (m / r + 1))) →
      (∀ (d : Bool) c e, e ∈ F c →
        ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A))) →
      (∀ d : Bool,
        let S := if d then B else A
        let T := P.shore {label d}
        let R := G.supportGraph.induce (S : Set V)
        S.Nonempty →
        S ⊆ T ∧ T \ S ⊆ ((A ∪ B)ᶜ : Finset V) ∧ α * (Fintype.card V : ℝ) ≤ S.card ∧
        (∀ v : ↥S, h - a ≤ R.degree v) ∧ ExpandsInside R ν τ univ ∧
        (∀ c, (quotientIncidences
          (fun e => (P.part (ends G e).1,P.part (ends G e).2))
          (F c ∩ P.real G) (label d)).card % 2 = T.card % 2)) →
      ∃ H : C → Finset (Copies G),
        (∀ c, F c ⊆ H c) ∧
        (∀ c e, e ∈ H c → e ∉ F c →
          ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨
          ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B)) ∧
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (∀ c c', c ≠ c' → Disjoint (H c) (H c')) ∧
        ∀ d : Bool, let S := if d then B else A
          S.Nonempty → ∃ (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V)),
            ExpandsInside R ν' σ₀ univ ∧
            ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨ε,ν',N₁,hε,hν',hPack⟩ :=
    exists_boundary_second_perfect_packing.{u,w} δ (δ / 2) ν τ σ₀
      hδ hδOne (by positivity) hν hντ hτ hσ₀
  obtain ⟨ε₀,N₂,hε₀,hNum⟩ := exists_boundary_second_core_parameters α δ κ ε t hα hδ hκ hε
  obtain ⟨N₃,hN₃⟩ := exists_nat_ge ((N₁ : ℝ) / α)
  refine ⟨ε₀,ν',max N₂ N₃,hε₀,hν',?_⟩
  intro V _ C _ Q P G A B hAB label F h a r m hN hDense hReg hR hM hL hA
    hExcept hMatch hDis hSmall hExterior hCore
  let n := Fintype.card V
  let f := 16 + 2 * t + 4 * (2 * (m / r + 1))
  have hN₂ : N₂ ≤ n := (le_max_left _ _).trans hN
  have hN₃' : (N₃ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₂ N₃).trans hN
  refine hPack P G A B hAB label (fun _ => (h : ℝ)) F f a
    hExcept hMatch hDis hSmall hExterior ?_
  intro d S T R hS
  obtain ⟨hST,hTZ,hSize,hMin,hExp,hParity⟩ := hCore d hS
  obtain ⟨hD,hPalette,hA',hF⟩ := hNum n S.card h a r m (Fintype.card C)
    hN₂ hSize (card_le_univ _) hDense hR hM hL hA
  have hNS : N₁ ≤ S.card := by
    have hBound := (div_le_iff₀ hα).mp (hN₃.trans hN₃')
    exact_mod_cast (show (N₁ : ℝ) ≤ S.card by linarith)
  have hDegree (v : ↥S) := boundary_core_support_degree_and_exterior G S h a hReg R le_rfl hMin v
  exact ⟨hST,hTZ,hNS,hD,hPalette,fun v => (hDegree v).1.trans hA',hExp,
    hF,hA',fun v hv => (hDegree ⟨v,hv⟩).2,hParity⟩

noncomputable local instance secondResidualCopyDecidableEq {V : Type*} (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

/-- The graph left after the second palette has the expected
regular degree, the old core minimum degree up to the same
error, and the robust reserve obtained during completion. -/
theorem boundary_second_residual_core {V C : Type*} [Fintype V] [Fintype C]
    (G : MultiGraph V) (S : Finset V) (h a : ℕ) (hReg : G.IsRegularOfDegree h)
    (H : C → Finset (Copies G))
    (hPerfect : ∀ c v, (quotientIncidences (ends G) (H c) v).card = 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (H c) (H c'))
    (hMin : ∀ v : ↥S, h - a ≤ (G.supportGraph.induce (S : Set V)).degree v)
    (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V))
    (hRetained : ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR)) :
    let residual := boundaryGraphOfCopies G (univ \ univ.biUnion H)
    residual.IsRegularOfDegree (h - Fintype.card C) ∧
    (∀ v : ↥S, h - Fintype.card C - a ≤ (residual.supportGraph.induce (S : Set V)).degree v) ∧
    R ≤ residual.supportGraph.induce (S : Set V) := by
  intro residual
  refine ⟨boundary_residual_regular G h hReg H hPerfect hDis,?_,?_⟩
  · intro v
    have hBound := boundary_residual_core_support_degree G S H hPerfect hDis v
    change (G.supportGraph.induce (S : Set V)).degree v ≤
      (residual.supportGraph.induce (S : Set V)).degree v + Fintype.card C at hBound
    have := hMin v
    omega
  · exact boundary_residual_support_contains_unused_core G S R hR H hRetained

end OverfullWork.ChenShan
