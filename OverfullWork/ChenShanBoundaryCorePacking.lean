module

public import OverfullWork.ChenShanBoundaryCoreCopies

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u w

private theorem expandsInside_transport {W : Type*}
    {f₁ f₂ : Fintype W} {e₁ e₂ : DecidableEq W}
    {P : SimpleGraph W} {d₁ d₂ : DecidableRel P.Adj}
    {ν τ : ℝ} {U : Finset W}
    (h : @ExpandsInside W f₁ e₁ P d₁ ν τ U) :
    @ExpandsInside W f₂ e₂ P d₂ ν τ U := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim e₁ e₂
  cases Subsingleton.elim d₁ d₂
  exact h

set_option maxHeartbeats 500000 in
/-- Apply Lemma 3.22 to actual copies using the size, parity and
load of the prescribed covered sets. -/
theorem exists_boundary_core_packing_of_covered (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {C : Type w} [Fintype C] (G : MultiGraph V) (S : Finset V)
        (Δ : ℝ) (F : C → Finset (Copies G)),
      let P := G.supportGraph.induce (S : Set V)
      let covered (c : C) := concreteBoundaryCoreCovered G S (F c)
      N ≤ S.card → α * (S.card : ℝ) ≤ Δ →
      (Fintype.card C : ℝ) ≤ Δ - γ * S.card →
      (∀ v : ↥S, |(P.degree v : ℝ) - Δ| ≤ ε * S.card) →
      ExpandsInside P ν τ univ →
      (∀ c, ((covered c).card : ℝ) ≤ ε * S.card) →
      (∀ c, Even (Fintype.card ↥((covered c : Set ↥S)ᶜ))) →
      (∀ v : ↥S, ((univ.filter (fun c => v ∈ covered c)).card : ℝ) ≤ ε * S.card) →
      ∃ (J : C → Finset (Copies G)) (R : SimpleGraph ↥S) (hR : R ≤ P),
        ExpandsInside R ν' σ₀ univ ∧
        (∀ c e, e ∈ J c → (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) ∧
        (∀ c (v : ↥S), (quotientIncidences (ends G) (J c) v.val).card =
          if ∃ e ∈ F c, Incident (ends G) e v.val then 0 else 1) ∧
        (∀ c c', c ≠ c' → Disjoint (J c) (J c')) ∧
        ∀ c, Disjoint (J c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ :=
    exists_ordinary_completion_of_fixed_covered_sets.{u} α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ C _ G S Δ F P covered hN hDense hPalette hDegree hExp hSize' hParity hLoad
  have hCard : Fintype.card ↥S = S.card := Fintype.card_coe S
  let eqv := Fintype.equivFin C
  let request (i : Fin (Fintype.card C)) := covered (eqv.symm i)
  have hLoad' (v : ↥S) :
      ((@Finset.filter _ (fun i => v ∈ request i)
        (fun i => @Finset.decidableMem _ (Classical.decEq _) v (request i)) univ).card : ℝ) ≤
        ε * Fintype.card ↥S := by
    have hEq : @Finset.filter _ (fun i => v ∈ request i)
        (fun i => @Finset.decidableMem _ (Classical.decEq _) v (request i)) univ =
        univ.filter (fun i => v ∈ request i) := by
      ext i
      simp only [mem_filter]
    rw [hEq,hCard]
    have hCard' : (univ.filter (fun i => v ∈ request i)).card =
        (univ.filter (fun i => v ∈ covered i)).card := by
      apply card_bij (fun i _ => eqv.symm i)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
      · intro i _ j _ h
        exact eqv.symm.injective h
      · intro c hc
        refine ⟨eqv c,mem_filter.mpr ⟨mem_univ _,?_⟩,eqv.symm_apply_apply c⟩
        change v ∈ covered (eqv.symm (eqv c))
        rw [eqv.symm_apply_apply]
        exact (mem_filter.mp hc).2
    rw [hCard']
    exact hLoad v
  have hRun := hPack (V := ↥S) P Δ (Fintype.card C) request (by rwa [hCard])
    (by rwa [hCard]) (by rwa [hCard]) (by rwa [hCard])
    (expandsInside_transport hExp) (fun i => by rw [hCard]; exact hSize' (eqv.symm i))
    (fun i => boundary_even_card_transport (hParity (eqv.symm i))) hLoad'
  obtain ⟨H,R,hOmit,hR,hRobust⟩ := hRun
  obtain ⟨J,hEnds,hDeg,hDisJ,hUsed⟩ := ordinary_matching_history_lifts G S P le_rfl H
  have hRP : R ≤ P := hR.trans sdiff_le
  have hDR : Disjoint H.used R := disjoint_sdiff_self_right.mono_right hR
  refine ⟨fun c => J (eqv c),R,hRP,expandsInside_transport hRobust,
    fun c => hEnds (eqv c),?_,fun c c' h => hDisJ _ _ (fun he => h (eqv.injective he)),?_⟩
  · intro c v
    have hMem : v ∈ H.omitted (eqv c) ↔ ∃ e ∈ F c, Incident (ends G) e v.val := by
      rw [hOmit (eqv c)]
      simp only [request,eqv.symm_apply_apply,covered,concreteBoundaryCoreCovered,mem_filter,mem_univ,true_and]
    have h := hDeg (eqv c) v
    by_cases hv : ∃ e ∈ F c, Incident (ends G) e v.val
    · rw [ite_eq_left (hMem.mpr hv)] at h
      rwa [ite_eq_left hv]
    · rw [ite_eq_right (fun hm => hv (hMem.mp hm))] at h
      rwa [ite_eq_right hv]
  · intro c
    exact disjoint_of_subset_left (hUsed (eqv c))
      (ordinary_core_copies_disjoint G S H.used R (H.used_le.trans le_rfl) hRP hDR)

set_option maxHeartbeats 500000 in
/-- Run Lemma 3.22 on the requests supplied by the actual exterior
matchings. The endpoint and exterior-degree bounds pay for the two
omission budgets. The reserve is represented by copies that survive
every internal matching. -/
theorem exists_concrete_boundary_core_packing (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {C : Type w} [Fintype C] (G : MultiGraph V) (A B : Finset V)
        (_hAB : Disjoint A B) (d : Bool) (Δ : ℝ)
        (F : C → Finset (Copies G)),
      let S := if d then B else A
      let P := G.supportGraph.induce (S : Set V)
      let covered (c : C) := concreteBoundaryCoreCovered G S (F c)
      N ≤ S.card → α * (S.card : ℝ) ≤ Δ →
      (Fintype.card C : ℝ) ≤ Δ - γ * S.card →
      (∀ v : ↥S, |(P.degree v : ℝ) - Δ| ≤ ε * S.card) →
      ExpandsInside P ν τ univ →
      (∀ c, (covered c).card ≤ ((A ∪ B)ᶜ : Finset V).card + 1 ∧
        Even (Fintype.card ↥((covered c : Set ↥S)ᶜ))) →
      (((A ∪ B)ᶜ : Finset V).card : ℝ) + 1 ≤ ε * S.card →
      (∀ v : ↥S, (crossingIncidence G S v.val : ℝ) ≤ ε * S.card) →
      (∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j) →
      (∀ c c', c ≠ c' → Disjoint (F c) (F c')) →
      ∃ (J : C → Finset (Copies G)) (R : SimpleGraph ↥S) (hR : R ≤ P),
        ExpandsInside R ν' σ₀ univ ∧
        (∀ c e, e ∈ J c → (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) ∧
        (∀ c (v : ↥S), (quotientIncidences (ends G) (J c) v.val).card =
          if ∃ e ∈ F c, Incident (ends G) e v.val then 0 else 1) ∧
        (∀ c c', c ≠ c' → Disjoint (J c) (J c')) ∧
        ∀ c, Disjoint (J c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ :=
    exists_boundary_core_packing_of_covered.{u,w} α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ C _ G A B hAB d Δ F S P covered hN hDense hPalette hDegree hExp hCovered hSize hCross hSub hDis
  have hSize' (i : C) : ((covered i).card : ℝ) ≤ ε * S.card := by
    apply le_trans _ hSize
    exact_mod_cast (hCovered i).1
  have hLoad (v : ↥S) : ((univ.filter (fun i => v ∈ covered i)).card : ℝ) ≤ ε * S.card := by
    have hEq : (univ.filter (fun i => v ∈ covered i)) =
        univ.filter (fun i => ∃ e ∈ F i, Incident (ends G) e v.val) := by
      ext i
      simp only [covered,concreteBoundaryCoreCovered,mem_filter,mem_univ,true_and]
    rw [hEq]
    have hNat := concrete_boundary_core_covered_load G A B hAB d F hSub hDis v.val v.property
    have hReal : ((univ.filter (fun i => ∃ e ∈ F i, Incident (ends G) e v.val)).card : ℝ) ≤
        (crossingIncidence G S v.val : ℝ) := by
      exact_mod_cast hNat
    exact hReal.trans (hCross v)
  have hParity (i : C) : Even (Fintype.card ↥((covered i : Set ↥S)ᶜ)) := (hCovered i).2
  exact hPack G S Δ F hN hDense hPalette hDegree hExp hSize' hParity hLoad

end OverfullWork.ChenShan
