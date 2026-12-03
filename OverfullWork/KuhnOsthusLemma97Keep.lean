/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusChordAbsorptionLink

@[expose] public section

/-!
# Lemma 9.7 and Lemma 11.2 with the prepared path systems kept

`kuhn_osthus_lemma_9_7_of_prepared_rounds` and
`kuhn_osthus_lemma_11_2_from_prepared_chord_rounds` export the Hamilton cycles only with a
*contracted* containment of the prepared path systems (`basicExceptionalPathSystem`). The
Hamilton decomposition theorem of Csaba–Kühn–Lo–Osthus–Treglown (Lemma 2.9.4(ii)(b)) needs that
the `i`-th Hamilton cycle contains the `i`-th prepared path system itself: fictive edges may be
parallel to real edges, so the contracted containment does not determine which arcs a cycle
uses. The chord completion `exists_original_chord_completions_of_cluster_budgets` does give the
full containment; here it is carried through Lemma 9.7 and through Lemma 11.2 from prepared
chord rounds.
-/

namespace OverfullWork.DirectedRobustExpansion

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
open OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

/-- Lemma 9.7 of Kühn–Osthus with the prepared path systems kept: the `i`-th Hamilton cycle
contains every arc of the `i`-th prepared system. -/
theorem kuhn_osthus_lemma_9_7_of_prepared_rounds_keep (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {n : ℕ}
      (B H U E : Digraph V) (Z : Finset V) (c : ↥Zᶜ → Fin (n+1))
      (r f q r₁ r₂ r₃ m K : ℕ) (ε : ℝ),
      let q' := f*(n+1)
      let s := r*q'
      let next := finRotate (n+1)
      let P := H ⊔ U ⊔ E
      let A (j : Fin (n+1)) := (univ : Finset ↥Zᶜ).filter (fun v => c v = j)
      ∀ Q : PreparedChordSystems P Z c next K (Fin r × Fin q'),
      N ≤ m → 0 ≤ ε → ε ≤ ρ/512 → (K:ℝ) ≤ (ρ/512)*(m:ℝ) →
      r*(n+1)*f^2 ≤ m → (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) →
      0 < q → s = q*r₃ →
      (∀ j, (A j).card = m) →
      (∀ j, IsSuperregularPair (induced B Zᶜ) ε ρ (A j) (A (next j))) →
      Disjoint P B →
      (∀ x y, B.Adj x y → ∃ a b : ↥Zᶜ, a.val = x ∧ b.val = y ∧ c b = next (c a)) →
      (∀ v, let d := if v ∈ Z then s else r₁+r₂+r+r₃
        inDegree (P ⊔ B) v = d ∧ outDegree (P ⊔ B) v = d) →
      ∃ F : Fin s → Equiv.Perm V,
        (∀ i, HasSpanningCycle (fun x y => F i x = y)) ∧
        (∀ i j, i ≠ j → ∀ v, F i v ≠ F j v) ∧
        P ≤ matchingUnion F ∧ matchingUnion F ≤ P ⊔ B ∧
        (∀ i x y, (Q.system i).Adj x y → F (finProdFinEquiv i) x = y) ∧
        let D := ((U ⊔ E) ⊔ B) \ matchingUnion F
        D = (P ⊔ B) \ matchingUnion F ∧
        (∀ x y, D.Adj x y → ∃ a b : ↥Zᶜ, a.val = x ∧ b.val = y ∧ c b = next (c a)) ∧
        ∀ v, let d := if v ∈ Z then 0 else r₁+r₂+r-(q-1)*r₃
          inDegree D v = d ∧ outDegree D v = d := by
  obtain ⟨N,hN⟩ := exists_original_chord_completions_of_cluster_budgets.{u} ρ hρ hρ1
  refine ⟨N,?_⟩
  intro V _ n B H U E Z c r f q r₁ r₂ r₃ m K ε q' s next P A Q hm hε hSmall hK hSize hF hq hs
    hA hPairs hDisB hSupp hDeg
  let e : Fin r × Fin q' ≃ Fin s := finProdFinEquiv
  let S := Q.reindex e.symm
  have hLe (i : Fin s) : S.system i ≤ P := S.le i
  have hDis (i j : Fin s) (hij : i ≠ j) : Disjoint (S.system i) (S.system j) := by
    apply disjoint_iff_inf_le.mpr
    intro x y hxy
    obtain ⟨k,_,hOwner⟩ := S.owns x y (hLe i hxy.1)
    exact (hij ((hOwner _ hxy.1).trans (hOwner _ hxy.2).symm)).elim
  obtain ⟨F,hC,hKeep,hEdges,hPack,hCovered⟩ := hN B S.system Z c m K ε hm hε hSmall hK
    (chord_round_count_budget r f (n+1) m ρ hSize hF) hA hPairs
    S.path S.covers S.no_internal hDis (fun i => hDisB.mono_left (hLe i)) S.balance S.footprint
  have hAll : P ≤ matchingUnion F := by
    intro x y hp
    obtain ⟨i,hi,_⟩ := S.owns x y hp
    exact hCovered (Digraph.iSup_adj.mpr ⟨i,hi⟩)
  have hR : matchingUnion F ≤ P ⊔ B := by
    rintro x y ⟨i,rfl⟩
    exact sup_le_sup_right (hLe i) _ (hEdges i x)
  have hFull (i : Fin r × Fin q') (x y : V) (he : (Q.system i).Adj x y) : F (e i) x = y :=
    hKeep (e i) x y (by simpa only [S,PreparedChordSystems.reindex,e.symm_apply_apply] using he)
  obtain ⟨hRB,hEq,hDegrees⟩ :=
    chord_round_residue_degrees B H U E Z F (r₁+r₂+r+r₃) hPack hAll hR hDeg
  rw [chord_residue_degree_formula r₁ r₂ r r₃ q s hq hs] at hDegrees
  exact ⟨F,hC,hPack,hAll,hR,hFull,hEq,fun x y h => hSupp x y (hRB h),hDegrees⟩

/-- Lemma 11.2 of Kühn–Osthus from prepared chord rounds, with the prepared path systems kept:
the chord cycle with label `i` contains every arc of `Q.system i`, and the parity cycles contain
their absorption blocks. -/
theorem kuhn_osthus_lemma_11_2_from_prepared_chord_rounds_keep (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] {n : ℕ}
      (B H U E : Digraph W) (Z : Finset W) (c : ↥Zᶜ → Fin (n+1))
      (r f q r₁ r₂ r₃ m K : ℕ) (ε : ℝ),
      let t := r*(f*(n+1))
      let s := r₁+r₂+r-(q-1)*r₃
      let A := (H ⊔ U ⊔ E) ⊔ B
      let X (j : Fin (n+1)) := (univ : Finset ↥Zᶜ).filter (fun v => c v = j)
      let e := (exceptionalCoordinates Z).toEmbedding
      ∀ Q : PreparedChordSystems (H ⊔ U ⊔ E) Z c (finRotate (n+1)) K (Fin r × Fin (f*(n+1))),
      N ≤ m → 0 ≤ ε → ε ≤ ρ/512 → (K:ℝ) ≤ (ρ/512)*(m:ℝ) →
      r*(n+1)*f^2 ≤ m → (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) →
      0 < q → t = q*r₃ →
      (∀ j, (X j).card = m) →
      (∀ j, IsSuperregularPair (induced B Zᶜ) ε ρ (X j) (X (finRotate (n+1) j))) →
      Disjoint (H ⊔ U ⊔ E) B →
      (∀ x y, B.Adj x y → ∃ a b : ↥Zᶜ, a.val = x ∧ b.val = y ∧ c b = finRotate (n+1) (c a)) →
      (∀ v, let d := if v ∈ Z then t else r₁+r₂+r+r₃
        inDegree A v = d ∧ outDegree A v = d) →
      ∀ (P : Fin s → Digraph (↥Zᶜ ⊕ ↥Z)) (L : Fin s → Fin 7 → Digraph (↥Zᶜ ⊕ ↥Z)),
      (∀ a, AbsorbsWindingFactor X (P a) (L a)) →
      Pairwise (fun a b => Disjoint (P a) (P b)) →
      Disjoint (pullDirectedPair e e A) (⨆ a, P a) →
      ∃ F : Fin (t+s*7) → Equiv.Perm W,
        matchingUnion F = A ⊔ liftDirectedPair e e (⨆ a, P a) ∧
        (∀ i j, i ≠ j → ∀ v, F i v ≠ F j v) ∧
        (∀ i, HasSpanningCycle (fun v w => F i v = w)) ∧
        (∀ (i : Fin r × Fin (f*(n+1))) x y, (Q.system i).Adj x y →
          F ((finProdFinEquiv i).castAdd (s*7)) x = y) ∧
        ∀ a i, liftDirectedPair e e (L a i) ≤
          ⟨fun v w => F ((finProdFinEquiv (a,i)).natAdd t) v = w⟩ := by
  obtain ⟨N,hN⟩ := kuhn_osthus_lemma_9_7_of_prepared_rounds_keep.{u} ρ hρ hρ1
  refine ⟨N,?_⟩
  intro W _ n B H U E Z c r f q r₁ r₂ r₃ m K ε t s A X e Q hm hε hη hK hSize hScale
    hq ht hCard hPairs hDis hSupp hDeg P L hAbsorb hBlocks hApart
  obtain ⟨C,hCycle,hDisC,_,hC,hFull,hD,hNext,hDegree⟩ := hN B H U E Z c r f q r₁ r₂ r₃ m K ε
    Q hm hε hη hK hSize hScale hq ht hCard hPairs hDis hSupp hDeg
  rw [hD] at hNext hDegree
  obtain ⟨F,hF,hDisF,hCycleF,hLeft,hRight⟩ := kuhn_osthus_lemma_11_2_of_ambient_chord_pack
    Z c A C hC hCycle hDisC hNext
    (fun v hv => by simpa only [ite_eq_right_iff, if_neg hv] using hDegree v) P L hAbsorb hBlocks hApart
  refine ⟨F,hF,hDisF,hCycleF,?_,hRight⟩
  intro i x y hxy
  rw [hLeft]
  exact hFull i x y hxy

end OverfullWork.DirectedRobustExpansion
