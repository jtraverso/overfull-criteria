module

public import OverfullWork.ChenShanBoundaryDistinguishedBudgets

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

theorem boundary_pattern_realized_of_positive_weight {I Z : Type*} [Fintype I]
    (patterns : I → BoundaryPattern Z) (weight : I → ℝ) (p : BoundaryPattern Z)
    (hp : 0 < boundaryPatternWeight patterns weight p) :
    ∃ i, patterns i = p := by
  by_contra! h
  simp [boundaryPatternWeight,h] at hp

/-- The old ordinary vertices lie at the two labels of the joining
bundle. When there is only one core, those labels coincide. -/
theorem distinguished_boundary_ordinary_labels (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) :
    let P := distinguishedBoundaryQuotient A B p
    ∀ v ∉ ((A ∪ B)ᶜ : Finset V), P.part v = P.join.1 ∨ P.part v = P.join.2 := by
  intro P v hv
  have hv' : v ∈ A ∪ B := not_not.mp (fun h => hv (mem_compl.mpr h))
  rcases mem_union.mp hv' with hA | hB
  · exact Or.inl (distinguished_boundary_part_first A B p hA)
  · have hNonempty : B.Nonempty := ⟨v,hB⟩
    refine Or.inr ?_
    change distinguishedBoundaryPart A B p v = (if h : B.Nonempty then boundarySecondPart B p h
      else boundaryFirstPart B p)
    rw [dite_eq_left hNonempty]
    exact distinguished_boundary_part_second A B hAB p hB

set_option maxHeartbeats 800000 in
/-- The distinguished partition supplies the admissible quotient and
the exceptional-vertex budget for the initial choice of colors in
Step 3 of Lemma 5.18. Each path uses exactly one incidence at each
joined part. -/
theorem distinguished_boundary_crossing_stage (G : MultiGraph V) (h r₀ a : ℕ)
    (hReg : G.IsRegularOfDegree h) (hOdd : G.NoOddOverfull h)
    (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (hRealized : ∃ (M : SimpleGraph V), (∀ v, ∃! w, M.Adj v w) ∧
      boundaryPatternOfMatching M A B (A ∪ B)ᶜ = p)
    (hPairs : p.internalPairs.card + (if B.Nonempty then 2 else 1) ≤ 4)
    (hReserve : ∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card)
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a) :
    let Z := (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    (∀ u : ↥p.internalPairs, (P.shore {.inr u}).card = 2) ∧
    (∀ v ∈ A ∪ B, crossingIncidence G (P.shore {P.part v}) v ≤ a) ∧
    (∀ v ∈ Z, crossingIncidence G (P.shore {P.part v}) v ≤ h - r₀) ∧
    ∃ (n : ℕ) (F : Fin n → Finset (Copies G)) (t : Fin n → ℕ),
      (∀ i v, (quotientIncidences (ends G) (F i) v).card ≤ 1) ∧
      (∀ i, (F i).card ≤ 4 ∧ t i ≤ 1) ∧
      (∀ i, F i ⊆ P.real G) ∧
      (∀ i q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F i) q).card ≤ 2) ∧
      (∀ e, e ∈ P.real G ↔ ∃! i, e ∈ F i) ∧
      ((univ : Finset (Fin n)).filter (fun i => t i = 1)).card = (if P.oddCase then h else 0) ∧
      (∀ i q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F i) q).card % 2 = if q = P.join.1 ∨ q = P.join.2 then t i else 0) ∧
      (∀ i q, t i = 1 → (q = P.join.1 ∨ q = P.join.2) →
        (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
          (F i) q).card = 1) ∧
      (univ.filter (fun i => ∃ v ∈ Z, ∃ e ∈ F i, Incident (ends G) e v)).card ≤ Z.card * (h - r₀) := by
  obtain ⟨M,hPerfect,rfl⟩ := hRealized
  intro Z P
  have hEx (v : V) (hv : v ∈ Z) : crossingIncidence G (P.shore {P.part v}) v ≤ h - r₀ :=
    distinguished_exception_exterior_le_degree_sub_reserve G A B hAB h r₀ hReg M hPerfect hReserve ⟨v,hv⟩
  have hCore (v : V) (hv : v ∈ A ∪ B) : crossingIncidence G (P.shore {P.part v}) v ≤ a := by
    rcases mem_union.mp hv with hvA | hvB
    · exact (distinguished_core_exterior_le G A B hAB _ false v hvA).trans (hOutside false v hvA)
    · exact (distinguished_core_exterior_le G A B hAB _ true v hvB).trans (hOutside true v hvB)
  obtain ⟨n,F,t,hMatch,hSize,hSub,hBound,hCover,hPaths,hParity⟩ :=
    distinguished_boundary_crossing_matchings G h hReg hOdd A B hAB M hPerfect hPairs
  refine ⟨distinguished_boundary_pair_shore_card A B M hPerfect,hCore,hEx,n,F,t,hMatch,hSize,
    hSub,hBound,hCover,hPaths,hParity,?_,?_⟩
  · intro i q hi hq
    have hp := hParity i q
    rw [ite_eq_left hq,hi] at hp
    let m := (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
      (F i) q).card
    have hb : m ≤ 2 := hBound i q
    change m % 2 = 1 at hp
    change m = 1
    omega
  · apply (quotient_matchings_touching_card_le P G F hSub hCover Z).trans
    calc
      _ ≤ ∑ _v ∈ Z, (h - r₀) := sum_le_sum hEx
      _ = _ := by simp

end OverfullWork.ChenShan
