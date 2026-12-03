module

public import OverfullWork.DenseHall
public import OverfullWork.ChenShanCompatibleCut
public import OverfullWork.ChenShanBoundaryPatternSelection

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Assign a distinct copy to each color while avoiding occupied vertices.
The footprint lists the vertices whose occupancy the assignment must respect. -/
theorem exists_boundary_footprint_realization_of_card {C E V : Type*}
    (colors : Finset C) (copies : Finset E) (footprint : E → Finset V) (occupied : C → Finset V)
    (t a : ℕ)
    (hOccupied : ∀ c ∈ colors, (occupied c).card ≤ t)
    (hEndpoint : ∀ v, (copies.filter (fun e => v ∈ footprint e)).card ≤ a)
    (hRoom : colors.card + t * a ≤ copies.card) :
    ∃ assign : ↥colors ↪ ↥copies, ∀ c, Disjoint (footprint (assign c).val) (occupied c.val) := by
  let allowed (c : ↥colors) (e : ↥copies) := Disjoint (footprint e.val) (occupied c.val)
  have hLocal (c : ↥colors) : colors.card ≤ ((univ : Finset ↥copies).filter (allowed c)).card := by
    let bad := copies.filter (fun e => ¬ Disjoint (footprint e) (occupied c.val))
    have hBad : bad ⊆ (occupied c.val).biUnion (fun v => copies.filter (fun e => v ∈ footprint e)) := by
      intro e he
      obtain ⟨heC,hOcc⟩ := mem_filter.mp he
      obtain ⟨v,hv,hvOcc⟩ := not_disjoint_iff.mp hOcc
      exact mem_biUnion.mpr ⟨v,hvOcc,mem_filter.mpr ⟨heC,hv⟩⟩
    have hCount : bad.card ≤ t * a := by
      calc
        _ ≤ ∑ v ∈ occupied c.val, (copies.filter (fun e => v ∈ footprint e)).card :=
          (card_le_card hBad).trans card_biUnion_le
        _ ≤ ∑ _v ∈ occupied c.val, a := sum_le_sum (fun v _ => hEndpoint v)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right a (hOccupied c.val c.property)
    have hPart : (copies.filter (fun e => Disjoint (footprint e) (occupied c.val))).card + bad.card =
        copies.card := by
      rw [show copies.filter (fun e => Disjoint (footprint e) (occupied c.val)) = copies \ bad by
        ext e
        simp only [bad,mem_filter,mem_sdiff]
        tauto]
      exact card_sdiff_add_card_eq_card (filter_subset _ _)
    have hTransfer :
        ((univ : Finset ↥copies).filter (allowed c)).card =
          (copies.filter (fun e => Disjoint (footprint e) (occupied c.val))).card := by
      convert DenseHall.subtype_filter_card copies (fun e => Disjoint (footprint e) (occupied c.val)) using 2 <;>
        congr!
    rw [hTransfer]
    omega
  have hHall (S : Finset ↥colors) :
      S.card ≤ ((univ : Finset ↥copies).filter (fun e => ∃ c ∈ S, allowed c e)).card := by
    rcases S.eq_empty_or_nonempty with hEmpty | ⟨c,hc⟩
    · simp [hEmpty]
    · have hSub : (univ.filter (allowed c)) ⊆
          (univ : Finset ↥copies).filter (fun e => ∃ c ∈ S, allowed c e) := by
        intro e he
        exact mem_filter.mpr ⟨mem_univ _,c,hc,(mem_filter.mp he).2⟩
      have hS : S.card ≤ colors.card := by simpa using card_le_univ S
      exact hS.trans ((hLocal c).trans (card_le_card hSub))
  obtain ⟨f,hInj,hAllowed⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective allowed).mp hHall
  exact ⟨⟨f,hInj⟩,hAllowed⟩

/-- Realize one bundle after the preceding bundles have occupied
endpoints in each color. Every color receives a distinct original copy,
and its core endpoint avoids all previously occupied vertices. -/
theorem exists_boundary_bundle_realization_of_card {C E V : Type*}
    (colors : Finset C) (copies : Finset E) (endpoint : E → V) (occupied : C → Finset V)
    (t a : ℕ)
    (hOccupied : ∀ c ∈ colors, (occupied c).card ≤ t)
    (hEndpoint : ∀ v, (copies.filter (fun e => endpoint e = v)).card ≤ a)
    (hRoom : colors.card + t * a ≤ copies.card) :
    ∃ assign : ↥colors ↪ ↥copies, ∀ c, endpoint (assign c).val ∉ occupied c.val := by
  obtain ⟨assign,hAssign⟩ := exists_boundary_footprint_realization_of_card colors copies
    (fun e => {endpoint e}) occupied t a hOccupied
    (fun v => by simpa [eq_comm] using hEndpoint v) hRoom
  exact ⟨assign,fun c => by simpa using hAssign c⟩

/-- A fractional budget implies the integer copy budget used for
realizing the first deletion's bundles. -/
theorem exists_boundary_bundle_realization {C E V : Type*}
    (colors : Finset C) (copies : Finset E) (endpoint : E → V) (occupied : C → Finset V)
    (t a : ℕ) (η : ℝ)
    (hOccupied : ∀ c ∈ colors, (occupied c).card ≤ t)
    (hEndpoint : ∀ v, (copies.filter (fun e => endpoint e = v)).card ≤ a)
    (hColors : (colors.card : ℝ) ≤ (1 - η) * copies.card)
    (hMargin : ((t * a : ℕ) : ℝ) ≤ η * copies.card) :
    ∃ assign : ↥colors ↪ ↥copies, ∀ c, endpoint (assign c).val ∉ occupied c.val := by
  apply exists_boundary_bundle_realization_of_card colors copies endpoint occupied t a hOccupied hEndpoint
  have h : (colors.card : ℝ) + ((t * a : ℕ) : ℝ) ≤ copies.card := by linarith
  exact_mod_cast h

/-- In Step 2, toggling a core vertex across an even whole cut still
leaves at least the residual degree across the resulting odd cut. -/
theorem boundary_residual_toggle_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G R : SimpleGraph.MultiGraph V) {k h a : ℕ}
    (hOriginal : G.IsRegularOfDegree k) (hResidual : R.IsRegularOfDegree h)
    (hOdd : ∀ X : Finset V, Odd X.card → k ≤ G.cutSize X)
    (hCopies : ∀ e, R.mult e ≤ G.mult e)
    (X : Finset V) (v : V) (hEven : Even X.card)
    (hOutside : crossingIncidence R X v ≤ a)
    (hCut : 2 * a ≤ R.cutSize X ∨ R.cutSize X = G.cutSize X) :
    h ≤ R.cutSize (if v ∈ X then X.erase v else insert v X) := by
  have hTwice : 2 * crossingIncidence R X v ≤ R.cutSize X := by
    rcases hCut with hCut | hCut
    · omega
    · have hMonotone : crossingIncidence R X v ≤ crossingIncidence G X v := by
        unfold crossingIncidence
        exact sum_le_sum (fun w _ => hCopies _)
      have hBound := twice_crossing_le_cut_of_even G hOriginal hOdd X hEven v
      omega
  by_cases hv : v ∈ X
  · rw [ite_eq_left hv]
    have hEq := cut_erase_add_twice_crossing R hResidual X v hv
    omega
  · rw [ite_eq_right hv]
    have hEq := cut_insert_add_twice_crossing R hResidual X v hv
    omega

end OverfullWork.ChenShan
