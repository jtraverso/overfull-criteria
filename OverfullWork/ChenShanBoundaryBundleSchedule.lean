module

public import OverfullWork.ChenShanBoundaryFootprintSchedule

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Realize the selected bundles successively. The bound on initially
occupied endpoints plus requests for each color pays for all intermediate
occupied sets. The copy assignments are injective within each bundle. -/
theorem exists_boundary_bundle_schedule_of_card {J C E V : Type*}
    (bundles : Finset J) (colors : J → Finset C) (copies : J → Finset E)
    (endpoint : E → V) (initial : C → Finset V) (t a : ℕ)
    (hOccupied : ∀ c,
      (initial c).card + (bundles.filter (fun j => c ∈ colors j)).card ≤ t)
    (hEndpoint : ∀ j ∈ bundles, ∀ v, ((copies j).filter (fun e => endpoint e = v)).card ≤ a)
    (hBudget : ∀ j ∈ bundles, (colors j).card + t * a ≤ (copies j).card) :
    ∃ assign : ∀ j : ↥bundles, ↥(colors j.val) ↪ ↥(copies j.val),
      (∀ j c, endpoint (assign j c).val ∉ initial c.val) ∧
      ∀ (j j' : ↥bundles) (c : ↥(colors j.val)) (c' : ↥(colors j'.val)),
        j ≠ j' → c.val = c'.val → endpoint (assign j c).val ≠ endpoint (assign j' c').val := by
  obtain ⟨assign,hInitial,hSeparate⟩ :=
    exists_boundary_footprint_schedule_of_card bundles colors copies (fun e => {endpoint e})
      initial 1 t a (fun c => by simpa using hOccupied c) (fun _ => by simp)
      (fun j hj v => by simpa [eq_comm] using hEndpoint j hj v) hBudget
  refine ⟨assign,fun j c => by simpa using hInitial j c,?_⟩
  intro j j' c c' hne he
  simpa using hSeparate j j' c c' hne he

/-- The fractional margins from the first deletion give an integer
budget for the same schedule. -/
theorem exists_boundary_bundle_schedule {J C E V : Type*}
    (bundles : Finset J) (colors : J → Finset C) (copies : J → Finset E)
    (endpoint : E → V) (initial : C → Finset V) (t a : ℕ) (η : ℝ)
    (hOccupied : ∀ c,
      (initial c).card + (bundles.filter (fun j => c ∈ colors j)).card ≤ t)
    (hEndpoint : ∀ j ∈ bundles, ∀ v, ((copies j).filter (fun e => endpoint e = v)).card ≤ a)
    (hColors : ∀ j ∈ bundles, ((colors j).card : ℝ) ≤ (1 - η) * (copies j).card)
    (hMargin : ∀ j ∈ bundles, ((t * a : ℕ) : ℝ) ≤ η * (copies j).card) :
    ∃ assign : ∀ j : ↥bundles, ↥(colors j.val) ↪ ↥(copies j.val),
      (∀ j c, endpoint (assign j c).val ∉ initial c.val) ∧
      ∀ (j j' : ↥bundles) (c : ↥(colors j.val)) (c' : ↥(colors j'.val)),
        j ≠ j' → c.val = c'.val → endpoint (assign j c).val ≠ endpoint (assign j' c').val := by
  apply exists_boundary_bundle_schedule_of_card bundles colors copies endpoint initial t a hOccupied hEndpoint
  intro j hj
  have h : ((colors j).card : ℝ) + ((t * a : ℕ) : ℝ) ≤ (copies j).card := by
    linarith [hColors j hj, hMargin j hj]
  exact_mod_cast h

/-- Schedule the requests of the second deletion when every bundle
has the same lower bound on its reserved copies. -/
theorem exists_boundary_reserved_bundle_schedule {J C E V : Type*}
    (bundles : Finset J) (selected : Finset C) (colors : J → Finset C) (copies : J → Finset E)
    (endpoint : E → V) (initial : C → Finset V) (u a r₀ : ℕ)
    (hOccupied : ∀ c,
      (initial c).card + (bundles.filter (fun j => c ∈ colors j)).card ≤ u)
    (hEndpoint : ∀ j ∈ bundles, ∀ v, ((copies j).filter (fun e => endpoint e = v)).card ≤ a)
    (hSelected : ∀ j ∈ bundles, colors j ⊆ selected)
    (hReserve : ∀ j ∈ bundles, r₀ ≤ (copies j).card)
    (hBudget : selected.card + u * a ≤ r₀) :
    ∃ assign : ∀ j : ↥bundles, ↥(colors j.val) ↪ ↥(copies j.val),
      (∀ j c, endpoint (assign j c).val ∉ initial c.val) ∧
      ∀ (j j' : ↥bundles) (c : ↥(colors j.val)) (c' : ↥(colors j'.val)),
        j ≠ j' → c.val = c'.val → endpoint (assign j c).val ≠ endpoint (assign j' c').val := by
  apply exists_boundary_bundle_schedule_of_card bundles colors copies endpoint initial u a
    hOccupied hEndpoint
  intro j hj
  exact ((Nat.add_le_add_right (card_le_card (hSelected j hj)) _).trans hBudget).trans
    (hReserve j hj)

end OverfullWork.ChenShan
