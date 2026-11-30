module

public import OverfullWork.ChenShanRecutExteriorBoundary
public import OverfullWork.ChenShanPaletteCopyBalance

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedClusterQuotient BiUniversalWalkPadding
open MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two large correction families and the active special rows of
the actual enlarged exterior. The cutoff is the minimum large family size. -/
noncomputable def exteriorSpecialPaletteBoundaryWeight (N : MultiGraph V)
    (role : V → PaletteVertexRole) (special : Finset V) (cutoff : ℕ) : V → ℝ :=
  let E (s : Bool) := if s then palettePlusCopies (ends N) role univ
    else paletteMinusCopies (ends N) role univ
  let large (s : Bool) := if cutoff ≤ (E s).card then E s else ∅
  let support (d : Copies N) := ({(ends N d).1,(ends N d).2} : Finset V).filter
    (fun v => (role v).isCore)
  let active := special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)
  let rep (d : Copies N) := if (role (ends N d).1).isCore then (ends N d).1 else (ends N d).2
  boundaryWeight large support active (paletteCoreRow (ends N) role univ) rep

theorem exteriorSpecialPaletteBoundaryWeight_nonneg (N : MultiGraph V)
    (role : V → PaletteVertexRole) (special : Finset V) (cutoff : ℕ) (x : V) :
    0 ≤ exteriorSpecialPaletteBoundaryWeight N role special cutoff x := by
  unfold exteriorSpecialPaletteBoundaryWeight
  exact boundaryWeight_nonneg _ _ _ _ _ _

theorem exteriorSpecialPaletteBoundaryWeight_mass (N : MultiGraph V)
    (role : V → PaletteVertexRole) (special : Finset V) (cutoff : ℕ) (S : Finset V) :
    (∑ x ∈ S, exteriorSpecialPaletteBoundaryWeight N role special cutoff x) ≤
      4+((special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)).card:ℝ) := by
  unfold exteriorSpecialPaletteBoundaryWeight
  apply boundaryWeight_total
  intro _ d _
  exact (card_filter_le _ _).trans (card_insert_le _ _ |>.trans (by simp))

/-- The large families charged by the boundary weight are precisely
those whose real size cutoff is used by the palette sampler. -/
theorem exteriorSpecialPaletteBoundaryWeight_of_real_cutoff (N : MultiGraph V)
    (role : V → PaletteVertexRole) (special : Finset V) (threshold : ℝ) :
    let E (b : Bool) := if b then palettePlusCopies (ends N) role univ
      else paletteMinusCopies (ends N) role univ
    let large (b : Bool) := if threshold ≤ ((E b).card:ℝ) then E b else ∅
    let support (d : Copies N) := ({(ends N d).1,(ends N d).2} : Finset V).filter
      (fun v => (role v).isCore)
    let active := special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)
    let rep (d : Copies N) := if (role (ends N d).1).isCore then (ends N d).1 else (ends N d).2
    exteriorSpecialPaletteBoundaryWeight N role special ⌈threshold⌉₊ =
      boundaryWeight large support active (paletteCoreRow (ends N) role univ) rep := by
  intro E large support active rep
  unfold exteriorSpecialPaletteBoundaryWeight
  have h (b : Bool) : (if ⌈threshold⌉₊ ≤ (E b).card then E b else ∅) = large b := by
    simp only [large,Nat.ceil_le]
  dsimp only
  rw [show (fun b => if ⌈threshold⌉₊ ≤ (E b).card then E b else ∅) = large from funext h]

/-- The version where all exterior rows are charged. -/
noncomputable def exteriorPaletteBoundaryWeight (N : MultiGraph V)
    (role : V → PaletteVertexRole) (cutoff : ℕ) : V → ℝ :=
  exteriorSpecialPaletteBoundaryWeight N role univ cutoff

theorem exteriorPaletteBoundaryWeight_nonneg (N : MultiGraph V)
    (role : V → PaletteVertexRole) (cutoff : ℕ) (x : V) :
    0 ≤ exteriorPaletteBoundaryWeight N role cutoff x := by
  exact exteriorSpecialPaletteBoundaryWeight_nonneg N role univ cutoff x

theorem exteriorPaletteBoundaryWeight_mass (N : MultiGraph V)
    (role : V → PaletteVertexRole) (cutoff : ℕ) (S : Finset V) :
    (∑ x ∈ S, exteriorPaletteBoundaryWeight N role cutoff x) ≤
      4+(((univ : Finset V).filter (fun v => role v = .prefersA ∨ role v = .prefersB)).card:ℝ) :=
  exteriorSpecialPaletteBoundaryWeight_mass N role univ cutoff S

/-- Select the boundary with the already fixed exterior roles and
degree cutoff from §5.1.2. As in §5.1.3, only the active special rows
contribute to the second term of the weight. -/
theorem exists_boundary_for_prepared_palette_roles
    {I : Type*} [Fintype I] (N : MultiGraph V)
    (base : I → Finset V) (p : I → Bool) (side : Bool) [Nonempty (Side p side)]
    (role : V → PaletteVertexRole) (special : Finset V) (z : ℕ) (hz : special.card ≤ z)
    (θ : ℝ) (k : ℕ)
    (hDis : Pairwise (fun i j => Disjoint (base i) (base j))) :
    let w := exteriorSpecialPaletteBoundaryWeight N role special ⌈θ*k/2^16⌉₊
    ∃ start : Side p side,
      (∀ j : Side p side, (∑ v ∈ base start, w v) ≤ ∑ v ∈ base j, w v) ∧
      (∑ v ∈ base start, w v) ≤ (4+(z:ℝ))/Fintype.card (Side p side) := by
  intro w
  have hNonneg : ∀ x, 0 ≤ w x := exteriorSpecialPaletteBoundaryWeight_nonneg N role special _
  have hMass : (∑ x, w x) ≤ 4+(z:ℝ) :=
    (exteriorSpecialPaletteBoundaryWeight_mass N role special _ univ).trans
      (add_le_add (le_refl (4:ℝ)) (by exact_mod_cast (card_filter_le _ _).trans hz))
  let cost (j : Side p side) := ∑ v ∈ base j, w v
  obtain ⟨start,_,hMin⟩ := (univ : Finset (Side p side)).exists_min_image cost univ_nonempty
  obtain ⟨j,hAvg⟩ := exists_boundary_base_of_weight
    (fun j : Side p side => base j) univ w hNonneg
    (fun _ _ h => hDis (fun eq => h (Subtype.ext eq))) (fun _ => subset_univ _) _ hMass
  exact ⟨start,fun j => hMin j (mem_univ j),(hMin j (mem_univ j)).trans hAvg⟩

/-- Choose the walk start using the normalized palette incidence of
the chosen coloring on the recut exterior. The active-role assignment
is allowed to depend on that coloring. -/
theorem recut_boundary_from_palette_incidence
    {I : Type*} [Fintype I] (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (owner : V → Option I) (a : V → Bool) (p : I → Bool) (side : Bool)
    [Nonempty (Side p side)] (k exteriorCap b cutoff z : ℕ)
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hColour : Nonempty (M.EdgeColoring k)) (hSlack : 3*(exteriorCap+2*b) ≤ k) :
    let A (bit : Bool) := (univ : Finset V).filter (fun x => a x = bit)
    let N (Del : Bool → Finset V) :=
      M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H (Del false ∪ Del true)))
    (∀ x y, H.Adj x y → x ∈ A false ∪ A true ∧ y ∈ A false ∪ A true) →
    (∀ v ∈ A false ∪ A true, M.degree v ≤ exteriorCap) →
    ∀ (role : ∀ Del, (N Del).EdgeColoring k → V → PaletteVertexRole),
      (∀ Del c, ((univ : Finset V).filter
        (fun v => role Del c v = .prefersA ∨ role Del c v = .prefersB)).card ≤ z) →
    RecutBoundaryChoice owner a p b (fun Del owner' start =>
      ∃ c : (N Del).EdgeColoring k,
        (∀ v ∈ (A false \ Del false) ∪ (A true \ Del true),
          (N Del).degree v ≤ exteriorCap+(Del false ∪ Del true).card) ∧
        p start = side ∧
        let w := exteriorPaletteBoundaryWeight (N Del) (role Del c) cutoff
        (∀ j : Side p side,
          (∑ v ∈ cluster owner' start, w v) ≤ ∑ v ∈ cluster owner' j, w v) ∧
        (∑ v ∈ cluster owner' start, w v) ≤ (4+(z:ℝ))/Fintype.card (Side p side)) := by
  intro A N hSupport hSmall role hActive
  exact recut_boundary_from_exterior_coloring M H owner a p side k exteriorCap b (4+(z:ℝ))
    hRegular hColour hSlack hSupport hSmall
    (fun Del c => exteriorPaletteBoundaryWeight (N Del) (role Del c) cutoff)
    (fun Del c => exteriorPaletteBoundaryWeight_nonneg (N Del) (role Del c) cutoff)
    (fun Del c => (exteriorPaletteBoundaryWeight_mass (N Del) (role Del c) cutoff univ).trans
      (add_le_add (le_refl (4:ℝ)) (by exact_mod_cast hActive Del c)))

end OverfullWork.ChenShan.ExpandedCycleVisit
