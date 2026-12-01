module

public import OverfullWork.ChenShanPaletteBoundary514
public import OverfullWork.ChenShanSpanningBiSetup
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

noncomputable local instance (priority := high) {Y : Type*} {N : MultiGraph Y} :
    DecidableEq (Copies N) := Classical.decEq _

/-- Apply the correction boundary estimates to the actual forward boundary of
the BST witness. The bound on ordinary representatives and the special-row
count are carried with that same boundary for the preferred selections. -/
theorem SpanningBiSetupBoundaryCertificate.palette_selection_boundary
    {V Y I : Type*} {T : Type} [Fintype V] [Fintype Y] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (s : Equiv.Perm I) (start : I) (side : I → Bool)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g L (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (P : Copy (Fin f) I → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (P a) m)
    (G : Digraph V) (ε d : ℝ) (emb : V ↪ Y)
    {q z k : ℕ} {β θmin θ₀ δ : ℝ} {N : MultiGraph Y} {A B : Finset Y}
    {θ : ℝ} {low : Finset Y} {balanced : N.EdgeColoring k}
    {colour : Copies N → Fin k} {k₁ k₂ : ℕ} {palette : Fin q ⊕ Fin 7 → Finset (Fin k)}
    (hPalette : ExteriorPaletteCertificate q z k β θmin θ₀ δ N A B θ low balanced colour k₁ k₂ palette)
    (special : Finset Y) (p₁ p₂ : ℝ) (sideSize : ℕ)
    (hEmb : ∀ v, emb v ∈ A ∪ B) :
    let role := exteriorPaletteRole A B low (rextPreferredSide N (fun b => if b then B else A))
    let E (b : Bool) := paletteSideCopies (ends N) role univ b
    let large (b : Bool) := if ⌈θ*k/2^16⌉₊ ≤ (E b).card then E b else ∅
    let endsInCore (e : Copies N) := ({(ends N e).1,(ends N e).2} : Finset Y).filter
      (fun v => (role v).isCore)
    let active := special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)
    let row := paletteCoreRow (ends N) role univ
    let rep := paletteCoreRepresentative (ends N) role
    let boundary := ((univ : Finset (Fin f)).biUnion (fun i => P (i,start,.forward))).map emb
    SpanningBiSetupBoundaryCertificate s start side tail walk P m F G ε d emb
      large endsInCore active row rep β p₁ p₂ θmin k sideSize →
    PaletteCorrectionBoundaryInputs (ends N) role colour palette boundary p₁ p₂ ∧
    (∀ v ∈ active, ((row v).filter (fun e => rep e ∈ boundary)).card ≤ (p₁/12) * ((row v).card:ℝ)) ∧
    (boundary.card:ℝ) ≤ β*p₁*θmin*k/32 := by
  intro role E large endsInCore active row rep boundary hBST
  obtain ⟨_,_,_,_,_,_,_,_,hOrd,hSpecial,hSize⟩ := hBST
  have hSub : boundary ⊆ A ∪ B := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact hEmb x
  refine ⟨hPalette.correction_inputs_off_boundary boundary p₁ p₂ hSub ?_,hSpecial,?_⟩
  · intro b
    exact hOrd b
  · dsimp only [boundary]
    rw [card_map]
    exact hSize

end OverfullWork.ChenShan.ExpandedCycleVisit
