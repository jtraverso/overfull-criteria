module

public import OverfullWork.ChenShanExteriorPalettePreparation
public import OverfullWork.ChenShanPaletteAssembly514
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

section Copies

variable {D V : Type*} [Fintype D]

/-- The copies excluded by the forward boundary, before either family is selected. -/
noncomputable def paletteBoundaryCopies (ends : D → V × V) (S : Finset V) : Finset D :=
  univ.filter fun d => (ends d).1 ∈ S ∨ (ends d).2 ∈ S

/-- The core endpoint of an exceptional-to-core copy. -/
def paletteCoreRepresentative (ends : D → V × V) (role : V → PaletteVertexRole) (d : D) : V :=
  if (role (ends d).1).isCore then (ends d).1 else (ends d).2

private theorem representative_mem_of_row_boundary
    (ends : D → V × V) (role : V → PaletteVertexRole) (S : Finset V) (v : V)
    (hv : (role v).isCore = false) (hvS : v ∉ S) {C : Finset D} {d : D}
    (hd : d ∈ paletteCoreRow ends role C v) (hBoundary : d ∈ paletteBoundaryCopies ends S) :
    paletteCoreRepresentative ends role d ∈ S := by
  have hb := (mem_filter.mp hBoundary).2
  rcases (mem_filter.mp hd).2 with ⟨he,hc⟩ | ⟨he,hc⟩
  · rw [he] at hb
    simpa only [paletteCoreRepresentative,he,hv,Bool.false_eq_true,ite_false] using
      hb.resolve_left hvS
  · rw [he] at hb
    simpa only [paletteCoreRepresentative,hc,ite_true] using hb.resolve_right hvS

/-- The two bounds on preferred-edge losses come from different counts.
An ordinary source uses one copy per representative. Special rows use
all indexed copies into the boundary. -/
theorem availablePreferredCopies_boundary_loss
    (ends : D → V × V) (role : V → PaletteVertexRole)
    (block boundary : Finset V) (source : V → Finset D) (v : V)
    (hv : (role v).isCore = false) (hvS : v ∉ boundary) :
    let S := availablePreferredCopies ends role block univ source v
    let lost := S ∩ paletteBoundaryCopies ends boundary
    let row := paletteCoreRow ends role univ v
    let rep := paletteCoreRepresentative ends role
    (Set.InjOn rep (source v : Set D) → lost.card ≤ boundary.card) ∧
    lost ⊆ row.filter (fun d => rep d ∈ boundary) := by
  intro S lost row rep
  have hSource (d : D) (hd : d ∈ S) : d ∈ source v :=
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hRep (d : D) (hd : d ∈ lost) : rep d ∈ boundary :=
    representative_mem_of_row_boundary ends role boundary v hv hvS
      (mem_inter.mp hd).1 (mem_inter.mp hd).2
  refine ⟨?_,?_⟩
  · intro hinj
    exact card_le_card_of_injOn rep hRep (hinj.mono fun d hd => hSource d (mem_inter.mp hd).1)
  · intro d hd
    refine mem_filter.mpr ⟨?_,hRep d hd⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp hd).1).2⟩

/-- The two forms of the boundary certificate pay for preferred-edge losses
with exactly the coefficients used in the two-family selection. -/
theorem preferred_boundary_loss_of_palette_bounds
    (ends : D → V × V) (role : V → PaletteVertexRole)
    (block boundary : Finset V) (source : V → Finset D) (v : V) (special : Bool)
    (β p₁ theta k c : ℝ) (hβ : 0 ≤ β) (hp₁ : 0 ≤ p₁)
    (hv : (role v).isCore = false) (hvS : v ∉ boundary)
    (hActive : theta*k ≤ c)
    (hOrdinary : (boundary.card:ℝ) ≤ β*p₁*theta*k/32)
    (hDistinct : special = false →
      Set.InjOn (paletteCoreRepresentative ends role) (source v : Set D))
    (hSpecial : special = true →
      (((paletteCoreRow ends role univ v).filter
        (fun d => paletteCoreRepresentative ends role d ∈ boundary)).card:ℝ) ≤ p₁*c/12) :
    let S := availablePreferredCopies ends role block univ source v
    ((S ∩ paletteBoundaryCopies ends boundary).card:ℝ) ≤
      if special then p₁*c/12 else β*p₁*c/32 := by
  intro S
  obtain ⟨hDistinctLoss,hRowLoss⟩ :=
    availablePreferredCopies_boundary_loss ends role block boundary source v hv hvS
  cases special
  · simp only [Bool.false_eq_true,ite_false]
    have h := mul_le_mul_of_nonneg_left hActive (mul_nonneg hβ hp₁)
    exact (show ((S ∩ paletteBoundaryCopies ends boundary).card:ℝ) ≤ boundary.card by
      exact_mod_cast hDistinctLoss (hDistinct rfl)).trans
        (hOrdinary.trans (by nlinarith only [h]))
  · simp only [ite_true]
    exact (show ((S ∩ paletteBoundaryCopies ends boundary).card:ℝ) ≤ _ by
      exact_mod_cast card_le_card hRowLoss).trans (hSpecial rfl)

end Copies

section Exterior

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Use the same decision procedure as the selection theorem.
noncomputable local instance (priority := high) {M : MultiGraph V} :
    DecidableEq (Copies M) := Classical.decEq _

/-- Counts and boundary losses admitted by the correction selection. -/
def PaletteCorrectionBoundaryInputs {D I : Type*} [Fintype D]
    (ends : D → V × V) (role : V → PaletteVertexRole) {k : ℕ}
    (colour : D → Fin k) (P : I → Finset (Fin k)) (boundary : Finset V) (p₁ p₂ : ℝ) : Prop :=
    let E (b : Bool) := paletteSideCopies ends role univ b
    let original (i : I) := (univ : Finset D).filter (fun d => colour d ∈ P i)
    let loss := paletteBoundaryCopies ends boundary
    (∀ i b, ((paletteSideCopies ends role (original i) b).card:ℝ) ≤
      (5/4:ℝ)*(((P i).card:ℝ)/k)*(E b).card) ∧
    (∀ i b, (paletteSideCopies ends role (original i) (!b)).card <
        (paletteSideCopies ends role (original i) b).card →
      ((loss ∩ E b).card:ℝ) ≤ p₁^2*(E b).card/512 ∧
      ((loss ∩ E b).card:ℝ) ≤ p₂^2*(E b).card/1024)

/-- Recover the correction counts and the applicable boundary losses
from the exterior palette certificate. Only a strict imbalance calls
for a correction, and such a sign necessarily has a large family. -/
theorem ExteriorPaletteCertificate.correction_inputs_off_boundary
    {q z k : ℕ} {β θmin θ₀ δ : ℝ} {M : MultiGraph V} {A B : Finset V}
    {θ : ℝ} {low : Finset V} {balanced : M.EdgeColoring k}
    {colour : Copies M → Fin k} {k₁ k₂ : ℕ} {P : Fin q ⊕ Fin 7 → Finset (Fin k)}
    (hPalette : ExteriorPaletteCertificate q z k β θmin θ₀ δ M A B θ low balanced colour k₁ k₂ P)
    (boundary : Finset V) (p₁ p₂ : ℝ) (hBoundary : boundary ⊆ A ∪ B) :
    let role := exteriorPaletteRole A B low (rextPreferredSide M (fun b => if b then B else A))
    let E (b : Bool) := paletteSideCopies (ends M) role univ b
    let large (b : Bool) := if ⌈θ*k/2^16⌉₊ ≤ (E b).card then E b else ∅
    let endsInCore (d : Copies M) := ({(ends M d).1,(ends M d).2} : Finset V).filter
      (fun v => (role v).isCore)
    (∀ b, (((large b).filter (fun d => (endsInCore d ∩ boundary).Nonempty)).card:ℝ) ≤
      min (p₁^2/512) (p₂^2/1024) * ((large b).card:ℝ)) →
    PaletteCorrectionBoundaryInputs (ends M) role colour P boundary p₁ p₂ := by
  intro role E large endsInCore hBudget
  let original (i : Fin q ⊕ Fin 7) := (univ : Finset (Copies M)).filter (fun d => colour d ∈ P i)
  let loss := paletteBoundaryCopies (ends M) boundary
  unfold PaletteCorrectionBoundaryInputs
  unfold ExteriorPaletteCertificate at hPalette
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hSizes,_,_,_,_,_,_,_,_,_,hLarge,hSmall⟩ := hPalette
  have hCounts (i : Fin q ⊕ Fin 7) (b : Bool) :
      paletteSideCopies (ends M) role (original i) b = (E b).filter (fun d => colour d ∈ P i) := by
    cases b <;> ext d <;>
      simp only [E,paletteSideCopies,palettePlusCopies,paletteMinusCopies,original,
        Bool.false_eq_true,ite_false,ite_true,mem_filter,mem_univ,true_and,and_comm]
  have hBig (i : Fin q ⊕ Fin 7) (b : Bool)
      (h : (paletteSideCopies (ends M) role (original i) (!b)).card <
        (paletteSideCopies (ends M) role (original i) b).card) :
      θ*k/2^16 ≤ ((E b).card:ℝ) := by
    by_contra! hh
    have hEmpty : (E b).filter (fun d => colour d ∈ P i) = ∅ := hSmall i b hh
    rw [hCounts i b,hEmpty,card_empty] at h
    omega
  have hEq (b : Bool) : loss ∩ E b =
      (E b).filter (fun d => (endsInCore d ∩ boundary).Nonempty) := by
    ext d
    have hCore (x : V) (hx : x ∈ boundary) : (role x).isCore = true :=
      (exteriorPaletteRole_core A B low _ x).mpr (hBoundary hx)
    simp only [loss,paletteBoundaryCopies,endsInCore,mem_filter,mem_inter,mem_univ,true_and,
      Finset.Nonempty,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h | h,he⟩
      · exact ⟨he,(ends M d).1,⟨⟨Or.inl rfl,hCore _ h⟩,h⟩⟩
      · exact ⟨he,(ends M d).2,⟨⟨Or.inr rfl,hCore _ h⟩,h⟩⟩
    · rintro ⟨he,x,⟨⟨rfl | rfl,_⟩,hx⟩⟩
      · exact ⟨Or.inl hx,he⟩
      · exact ⟨Or.inr hx,he⟩
  constructor
  · intro i b
    rw [hCounts]
    by_cases hb : θ*k/2^16 ≤ ((E b).card:ℝ)
    · rw [(hSizes i).2]
      exact hLarge i b hb
    · have hEmpty : (E b).filter (fun d => colour d ∈ P i) = ∅ :=
        hSmall i b (lt_of_not_ge hb)
      rw [hEmpty,card_empty,Nat.cast_zero]
      positivity
  · intro i b hb
    have hCeil : ⌈θ*k/2^16⌉₊ ≤ (E b).card := Nat.ceil_le.mpr (hBig i b hb)
    have h := hBudget b
    simp only [large,ite_eq_left hCeil] at h
    rw [hEq]
    have hCard : 0 ≤ ((E b).card:ℝ) := Nat.cast_nonneg _
    constructor
    · have ht := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hCard)
      convert ht using 1
      ring
    · have ht := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hCard)
      convert ht using 1
      ring

end Exterior

end OverfullWork.ChenShan
