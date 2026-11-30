module

public import OverfullWork.ChenShanExteriorPalettePreparation
public import OverfullWork.ChenShanRecutPaletteBoundary

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A correction family consists of the copies internal to its shore
and the copies from active vertices preferring the other shore. -/
theorem prepared_correction_family_card
    (M : MultiGraph V) (shore : Bool → Finset V) (low : Finset V) (b : Bool)
    (hShore : Disjoint (shore false) (shore true)) :
    let C := shore false ∪ shore true
    let pref := rextPreferredSide M shore
    let Z := (Cᶜ \ low).filter (fun z => pref z = !b)
    let role := exteriorPaletteRole (shore false) (shore true) low pref
    let E := if b then palettePlusCopies (ends M) role univ else paletteMinusCopies (ends M) role univ
    E.card = M.edgesWithin (shore b) + ∑ z ∈ Z, M.degreeInto (shore b) z := by
  intro C pref Z role E
  let S := shore b
  let internal := (univ : Finset (Copies M)).filter
    (fun d => (ends M d).1 ∈ S ∧ (ends M d).2 ∈ S)
  let rows (z : V) := (univ : Finset (Copies M)).filter
    (fun d => ((ends M d).1 = z ∧ (ends M d).2 ∈ S) ∨
      ((ends M d).2 = z ∧ (ends M d).1 ∈ S))
  have hOutside (z : V) (hz : z ∈ Z) : z ∉ S := by
    have h := (mem_compl.mp (mem_sdiff.mp (mem_filter.mp hz).1).1)
    intro hs
    apply h
    cases b
    · exact mem_union_left _ hs
    · exact mem_union_right _ hs
  have hShoreRole (x : V) :
      role x = (if b then PaletteVertexRole.coreB else .coreA) ↔ x ∈ S := by
    cases b
    · by_cases ha : x ∈ shore false
      · simp [role,exteriorPaletteRole,S,ha]
      · by_cases hb : x ∈ shore true
        · simp [role,exteriorPaletteRole,S,ha,hb]
        · by_cases hl : x ∈ low <;> cases hp : pref x <;>
            simp [role,exteriorPaletteRole,S,ha,hb,hl,hp]
    · by_cases ha : x ∈ shore false
      · have hn : x ∉ shore true := fun hx => (Finset.disjoint_left.mp hShore ha hx)
        simp [role,exteriorPaletteRole,S,ha,hn]
      · by_cases hb : x ∈ shore true
        · simp [role,exteriorPaletteRole,S,ha,hb]
        · by_cases hl : x ∈ low <;> cases hp : pref x <;>
            simp [role,exteriorPaletteRole,S,ha,hb,hl,hp]
  have hOppRole (x : V) :
      role x = (if b then PaletteVertexRole.prefersA else .prefersB) ↔ x ∈ Z := by
    by_cases ha : x ∈ shore false <;> by_cases hb : x ∈ shore true <;> by_cases hl : x ∈ low <;>
      cases hpr : pref x <;> cases b <;>
      simp [role,exteriorPaletteRole,Z,C,ha,hb,hl,hpr]
  have hFamily : E = internal ∪ Z.biUnion rows := by
    ext d
    let x := (ends M d).1
    let y := (ends M d).2
    have hRight : d ∈ internal ∪ Z.biUnion rows ↔
        (x ∈ S ∧ y ∈ S) ∨ (x ∈ Z ∧ y ∈ S) ∨ (y ∈ Z ∧ x ∈ S) := by
      simp only [internal,rows,mem_union,mem_biUnion,mem_filter,mem_univ,true_and]
      constructor
      · rintro (h | ⟨z,hz,⟨he,hy⟩ | ⟨he,hx⟩⟩)
        · exact Or.inl h
        · change x = z at he
          exact Or.inr (Or.inl ⟨he.symm ▸ hz,hy⟩)
        · change y = z at he
          exact Or.inr (Or.inr ⟨he.symm ▸ hz,hx⟩)
      · rintro (h | ⟨hx,hy⟩ | ⟨hy,hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x,hx,Or.inl ⟨rfl,hy⟩⟩
        · exact Or.inr ⟨y,hy,Or.inr ⟨rfl,hx⟩⟩
    rw [hRight,←hShoreRole x,←hShoreRole y,←hOppRole x,←hOppRole y]
    have hLeft : d ∈ E ↔ (if b then (role x).plus (role y) else (role x).minus (role y)) = true := by
      cases b <;> simp [E,x,y,palettePlusCopies,paletteMinusCopies]
    rw [hLeft]
    cases b <;> cases hx : role x <;> cases hy : role y <;>
      simp [PaletteVertexRole.plus,PaletteVertexRole.minus]
  have hDis : Disjoint internal (Z.biUnion rows) := by
    apply Finset.disjoint_left.mpr
    intro d hi ho
    obtain ⟨z,hz,hd⟩ := mem_biUnion.mp ho
    have hx := (mem_filter.mp hi).2
    rcases (mem_filter.mp hd).2 with h | h
    · exact hOutside z hz (h.1 ▸ hx.1)
    · exact hOutside z hz (h.1 ▸ hx.2)
  have hRowDis : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (rows z) (rows z') := by
    intro z hz z' hz' hne
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    rcases (mem_filter.mp hd).2 with h | h <;> rcases (mem_filter.mp hd').2 with h' | h'
    · exact hne (h.1.symm.trans h'.1)
    · exact hOutside z hz (h.1 ▸ h'.2)
    · exact hOutside z hz (h.1 ▸ h'.2)
    · exact hne (h.1.symm.trans h'.1)
  have hInternal : internal.card = M.edgesWithin S := by
    have h := copies_in_subset_count M S
    have h' : (internal.card:ℝ) =
        ∑ d : Copies M, eventIndicator ((ends M d).1 ∈ S ∧ (ends M d).2 ∈ S) := by
      rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      apply sum_congr rfl
      intro d _
      unfold eventIndicator
      split <;> simp_all
    exact_mod_cast h'.trans h
  have hRow (z : V) : (rows z).card = M.degreeInto S z := by
    let r (v : V) := if v ∈ S then PaletteVertexRole.coreA else .low
    have hr (v : V) : (r v).isCore = true ↔ v ∈ S := by
      by_cases hv : v ∈ S <;> simp [r,hv,PaletteVertexRole.isCore]
    have hEq : rows z = paletteCoreRow (ends M) r univ z := by
      ext d
      simp only [rows,paletteCoreRow,mem_filter,hr]
    rw [hEq,exterior_palette_core_row_card M r S z hr]
  rw [hFamily,card_union_of_disjoint hDis,card_biUnion hRowDis,hInternal]
  simp only [hRow]
  rfl

end OverfullWork.ChenShan
