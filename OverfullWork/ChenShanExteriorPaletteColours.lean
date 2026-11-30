module

public import OverfullWork.ChenShanPaletteCapacity
public import OverfullWork.ChenShanPaletteCopyBalance

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

/-- The selected copies of an exceptional row are counted exactly by
the available colors, including when several copies share endpoints. -/
theorem exterior_palette_row_count {D C : Type*} [DecidableEq C]
    (colour : D → C) (row : Finset D) (P : Finset C)
    (hinj : Set.InjOn colour (row : Set D)) :
    (row.filter (fun d => colour d ∈ P)).card = (row.image colour ∩ P).card := by
  have hImage : (row.filter (fun d => colour d ∈ P)).image colour = row.image colour ∩ P := by
    ext c
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨d,⟨hd,hp⟩,rfl⟩
      exact ⟨⟨d,hd,rfl⟩,hp⟩
    · rintro ⟨⟨d,hd,rfl⟩,hp⟩
      exact ⟨d,⟨hd,hp⟩,rfl⟩
  rw [←hImage,card_image_of_injOn]
  exact hinj.mono (fun _ hd => (mem_filter.mp hd).1)

theorem exterior_palette_core_row_injective {V : Type*} [Fintype V] [DecidableEq V]
    (M : MultiGraph V) {k : ℕ} (colour : Copies M → Fin k) (role : V → PaletteVertexRole)
    (v : V)
    (hProper : ∀ v j d e, v ∈ d.1 → v ∈ e.1 → colour d = j → colour e = j → d = e) :
    Set.InjOn colour (paletteCoreRow (ends M) role univ v : Set (Copies M)) := by
  intro d hd e he h
  have incident (f : Copies M) (hf : f ∈ paletteCoreRow (ends M) role univ v) : v ∈ f.1 := by
    apply (incident_iff M f v).1
    simp only [paletteCoreRow,mem_filter,mem_univ,true_and] at hf
    rcases hf with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  exact hProper v (colour d) d e (incident d hd) (incident e he) rfl h.symm

/-- The full exceptional row has exactly the physical core degree,
counting parallel copies. -/
theorem exterior_palette_core_row_card {V : Type*} [Fintype V] [DecidableEq V]
    (M : MultiGraph V) (role : V → PaletteVertexRole) (core : Finset V) (v : V)
    (hRole : ∀ w, (role w).isCore = true ↔ w ∈ core) :
    (paletteCoreRow (ends M) role univ v).card = M.degreeInto core v := by
  let fibre (w : V) := (univ : Finset (Copies M)).filter (fun d => d.1 = s(v,w))
  have hRow : paletteCoreRow (ends M) role univ v = core.biUnion fibre := by
    ext d
    simp only [paletteCoreRow,mem_filter,mem_univ,true_and,mem_biUnion,fibre,hRole]
    constructor
    · rintro (⟨hv,hw⟩ | ⟨hv,hw⟩)
      · refine ⟨(ends M d).2,hw,?_⟩
        rw [← endpoints_eq d.1]
        change s((ends M d).1,(ends M d).2) = _
        rw [hv]
      · refine ⟨(ends M d).1,hw,?_⟩
        rw [← endpoints_eq d.1]
        change s((ends M d).1,(ends M d).2) = _
        rw [hv,Sym2.eq_swap]
    · rintro ⟨w,hw,he⟩
      rcases Sym2.eq_iff.mp ((endpoints_eq d.1).trans he) with h | h
      · exact Or.inl ⟨h.1,h.2.symm ▸ hw⟩
      · exact Or.inr ⟨h.2,h.1.symm ▸ hw⟩
  have hDis : ∀ w ∈ core, ∀ w' ∈ core, w ≠ w' → Disjoint (fibre w) (fibre w') := by
    intro w _ w' _ hn
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    have he : s(v,w) = s(v,w') := (mem_filter.mp hd).2.symm.trans (mem_filter.mp hd').2
    rcases Sym2.eq_iff.mp he with h | h
    · exact hn h.2
    · exact hn (h.2.trans h.1)
  rw [hRow,card_biUnion hDis]
  simp only [MultiGraph.degreeInto,fibre,edge_fibre_card]

/-- Apply the low-row and small-family exclusion budget directly to
edge copies. The retained bound counts copies in each active row. -/
theorem exterior_palette_copy_exclusions {V : Type*} [Fintype V] [DecidableEq V]
    (M : MultiGraph V) {k : ℕ} (colour : Copies M → Fin k)
    (role : V → PaletteVertexRole) (low : Finset V) (small : Bool → Finset (Copies M))
    (z : ℕ) (T : ℝ) (hT : 0 < T) (hTk : T ≤ k)
    (hProper : ∀ v j d e, v ∈ d.1 → v ∈ e.1 → colour d = j → colour e = j → d = e)
    (hLow : low.card ≤ z)
    (hWeight : ∀ x ∈ low, ((paletteCoreRow (ends M) role univ x).card:ℝ) ≤ T/(2^16*((z:ℝ)+1)))
    (hSmall : ∀ b, ((small b).card:ℝ) ≤ T/2^16) :
    let row (x : V) := paletteCoreRow (ends M) role univ x
    let C (x : V) := (row x).image colour
    let forbidden := low.biUnion C ∪ (small false).image colour ∪ (small true).image colour
    let allowed := (univ : Finset (Fin k)) \ forbidden
    (forbidden.card:ℝ) < T/512 ∧
    (511/512:ℝ)*k ≤ allowed.card ∧ allowed.card ≤ k ∧
    (∀ x, T ≤ ((row x).card:ℝ) →
      (511/512:ℝ)*(row x).card ≤ ((row x).filter (fun d => colour d ∈ allowed)).card) ∧
    (∀ x ∈ low, (row x).filter (fun d => colour d ∈ allowed) = ∅) ∧
    ∀ b, (small b).filter (fun d => colour d ∈ allowed) = ∅ := by
  intro row C forbidden allowed
  have hInj (x : V) : Set.InjOn colour (row x : Set (Copies M)) :=
    exterior_palette_core_row_injective M colour role x hProper
  have hC (x : V) : (C x).card = (row x).card := card_image_of_injOn (hInj x)
  obtain ⟨hForbid,hActive⟩ := palette_exclusion_budget low C
    ((small false).image colour) ((small true).image colour) z T hT hLow
    (fun x hx => by rw [hC]; exact hWeight x hx)
    ((by exact_mod_cast card_image_le : (((small false).image colour).card:ℝ) ≤
      (small false).card).trans (hSmall false))
    ((by exact_mod_cast card_image_le : (((small true).image colour).card:ℝ) ≤
      (small true).card).trans (hSmall true))
  have hSize : (allowed.card:ℝ)+(forbidden.card:ℝ) = k := by
    exact_mod_cast (show allowed.card+forbidden.card = k by
      change (forbiddenᶜ : Finset (Fin k)).card+forbidden.card = k
      rw [card_compl_add_card,Fintype.card_fin])
  refine ⟨hForbid,by linarith only [hSize,hForbid,hTk],by simpa only [Fintype.card_fin] using card_le_univ allowed,?_,?_,?_⟩
  · intro x hx
    rw [exterior_palette_row_count colour (row x) allowed (hInj x)]
    have hEq : C x ∩ allowed = C x \ forbidden := by ext v; simp [allowed]
    change (511/512:ℝ)*((row x).card:ℝ) ≤ ((C x ∩ allowed).card:ℝ)
    rw [hEq,←hC]
    exact hActive x (by rwa [hC])
  · intro x hx
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hr,ha⟩ := mem_filter.mp hd
    exact (mem_sdiff.mp ha).2 (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hr⟩)))
  · intro b
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hr,ha⟩ := mem_filter.mp hd
    apply (mem_sdiff.mp ha).2
    cases b
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hr))
    · exact mem_union_right _ (mem_image_of_mem _ hr)

/-- The color weights in the large-family test count precisely the
copies of that family whose colors lie in the selected palette. -/
theorem exterior_palette_family_count {D C : Type*} [DecidableEq C]
    (colour : D → C) (E : Finset D) (P : Finset C) :
    (∑ j ∈ P, (((E.filter (fun d => colour d = j)).card):ℝ)) =
      ((E.filter (fun d => colour d ∈ P)).card:ℝ) := by
  exact_mod_cast sum_card_fiberwise_eq_card_filter E P colour

/-- Properness makes the core endpoint witness injective within a
color class of either correction family. -/
theorem exterior_family_colour_count_le_core_coverage
    {V : Type*} [Fintype V] [DecidableEq V] (M : MultiGraph V) {k : ℕ}
    (colour : Copies M → Fin k) (core : Finset V) (E : Finset (Copies M)) (j : Fin k)
    (hProper : ∀ v i d e, v ∈ d.1 → v ∈ e.1 → colour d = i → colour e = i → d = e)
    (hCore : ∀ d ∈ E, ∃ v ∈ core, v ∈ d.1) :
    (E.filter (fun d => colour d = j)).card ≤
      (core.filter (fun v => ∃ d : Copies M, v ∈ d.1 ∧ colour d = j)).card := by
  let F := E.filter (fun d => colour d = j)
  let C := core.filter (fun v => ∃ d : Copies M, v ∈ d.1 ∧ colour d = j)
  let rep (d : F) := Classical.choose (hCore d.1 (mem_filter.mp d.2).1)
  have hRep (d : F) : rep d ∈ core ∧ rep d ∈ d.1.1 :=
    Classical.choose_spec (hCore d.1 (mem_filter.mp d.2).1)
  let f : ↥F → ↥C := fun d =>
    ⟨rep d,mem_filter.mpr ⟨(hRep d).1,d.1,(hRep d).2,(mem_filter.mp d.2).2⟩⟩
  have hInj : Function.Injective f := by
    intro d e he
    have hr : rep d = rep e := congrArg Subtype.val he
    exact Subtype.ext (hProper (rep d) j d.1 e.1 (hRep d).2 (hr.symm ▸ (hRep e).2)
      (mem_filter.mp d.2).2 (mem_filter.mp e.2).2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hInj

end OverfullWork.ChenShan
