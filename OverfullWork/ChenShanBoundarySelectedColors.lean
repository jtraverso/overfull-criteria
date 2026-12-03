module

public import OverfullWork.ChenShanBoundaryDistinguishedCrossing
public import OverfullWork.ChenShanBoundaryPathPartners

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The vertices incident with copies in a given color. -/
noncomputable def boundaryColorVertices (G : MultiGraph V) (F : Finset (Copies G)) : Finset V :=
  F.biUnion (fun e => {(ends G e).1, (ends G e).2})

omit [Fintype V] in
theorem mem_boundaryColorVertices (G : MultiGraph V) (F : Finset (Copies G)) (v : V) :
    v ∈ boundaryColorVertices G F ↔ (quotientIncidences (ends G) F v).Nonempty := by
  constructor
  · intro hv
    obtain ⟨e,he,hend⟩ := mem_biUnion.mp hv
    exact ⟨e,mem_filter.mpr ⟨he,by
      simpa [Incident,eq_comm (a := v)] using hend⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨heF,hend⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨e,heF,by
      simpa [Incident,eq_comm (a := v)] using hend⟩

omit [Fintype V] in
theorem boundaryColorVertices_card_le (G : MultiGraph V) (F : Finset (Copies G)) :
    (boundaryColorVertices G F).card ≤ 2 * F.card := by
  calc
    _ ≤ ∑ e ∈ F, ({(ends G e).1, (ends G e).2} : Finset V).card := card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := sum_le_sum (fun e _ => (card_insert_le _ _).trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

/-- In the odd case, retain every color meeting an exceptional vertex.
Pair each affected non-path color with a different unaffected path
color having disjoint endpoints, and set aside another `r` paths. -/
theorem exists_boundary_selected_colors {Q C : Type*} [Fintype C] [DecidableEq C]
    (P : QuotientParts V Q) (G : MultiGraph V) (F : C → Finset (Copies G))
    (hSub : ∀ c, F c ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! c, e ∈ F c)
    (hSize : ∀ c, (F c).card ≤ 4)
    (Z : Finset V) (paths : Finset C) (a b r : ℕ)
    (hOutside : ∀ v, crossingIncidence G (P.shore {P.part v}) v ≤ a)
    (hExceptional : ∀ v ∈ Z, crossingIncidence G (P.shore {P.part v}) v ≤ b)
    (hRoom : Z.card * b + 8 * a + r < paths.card) :
    let affected := (univ : Finset C).filter (fun c => ∃ v ∈ Z, v ∈ boundaryColorVertices G (F c))
    ∃ (f : C → C) (extra : Finset C),
      Set.InjOn f (affected \ paths) ∧
      (∀ c ∈ affected \ paths, f c ∈ paths \ affected ∧
        Disjoint (boundaryColorVertices G (F c)) (boundaryColorVertices G (F (f c)))) ∧
      extra ⊆ paths \ (affected ∪ (affected \ paths).image f) ∧ extra.card = r ∧
      (affected ∪ extra).card ≤ Z.card * b + r := by
  intro affected
  let used := affected ∩ paths
  let items := affected \ paths
  have hUsed : used ⊆ paths := inter_subset_right
  have hUsedItems : used.card + items.card = affected.card := by
    change (affected ∩ paths).card + (affected \ paths).card = _
    rw [add_comm,card_sdiff_add_card_inter]
  have hAffected : affected.card ≤ Z.card * b := by
    have heq : affected = univ.filter (fun c => ∃ v ∈ Z, ∃ e ∈ F c, Incident (ends G) e v) := by
      ext c
      simp [affected,mem_boundaryColorVertices,quotientIncidences,Finset.nonempty_def]
    rw [heq]
    exact (quotient_matchings_touching_card_le P G F hSub hCover Z).trans
      (by simpa using sum_le_sum hExceptional)
  have hLoads (v : V) : (paths.filter (fun c => v ∈ boundaryColorVertices G (F c))).card ≤ a := by
    simp only [mem_boundaryColorVertices]
    exact (quotient_matching_vertex_load_le P G F hSub hCover paths v).trans (hOutside v)
  obtain ⟨f,extra,hInj,hF,hExtra,hCard⟩ :=
    exists_boundary_path_partners items paths used hUsed (fun c => boundaryColorVertices G (F c))
      (fun c => boundaryColorVertices G (F c)) 8 a r
      (fun c _ => (boundaryColorVertices_card_le G (F c)).trans (by have := hSize c; omega))
      hLoads (by rw [hUsedItems]; omega)
  refine ⟨f,extra,by simpa [items,coe_sdiff] using hInj,?_,?_,hCard,?_⟩
  · intro c hc
    obtain ⟨hf,hDis⟩ := hF c hc
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hf
    exact ⟨mem_sdiff.mpr ⟨hp,fun ha => hn (mem_inter.mpr ⟨ha,hp⟩)⟩,hDis⟩
  · intro c hc
    obtain ⟨hp,hn⟩ := mem_sdiff.mp (hExtra hc)
    refine mem_sdiff.mpr ⟨hp,?_⟩
    rw [mem_union] at hn ⊢
    exact fun h => hn (h.elim (fun ha => Or.inl (mem_inter.mpr ⟨ha,hp⟩)) Or.inr)

  · exact (card_union_le _ _).trans (add_le_add hAffected hCard.le)

/-- Specialize the selection to the residual of the first deletion.
The selected colors fit within the reserve for adding exceptional
edges. The path sets are the actual virtual-edge classes. -/
theorem exists_boundary_odd_color_selection {Q C : Type*} [Fintype C]
    (P : QuotientParts V Q) (G : MultiGraph V) (F : C → Finset (Copies G)) (t : C → ℕ)
    (hSub : ∀ c, F c ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! c, e ∈ F c)
    (hSize : ∀ c, (F c).card ≤ 4)
    (A B : Finset V) (h r₀ a r u : ℕ)
    (hPaths : (univ.filter (fun c => t c = 1)).card = h)
    (hCore : ∀ v ∈ A ∪ B, crossingIncidence G (P.shore {P.part v}) v ≤ a)
    (hExceptional : ∀ v ∈ (A ∪ B)ᶜ, crossingIncidence G (P.shore {P.part v}) v ≤ h - r₀)
    (hRoom : ((A ∪ B)ᶜ : Finset V).card * (h - r₀) + 8 * max a (h - r₀) + r < h)
    (hReserve : ((A ∪ B)ᶜ : Finset V).card * (h - r₀) + r + u * a < r₀) :
    let Z := (A ∪ B)ᶜ
    let paths := (univ : Finset C).filter (fun c => t c = 1)
    let affected := (univ : Finset C).filter (fun c => ∃ v ∈ Z, v ∈ boundaryColorVertices G (F c))
    ∃ (f : C → C) (extra : Finset C),
      Set.InjOn f (affected \ paths) ∧
      (∀ c ∈ affected \ paths, f c ∈ paths \ affected ∧
        Disjoint (boundaryColorVertices G (F c)) (boundaryColorVertices G (F (f c)))) ∧
      extra ⊆ paths \ (affected ∪ (affected \ paths).image f) ∧ extra.card = r ∧
      (affected ∪ extra).card + u * a < r₀ := by
  intro Z paths affected
  have hOutside (v : V) : crossingIncidence G (P.shore {P.part v}) v ≤ max a (h - r₀) := by
    by_cases hv : v ∈ A ∪ B
    · exact (hCore v hv).trans (le_max_left _ _)
    · exact (hExceptional v (mem_compl.mpr hv)).trans (le_max_right _ _)
  obtain ⟨f,extra,hInj,hF,hExtra,hCard,hTotal⟩ :=
    exists_boundary_selected_colors P G F hSub hCover hSize Z paths (max a (h - r₀))
      (h - r₀) r hOutside hExceptional (by rw [show paths.card = h from hPaths]; exact hRoom)
  exact ⟨f,extra,hInj,hF,hExtra,hCard,(Nat.add_le_add_right hTotal _).trans_lt hReserve⟩

omit [Fintype V] in
theorem boundary_color_union_incidence_card {Q : Type*} (G : MultiGraph V)
    {F H : Finset (Copies G)} (hDis : Disjoint F H) (endpoints : Copies G → Q × Q) (q : Q) :
    (quotientIncidences endpoints (F ∪ H) q).card =
      (quotientIncidences endpoints F q).card + (quotientIncidences endpoints H q).card := by
  have hEq : quotientIncidences endpoints (F ∪ H) q =
      quotientIncidences endpoints F q ∪ quotientIncidences endpoints H q := by
    ext e
    simp only [quotientIncidences,mem_filter,mem_union]
    tauto
  rw [hEq,card_union_of_disjoint]
  exact hDis.mono (filter_subset _ _) (filter_subset _ _)

omit [Fintype V] in
/-- Combining a surplus circuit with its chosen path preserves
the matching condition and the parity of the path in each part. -/
theorem boundary_merge_path_matching {Q : Type*} (G : MultiGraph V)
    (F H : Finset (Copies G)) (part : V → Q)
    (hDis : Disjoint (boundaryColorVertices G F) (boundaryColorVertices G H))
    (hF : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1)
    (hH : ∀ v, (quotientIncidences (ends G) H v).card ≤ 1)
    (hSizeF : F.card ≤ 4) (hSizeH : H.card ≤ 4)
    (hEven : ∀ q, (quotientIncidences (fun e => (part (ends G e).1,part (ends G e).2)) F q).card % 2 = 0) :
    let quotientEnds : Copies G → Q × Q := fun e => (part (ends G e).1,part (ends G e).2)
    (∀ v, (quotientIncidences (ends G) (F ∪ H) v).card ≤ 1) ∧
    (boundaryColorVertices G (F ∪ H)).card ≤ 16 ∧
    (∀ q, (quotientIncidences quotientEnds (F ∪ H) q).card % 2 =
       (quotientIncidences quotientEnds H q).card % 2) := by
  intro quotientEnds
  have hDisCopies : Disjoint F H := by
    apply Finset.disjoint_left.mpr
    intro e heF heH
    have hMem (I : Finset (Copies G)) (he : e ∈ I) :
        (ends G e).1 ∈ boundaryColorVertices G I :=
      (mem_boundaryColorVertices G I _).mpr ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
    exact Finset.disjoint_left.mp hDis (hMem F heF) (hMem H heH)
  refine ⟨?_,(boundaryColorVertices_card_le G _).trans ?_,?_⟩
  · intro v
    rw [boundary_color_union_incidence_card G hDisCopies]
    by_cases h : v ∈ boundaryColorVertices G F
    · have hNo := fun hv => Finset.disjoint_left.mp hDis h hv
      rw [mem_boundaryColorVertices] at hNo
      rw [not_nonempty_iff_eq_empty.mp hNo,card_empty,add_zero]
      exact hF v
    · rw [mem_boundaryColorVertices] at h
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_add]
      exact hH v
  · have := card_union_le F H
    omega
  · intro q
    rw [boundary_color_union_incidence_card G hDisCopies,Nat.add_mod]
    have hq : (quotientIncidences quotientEnds F q).card % 2 = 0 := hEven q
    rw [hq,zero_add,Nat.mod_mod]

end OverfullWork.ChenShan
