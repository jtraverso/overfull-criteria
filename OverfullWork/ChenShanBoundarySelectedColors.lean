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
theorem exists_boundary_selected_colors {Q C : Type*} [Fintype C]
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
      extra ⊆ paths \ (affected ∪ (affected \ paths).image f) ∧ extra.card = r := by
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
  refine ⟨f,extra,by simpa [items,coe_sdiff] using hInj,?_,?_,hCard⟩
  · intro c hc
    obtain ⟨hf,hDis⟩ := hF c hc
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hf
    exact ⟨mem_sdiff.mpr ⟨hp,fun ha => hn (mem_inter.mpr ⟨ha,hp⟩)⟩,hDis⟩
  · intro c hc
    obtain ⟨hp,hn⟩ := mem_sdiff.mp (hExtra hc)
    refine mem_sdiff.mpr ⟨hp,?_⟩
    rw [mem_union] at hn ⊢
    exact fun h => hn (h.elim (fun ha => Or.inl (mem_inter.mpr ⟨ha,hp⟩)) Or.inr)

end OverfullWork.ChenShan
