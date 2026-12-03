module

public import OverfullWork.ChenShanBoundaryConcreteCuts
public import OverfullWork.ChenShanBoundaryCoreCompletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]
noncomputable local instance boundaryCompletionInputCopyDecidableEq (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

/-- Every exceptional vertex is covered by the realized exterior
matching, through its exceptional pair or through its assigned core. -/
theorem concrete_boundary_matching_covers_exception (G : MultiGraph V) (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (F : Finset (Copies G))
    (hCount : ∀ j, (F ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j P = true then 1 else 0)
    (z : ↥((A ∪ B)ᶜ : Finset V)) :
    ∃ e ∈ F, Incident (ends G) e z.val := by
  have hCopy (j) (hj : boundaryResourceUsed j P = true) :
      ∃ e ∈ F, e ∈ boundaryResourceCopies G A B j := by
    have h := hCount j
    rw [ite_eq_left hj] at h
    obtain ⟨e,he⟩ := card_pos.mp (h.symm ▸ Nat.zero_lt_one : 0 < (F ∩ boundaryResourceCopies G A B j).card)
    exact ⟨e,(mem_inter.mp he).1,(mem_inter.mp he).2⟩
  by_cases hPair : ∃ p ∈ P.internalPairs, z ∈ p.val
  · obtain ⟨p,hp,hz⟩ := hPair
    obtain ⟨e,he,he'⟩ := hCopy (.inl (some p)) ((boundary_resource_uses_pair P p).mpr hp)
    have heq : e.1 = Sym2.map Subtype.val p.val := mem_singleton.mp (mem_filter.mp he').2
    refine ⟨e,he,(incident_iff G e z.val).mpr ?_⟩
    rw [heq]
    exact Sym2.mem_map.mpr ⟨z,hz,rfl⟩
  · let b := P.assignedSecond z
    obtain ⟨e,he,he'⟩ := hCopy (.inr (z,b)) ((boundary_resource_uses_bundle P z b).mpr ⟨hPair,rfl⟩)
    refine ⟨e,he,?_⟩
    rcases (boundary_bundle_copy_shape G A B z b e he').2 with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd h)

/-- The aggregate omission budget in a core is bounded by its original
exterior incidence, since each omitted color consumes a different copy. -/
theorem concrete_boundary_core_covered_load {C : Type*} [Fintype C]
    (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B) (d : Bool)
    (F : C → Finset (Copies G))
    (hSub : ∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c'))
    (v : V) (hv : v ∈ (if d then B else A)) :
    (univ.filter (fun c => ∃ e ∈ F c, Incident (ends G) e v)).card ≤
      crossingIncidence G (if d then B else A) v := by
  let S := if d then B else A
  let crossing := crossingCopies (ends G) univ S
  let F' (c : C) := F c ∩ crossing
  have hMem (c : C) (e : Copies G) (he : e ∈ F c) (hInc : Incident (ends G) e v) : e ∈ F' c := by
    obtain ⟨j,hj⟩ := hSub c e he
    have h := boundary_resource_copy_avoids_core_interiors G A B hAB j e hj
    have hNo : ¬ ((ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) := by
      cases d
      · exact h.1
      · exact h.2
    refine mem_inter.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases hInc with h₁ | h₂
    · have h₁' : (ends G e).1 ∈ S := h₁.symm ▸ hv
      exact Or.inl ⟨h₁',fun h₂' => hNo ⟨h₁',h₂'⟩⟩
    · have h₂' : (ends G e).2 ∈ S := h₂.symm ▸ hv
      exact Or.inr ⟨h₂',fun h₁' => hNo ⟨h₁',h₂'⟩⟩
  have hFilter : (univ.filter fun c => ∃ e ∈ F c, Incident (ends G) e v) ⊆
      (univ.filter fun c => (quotientIncidences (ends G) (F' c) v).Nonempty) := by
    intro c hc
    obtain ⟨e,he,hi⟩ := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨hMem c e he hi,hi⟩⟩
  have hLoad := boundary_matching_vertex_load univ F' crossing (ends G) v
    (fun _ _ => inter_subset_right)
    (fun c _ c' _ h => disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left (hDis c c' h)))
  exact (card_le_card hFilter).trans (hLoad.trans_eq (original_cut_incidence_copy_card G S v))

/-- Read the covered set of an exterior color inside the vertex type
of its ordinary core. -/
noncomputable def concreteBoundaryCoreCovered (G : MultiGraph V) (S : Finset V)
    (F : Finset (Copies G)) : Finset ↥S :=
  univ.filter (fun v => ∃ e ∈ F, Incident (ends G) e v.val)

omit [Fintype V] in
theorem concrete_boundary_core_covered_card (G : MultiGraph V) (S : Finset V)
    (F : Finset (Copies G)) :
    (concreteBoundaryCoreCovered G S F).card =
      (S.filter (fun v => ∃ e ∈ F, Incident (ends G) e v)).card := by
  apply card_bij (fun v _ => v.val)
  · intro v hv
    exact mem_filter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
  · intro v _ w _ h
    exact Subtype.ext h
  · intro v hv
    obtain ⟨hvS,hvF⟩ := mem_filter.mp hv
    exact ⟨⟨v,hvS⟩,mem_filter.mpr ⟨mem_univ _,hvF⟩,rfl⟩

theorem boundary_even_card_transport {W : Type*} {I J : Fintype W}
    (h : Even (@Fintype.card W I)) : Even (@Fintype.card W J) :=
  (@Fintype.card_congr W W I J (Equiv.refl W)) ▸ h

set_option maxHeartbeats 400000 in
/-- The exterior matchings give the size, parity and load hypotheses
for Lemma 3.22, with one omission request per selected color. -/
theorem concrete_boundary_core_completion_input {C I : Type*} [Fintype C]
    (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B) (d : Bool)
    (M : I → SimpleGraph V) (hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
    (F : C → Finset (Copies G)) (pattern : C → BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (hRealized : ∀ c, ∃ i, boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ = pattern c)
    (hSub : ∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j)
    (hCount : ∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
      if boundaryResourceUsed j (pattern c) = true then 1 else 0)
    (hMatch : ∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c')) :
    let S := if d then B else A
    let covered (c : C) := concreteBoundaryCoreCovered G S (F c)
    (∀ c, (covered c).card ≤ ((A ∪ B)ᶜ : Finset V).card + 1 ∧
      Even (Fintype.card ↥((covered c : Set ↥S)ᶜ))) ∧
    (∀ v : ↥S, (univ.filter (fun c => v ∈ covered c)).card ≤ crossingIncidence G S v.val) := by
  intro S covered
  constructor
  · intro c
    obtain ⟨i,hi⟩ := hRealized c
    have hc := concrete_boundary_matching_core_covered G A B hAB d (M i) (hPerfect i)
      (F c) (hSub c) (by rw [hi]; exact hCount c) (hMatch c)
    have hEq := concrete_boundary_core_covered_card G S (F c)
    change (covered c).card = _ at hEq
    refine ⟨hEq.trans_le hc.1,?_⟩
    have hParity : (covered c).card % 2 = Fintype.card ↥S % 2 := by
      rw [hEq,Fintype.card_coe]
      exact hc.2
    exact boundary_even_card_transport (even_uncovered_of_covered_parity (covered c) hParity)
  · intro v
    have hEq : (univ.filter (fun c => v ∈ covered c)) =
        univ.filter (fun c => ∃ e ∈ F c, Incident (ends G) e v.val) := by
      ext c
      simp only [covered,concreteBoundaryCoreCovered,mem_filter,mem_univ,true_and]
    rw [hEq]
    exact concrete_boundary_core_covered_load G A B hAB d F hSub hDis v.val v.property

end OverfullWork.ChenShan
