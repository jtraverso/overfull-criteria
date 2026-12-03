module

public import OverfullWork.ChenShanBoundarySelectedColors

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Fill the missed unpaired vertices of the distinguished pattern
using its reserved bundle copies. The new endpoints are fresh in each
color, and different requests at one exceptional vertex use distinct
copies. -/
theorem exists_distinguished_boundary_bundle_assignments {C : Type*}
    (G : MultiGraph V) (A B : Finset V)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (selected : Finset C) (F : C → Finset (Copies G)) (t a r₀ : ℕ)
    (hZ : ((A ∪ B)ᶜ : Finset V).card ≤ t)
    (hSmall : ∀ c, (boundaryColorVertices G (F c)).card ≤ 16)
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a)
    (hReserve : ∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card)
    (hBudget : selected.card + (t + 16) * a ≤ r₀) :
    let Z := (A ∪ B)ᶜ
    let unpaired := (univ : Finset ↥Z).filter (fun z => ¬ ∃ e ∈ p.internalPairs, z ∈ e.val)
    let requests (z : ↥Z) := selected.filter (fun c => z.val ∉ boundaryColorVertices G (F c))
    let copies (z : ↥Z) := boundaryResourceCopies G A B (.inr (z,p.assignedSecond z))
    ∃ assign : ∀ z : ↥unpaired, ↥(requests z.val) ↪ ↥(copies z.val),
      (∀ z c, boundaryCoreEndpoint G A B (assign z c).val ∉ boundaryColorVertices G (F c.val)) ∧
      (∀ (z w : ↥unpaired) (c : ↥(requests z.val)) (c' : ↥(requests w.val)),
        z ≠ w → c.val = c'.val →
          boundaryCoreEndpoint G A B (assign z c).val ≠ boundaryCoreEndpoint G A B (assign w c').val) ∧
      ∀ z c, Incident (ends G) (assign z c).val z.val.val := by
  intro Z unpaired requests copies
  have hOccupied (c : C) :
      (boundaryColorVertices G (F c)).card + (unpaired.filter (fun j => c ∈ requests j)).card ≤ t + 16 := by
    have hReq : (unpaired.filter (fun j => c ∈ requests j)).card ≤ t :=
      (card_le_univ _).trans (by rw [Fintype.card_coe]; exact hZ)
    have := hSmall c
    omega
  obtain ⟨assign,hFresh,hSeparate⟩ := exists_boundary_reserved_bundle_schedule unpaired selected
    requests copies (boundaryCoreEndpoint G A B) (fun c => boundaryColorVertices G (F c))
    (t+16) a r₀ hOccupied
    (fun z _ v => boundary_bundle_endpoint_count G A B a z (p.assignedSecond z) v
      (hOutside (p.assignedSecond z)))
    (fun _ _ => filter_subset _ _)
    (fun z hz => hReserve _ ((boundary_resource_uses_bundle p z (p.assignedSecond z)).mpr
      ⟨(mem_filter.mp hz).2,rfl⟩)) hBudget
  refine ⟨assign,hFresh,hSeparate,?_⟩
  intro z c
  obtain ⟨_,he | he⟩ := boundary_bundle_copy_shape G A B z.val (p.assignedSecond z.val)
    (assign z c).val (assign z c).property
  · exact Or.inl (congrArg Prod.fst he)
  · exact Or.inr (congrArg Prod.snd he)

end OverfullWork.ChenShan
