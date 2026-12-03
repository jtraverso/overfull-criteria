module

public import OverfullWork.ChenShanFanZhangCatalogueReduction
public import OverfullWork.ChenShanFanZhangLayoutTable
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

/-- Representatives obtained by fixing vertex zero and permuting the other three. -/
def rootedLayoutTable : List Endpoints := [
  layoutFromCounts 4 2 0 2 0 0,
  layoutFromCounts 4 2 0 0 2 0,
  layoutFromCounts 4 1 1 2 0 1,
  layoutFromCounts 3 3 0 3 0 0,
  layoutFromCounts 3 3 0 2 1 1,
  layoutFromCounts 3 3 0 1 2 0,
  layoutFromCounts 3 3 0 0 3 1,
  layoutFromCounts 3 2 1 3 0 1,
  layoutFromCounts 3 2 1 2 1 0,
  layoutFromCounts 3 2 1 2 1 2,
  layoutFromCounts 3 2 1 1 2 1,
  layoutFromCounts 3 2 1 1 0 3,
  layoutFromCounts 3 2 1 0 3 0,
  layoutFromCounts 2 3 1 0 2 3,
  layoutFromCounts 3 2 1 0 1 4,
  layoutFromCounts 2 2 2 4 0 0,
  layoutFromCounts 2 2 2 3 1 1,
  layoutFromCounts 2 2 2 2 2 0]

private def rootedPermutations : List (Equiv.Perm (Fin 4)) :=
  [Equiv.refl _, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
    (Equiv.swap 1 2).trans (Equiv.swap 2 3), (Equiv.swap 2 3).trans (Equiv.swap 1 2)]

private def covered (P : Endpoints) : Bool :=
  rootedPermutations.any (fun σ => decide (σ 0 = 0 ∧ renameLayout σ P ∈ rootedLayoutTable))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 15000000

private theorem covered_at (i : Fin layoutTable.length) : covered (layoutTable.get i) = true := by
  change Fin 93 at i
  fin_cases i <;> decide_cbv

/-- Every normalized layout has a representative and a verified
root-preserving permutation. -/
theorem exists_rooted_layout_representative (P : Endpoints) (hP : P ∈ layoutsForScan) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ renameLayout σ P ∈ rootedLayoutTable := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_layoutTable_of_mem_layoutsForScan hP)
  obtain ⟨σ,_,hσ⟩ := List.any_eq_true.mp (covered_at i)
  exact ⟨σ,of_decide_eq_true hσ⟩

theorem rootedLayoutTable_length : rootedLayoutTable.length = 18 := rfl

end OverfullWork.ChenShan.ThreeClassCertificate
