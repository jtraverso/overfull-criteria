module

public import OverfullWork.AlignedInternal
public import OverfullWork.MissingPairs

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset SimpleGraph
open scoped Classical

/-- At the odd-set edge capacity, every color misses exactly one
vertex. The ambient vertices outside the set have degree zero. -/
theorem each_colour_misses_one_of_odd_capacity {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k) (S : Finset V)
    (hOdd : Odd S.card) (hSupport : ∀ v ∉ S, M.degree v = 0)
    (hSize : M.edgeCount = k*(S.card/2)) :
    ∀ i : Fin k, (C.missingSet S i).card = 1 := by
  have hSum (i : Fin k) : (∑ v ∈ S, (C.colourGraph i).degree v) = 2*C.colourMass i := by
    rw [sum_subset (subset_univ S) (fun v _ hv => Nat.eq_zero_of_le_zero
      ((C.incidence_le_degree v i).trans_eq (hSupport v hv)))]
    exact (C.colourGraph i).sum_degrees_eq_twice_edgeCount
  have hCapacity (i : Fin k) : C.colourMass i ≤ S.card/2 := by
    have h := C.missing_card_add_degree_sum S i
    rw [hSum] at h
    omega
  have hTotal : (∑ i : Fin k, C.colourMass i) = ∑ _i : Fin k, S.card/2 := by
    rw [C.sum_colourMass,hSize]
    simp [Nat.mul_comm]
  have hMass : ∀ i : Fin k, C.colourMass i = S.card/2 :=
    fun i => (sum_eq_sum_iff_of_le (fun j _ => hCapacity j)).mp hTotal i (mem_univ _)
  intro i
  have h := C.missing_card_add_degree_sum S i
  rw [hSum,hMass] at h
  obtain ⟨n,hn⟩ := hOdd
  omega

end OverfullWork.ChenShan.PetersenSharpness
