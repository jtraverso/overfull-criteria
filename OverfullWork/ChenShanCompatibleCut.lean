module

public import OverfullWork.InducedEdgeExchange

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges crossing the cut at one endpoint, counted with multiplicity. -/
def crossingIncidence (M : MultiGraph V) (S : Finset V) (v : V) : ℕ :=
  ∑ w ∈ (if v ∈ S then Sᶜ else S), M.mult s(v,w)

/-- The cut-change formula used in (5.17) and (5.20), written without
subtraction to preserve the integer identity. -/
theorem cut_insert_add_twice_crossing (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k) (S : Finset V) (v : V) (hv : v ∉ S) :
    M.cutSize (insert v S) + 2 * crossingIncidence M S v = k + M.cutSize S := by
  have ho := M.regular_cut_identity hReg S
  have hn := M.regular_cut_identity hReg (insert v S)
  rw [InducedEdgeExchange.twice_internal_insert M S v hv,
    card_insert_of_notMem hv, Nat.mul_add, mul_one] at hn
  rw [show crossingIncidence M S v = ∑ w ∈ S, M.mult s(v,w) by
    simp [crossingIncidence,hv]]
  omega

theorem crossingIncidence_compl (M : MultiGraph V) (S : Finset V) (v : V) :
    crossingIncidence M Sᶜ v = crossingIncidence M S v := by
  by_cases hv : v ∈ S <;> simp [crossingIncidence,hv]

theorem cut_erase_add_twice_crossing (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k) (S : Finset V) (v : V) (hv : v ∈ S) :
    M.cutSize (S.erase v) + 2 * crossingIncidence M S v = k + M.cutSize S := by
  have h := cut_insert_add_twice_crossing M hReg Sᶜ v (by simpa)
  rw [crossingIncidence_compl,M.cutSize_compl,← compl_erase,M.cutSize_compl] at h
  exact h

/-- On an even union of parts, toggling an original endpoint gives an
odd cut. Its lower bound yields admissibility for the original class. -/
theorem twice_crossing_le_cut_of_even (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k)
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (S : Finset V) (hEven : Even S.card) (v : V) :
    2 * crossingIncidence M S v ≤ M.cutSize S := by
  obtain ⟨m,hm⟩ := hEven
  by_cases hv : v ∈ S
  · have ho : Odd (S.erase v).card := by
      have hpos := card_pos.mpr ⟨v,hv⟩
      rw [card_erase_of_mem hv]
      exact ⟨m-1,by omega⟩
    have hl := hOdd _ ho
    have h := cut_erase_add_twice_crossing M hReg S v hv
    omega
  · have ho : Odd (insert v S).card := by
      rw [card_insert_of_notMem hv]
      exact ⟨m,by omega⟩
    have hl := hOdd _ ho
    have h := cut_insert_add_twice_crossing M hReg S v hv
    omega

/-- On an odd union separating the two odd parts, the added virtual
copies increase the cut by the full degree. Any class contributes at
most that degree, including the single class of virtual copies. -/
theorem twice_class_le_augmented_odd_cut (M : MultiGraph V) {k classCount : ℕ}
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (S : Finset V) (hS : Odd S.card) (hClass : classCount ≤ k) :
    2 * classCount ≤ M.cutSize S + k := by
  have hl := hOdd S hS
  omega

end OverfullWork.ChenShan
