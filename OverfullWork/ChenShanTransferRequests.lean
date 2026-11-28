module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {I : Type*} [Fintype I]

private theorem transfer_fibre_count {J : Type*} [Fintype J] {q : ℕ} (n : J → ℕ)
    (e : Fin q ≃ (Σ j, Fin (n j))) (j : J) :
    (univ.filter (fun l => (e l).1 = j)).card = n j := by
  let f : Fin (n j) ↪ Fin q :=
    ⟨fun k => e.symm ⟨j,k⟩,fun a b h => by
      have h' := e.symm.injective h
      simpa using h'⟩
  have he : (univ.filter (fun l => (e l).1 = j)) = univ.map f := by
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hl
      cases hv : e l with
      | mk i k =>
        rw [hv] at hl
        change i = j at hl
        subst i
        exact ⟨k,e.injective ((e.apply_symm_apply _).trans hv.symm)⟩
    · rintro ⟨k,rfl⟩
      change (e (e.symm ⟨j,k⟩)).1 = j
      simp
  rw [he,card_map,card_univ,Fintype.card_fin]

/-- Pair all surplus slots with all deficit slots, with the exact
multiplicity at both endpoints. -/
theorem exists_transfer_requests {K : Type*} [Fintype K]
    (s : I → ℕ) (d : K → ℕ) (hBalance : (∑ i, s i) = ∑ k, d k) :
    ∃ (src : Fin (∑ i, s i) → I) (dst : Fin (∑ i, s i) → K),
      (∀ i, (univ.filter (fun j => src j = i)).card = s i) ∧
      (∀ k, (univ.filter (fun j => dst j = k)).card = d k) := by
  let eS : Fin (∑ i, s i) ≃ (Σ i, Fin (s i)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eD : Fin (∑ i, s i) ≃ (Σ k, Fin (d k)) :=
    (Fintype.equivFinOfCardEq (by simpa using hBalance.symm)).symm
  exact ⟨fun j => (eS j).1,fun j => (eD j).1,transfer_fibre_count s eS,transfer_fibre_count d eD⟩

/-- The provisional assignment puts `added i` extra vertices in
subcluster zero of index `i`. Compute the surplus there and the
deficits in the three subclusters of each index. -/
theorem three_cell_transfer_demands (added : I → ℕ) (u : ℕ)
    (hTotal : (∑ i, added i) = 3*Fintype.card I*u) :
    let surplus (i : I) := added i-u
    let deficit (p : I × Fin 3) := if p.2 = 0 then u-added p.1 else u
    (∑ i, surplus i) = ∑ p, deficit p := by
  intro surplus deficit
  have hLocal (i : I) : surplus i+3*u = added i+∑ k : Fin 3, deficit (i,k) := by
    simp [surplus,deficit,Fin.sum_univ_three]
    omega
  have hSum := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => hLocal i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at hSum
  rw [Fintype.sum_prod_type]
  rw [hTotal] at hSum
  rw [show Fintype.card I*(3*u) = 3*Fintype.card I*u by ring] at hSum
  omega

/-- Produce the actual requests to subclusters, retaining the terminal
subcluster number for the possible extra step at the destination. -/
theorem exists_three_cell_transfer_requests (added : I → ℕ) (u : ℕ)
    (hTotal : (∑ i, added i) = 3*Fintype.card I*u) :
    let q := ∑ i, (added i-u)
    ∃ (src : Fin q → I) (dst : Fin q → I × Fin 3),
      (∀ i, (univ.filter (fun j => src j = i)).card = added i-u) ∧
      (∀ i k, (univ.filter (fun j => dst j = (i,k))).card = if k = 0 then u-added i else u) ∧
      q ≤ 3*Fintype.card I*u := by
  intro q
  obtain ⟨src,dst,hSrc,hDst⟩ := exists_transfer_requests
    (fun i => added i-u) (fun p : I × Fin 3 => if p.2 = 0 then u-added p.1 else u)
    (three_cell_transfer_demands added u hTotal)
  refine ⟨src,dst,hSrc,fun i k => ?_,?_⟩
  · have h := hDst (i,k)
    convert h using 1
    congr 1
    ext j
    simp only [mem_filter]
  · exact (sum_le_sum fun i _ => Nat.sub_le (added i) u).trans_eq hTotal


omit [Fintype I] in
/-- The two sibling deficits contribute exactly `2*u` terminal
departures at each index. Requests ending at subcluster zero
need no such departure. -/
theorem three_cell_terminal_departures {q : ℕ} (dst : Fin q → I × Fin 3)
    (i : I) (u : ℕ)
    (hDst : ∀ k, k ≠ (0:Fin 3) → (univ.filter (fun j => dst j = (i,k))).card = u) :
    (univ.filter (fun j => (dst j).1 = i ∧ (dst j).2 ≠ 0)).card = 2*u := by
  let A : Finset (Fin q) := univ.filter (fun j => dst j = (i,1))
  let B : Finset (Fin q) := univ.filter (fun j => dst j = (i,2))
  have hDis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    exact (by decide : (1:Fin 3) ≠ 2) (congrArg Prod.snd h)
  have hEq : (univ.filter (fun j => (dst j).1 = i ∧ (dst j).2 ≠ 0)) = A ∪ B := by
    ext j
    simp only [A,B,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨h1,h2⟩
      have casesNonzero : ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = 2 := by decide
      have hk := casesNonzero (dst j).2 h2
      exact hk.elim (fun h => Or.inl (Prod.ext h1 h)) (fun h => Or.inr (Prod.ext h1 h))
    · intro h
      rcases h with h | h
      · rw [h]; exact ⟨rfl,(by decide : (1:Fin 3) ≠ 0)⟩
      · rw [h]; exact ⟨rfl,(by decide : (2:Fin 3) ≠ 0)⟩
  rw [hEq,card_union_of_disjoint hDis]
  unfold A B
  rw [hDst 1 (by decide),hDst 2 (by decide)]
  omega

end OverfullWork.ChenShan
