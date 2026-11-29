module

public import OverfullWork.ChenShanBiUniversalWalkPadding
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset DirectedRobustExpansion
open scoped Classical

variable {I : Type*}

abbrev ChordPositions (tail : I → List I) := Σ j, Fin (tail j).length

/-- The route graph shifts sources by one step of the Hamilton cycle.
The chord occurrences are kept separate even when their endpoints agree. -/
def chordSource (s : Equiv.Perm I) (tail : I → List I) (e : ChordPositions tail) : I :=
  s.symm ((e.1 :: tail e.1)[e.2.val]'(Nat.lt_succ_of_lt e.2.isLt))

def chordTarget (tail : I → List I) (e : ChordPositions tail) : I :=
  (tail e.1)[e.2.val]

variable [Fintype I]

private theorem count_chord_part (tail : I → List I) (p : I → Bool)
    (f : ∀ j, Fin (tail j).length → I) (b : Bool) (x : I) :
    partDegree (fun e : ChordPositions tail => f e.1 e.2) (fun e => p e.1) b x =
      ∑ j : I, if p j = b then (∑ k : Fin (tail j).length, if f j k = x then 1 else 0) else 0 := by
  unfold partDegree
  rw [card_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  change (∑ k : Fin (tail j).length, if p j = b ∧ f j k = x then 1 else 0) = _
  by_cases h : p j = b <;> simp [h]

theorem out_chord_part (s : Equiv.Perm I) (tail : I → List I) (p : I → Bool)
    (b : Bool) (x : I) :
    partDegree (chordSource s tail) (fun e => p e.1) b x =
      ∑ j : I, if p j = b then (chordSources s j (tail j)).count x else 0 := by
  rw [count_chord_part tail p (fun j k => chordSource s tail ⟨j,k⟩)]
  apply sum_congr rfl
  intro j _
  congr 1
  rw [← sum_positions_eq_count]
  let e := finCongr (chordSources_length s j (tail j)).symm
  apply Fintype.sum_equiv e
  intro k
  simp only [e,chordSources,List.getElem_map,List.getElem_dropLast]
  rfl

theorem in_chord_part (tail : I → List I) (p : I → Bool) (b : Bool) (x : I) :
    partDegree (chordTarget tail) (fun e => p e.1) b x =
      ∑ j : I, if p j = b then (tail j).count x else 0 := by
  rw [count_chord_part tail p (fun j k => chordTarget tail ⟨j,k⟩)]
  exact sum_congr rfl (fun j _ => by rw [← sum_positions_eq_count (tail j) x]; rfl)

/-- Routes join each cluster to its successor on the same side. In each
family the demand endpoints cancel because this successor preserves the
family and permutes the clusters. -/
theorem shifted_balance_of_chord_routes (s t : Equiv.Perm I)
    (tail : I → List I) (p : I → Bool) (hp : ∀ j, p (t j) = p j)
    (hEnd : ∀ j, (j :: tail j).getLast? = some (t j)) (b : Bool) (x : I) :
    partDegree (chordSource s tail) (fun e => p e.1) b x =
      partDegree (chordTarget tail) (fun e => p e.1) b (s x) := by
  rw [out_chord_part, in_chord_part]
  have hBalance (j : I) :
      (if p j = b then (chordSources s j (tail j)).count x else 0) +
        (if p j = b ∧ t j = s x then (1 : ℕ) else 0) =
      (if p j = b then (tail j).count (s x) else 0) +
        (if p j = b ∧ j = s x then (1 : ℕ) else 0) := by
    by_cases hb : p j = b
    · simpa [hb] using chord_count_balance s j (t j) x (tail j) (hEnd j)
    · simp [hb]
  have hSum := sum_congr (s₁ := (univ : Finset I)) rfl (fun j _ => hBalance j)
  rw [sum_add_distrib,sum_add_distrib] at hSum
  have hEndpoints :
      (∑ j : I, if p j = b ∧ t j = s x then (1 : ℕ) else 0) =
      ∑ j : I, if p j = b ∧ j = s x then (1 : ℕ) else 0 := by
    symm
    apply Fintype.sum_equiv t.symm
    intro j
    rw [t.apply_symm_apply]
    rw [← hp (t.symm j), t.apply_symm_apply]
  rw [hEndpoints] at hSum
  exact Nat.add_right_cancel hSum

/-- Assemble the two families from routed demands, keeping every chord
occurrence with its family. The parameter is twice the prescribed part degree. -/
theorem exists_walk_of_bi_chord_routes (R : Digraph I) (s : Equiv.Perm I) (root : I)
    (L : ℕ) (tail : I → List I) (p : I → Bool) (hp : ∀ j, p (s (s j)) = p j)
    (hs : ∀ x, R.Adj x (s x)) (hCycle : ∀ x, s.SameCycle root x)
    (hRoute : ∀ j, DirectedListRoutes.Route (reindexSources R s.symm) j (s (s j)) (tail j))
    (hCap : ∀ b x, (∑ j : I, if p j = b then (chordSources s j (tail j)).count x else 0) < L) :
    ∃ (n : Bool → I → ℕ),
      let E := (Bool × I) ⊕ (ChordPositions tail ⊕ Padding n)
      ∃ (a b : E → I) (part : E → Bool) (ρ : Equiv.Perm E),
        (∀ e, ρ.SameCycle (Sum.inl (false,root)) e) ∧
        (∀ e, a (ρ e) = b e ∧ R.Adj (a e) (b e)) ∧
        (∀ e : ChordPositions tail, a (Sum.inr (Sum.inl e)) = chordSource s tail e ∧
          b (Sum.inr (Sum.inl e)) = chordTarget tail e ∧ part (Sum.inr (Sum.inl e)) = p e.1) ∧
        (∀ e, (¬ ∃ c : ChordPositions tail, Sum.inr (Sum.inl c) = e) → b e = s (a e)) ∧
        ∀ bit x, partDegree a part bit x = L ∧ partDegree b part bit x = L := by
  apply exists_walk_of_shifted_chord_balance R s root L
    (chordSource s tail) (chordTarget tail) (fun e => p e.1) hs hCycle
  · intro e
    exact List.isChain_iff_getElem.mp (hRoute e.1).1 e.2.val (by
      simpa only [List.length_cons,Nat.add_lt_add_iff_right] using e.2.isLt)
  · exact shifted_balance_of_chord_routes s (s.trans s) tail p hp (fun j => (hRoute j).2)
  · intro b x
    rw [out_chord_part]
    exact hCap b x

end OverfullWork.ChenShan.BiUniversalWalkPadding
