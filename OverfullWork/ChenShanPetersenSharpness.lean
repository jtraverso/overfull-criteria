module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset

/-- The indices in each of the two pentagons, and the ends of the five spokes. -/
abbrev Pent := Fin 5

/-- The outer cycle of the Petersen graph uses index step one.
The inner cycle uses index step two. -/
def stepTargets (d : Pent) (L : Finset Pent) : Finset Pent :=
  L.image (· + d)

/-- The two cycle matchings of a Petersen perfect matching cover the
same indices. They each consist of either zero or two cycle edges. -/
theorem petersen_cycle_matching_sizes :
    ∀ L R : Finset Pent, Disjoint L (stepTargets 1 L) → Disjoint R (stepTargets 2 R) →
      L ∪ stepTargets 1 L = R ∪ stepTargets 2 R → L.card + R.card = 0 ∨ L.card + R.card = 4 := by
  decide +kernel

/-- A family of perfect matchings cannot use each of the ten cycle
edges once, regardless of the number of available spoke copies. -/
theorem petersen_no_factor_colours {C : Type*} [Fintype C] (L R : C → Finset Pent)
    (hL : ∀ c, Disjoint (L c) (stepTargets 1 (L c)))
    (hR : ∀ c, Disjoint (R c) (stepTargets 2 (R c)))
    (hCover : ∀ c, L c ∪ stepTargets 1 (L c) = R c ∪ stepTargets 2 (R c))
    (hTotal : (∑ c, ((L c).card + (R c).card)) = 10) : False := by
  have hDiv : 4 ∣ ∑ c, ((L c).card + (R c).card) := by
    apply Finset.dvd_sum
    intro c _
    rcases petersen_cycle_matching_sizes (L c) (R c) (hL c) (hR c) (hCover c) with he | he
    · rw [he]
      exact dvd_zero _
    · rw [he]
  rw [hTotal] at hDiv
  omega

/-- It is enough to know the colors of the two pentagons and
whether a color uses a spoke at each index. At each vertex the
cycle and spoke incidences must account for that color exactly once. -/
theorem petersen_impossible_cycle_colours {C : Type*} [Fintype C] [DecidableEq C]
    (A B : Pent → C) (spoke : Pent → C → Prop)
    (hA : ∀ i c, (A i = c ∨ A (i-1) = c) ↔ ¬ spoke i c)
    (hB : ∀ i c, (B i = c ∨ B (i-2) = c) ↔ ¬ spoke i c)
    (hAProper : ∀ i, A i ≠ A (i-1)) (hBProper : ∀ i, B i ≠ B (i-2)) : False := by
  let L (c : C) := univ.filter (fun i => A i = c)
  let R (c : C) := univ.filter (fun i => B i = c)
  have hTail (f : Pent → C) (c : C) (d i : Pent) :
      i ∈ stepTargets d (univ.filter (fun j => f j = c)) ↔ f (i-d) = c := by
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      have hj' : j = i-d := by rw [← he,add_sub_cancel_right]
      exact hj' ▸ (mem_filter.mp hj).2
    · intro h
      exact mem_image.mpr ⟨i-d,mem_filter.mpr ⟨mem_univ _,h⟩,sub_add_cancel _ _⟩
  have hDisjoint (f : Pent → C) (d : Pent) (hProper : ∀ i, f i ≠ f (i-d)) (c : C) :
      let F := univ.filter (fun j => f j = c)
      Disjoint F (stepTargets d F) := by
    intro F
    exact Finset.disjoint_left.mpr (fun i hi hj => hProper i
      ((mem_filter.mp hi).2.trans ((hTail f c d i).mp hj).symm))
  have hCards (f : Pent → C) : (∑ i : C, (univ.filter (fun j => f j = i)).card) = 5 := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  apply petersen_no_factor_colours L R (hDisjoint A 1 hAProper) (hDisjoint B 2 hBProper)
  · intro c
    ext i
    simp only [mem_union,L,R,hTail,mem_filter,mem_univ,true_and]
    exact (hA i c).trans (hB i c).symm
  · rw [sum_add_distrib,hCards A,hCards B]

/-- Count the edges between a set of indices and its complement on a
pentagon of the given step. -/
def cycleCut (d : Pent) (X : Finset Pent) : ℕ :=
  (univ.filter (fun i : Pent => (i ∈ X ∧ i+d ∉ X) ∨ (i ∉ X ∧ i+d ∈ X))).card

/-- Count spokes whose endpoints belong to different shores of a cut. -/
def spokeCut (X Y : Finset Pent) : ℕ :=
  ((X \ Y) ∪ (Y \ X)).card

/-- Every odd cut of the Petersen skeleton uses at least three edges
and at least one spoke. The finite check ranges over the two subsets
of five indices. -/
theorem petersen_odd_cut :
    ∀ X Y : Finset Pent, (X.card + Y.card) % 2 = 1 →
      3 ≤ cycleCut 1 X + cycleCut 2 Y + spokeCut X Y ∧ 1 ≤ spokeCut X Y := by
  decide +kernel

/-- Adding parallel copies of the spoke matching preserves the
degree lower bound on every odd cut. -/
theorem thickened_petersen_odd_cut (k : ℕ) (hk : 3 ≤ k) (X Y : Finset Pent)
    (hOdd : (X.card + Y.card) % 2 = 1) :
    k ≤ cycleCut 1 X + cycleCut 2 Y + (k-2)*spokeCut X Y := by
  obtain ⟨hCut,hSpoke⟩ := petersen_odd_cut X Y hOdd
  have hAdd : k-3 ≤ (k-3)*spokeCut X Y := by
    simpa only [mul_one] using Nat.mul_le_mul_left (k-3) hSpoke
  have hEq : (k-2)*spokeCut X Y = spokeCut X Y+(k-3)*spokeCut X Y := by
    rw [show k-2 = 1+(k-3) by omega, Nat.add_mul,one_mul]
  omega

end OverfullWork.ChenShan.PetersenSharpness
