module

public import OverfullWork.DirectedRobustShortPaths
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

variable {I : Type*} [Fintype I]

/-- The tail contains the destination, which is omitted from the
intermediate load. In a simple route the tail omits the source. -/
noncomputable def transferIntermediates (dst : I) (tail : List I) : Finset I :=
  tail.toFinset.erase dst

noncomputable def transferIntermediateLoad {q : ℕ} (dst : Fin q → I)
    (tails : Fin q → List I) (i : I) : ℕ :=
  ∑ j, if i ∈ transferIntermediates (dst j) (tails j) then 1 else 0

omit [Fintype I] in
private theorem transferIntermediates_card (y : I) (l : List I) :
    (transferIntermediates y l).card ≤ l.length :=
  (card_erase_le).trans (List.toFinset_card_le l)

private theorem total_intermediate_load {q L : ℕ} (dst : Fin q → I)
    (tails : Fin q → List I) (hLen : ∀ j, (tails j).length ≤ L) :
    (∑ i, transferIntermediateLoad dst tails i) ≤ q*L := by
  unfold transferIntermediateLoad
  rw [sum_comm]
  calc
    _ = ∑ j, (transferIntermediates (dst j) (tails j)).card := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp
    _ ≤ ∑ _j : Fin q, L :=
      sum_le_sum fun j _ => (transferIntermediates_card _ _).trans (hLen j)
    _ = _ := by simp

/-- Route all transfers with bounded intermediate congestion. The
source and destination are exempt from the forbidden set for their
own route, and their separate endpoint loads are not charged here. -/
theorem exists_transfer_paths_with_congestion (D : Digraph I)
    (r r' t z c qMax : ℕ) (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hBudget : z+r' ≤ r)
    (hOut : ∀ i, t+z ≤ outDegree D i) (hIn : ∀ i, t ≤ inDegree D i)
    (hCharge : qMax*(Fintype.card I/r'+3) < c*(z+1)) :
    ∀ (q : ℕ), q ≤ qMax → ∀ (src dst : Fin q → I),
      ∃ tails : Fin q → List I,
        (∀ j, Route D (src j) (dst j) (tails j) ∧
          (src j :: tails j).Nodup ∧ (tails j).length ≤ Fintype.card I/r'+3) ∧
        ∀ i, transferIntermediateLoad dst tails i ≤ c := by
  let L := Fintype.card I/r'+3
  intro q
  induction q with
  | zero =>
    intro _ src dst
    exact ⟨Fin.elim0,fun j => j.elim0,by intro i; simp [transferIntermediateLoad]⟩
  | succ q ih =>
    intro hq src dst
    let src' (j : Fin q) := src j.succ
    let dst' (j : Fin q) := dst j.succ
    obtain ⟨tails,hPaths,hCap⟩ := ih (by omega) src' dst'
    let load := transferIntermediateLoad dst' tails
    let saturated := (univ : Finset I).filter (fun i => c ≤ load i)
    have hSat : c*saturated.card ≤ q*L := by
      calc
        _ = ∑ _i ∈ saturated, c := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ saturated, load i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
        _ ≤ ∑ i, load i := sum_le_sum_of_subset (subset_univ _)
        _ ≤ _ := total_intermediate_load dst' tails (fun j => (hPaths j).2.2)
    have hSize : saturated.card ≤ z := by
      by_contra h
      have hLower := Nat.mul_le_mul_left c (show z+1 ≤ saturated.card by omega)
      have hUpper := Nat.mul_le_mul_right L (show q ≤ qMax by omega)
      exact (Nat.not_le_of_gt hCharge) (hLower.trans (hSat.trans hUpper))
    let x := src 0
    let y := dst 0
    let Z := (saturated.erase x).erase y
    have hZ : Z.card ≤ z := (card_erase_le.trans card_erase_le).trans hSize
    have hx : x ∉ Z := by simp [Z]
    have hy : y ∉ Z := by simp [Z]
    obtain ⟨l,hl,hn,hlen,hAvoid⟩ := DirectedRobustShortPaths.exists_short_path_avoiding
      D Z r r' t hRobust hr' (by omega) x y hx hy (by have := hOut x; omega) (hIn y)
    let all : Fin (q+1) → List I := Fin.cons l tails
    refine ⟨all,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [all,Fin.cons_zero] using And.intro hl (And.intro hn hlen)
      · simpa only [all,Fin.cons_succ,src',dst'] using hPaths k
    · intro i
      have hEq : transferIntermediateLoad dst all i =
          (if i ∈ transferIntermediates y l then 1 else 0)+load i := by
        simp only [transferIntermediateLoad,Fin.sum_univ_succ,all,Fin.cons_zero,Fin.cons_succ,
          dst',load,y]
      rw [hEq]
      split_ifs with hi
      · have hyi : i ≠ y := (mem_erase.mp hi).1
        have hil : i ∈ l := List.mem_toFinset.mp (mem_erase.mp hi).2
        have hix : i ≠ x := by rintro rfl; exact (List.nodup_cons.mp hn).1 hil
        have hNot := hAvoid i (List.mem_cons_of_mem _ hil)
        have hLess : load i < c := by
          by_contra h
          exact hNot (mem_erase.mpr ⟨hyi,mem_erase.mpr ⟨hix,mem_filter.mpr
            ⟨mem_univ _,Nat.le_of_not_gt h⟩⟩⟩)
        omega
      · simpa only [zero_add] using hCap i


/-- Each request sends a vertex at every departure on its simple path.
If a final move to a sibling subcluster is needed, its source is the
last index of the path and is counted once. -/
def transferDeparts {q : ℕ} (src dst : Fin q → I) (tails : Fin q → List I)
    (localMove : Fin q → Bool) (j : Fin q) (i : I) : Prop :=
  i ∈ (src j :: tails j).toFinset.erase (dst j) ∨ (i = dst j ∧ localMove j = true)

noncomputable def transferDepartureCount {q : ℕ} (src dst : Fin q → I) (tails : Fin q → List I)
    (localMove : Fin q → Bool) (i : I) : ℕ :=
  ((univ : Finset (Fin q)).filter (fun j => transferDeparts src dst tails localMove j i)).card

omit [Fintype I] in
/-- The outgoing load for actual moves is the intermediate load plus
the budgets for initial surpluses and final sibling moves. -/
theorem transfer_departure_count_le {q : ℕ} (src dst : Fin q → I) (tails : Fin q → List I)
    (localMove : Fin q → Bool) (i : I) :
    transferDepartureCount src dst tails localMove i ≤
      transferIntermediateLoad dst tails i +
      ((univ : Finset (Fin q)).filter (fun j => src j = i)).card +
      ((univ : Finset (Fin q)).filter (fun j => dst j = i ∧ localMove j = true)).card := by
  have hSub :
      (univ.filter (fun j => transferDeparts src dst tails localMove j i)) ⊆
        (univ.filter (fun j => i ∈ transferIntermediates (dst j) (tails j))) ∪
        (univ.filter (fun j => src j = i)) ∪
        (univ.filter (fun j => dst j = i ∧ localMove j = true)) := by
    intro j hj
    rcases (mem_filter.mp hj).2 with h | ⟨he,hLocal⟩
    · obtain ⟨hne,hm⟩ := mem_erase.mp h
      rcases List.mem_cons.mp (List.mem_toFinset.mp hm) with he | hi
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he.symm⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
          mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hi⟩⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he.symm,hLocal⟩)
  have hSum : (univ.filter (fun j => i ∈ transferIntermediates (dst j) (tails j))).card =
      transferIntermediateLoad dst tails i := by
    rw [transferIntermediateLoad,← sum_filter]
    simp
  have h₁ := (card_le_card hSub).trans (card_union_le _ _)
  have h₂ := card_union_le
    (univ.filter (fun j => i ∈ transferIntermediates (dst j) (tails j)))
    (univ.filter (fun j => src j = i))
  rw [hSum] at h₂
  exact h₁.trans (Nat.add_le_add_right h₂ _)

/-- Route and charge departures in a single schedule. The budgets
`a` and `b` correspond to surplus starts and final moves into
sibling subclusters. -/
theorem exists_transfer_schedule_with_bounded_departures (D : Digraph I)
    (r r' t z c q a b : ℕ) (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hBudget : z+r' ≤ r)
    (hOut : ∀ i, t+z ≤ outDegree D i) (hIn : ∀ i, t ≤ inDegree D i)
    (hCharge : q*(Fintype.card I/r'+3) < c*(z+1))
    (src dst : Fin q → I) (localMove : Fin q → Bool)
    (hSrc : ∀ i, ((univ : Finset (Fin q)).filter (fun j => src j = i)).card ≤ a)
    (hDst : ∀ i, ((univ : Finset (Fin q)).filter (fun j => dst j = i ∧ localMove j = true)).card ≤ b) :
    ∃ tails : Fin q → List I,
      (∀ j, Route D (src j) (dst j) (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ Fintype.card I/r'+3) ∧
      ∀ i, transferDepartureCount src dst tails localMove i ≤ c+a+b := by
  obtain ⟨tails,hPaths,hCong⟩ := exists_transfer_paths_with_congestion D r r' t z c q
    hRobust hr' hBudget hOut hIn hCharge q le_rfl src dst
  exact ⟨tails,hPaths,fun i => (transfer_departure_count_le src dst tails localMove i).trans
    (Nat.add_le_add (Nat.add_le_add (hCong i) (hSrc i)) (hDst i))⟩

end OverfullWork.ChenShan
