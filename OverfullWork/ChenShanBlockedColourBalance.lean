module

public import OverfullWork.WeightedComponentSwap
public import OverfullWork.EquitableRecolouring

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {M : MultiGraph V} {k : ℕ}

/-- A set of vertices where each internal color is already used by
the fixed exterior coloring. -/
def AvoidsColourBlocks (C : M.EdgeColoring k) (blocked : Fin k → Finset V) : Prop :=
  ∀ i v, v ∈ blocked i → (C.colourGraph i).degree v = 0

private theorem positive_component_saturates_larger_colour (C : M.EdgeColoring k)
    (a b : Fin k) (z : (C.twoColourGraph a b).ConnectedComponent)
    (hGap : (C.colourGraph a).edgesWithin (C.componentSet a b z) =
      (C.colourGraph b).edgesWithin (C.componentSet a b z) + 1) :
    ∀ v ∈ C.componentSet a b z, (C.colourGraph a).degree v = 1 := by
  let S := C.componentSet a b z
  have hCut : (C.colourGraph a).cutSize S = 0 := by
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    change C.col s(u,v) a = 0
    by_contra hn
    have hPos : 0 < C.col s(u,v) a+C.col s(u,v) b := by omega
    exact (mem_compl.mp hv) ((C.component_closed a b z u v hPos).mp hu)
  have hDegree : (∑ v ∈ S, (C.colourGraph a).degree v) =
      2*(C.colourGraph a).edgesWithin S := by
    rw [(C.colourGraph a).sum_degree_eq_internal_add_cut,twiceInternal_eq,hCut,add_zero]
  have hCard := C.component_size_bound a b z
  change S.card ≤ (C.colourGraph a).edgesWithin S+(C.colourGraph b).edgesWithin S+1 at hCard
  change (C.colourGraph a).edgesWithin S = (C.colourGraph b).edgesWithin S+1 at hGap
  have hBounds : ∀ v ∈ S, (C.colourGraph a).degree v ≤ (1:ℕ) := fun v _ => C.colourGraph_degree_le_one a v
  have hSum : (∑ v ∈ S, (C.colourGraph a).degree v) = ∑ _v ∈ S, (1:ℕ) := by
    apply le_antisymm (sum_le_sum hBounds)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one]
    omega
  exact (sum_eq_sum_iff_of_le hBounds).mp hSum

private theorem exists_unblocked_positive_component (C : M.EdgeColoring k)
    (a b : Fin k) (T : Finset V) (hGap : C.colourMass b + T.card < C.colourMass a) :
    ∃ z : (C.twoColourGraph a b).ConnectedComponent,
      (C.colourGraph a).edgesWithin (C.componentSet a b z) =
        (C.colourGraph b).edgesWithin (C.componentSet a b z) + 1 ∧
      Disjoint (C.componentSet a b z) T := by
  let μ (i : Fin k) (z : (C.twoColourGraph a b).ConnectedComponent) :=
    (C.colourGraph i).edgesWithin (C.componentSet a b z)
  let P := univ.filter (fun z => μ a z = μ b z + 1)
  have hPos : T.card < P.card := by
    have hMass (z : (C.twoColourGraph a b).ConnectedComponent) :
        μ a z ≤ μ b z + if z ∈ P then 1 else 0 := by
      have h := C.component_colour_balance a b z
      change μ a z ≤ μ b z + 1 at h
      by_cases hz : μ a z = μ b z+1 <;> simp [P,hz] <;> omega
    have hs := sum_le_sum (s := univ) (fun z _ => hMass z)
    rw [sum_add_distrib,C.sum_component_mass a b a (Or.inl rfl),
      C.sum_component_mass a b b (Or.inr rfl),←sum_filter] at hs
    simp only [filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul,mul_one] at hs
    omega
  let f : V → (C.twoColourGraph a b).ConnectedComponent := (C.twoColourGraph a b).connectedComponentMk
  have hSome : ∃ z ∈ P, z ∉ T.image f := by
    by_contra hn
    push Not at hn
    exact (not_lt_of_ge ((card_le_card hn).trans card_image_le)) hPos
  obtain ⟨z,hz,hOut⟩ := hSome
  refine ⟨z,(mem_filter.mp hz).2,Finset.disjoint_left.mpr ?_⟩
  intro v hv hT
  have he : f v = z := by simpa only [f,EdgeColoring.componentSet,Set.mem_toFinset,
    ConnectedComponent.mem_supp_iff] using hv
  exact hOut (mem_image.mpr ⟨v,hT,he⟩)

private theorem energy_drop_of_unblocked_component (C : M.EdgeColoring k) (a b : Fin k)
    (blocked : Fin k → Finset V) (hC : AvoidsColourBlocks C blocked)
    (hGap : C.colourMass b + (blocked b).card + 1 < C.colourMass a) :
    ∃ B : M.EdgeColoring k, AvoidsColourBlocks B blocked ∧ B.energy < C.energy := by
  have hab : a ≠ b := by intro h; subst b; omega
  obtain ⟨z,hLocal,hUnblocked⟩ :=
    exists_unblocked_positive_component C a b (blocked b) (by omega)
  let B := C.swapComponent a b z
  have hSat := positive_component_saturates_larger_colour C a b z hLocal
  have hAvoid : AvoidsColourBlocks B blocked := by
    intro i v hv
    change ((C.swapClosed a b (C.componentSet a b z) (C.component_closed a b z)).colourGraph i).degree v = 0
    rw [C.swapClosed_degree]
    split
    next hz =>
      by_cases ha : i = a
      · subst i
        exact (Nat.one_ne_zero ((hSat v hz).symm.trans (hC a v hv))).elim
      by_cases hb : i = b
      · subst i
        exact (Finset.disjoint_left.mp hUnblocked hz hv).elim
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      exact hC i v hv
    next => exact hC i v hv
  have hA := C.swapComponent_mass_left a b z
  have hB := C.swapComponent_mass_right a b z
  have hdA : B.colourMass a+1 = C.colourMass a := by dsimp only [B]; omega
  have hdB : B.colourMass b = C.colourMass b+1 := by dsimp only [B]; omega
  have hDrop : (B.colourMass a)^2+(B.colourMass b)^2 <
      (C.colourMass a)^2+(C.colourMass b)^2 := by nlinarith
  have hRest : (∑ i ∈ (univ.erase a).erase b, (B.colourMass i)^2) =
      ∑ i ∈ (univ.erase a).erase b, (C.colourMass i)^2 := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hb,ha⟩ := mem_erase.mp hi
    rw [C.swapComponent_mass_other a b z i (mem_erase.mp ha).1 hb]
  refine ⟨B,hAvoid,?_⟩
  unfold EdgeColoring.energy
  rw [EdgeColoring.sum_two_erase _ a b hab,EdgeColoring.sum_two_erase _ a b hab,hRest]
  omega

/-- Lemma 5.15, Step 2. Preserve the exterior coloring and make the
internal class sizes differ by at most one plus the number of vertices
where the smaller class's color is already used by the exterior. -/
theorem exists_balanced_colouring_avoiding_blocks (C : M.EdgeColoring k)
    (blocked : Fin k → Finset V) (hC : AvoidsColourBlocks C blocked) :
    ∃ B : M.EdgeColoring k, AvoidsColourBlocks B blocked ∧
      ∀ a b, B.colourMass a ≤ B.colourMass b + (blocked b).card + 1 := by
  induction hn : C.energy using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases h : ∀ a b, C.colourMass a ≤ C.colourMass b + (blocked b).card + 1
    · exact ⟨C,hC,h⟩
    obtain ⟨a,b,hGap⟩ : ∃ a b, C.colourMass b + (blocked b).card + 1 < C.colourMass a := by
      simpa only [not_forall,not_le] using h
    obtain ⟨B,hB,hDrop⟩ := energy_drop_of_unblocked_component C a b blocked hC hGap
    exact ih B.energy (hn ▸ hDrop) B hB rfl

end OverfullWork.ChenShan
