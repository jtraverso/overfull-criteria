module

public import OverfullWork.ChenShanPetersenSharpness
public import Mathlib.Data.Sym.Sym2

@[expose] public section

namespace OverfullWork.ChenShan.PetersenSharpness

open Finset

def outerKey (i : Pent) : Sym2 (Pent ⊕ Pent) := s(Sum.inl i,Sum.inl (i+1))
def innerKey (i : Pent) : Sym2 (Pent ⊕ Pent) := s(Sum.inr i,Sum.inr (i+2))
def spokeKey (i : Pent) : Sym2 (Pent ⊕ Pent) := s(Sum.inl i,Sum.inr i)

theorem outer_key_injective : Function.Injective outerKey := by decide
theorem inner_key_injective : Function.Injective innerKey := by decide
theorem outer_ne_inner (i j : Pent) : outerKey i ≠ innerKey j := (by decide : ∀ x y : Pent, outerKey x ≠ innerKey y) i j
theorem outer_ne_spoke (i j : Pent) : outerKey i ≠ spokeKey j := (by decide : ∀ x y : Pent, outerKey x ≠ spokeKey y) i j
theorem inner_ne_spoke (i j : Pent) : innerKey i ≠ spokeKey j := (by decide : ∀ x y : Pent, innerKey x ≠ spokeKey y) i j

/-- The two pentagons cannot each be colored once by a family of
perfect matchings on the Petersen skeleton. Copies of a spoke can
appear in different matchings and need no copy-count hypothesis. -/
theorem petersen_matching_obstruction {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} (edge : ∀ c, E c → Sym2 (Pent ⊕ Pent))
    (hShape : ∀ c a, (∃ i, edge c a = outerKey i) ∨
      (∃ i, edge c a = innerKey i) ∨ (∃ i, edge c a = spokeKey i))
    (hPerfect : ∀ c v, ∃! a, v ∈ edge c a)
    (hOuter : ∀ i, ∃! c, ∃ a, edge c a = outerKey i)
    (hInner : ∀ i, ∃! c, ∃ a, edge c a = innerKey i) : False := by
  let A (i : Pent) : C := Classical.choose (hOuter i)
  let B (i : Pent) : C := Classical.choose (hInner i)
  let spoke (i : Pent) (c : C) := ∃ a, edge c a = spokeKey i
  have hA (i : Pent) (c : C) : A i = c ↔ ∃ a, edge c a = outerKey i := by
    constructor
    · rintro rfl
      exact (hOuter i).choose_spec.1
    · intro h
      exact ((hOuter i).choose_spec.2 c h).symm
  have hB (i : Pent) (c : C) : B i = c ↔ ∃ a, edge c a = innerKey i := by
    constructor
    · rintro rfl
      exact (hInner i).choose_spec.1
    · intro h
      exact ((hInner i).choose_spec.2 c h).symm
  have hUniq (c : C) (v : Pent ⊕ Pent) (a b : E c) (ha : v ∈ edge c a) (hb : v ∈ edge c b) :
      edge c a = edge c b := by
    obtain ⟨t,_,ht⟩ := hPerfect c v
    exact congrArg (edge c) ((ht a ha).trans (ht b hb).symm)
  have hMemA : ∀ i j : Pent, Sum.inl i ∈ outerKey j ↔ j = i ∨ j = i-1 := by decide
  have hMemB : ∀ i j : Pent, Sum.inr i ∈ innerKey j ↔ j = i ∨ j = i-2 := by decide
  have hMemSL : ∀ i j : Pent, Sum.inl i ∈ spokeKey j ↔ i = j := by decide
  have hMemSR : ∀ i j : Pent, Sum.inr i ∈ spokeKey j ↔ i = j := by decide
  have hNoL : ∀ i j : Pent, Sum.inl i ∉ innerKey j := by decide
  have hNoR : ∀ i j : Pent, Sum.inr i ∉ outerKey j := by decide
  have hAdjA : ∀ i : Pent, outerKey i ≠ outerKey (i-1) := by decide
  have hAdjB : ∀ i : Pent, innerKey i ≠ innerKey (i-2) := by decide
  apply petersen_impossible_cycle_colours A B spoke
  · intro i c
    constructor
    · intro hc hs
      obtain ⟨b,hb⟩ := hs
      have hWitness : ∃ j a, edge c a = outerKey j ∧ Sum.inl i ∈ outerKey j := by
        rcases hc with h | h
        · obtain ⟨a,ha⟩ := (hA i c).mp h
          exact ⟨i,a,ha,(hMemA i i).mpr (Or.inl rfl)⟩
        · obtain ⟨a,ha⟩ := (hA (i-1) c).mp h
          exact ⟨i-1,a,ha,(hMemA i (i-1)).mpr (Or.inr rfl)⟩
      obtain ⟨j,a,ha,hMem⟩ := hWitness
      exact outer_ne_spoke j i (ha.symm.trans
        ((hUniq c (.inl i) a b (ha.symm ▸ hMem) (hb.symm ▸ (hMemSL i i).mpr rfl)).trans hb))
    · intro hs
      obtain ⟨a,ha,_⟩ := hPerfect c (.inl i)
      rcases hShape c a with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
      · rcases (hMemA i j).mp (hj ▸ ha) with rfl | rfl
        · exact Or.inl ((hA _ _).mpr ⟨a,hj⟩)
        · exact Or.inr ((hA _ _).mpr ⟨a,hj⟩)
      · exact (hNoL i j (hj ▸ ha)).elim
      · have he := (hMemSL i j).mp (hj ▸ ha)
        exact (hs ⟨a,he.symm ▸ hj⟩).elim
  · intro i c
    constructor
    · intro hc hs
      obtain ⟨b,hb⟩ := hs
      have hWitness : ∃ j a, edge c a = innerKey j ∧ Sum.inr i ∈ innerKey j := by
        rcases hc with h | h
        · obtain ⟨a,ha⟩ := (hB i c).mp h
          exact ⟨i,a,ha,(hMemB i i).mpr (Or.inl rfl)⟩
        · obtain ⟨a,ha⟩ := (hB (i-2) c).mp h
          exact ⟨i-2,a,ha,(hMemB i (i-2)).mpr (Or.inr rfl)⟩
      obtain ⟨j,a,ha,hMem⟩ := hWitness
      exact inner_ne_spoke j i (ha.symm.trans
        ((hUniq c (.inr i) a b (ha.symm ▸ hMem) (hb.symm ▸ (hMemSR i i).mpr rfl)).trans hb))
    · intro hs
      obtain ⟨a,ha,_⟩ := hPerfect c (.inr i)
      rcases hShape c a with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
      · exact (hNoR i j (hj ▸ ha)).elim
      · rcases (hMemB i j).mp (hj ▸ ha) with rfl | rfl
        · exact Or.inl ((hB _ _).mpr ⟨a,hj⟩)
        · exact Or.inr ((hB _ _).mpr ⟨a,hj⟩)
      · have he := (hMemSR i j).mp (hj ▸ ha)
        exact (hs ⟨a,he.symm ▸ hj⟩).elim
  · intro i h
    obtain ⟨a,ha⟩ := (hA i (A i)).mp rfl
    obtain ⟨b,hb⟩ := (hA (i-1) (A i)).mp h.symm
    exact hAdjA i (ha.symm.trans
      ((hUniq (A i) (.inl i) a b (ha.symm ▸ (hMemA i i).mpr (Or.inl rfl))
        (hb.symm ▸ (hMemA i (i-1)).mpr (Or.inr rfl))).trans hb))
  · intro i h
    obtain ⟨a,ha⟩ := (hB i (B i)).mp rfl
    obtain ⟨b,hb⟩ := (hB (i-2) (B i)).mp h.symm
    exact hAdjB i (ha.symm.trans
      ((hUniq (B i) (.inr i) a b (ha.symm ▸ (hMemB i i).mpr (Or.inl rfl))
        (hb.symm ▸ (hMemB i (i-2)).mpr (Or.inr rfl))).trans hb))

end OverfullWork.ChenShan.PetersenSharpness
