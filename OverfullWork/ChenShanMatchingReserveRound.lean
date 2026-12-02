module

public import OverfullWork.ChenShanMatchingDeficit
public import OverfullWork.ChenShanReserveAlternatingCycle

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R]

/-- One round with a balanced omitted set. The preliminary matching
uses only active vertices, while the search uses expansion on the
original shores and avoids every omitted pair. -/
theorem exists_crossing_matching_with_omissions
    (X : Finset L) (Y : Finset R) (A : Finset ↥Xᶜ) (B : Finset ↥Yᶜ)
    (E : ↥Xᶜ → ↥Yᶜ → Prop) (P : L → R → Prop)
    (b r r' t : ℕ) (hSize : Fintype.card L = Fintype.card R) (hXY : X.card = Y.card)
    (hSeparate : ∀ x y, E x y → ¬ P x.val y.val)
    (hHall : ∀ S : Finset ↥Xᶜ, S.card ≤ (matchingNeighbours E S).card+b)
    (hA : ∀ x ∈ A, A.card ≤ (univ.filter (E x)).card)
    (hB : ∀ y ∈ B, B.card ≤ (univ.filter fun x => E x y).card)
    (hr' : 0 < r') (hBudget : X.card+A.card+B.card+b*(Fintype.card L/r'+4)+r' ≤ r)
    (hIn : ∀ y, t ≤ (univ.filter (fun x => P x y)).card)
    (hOut : ∀ x, t+X.card+A.card+B.card+b*(Fintype.card L/r'+4) ≤ (univ.filter (P x)).card)
    (hExpand : ∀ S : Finset L, t ≤ S.card → S.card+t ≤ Fintype.card L →
      S.card+r ≤ (univ.filter (fun y : R => r ≤ (S.filter (fun x => P x y)).card)).card) :
    ∃ (f : ↥Xᶜ ≃ ↥Yᶜ) (U : Finset ↥Xᶜ),
      U.card ≤ b*(Fintype.card L/r'+4) ∧
      (∀ x ∈ U, P x.val (f x).val) ∧ (∀ x ∉ U, E x (f x)) ∧
      (∀ x, P x.val (f x).val ↔ x ∈ U) ∧
      (∀ x ∈ U, x ∉ A ∧ f x ∉ B) := by
  have hActive : Fintype.card ↥Xᶜ = Fintype.card ↥Yᶜ := by
    simp only [Fintype.card_coe]
    have hL := card_add_card_compl X
    have hR := card_add_card_compl Y
    omega
  obtain ⟨K,e,hK,hKA,hKB,hPair⟩ := exists_pairing_with_matching_holes E A B b hActive hHall hA hB
  let iX : ↥Xᶜ ↪ L := Function.Embedding.subtype _
  let iY : ↥Yᶜ ↪ R := Function.Embedding.subtype _
  let cX : {x : L // ¬ x ∈ X} ≃ ↥Xᶜ := Equiv.subtypeEquivRight (fun _ => mem_compl.symm)
  let cY : {y : R // ¬ y ∈ Y} ≃ ↥Yᶜ := Equiv.subtypeEquivRight (fun _ => mem_compl.symm)
  let eXY : ↥X ≃ ↥Y := X.equivOfCardEq hXY
  let eFull := (Equiv.sumCompl (· ∈ X)).symm.trans
    ((eXY.sumCongr (cX.trans (e.trans cY.symm))).trans (Equiv.sumCompl (· ∈ Y)))
  have hFullIn (x : ↥X) : eFull x.val = (eXY x).val := by
    simp only [eFull,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos x.prop]
    rfl
  have hFullAway (x : ↥Xᶜ) : eFull x.val = (e x).val := by
    simp only [eFull,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg (mem_compl.mp x.prop)]
    rfl
  let T := (B.map e.symm.toEmbedding).map iX
  let Z := (X ∪ A.map iX) ∪ T
  let K' := K.map iX
  have hZ : Z.card ≤ X.card+A.card+B.card := by
    calc
      _ ≤ (X ∪ A.map iX).card+T.card := card_union_le _ _
      _ ≤ X.card+(A.map iX).card+T.card := Nat.add_le_add_right (card_union_le _ _) _
      _ = _ := by simp [T]
  have hKZ : Disjoint K' Z := by
    apply disjoint_left.mpr
    intro x hx hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with hX | hA'
      · exact (mem_compl.mp a.prop) hX
      · obtain ⟨a',ha',he⟩ := mem_map.mp hA'
        exact disjoint_left.mp hKA ha (iX.injective he ▸ ha')
    · obtain ⟨a',ha',he⟩ := mem_map.mp h
      obtain ⟨y,hy,heY⟩ := mem_map.mp ha'
      have h : e.symm y = a := heY.trans (iX.injective he)
      exact hKB a ha ((e.symm_apply_eq.mp h) ▸ hy)
  have hKL : K'.card*(Fintype.card L/r'+4) ≤ b*(Fintype.card L/r'+4) := by
    rw [card_map]
    exact Nat.mul_le_mul_right _ hK
  obtain ⟨S,f,hKS,hSZ,hS,hAct,hKeep⟩ :=
    repair_pairs_in_bipartite_reserve P eFull K' Z r r' t hr' hKZ (by omega)
      hIn (fun x => by have h := hOut x; omega) hExpand
  have hOmitted (x : L) (hx : x ∈ X) : f x = (eXY ⟨x,hx⟩).val := by
    exact (hKeep x (fun h => disjoint_left.mp hSZ h (mem_union_left _
      (mem_union_left _ hx)))).trans (hFullIn ⟨x,hx⟩)
  have hSide (x : L) : x ∈ X ↔ f x ∈ Y := by
    constructor
    · intro hx
      rw [hOmitted x hx]
      exact (eXY ⟨x,hx⟩).prop
    · intro hy
      obtain ⟨a,ha⟩ := eXY.surjective ⟨f x,hy⟩
      have he : f a.val = f x :=
        (hOmitted a.val a.prop).trans (congrArg Subtype.val ha)
      exact f.injective he ▸ a.prop
  let g : ↥Xᶜ ≃ ↥Yᶜ := f.subtypeEquiv (fun x => by simp only [mem_compl,not_congr (hSide x)])
  let U := S.preimage iX iX.injective.injOn
  have hU (x : ↥Xᶜ) : x ∈ U ↔ x.val ∈ S := by
    simp only [U,mem_preimage]
    rfl
  have hOld (x : ↥Xᶜ) (hx : x ∉ U) : g x = e x := by
    apply Subtype.ext
    exact (hKeep x.val (fun h => hx ((hU x).mpr h))).trans (hFullAway x)
  have hOutside (x : ↥Xᶜ) (hx : x ∉ U) : E x (g x) := by
    rw [hOld x hx]
    exact hPair x (fun h => hx ((hU x).mpr (hKS (mem_map.mpr ⟨x,h,rfl⟩))))
  have hInside (x : ↥Xᶜ) (hx : x ∈ U) : P x.val (g x).val := hAct x.val ((hU x).mp hx)
  have hUCard : U.card ≤ S.card := by
    rw [← card_map iX]
    exact card_le_card (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact (hU y).mp hy)
  refine ⟨g,U,hUCard.trans (hS.trans hKL),hInside,hOutside,
    fun x => ⟨?_,hInside x⟩,?_⟩
  · intro h
    by_contra hn
    exact hSeparate x (g x) (hOutside x hn) h
  · intro x hx
    have hSx := (hU x).mp hx
    have hxAway := disjoint_left.mp hSZ hSx
    refine ⟨fun h => hxAway (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨x,h,rfl⟩))),?_⟩
    intro hy
    let y := e.symm (g x)
    have hyT : y.val ∈ T := mem_map.mpr ⟨y,mem_map.mpr ⟨g x,hy,rfl⟩,rfl⟩
    have hyS : y.val ∉ S := fun h => disjoint_left.mp hSZ h (mem_union_right _ hyT)
    have hyf : f y.val = f x.val := by
      rw [hKeep _ hyS,hFullAway y]
      exact congrArg Subtype.val (e.apply_symm_apply (g x))
    exact hyS (f.injective hyf ▸ hSx)

end OverfullWork.ChenShan
