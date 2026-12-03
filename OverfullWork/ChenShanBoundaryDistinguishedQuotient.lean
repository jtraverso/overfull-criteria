module

public import OverfullWork.ChenShanBoundaryDistinguishedParts
public import OverfullWork.ChenShanFanZhangFourVertex

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The quotient of the distinguished pattern has one label per core
and per exceptional pair. Its virtual bundle joins the two core
labels when the extracted joining parity is odd. -/
noncomputable def distinguishedBoundaryQuotient (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) : QuotientParts V (BoundaryPartLabel B P) where
  part := distinguishedBoundaryPart A B P
  oddCase := P.joiningOdd
  join := (boundaryFirstPart B P,
    if h : B.Nonempty then boundarySecondPart B P h else boundaryFirstPart B P)

private theorem distinguished_boundary_join_ne_of_nonempty (A B : Finset V)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (hB : B.Nonempty) :
    (distinguishedBoundaryQuotient A B P).join.1 ≠ (distinguishedBoundaryQuotient A B P).join.2 := by
  simp [distinguishedBoundaryQuotient,hB,boundary_first_ne_second]

private theorem matching_join_exists_second_core (A B : Finset V) (M : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ (M.between (A : Set V) (B : Set V)).edgeFinset) : B.Nonempty := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have h : (M.between (A : Set V) (B : Set V)).Adj x y := by
      simpa only [mem_edgeFinset,mem_edgeSet] using he
    rcases (between_adj.mp h).2 with h | h
    · exact ⟨y,h.2⟩
    · exact ⟨x,h.1⟩

theorem distinguished_boundary_odd_has_two_parts (A B : Finset V) (M : SimpleGraph V) :
    let P := distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)
    P.oddCase = true → P.join.1 ≠ P.join.2 := by
  intro P hOdd
  have h := (boundaryPattern_joiningOdd M A B (A ∪ B)ᶜ).mp hOdd
  obtain ⟨e,he⟩ := card_pos.mp h.pos
  exact distinguished_boundary_join_ne_of_nonempty A B _ (matching_join_exists_second_core A B M he)

private theorem distinguished_boundary_join_cross (A B : Finset V) (hAB : Disjoint A B)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (q : BoundaryPartLabel B P)
    (x y : V) (hx : x ∈ A) (hy : y ∈ B) :
    let D := distinguishedBoundaryQuotient A B P
    boundaryCrosses (D.shore {q}) s(x,y) ↔ D.join.1 = q ∨ D.join.2 = q := by
  intro D
  have hb : B.Nonempty := ⟨y,hy⟩
  have hNE := distinguished_boundary_join_ne_of_nonempty A B P hb
  have h1 : D.part x = D.join.1 := distinguished_boundary_part_first A B P hx
  have h2 : D.part y = D.join.2 := by
    rw [show D.part y = boundarySecondPart B P hb from distinguished_boundary_part_second A B hAB P hy]
    simp only [D,distinguishedBoundaryQuotient,dite_eq_left hb]
  rw [boundaryCrosses_mk]
  simp only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton,h1,h2]
  by_cases hxq : D.join.1 = q <;> by_cases hyq : D.join.2 = q
  · exact (hNE (hxq.trans hyq.symm)).elim
  all_goals simp [hxq,hyq]

private theorem distinguished_boundary_matching_edge_crosses (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (q : BoundaryPartLabel B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ))
    (x y : V) (hAdj : M.Adj x y) :
    let D := distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)
    boundaryCrosses (D.shore {q}) s(x,y) ↔
      ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧ (D.join.1 = q ∨ D.join.2 = q) := by
  intro D
  have hSame (h : D.part x = D.part y) : ¬ boundaryCrosses (D.shore {q}) s(x,y) := by
    rw [boundaryCrosses_mk]
    simp [QuotientParts.shore,h]
  by_cases hx : x ∈ A ∪ B
  · by_cases hy : y ∈ A ∪ B
    · rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · have hxB : x ∉ B := fun h => Finset.disjoint_left.mp hAB hx h
        have hyB : y ∉ B := fun h => Finset.disjoint_left.mp hAB hy h
        have h := hSame ((distinguished_boundary_part_first A B _ hx).trans
          (distinguished_boundary_part_first A B _ hy).symm)
        simp [h,hxB,hyB]
      · exact (distinguished_boundary_join_cross A B hAB _ q x y hx hy).trans
          (by change (D.join.1 = q ∨ D.join.2 = q) ↔ _; simp [hx,hy])
      · have h := distinguished_boundary_join_cross A B hAB _ q y x hy hx
        rw [Sym2.eq_swap] at h
        exact h.trans (by change (D.join.1 = q ∨ D.join.2 = q) ↔ _; simp [hx,hy])
      · have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hAB h hx
        have hyA : y ∉ A := fun h => Finset.disjoint_left.mp hAB h hy
        have h := hSame ((distinguished_boundary_part_second A B hAB _ hx).trans
          (distinguished_boundary_part_second A B hAB _ hy).symm)
        simp [h,hxA,hyA]
    · have h := hSame (distinguished_matching_exception_kept A B hAB M hPerfect
        ⟨y,mem_compl.mpr hy⟩ x hAdj.symm).symm
      simp [not_or.mp (by simpa only [mem_union] using hy),h]
  · have h := hSame (distinguished_matching_exception_kept A B hAB M hPerfect
      ⟨x,mem_compl.mpr hx⟩ y hAdj)
    simp [not_or.mp (by simpa only [mem_union] using hx),h]

/-- Every exceptional pair is an even part. The two core parts have
exactly the parity of the joining bit. -/
theorem distinguished_boundary_has_part_parity (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w) :
    (distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)).HasPartParity := by
  let D := distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)
  let J := (M.between (A : Set V) (B : Set V)).edgeFinset
  intro q
  have hEq : M.edgeFinset.filter (boundaryCrosses (D.shore {q})) =
      if D.join.1 = q ∨ D.join.2 = q then J else ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [mem_filter]
      by_cases he : M.Adj x y
      · have heE : s(x,y) ∈ M.edgeFinset := by simpa only [mem_edgeFinset,mem_edgeSet] using he
        have hcross : boundaryCrosses (D.shore {q}) s(x,y) ↔
            ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧ (D.join.1 = q ∨ D.join.2 = q) :=
          distinguished_boundary_matching_edge_crosses A B hAB M hPerfect q x y he
        simp only [heE,true_and,hcross]
        by_cases hq : D.join.1 = q ∨ D.join.2 = q <;>
          simp [J,hq,mem_edgeFinset,mem_edgeSet,between_adj,he]
      · have hn : s(x,y) ∉ M.edgeFinset := by simpa only [mem_edgeFinset,mem_edgeSet] using he
        by_cases hq : D.join.1 = q ∨ D.join.2 = q <;>
          simp [J,hq,hn,mem_edgeFinset,mem_edgeSet,between_adj,he]

  change Odd (D.shore {q}).card ↔ D.oddCase = true ∧ (D.join.1 = q ∨ D.join.2 = q)
  have hParity := boundary_matching_cut_parity M hPerfect (D.shore {q})
  rw [hEq] at hParity
  have hBit : D.oddCase = true ↔ Odd J.card := boundaryPattern_joiningOdd M A B (A ∪ B)ᶜ
  by_cases hq : D.join.1 = q ∨ D.join.2 = q
  · rw [ite_eq_left hq] at hParity
    simp only [hq,and_true,hBit,Nat.odd_iff,hParity]
  · rw [ite_eq_right hq,card_empty] at hParity
    simp only [hq,and_false,Nat.odd_iff,← hParity]
    decide

/-- The fiber labeled by an internal exceptional pair consists
of precisely its two endpoints. -/
theorem distinguished_boundary_pair_shore_card (A B : Finset V) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (p : ↥(boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs) :
    let P := distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)
    (P.shore {.inr p}).card = 2 := by
  intro P
  have hEq : P.shore {.inr p} = (Sym2.map Subtype.val p.val.val).toFinset := by
    ext v
    simp only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton,Sym2.mem_toFinset]
    exact distinguished_boundary_part_pair_iff A B M hPerfect p v
  rw [hEq]
  exact Sym2.card_toFinset_of_not_isDiag _ (fun h => p.val.property ((Sym2.isDiag_map Subtype.val_injective).mp h))

/-- Apply the compatible-circuit theorem to the quotient determined by
the distinguished pattern. The matchings use the original crossing
copies, including when the odd case requires virtual edges. -/
theorem distinguished_boundary_crossing_matchings (G : MultiGraph V) (h : ℕ)
    (hReg : G.IsRegularOfDegree h) (hOdd : G.NoOddOverfull h)
    (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (hPairs : (boundaryPatternOfMatching M A B (A ∪ B)ᶜ).internalPairs.card +
      (if B.Nonempty then 2 else 1) ≤ 4) :
    let P := distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)
    ∃ (n : ℕ) (F : Fin n → Finset (Copies G)) (t : Fin n → ℕ),
      (∀ i v, (quotientIncidences (ends G) (F i) v).card ≤ 1) ∧
      (∀ i, (F i).card ≤ 4 ∧ t i ≤ 1) ∧
      (∀ i, F i ⊆ P.real G) ∧
      (∀ i q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F i) q).card ≤ 2) ∧
      (∀ e, e ∈ P.real G ↔ ∃! i, e ∈ F i) ∧
      ((univ : Finset (Fin n)).filter (fun i => t i = 1)).card = (if P.oddCase then h else 0) ∧
      (∀ i q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F i) q).card % 2 = if q = P.join.1 ∨ q = P.join.2 then t i else 0) := by
  intro P
  have hOrder : Fintype.card (BoundaryPartLabel B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)) ≤ 4 := by
    rw [boundary_part_label_card,add_comm]
    exact hPairs
  have hOddCut (S : Finset V) (hS : Odd S.card) : h ≤ G.cutSize S := by
    by_contra! hn
    exact (not_lt_of_ge (hOdd S hS)) ((G.odd_overfull_iff_small_cut hReg S hS).mpr hn)
  obtain ⟨n,F,t,hMatch,hShape,hSub,hBound,hCover,hVirtual,hParts⟩ :=
    P.exists_crossing_matchings_with_support_of_order_le_four G hReg hOddCut
    (distinguished_boundary_has_part_parity A B hAB M hPerfect)
    (distinguished_boundary_odd_has_two_parts A B M) hOrder
  refine ⟨n,F,t,hMatch,hShape,hSub,hBound,hCover,hVirtual,?_⟩
  intro i q
  have hh := hParts i q
  by_cases hq : q = P.join.1 ∨ q = P.join.2
  · rw [ite_eq_left hq] at hh ⊢
    exact hh
  · rw [ite_eq_right hq] at hh ⊢
    exact hh

end OverfullWork.ChenShan
