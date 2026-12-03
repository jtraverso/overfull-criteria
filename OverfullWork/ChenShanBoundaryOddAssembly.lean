module

public import OverfullWork.ChenShanBoundaryPieceAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem boundary_contracted_piece_congr (G : MultiGraph V) (F F' : Finset (Copies G))
    (S : Finset V) (h : boundaryShoreCopies G F S = boundaryShoreCopies G F' S) :
    boundaryContractedPiece G F S = boundaryContractedPiece G F' S := by
  unfold boundaryContractedPiece
  generalize_proofs h₁ h₂
  revert h₁ h₂
  rw [h]
  intros
  rfl

/-- In the odd case the merged ordinary shores form a closed part.
Align their two contraction palettes and combine the result with
the isolated exceptional pairs to factor the entire residual. -/
theorem distinguished_boundary_residual_factor_odd (G : MultiGraph V) (F L : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    P.oddCase = true → F ∩ P.real G = L → L.card = k →
    (∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) →
    Nonempty ((boundaryContractedPiece G F (P.shore {P.join.1})).EdgeColoring k) →
    Nonempty ((boundaryContractedPiece G F (P.shore {P.join.2})).EdgeColoring k) →
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  intro p P hOdd hLeft hCard hBetween hColA hColB
  let U := P.shore {P.join.1}
  let W := P.shore {P.join.2}
  have hNe : P.join.1 ≠ P.join.2 := distinguished_boundary_odd_has_two_parts A B M hOdd
  have hB : B.Nonempty := by
    by_contra! hEmpty
    exact hNe (by simp [P,distinguishedBoundaryQuotient,hEmpty])
  have hAq : P.join.1 = boundaryFirstPart B p := rfl
  have hBq : P.join.2 = boundarySecondPart B p hB := by simp [P,distinguishedBoundaryQuotient,hB]
  let part (v : V) : Option ↥p.internalPairs := (P.part v).elim (fun _ => none) some
  have hU (v : V) : v ∈ U ↔ P.part v = P.join.1 := by simp [U,QuotientParts.shore]
  have hW (v : V) : v ∈ W ↔ P.part v = P.join.2 := by simp [W,QuotientParts.shore]
  have hDis : Disjoint U W := disjoint_left.mpr (fun v hv hw =>
    hNe (((hU v).mp hv).symm.trans ((hW v).mp hw)))
  have hFirst (v : V) (hv : v ∈ A) : part v = none := by
    change (distinguishedBoundaryPart A B p v).elim (fun _ => none) some = none
    rw [distinguished_boundary_part_first A B p hv]
    rfl
  have hSecond (v : V) (hv : v ∈ B) : part v = none := by
    change (distinguishedBoundaryPart A B p v).elim (fun _ => none) some = none
    rw [distinguished_boundary_part_second A B hAB p hv]
    rfl
  have hClosed (e : Copies G) (he : e ∈ F) : part (ends G e).1 = part (ends G e).2 := by
    by_cases h : P.part (ends G e).1 = P.part (ends G e).2
    · exact congrArg (Sum.elim (fun _ => none) some) h
    · have hL : e ∈ L := hLeft ▸ mem_inter.mpr ⟨he,(P.mem_real_iff G e).mpr h⟩
      rcases hBetween e hL with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact (hFirst _ ha).trans (hSecond _ hb).symm
      · exact (hSecond _ hb).trans (hFirst _ ha).symm
  have hNone (v : V) : part v = none ↔ v ∈ U ∪ W := by
    rw [mem_union,hU,hW,hAq,hBq]
    unfold part
    cases h : P.part v with
    | inl b =>
      obtain ⟨b,hb⟩ := b
      cases b <;> simp [boundaryFirstPart,boundarySecondPart]
    | inr j => simp [boundaryFirstPart,boundarySecondPart]
  let X := U ∪ W
  let I := boundaryInternalCopies G F X
  have hX (e : Copies G) (he : e ∈ F) : (ends G e).1 ∈ X ↔ (ends G e).2 ∈ X := by
    change _ ∈ U ∪ W ↔ _ ∈ U ∪ W
    rw [← hNone,← hNone,hClosed e he]
  have hSupport (e : Copies G) (he : e ∈ I) : (ends G e).1 ∈ X ∧ (ends G e).2 ∈ X :=
    (mem_filter.mp he).2
  have hInc (e : Copies G) (he : e ∈ F) (v : V) (hv : v ∈ X)
      (hi : Incident (ends G) e v) : e ∈ I := by
    apply mem_filter.mpr
    exact ⟨he,hi.elim (fun h => ⟨h.symm ▸ hv,(hX e he).mp (h.symm ▸ hv)⟩)
      (fun h => ⟨(hX e he).mpr (h.symm ▸ hv),h.symm ▸ hv⟩)⟩
  have hRegI (v : V) (hv : v ∈ X) : (boundaryGraphOfCopies G I).degree v = k := by
    rw [← hReg v,boundary_graph_of_copies_degree,boundary_graph_of_copies_degree]
    congr 1
    ext e
    apply mem_filter.trans
    constructor
    · intro ⟨he,hi⟩
      exact mem_filter.mpr ⟨(mem_filter.mp he).1,hi⟩
    · intro he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      exact ⟨hInc e he v hv hi,hi⟩
  have hShore (S : Finset V) (hS : S ⊆ X) :
      boundaryShoreCopies G I S = boundaryShoreCopies G F S := by
    ext e
    constructor
    · intro he
      obtain ⟨heI,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp heI).1,hi⟩
    · intro he
      obtain ⟨heF,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hi.elim
        (fun h => hInc e heF _ (hS h) (Or.inl rfl))
        (fun h => hInc e heF _ (hS h) (Or.inr rfl)),hi⟩
  have hCut (S : Finset V) (hS : S ⊆ X) :
      crossingCopies (ends G) I S = crossingCopies (ends G) F S := by
    ext e
    constructor
    · intro he
      obtain ⟨heI,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp heI).1,hi⟩
    · intro he
      obtain ⟨heF,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hi.elim
        (fun h => hInc e heF _ (hS h.1) (Or.inl rfl))
        (fun h => hInc e heF _ (hS h.1) (Or.inr rfl)),hi⟩
  have hCuts := (distinguished_boundary_residual_cuts G F L A B hAB p hLeft hBetween).1
  have hCardU : (crossingCopies (ends G) I U).card = k := by
    rw [hCut U subset_union_left]
    exact (congrArg Finset.card (hCuts false)).trans hCard
  have hCardW : (crossingCopies (ends G) I W).card = k := by
    rw [hCut W subset_union_right]
    exact (congrArg Finset.card (hCuts true)).trans hCard
  have hCU := boundary_contracted_piece_congr G I F U (hShore U subset_union_left)
  have hCW := boundary_contracted_piece_congr G I F W (hShore W subset_union_right)
  obtain ⟨c,hC⟩ := boundary_glue_contracted_palettes G I U W hDis k hSupport hRegI
    hCardU hCardW (hCU ▸ hColA) (hCW ▸ hColB)
  obtain ⟨pal,hPal⟩ := boundary_assemble_closed_piece_palettes G F part k hClosed (fun q => by
    cases q with
    | none =>
      have heq : @Finset.filter V (fun v => part v = none) (fun _ => Classical.propDecidable _) univ = X := by
        ext v
        simpa only [mem_filter,mem_univ,true_and] using hNone v
      dsimp only
      rw [heq]
      exact ⟨c,hC⟩
    | some j =>
      have heq : @Finset.filter V (fun v => part v = some j) (fun _ => Classical.propDecidable _) univ = P.shore {.inr j} := by
        ext v
        simp only [mem_filter,mem_univ,true_and,QuotientParts.shore,mem_singleton]
        unfold part
        cases P.part v <;> simp
      dsimp only
      rw [heq]
      obtain ⟨C,_⟩ := distinguished_boundary_residual_pairs_factor G F L A B hAB M hPerfect k
        hReg hLeft hBetween j
      exact boundary_isolated_labelled_palette G F _ k hReg
        (boundary_closed_of_crossing_empty G F _
          ((distinguished_boundary_residual_cuts G F L A B hAB p hLeft hBetween).2 j)) ⟨C⟩)
  exact boundary_factorization_of_perfect_palette G F k hReg pal hPal

set_option maxHeartbeats 900000 in
/-- Assemble the ordinary pieces and exceptional pairs in either
parity branch, using only the colorings of the nonempty cores. -/
theorem distinguished_boundary_residual_factor_of_core_pieces (G : MultiGraph V)
    (F L : Finset (Copies G)) (A B : Finset V) (hAB : Disjoint A B) (hA : A.Nonempty)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    F ∩ P.real G = L → L.card = (if P.oddCase then k else 0) →
    (∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) →
    (∀ b : Bool, let S := if b then B else A
      let T := P.shore {if b then P.join.2 else P.join.1}
      S.Nonempty →
      (P.oddCase = true → Nonempty ((boundaryContractedPiece G F T).EdgeColoring k)) ∧
      (P.oddCase = false → Nonempty ((boundaryIsolatedPiece G F T).EdgeColoring k))) →
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  intro p P hLeft hCard hBetween hPieces
  cases ho : P.oddCase
  · have hEmpty : L = ∅ := card_eq_zero.mp (by simpa [ho] using hCard)
    apply distinguished_boundary_residual_factor_even G F A B hAB M hPerfect k hReg
      (hLeft.trans hEmpty)
    intro b hb
    cases b
    · exact (hPieces false hA).2 ho
    · exact (hPieces true (hb rfl)).2 ho
  · have hNe := distinguished_boundary_odd_has_two_parts A B M ho
    have hB : B.Nonempty := by
      by_contra! hEmpty
      exact hNe (by simp [distinguishedBoundaryQuotient,hEmpty])
    exact distinguished_boundary_residual_factor_odd G F L A B hAB M hPerfect k hReg ho
      hLeft (by simpa [ho] using hCard) hBetween
      ((hPieces false hA).1 ho) ((hPieces true hB).1 ho)

end OverfullWork.ChenShan
