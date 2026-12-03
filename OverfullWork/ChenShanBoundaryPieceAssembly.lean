module

public import OverfullWork.ChenShanBoundaryResidualGeometry

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Lift a coloring of an isolated residual piece back to a palette
on its original edge labels. -/
theorem boundary_isolated_labelled_palette (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (k : ℕ) (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hClosed : ∀ e ∈ F, (ends G e).1 ∈ S ↔ (ends G e).2 ∈ S)
    (hColor : Nonempty ((boundaryIsolatedPiece G F S).EdgeColoring k)) :
    ∃ col : ↥(boundaryInternalCopies G F S) → Fin k,
      ∀ v ∈ S, ∀ i, ∃! e : ↥(boundaryInternalCopies G F S), Incident (ends G) e.val v ∧ col e = i := by
  obtain ⟨c,hc⟩ := boundary_labelled_perfect_palette (boundaryInternalEnds G F S)
    (fun e h => MultiGraph.GeneralCopies.loopless G e.val (congrArg Subtype.val h)) k
    (boundary_isolated_regular G F S k hReg hClosed) hColor
  refine ⟨c,?_⟩
  intro v hv i
  simpa only [boundaryInternalEnds_incident] using hc ⟨v,hv⟩ i

/-- A regular isolated piece on two vertices is factorizable by
giving each parallel copy its own color. -/
theorem boundary_isolated_pair_colourable (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V)
    (k : ℕ) (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hClosed : ∀ e ∈ F, (ends G e).1 ∈ S ↔ (ends G e).2 ∈ S) (hPair : S.card = 2) :
    Nonempty ((boundaryIsolatedPiece G F S).EdgeColoring k) := by
  obtain ⟨x,y,hxy,hS⟩ := card_eq_two.mp hPair
  let E := ↥(boundaryInternalCopies G F S)
  let ep := boundaryInternalEnds G F S
  let v : ↥S := ⟨x,by simp [hS]⟩
  have hAll (e : E) : Incident ep e v := by
    let g : Copies G := e.val
    have hm : (ends G g).1 ∈ S ∧ (ends G g).2 ∈ S := (mem_filter.mp e.property).2
    have h1 : (ends G g).1 = x ∨ (ends G g).1 = y := by simpa [hS] using hm.1
    have h2 : (ends G g).2 = x ∨ (ends G g).2 = y := by simpa [hS] using hm.2
    have hn := MultiGraph.GeneralCopies.loopless G g
    rw [boundaryInternalEnds_incident]
    change (ends G g).1 = x ∨ (ends G g).2 = x
    exact h1.elim Or.inl (fun he => Or.inr (h2.resolve_right (fun hf => hn (he.trans hf.symm))))
  have hDeg := boundary_isolated_regular G F S k hReg hClosed v
  have hCount := boundary_labelled_graph_degree ep
    (fun e h => MultiGraph.GeneralCopies.loopless G e.val (congrArg Subtype.val h)) v
  have hHits : quotientIncidences ep univ v = (univ : Finset E) :=
    filter_eq_self.mpr (fun e _ => hAll e)
  rw [hHits,card_univ] at hCount
  let color : E ≃ Fin k := Fintype.equivOfCardEq (hCount.symm.trans (hDeg.trans (Fintype.card_fin k).symm))
  apply colourable_of_labelled_family (boundaryIsolatedPiece G F S) ep k (fun _ => rfl) color
  intro e e' hne _ heq
  exact hne (color.injective heq)

/-- Labelled palettes of the closed pieces of a partition give one
global coloring of the residual. Each copy uses the palette of its
unique piece. -/
theorem boundary_assemble_closed_piece_palettes {Q : Type*} (G : MultiGraph V)
    (F : Finset (Copies G)) (part : V → Q) (k : ℕ)
    (hClosed : ∀ e ∈ F, part (ends G e).1 = part (ends G e).2)
    (hPalette : ∀ q : Q,
      let S := univ.filter (fun v => part v = q)
      ∃ col : ↥(boundaryInternalCopies G F S) → Fin k,
        ∀ v ∈ S, ∀ i, ∃! e : ↥(boundaryInternalCopies G F S), Incident (ends G) e.val v ∧ col e = i) :
    ∃ col : ↥F → Fin k, ∀ v i, ∃! e : ↥F, Incident (ends G) e.val v ∧ col e = i := by
  choose color hColor using hPalette
  let shore (q : Q) := (univ : Finset V).filter (fun v => part v = q)
  let label (e : ↥F) := part (ends G e.val).1
  have hEdge (e : ↥F) : e.val ∈ boundaryInternalCopies G F (shore (label e)) :=
    mem_filter.mpr ⟨e.property,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,(hClosed e.val e.property).symm⟩⟩
  let col (e : ↥F) := color (label e) ⟨e.val,hEdge e⟩
  have hLabel (e : ↥F) (v : V) (he : Incident (ends G) e.val v) : label e = part v := by
    rcases he with h | h
    · exact congrArg part h
    · exact (hClosed e.val e.property).trans (congrArg part h)
  have hCol (e : ↥F) (q : Q) (he : e.val ∈ boundaryInternalCopies G F (shore q)) :
      col e = color q ⟨e.val,he⟩ := by
    have h : label e = q := (mem_filter.mp (mem_filter.mp he).2.1).2
    unfold col
    generalize hEdge e = hh
    revert he hh
    rw [h]
    intro _ _
    rfl
  refine ⟨col,?_⟩
  intro v i
  obtain ⟨e,⟨heI,heC⟩,hu⟩ := hColor (part v) v (mem_filter.mpr ⟨mem_univ _,rfl⟩) i
  let e' : ↥F := ⟨e.val,(mem_filter.mp e.property).1⟩
  refine ⟨e',⟨heI,(hCol e' (part v) e.property).trans heC⟩,?_⟩
  rintro f ⟨hfI,hfC⟩
  have hf : f.val ∈ boundaryInternalCopies G F (shore (part v)) := by
    have h := hEdge f
    rwa [hLabel f v hfI] at h
  exact Subtype.ext (congrArg
    (fun x : ↥(boundaryInternalCopies G F (shore (part v))) => x.val)
    (hu ⟨f.val,hf⟩ ⟨hfI,(hCol f (part v) hf).symm.trans hfC⟩))

/-- A perfect palette on the original copy labels factors the residual. -/
theorem boundary_factorization_of_perfect_palette (G : MultiGraph V)
    (F : Finset (Copies G)) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k) (c : ↥F → Fin k)
    (hPerfect : ∀ v i, ∃! e : ↥F, Incident (ends G) e.val v ∧ c e = i) :
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  have hProper : ShannonColouring.IsProperEdgeColouring (fun e : ↥F => ends G e.val) c := by
    intro e e' hne hInc hEq
    obtain ⟨v,hv,hv'⟩ := hInc
    exact hne ((hPerfect v (c e')).unique ⟨hv,hEq⟩ ⟨hv',rfl⟩)
  obtain ⟨C⟩ := colourable_of_labelled_family (boundaryGraphOfCopies G F)
    (fun e : ↥F => ends G e.val) k (fun p => by
      have he (e : ↥F) : s((ends G e.val).1,(ends G e.val).2) = e.val.1 := endpoints_eq e.val.1
      simp_rw [he]
      unfold boundaryGraphOfCopies
      apply card_bij (fun e _ => e.val)
      · intro e he
        exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro e he
        obtain ⟨heF,hp⟩ := mem_filter.mp he
        exact ⟨⟨e,heF⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩) c hProper
  exact ⟨C,C.isFactorization_of_regular hReg⟩

/-- The copy-based palette of the partition induces a factorization
of the actual residual multigraph. -/
theorem boundary_factorization_of_closed_pieces {Q : Type*} (G : MultiGraph V)
    (F : Finset (Copies G)) (part : V → Q) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hClosed : ∀ e ∈ F, part (ends G e).1 = part (ends G e).2)
    (hColor : ∀ q : Q,
      Nonempty ((boundaryIsolatedPiece G F (univ.filter (fun v => part v = q))).EdgeColoring k)) :
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  obtain ⟨c,hPerfect⟩ := boundary_assemble_closed_piece_palettes G F part k hClosed (fun q =>
    boundary_isolated_labelled_palette G F _ k hReg
      (fun e he => by simp only [mem_filter,mem_univ,true_and,hClosed e he]) (hColor q))
  exact boundary_factorization_of_perfect_palette G F k hReg c hPerfect

/-- Every distinguished pair in the residual is isolated and
admits a factorization using its parallel copies. -/
theorem distinguished_boundary_residual_pairs_factor (G : MultiGraph V) (F L : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    F ∩ P.real G = L →
    (∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) →
    ∀ j : ↥p.internalPairs,
      ∃ C : (boundaryIsolatedPiece G F (P.shore {.inr j})).EdgeColoring k, C.IsFactorization := by
  intro p P hLeft hBetween j
  let S := P.shore {.inr j}
  have hClosed := boundary_closed_of_crossing_empty G F S
    ((distinguished_boundary_residual_cuts G F L A B hAB p hLeft hBetween).2 j)
  obtain ⟨C⟩ := boundary_isolated_pair_colourable G F S k hReg hClosed
    (distinguished_boundary_pair_shore_card A B M hPerfect j)
  exact ⟨C,C.isFactorization_of_regular (boundary_isolated_regular G F S k hReg hClosed)⟩

/-- In the odd case both core contractions have even order and are
regular of the residual degree. In the even case the ordinary
parts are isolated, even, and regular. -/
theorem distinguished_boundary_residual_core_pieces (G : MultiGraph V) (F L : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    F ∩ P.real G = L → L.card = (if P.oddCase then k else 0) →
    (∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) →
    ∀ d : Bool, let S := P.shore {if d then P.join.2 else P.join.1}
      (P.oddCase = true →
        (boundaryContractedPiece G F S).IsRegularOfDegree k ∧ Even (Fintype.card (Option ↥S))) ∧
      (P.oddCase = false →
        (∀ e ∈ F, (ends G e).1 ∈ S ↔ (ends G e).2 ∈ S) ∧
        (boundaryIsolatedPiece G F S).IsRegularOfDegree k ∧ Even S.card) := by
  intro p P hLeft hL hBetween d S
  have hCut : crossingCopies (ends G) F S = L :=
    (distinguished_boundary_residual_cuts G F L A B hAB p hLeft hBetween).1 d
  have hParity : S.card % 2 = (if P.oddCase then 1 else 0) :=
    distinguished_boundary_core_shore_parity A B hAB M hPerfect d
  constructor
  · intro hOdd
    have hCutK : (crossingCopies (ends G) F S).card = k := by
      rw [hCut,hL,ite_eq_left hOdd]
    refine ⟨boundary_contracted_regular G F S k hReg hCutK,?_⟩
    rw [Fintype.card_option,Fintype.card_coe,Nat.even_iff]
    rw [ite_eq_left hOdd] at hParity
    omega
  · intro hEven
    have hL0 : L.card = 0 := by rw [hL,hEven]; rfl
    have hClosed := boundary_closed_of_crossing_empty G F S (hCut.trans (card_eq_zero.mp hL0))
    refine ⟨hClosed,boundary_isolated_regular G F S k hReg hClosed,?_⟩
    rw [Nat.even_iff,hParity,hEven]
    rfl

/-- In the even case the isolated exceptional pairs factor
automatically. Only the ordinary pieces require a coloring input. -/
theorem distinguished_boundary_residual_factor_even (G : MultiGraph V) (F : Finset (Copies G))
    (A B : Finset V) (hAB : Disjoint A B) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    F ∩ P.real G = ∅ →
    (∀ d : Bool, (d = true → B.Nonempty) →
      Nonempty ((boundaryIsolatedPiece G F (P.shore {if d then P.join.2 else P.join.1})).EdgeColoring k)) →
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  intro p P hCut hColor
  have hClosed (e : Copies G) (he : e ∈ F) : P.part (ends G e).1 = P.part (ends G e).2 := by
    by_contra hn
    exact notMem_empty e (hCut ▸ mem_inter.mpr ⟨he,(P.mem_real_iff G e).mpr hn⟩)
  apply boundary_factorization_of_closed_pieces G F P.part k hReg hClosed
  intro q
  have hShore : @Finset.filter V (fun v => P.part v = q) (fun _ => Classical.propDecidable _) univ =
      P.shore {q} := by
    ext v
    simp [QuotientParts.shore]
  rw [hShore]
  cases q with
  | inl d =>
    obtain ⟨d,hd⟩ := d
    cases d
    · exact hColor false hd
    · have hB := hd rfl
      have hq : P.join.2 = .inl ⟨true,hd⟩ := by
        simp [P,distinguishedBoundaryQuotient,hB,boundarySecondPart]
      have hc := hColor true hd
      rw [ite_eq_left (show true = true from rfl),hq] at hc
      exact hc
  | inr j =>
    obtain ⟨C,_⟩ := distinguished_boundary_residual_pairs_factor G F ∅ A B hAB M hPerfect k hReg
      hCut (fun e he => (notMem_empty e he).elim) j
    exact ⟨C⟩

end OverfullWork.ChenShan
