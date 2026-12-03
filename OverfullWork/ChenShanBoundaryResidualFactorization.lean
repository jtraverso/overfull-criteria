module

public import OverfullWork.ChenShanBoundaryConcretePiece
public import OverfullWork.ChenShanBoundaryOddAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

noncomputable local instance boundaryFactorCopyDecidableEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 900000 in
/-- Step 4 of Lemma 5.18. The residual of the actual second
palette factors once its numerical budgets fit the common
choice of parameters for Lemma 5.15. -/
theorem boundary_factor_second_residual (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (hA : A.Nonempty)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (h ℓ a r₀ d s N : ℕ) (α ε ν τ : ℝ)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hνOne : ν ≤ 1)
    (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hReg : G.IsRegularOfDegree h) (hZ : ((A ∪ B)ᶜ : Finset V).card ≤ s)
    (hSmall : a + 1 ≤ d) (hExceptional : h - r₀ + a ≤ d) (hSlack : 3 * d ≤ h - ℓ)
    (hFactor : BoundaryPieceFactorizer.{u,u} s N α ε (ν / 2) (2 * τ))
    (H : Fin ℓ → Finset (Copies G)) (L : Finset (Copies G))
    (hHP : ∀ c v, (quotientIncidences (ends G) (H c) v).card = 1)
    (hHD : ∀ c c', c ≠ c' → Disjoint (H c) (H c')) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    let F := univ \ univ.biUnion H
    P.real G \ univ.biUnion H = L → L.card = (if P.oddCase then h - ℓ else 0) →
    (∀ e ∈ L, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
      ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) →
    (∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card) →
    (∀ b : Bool, let S := if b then B else A
      S.Nonempty →
      (∀ v : ↥S, h - a ≤ (G.supportGraph.induce (S : Set V)).degree v) ∧
      N + 1 ≤ S.card ∧ α * (S.card : ℝ) ≤ ((h - ℓ : ℕ) : ℝ) ∧
      ((a + 1 : ℕ) : ℝ) ≤ ε * ((S.card - 1 : ℕ) : ℝ) ∧
      4 ≤ τ * (S.card : ℝ) ∧ 8 ≤ ν * (S.card : ℝ) ∧
      ∃ (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V)),
        ExpandsInside R ν τ univ ∧ ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR)) →
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring (h - ℓ), C.IsFactorization := by
  intro p P F hLeft hL hBetween hReserve hCore
  let k := h - ℓ
  have hLeft' : @Inter.inter (Finset (Copies G)) (@instInter _ (fun a b => Sigma.instDecidableEqSigma a b))
      F (P.real G) = L := by
    rw [← hLeft]
    ext e
    simp only [F,mem_inter,mem_sdiff,mem_univ,true_and,and_comm]
  have hRF : (boundaryGraphOfCopies G F).IsRegularOfDegree k := by
    simpa [k,F] using boundary_residual_regular G h hReg H hHP hHD
  apply distinguished_boundary_residual_factor_of_core_pieces G F L A B hAB hA M hPerfect k hRF
    hLeft' hL hBetween
  intro b S T hS
  obtain ⟨hMin,hSize,hDensity,hError,hWindow,hSurplus,R,hR,hExp,hUnused⟩ := hCore b hS
  obtain ⟨_,hMin',hRetained⟩ := boundary_second_residual_core G S h a hReg H hHP hHD
    hMin R hR hUnused
  rw [Fintype.card_fin] at hMin'
  have hCross (v : V) (hv : v ∈ S) : crossingIncidence G S v ≤ a :=
    (boundary_core_support_degree_and_exterior G S h a hReg _ le_rfl hMin ⟨v,hv⟩).2
  have hBoth := distinguished_boundary_factor_core_pieces G F L A B hAB M hPerfect h k a r₀ d s N
    α ε ν τ hα hε hν hνOne hτ hτHalf hReg hRF hZ hSmall hExceptional hSlack hFactor
    hLeft' hL hBetween hReserve b hCross hSize hDensity hError hWindow hSurplus hMin' R hRetained hExp
  exact ⟨fun ho => let ⟨C,_⟩ := hBoth.1 ho; ⟨C⟩,
    fun he => let ⟨C,_⟩ := hBoth.2 he; ⟨C⟩⟩

/-- Restore the colors deleted in either boundary stage, using
the original copy labels and a palette disjoint from the residual. -/
theorem boundary_restore_deleted_palette (G : MultiGraph V) {I : Type*} [Fintype I] (h : ℕ)
    (hReg : G.IsRegularOfDegree h) (hLe : Fintype.card I ≤ h)
    (H : I → Finset (Copies G))
    (hHP : ∀ c v, (quotientIncidences (ends G) (H c) v).card = 1)
    (hHD : ∀ c c', c ≠ c' → Disjoint (H c) (H c'))
    (hColor : Nonempty ((boundaryGraphOfCopies G (univ \ univ.biUnion H)).EdgeColoring (h - Fintype.card I))) :
    ∃ C : G.EdgeColoring h, C.IsFactorization := by
  let ℓ := Fintype.card I
  let eqv : I ≃ Fin ℓ := Fintype.equivFin I
  let gone := univ.biUnion H
  let left := (univ : Finset (Copies G)) \ gone
  have hMem (e : ↥gone) : ∃ c, e.val ∈ H c := by
    simpa only [gone,mem_biUnion,mem_univ,true_and] using e.property
  let c (e : ↥gone) : Fin ℓ := eqv (hMem e).choose
  have hCol (e : ↥gone) (i : I) : c e = eqv i ↔ e.val ∈ H i := by
    constructor
    · intro hi
      exact (eqv.injective hi) ▸ (hMem e).choose_spec
    · intro hi
      by_contra hn
      exact Finset.disjoint_left.mp (hHD _ i (fun h => hn (congrArg eqv h))) (hMem e).choose_spec hi
  have hPerfect (v : V) (i : Fin ℓ) :
      ∃! e : ↥gone, Incident (ends G) e.val v ∧ c e = i := by
    let j := eqv.symm i
    have hj : eqv j = i := eqv.apply_symm_apply i
    obtain ⟨e,he⟩ := card_eq_one.mp (hHP j v)
    have hHit := mem_filter.mp (show e ∈ quotientIncidences (ends G) (H j) v from he.symm ▸ mem_singleton_self e)
    have heGone : e ∈ gone := mem_biUnion.mpr ⟨j,mem_univ _,hHit.1⟩
    refine ⟨⟨e,heGone⟩,⟨hHit.2,((hCol _ j).mpr hHit.1).trans hj⟩,?_⟩
    rintro e' ⟨hI,hColor'⟩
    apply Subtype.ext
    have h : e'.val ∈ quotientIncidences (ends G) (H j) v :=
      mem_filter.mpr ⟨(hCol e' j).mp (hColor'.trans hj.symm),hI⟩
    exact mem_singleton.mp (he ▸ h)
  have hRegGone : (boundaryGraphOfCopies G gone).IsRegularOfDegree ℓ := by
    intro v
    dsimp only [gone]
    rw [boundary_graph_of_copies_degree,boundary_removed_vertex_incidence_card (ends G) H hHP hHD]
  obtain ⟨C,_⟩ := boundary_factorization_of_perfect_palette G gone ℓ hRegGone c hPerfect
  obtain ⟨D⟩ := hColor
  have hEq : (boundaryGraphOfCopies G gone).addCopies (boundaryGraphOfCopies G left) = G := by
    apply MultiGraph.ext_mult
    intro p
    change (gone.filter (fun e => e.1 = p)).card + (left.filter (fun e => e.1 = p)).card = _
    have hPart : (gone.filter (fun e => e.1 = p)) ∪ (left.filter (fun e => e.1 = p)) =
        univ.filter (fun e : Copies G => e.1 = p) := by
      ext e
      simp only [left,mem_union,mem_filter,mem_sdiff,mem_univ,true_and]
      tauto
    have hDis : Disjoint (gone.filter (fun e => e.1 = p)) (left.filter (fun e => e.1 = p)) := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      exact (mem_sdiff.mp (mem_filter.mp he').1).2 (mem_filter.mp he).1
    rw [← card_union_of_disjoint hDis,hPart,edge_fibre_card]
  have hSum : ℓ + (h - ℓ) = h := Nat.add_sub_of_le hLe
  have hCombined : G.EdgeColoring h := hEq ▸ hSum ▸ C.addCopies D
  exact ⟨hCombined,hCombined.isFactorization_of_regular hReg⟩

end OverfullWork.ChenShan
