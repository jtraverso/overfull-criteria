module

public import OverfullWork.ChenShanProposition530FourOddFinal
public import OverfullWork.ChenShanLemma527
public import OverfullWork.ChenShanExceptionalBoundaryReduction
public import OverfullWork.ChenShanTerminalExpansionRange

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l

noncomputable local instance (priority := high) terminalCopyDecEq {V : Type u} (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 1100000 in
/-- Factor a regular graph with a bounded exceptional set by applying
Lemma 5.27, Proposition 5.30, and restoring the deleted palette. -/
theorem lemma531_factor_bounded_cores (t : ℕ) (β ν σ : ℝ) (hβ : 0 < β) (hβOne : β ≤ 1)
    (hν : 0 < ν) (hνσ : ν ≤ σ)
    (hσ : σ ≤ (β / (3 * ordinaryBoundaryPatternBound t)) / 8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Nonempty V] [Fintype Q] [Nonempty Q]
        (g : SimpleGraph V) (U : Q → Finset V) (k a : ℕ),
      let n := Fintype.card V
      let G := ofSimpleGraph g
      N ≤ n → Even n → β*n ≤ k →
      G.IsRegularOfDegree k → G.NoOddOverfull k →
      3 ≤ Fintype.card Q → Fintype.card Q ≤ 4 →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, β*n ≤ (U i).card) →
      1 ≤ a → (a : ℝ) ≤ δ*n →
      (∀ i v, k-a ≤ (G.supportGraph.induce (U i : Set V)).degree v) →
      (∀ i, ExpandsInside (G.supportGraph.induce (U i : Set V)) ν σ univ) →
      ∃ C : G.EdgeColoring k, C.IsFactorization := by
  let B : ℝ := ordinaryBoundaryPatternBound t
  have hB : 1 ≤ B := by
    dsimp [B]
    have ht : 0 < ordinaryBoundaryPatternBound t := by unfold ordinaryBoundaryPatternBound; positivity
    exact_mod_cast (show 1 ≤ ordinaryBoundaryPatternBound t by omega)
  let α := β/(3*B)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαβ : α ≤ β := by
    apply (div_le_iff₀ (show 0 < 3*B by linarith only [hB])).mpr
    nlinarith only [hβ,hB]
  have hσβ : σ ≤ β/8 := hσ.trans (by linarith only [hαβ])
  obtain ⟨ν',τ',hν',hτ',hντ',hτLe,hReduce⟩ :=
    chen_shan_lemma527_uniform.{u,l} t β σ ν hβ hβOne hν hνσ hσβ
  obtain ⟨δF,NF,hδF,hFactor⟩ := chen_shan_proposition530.{u,l} α ν' τ'
    hα (hαβ.trans hβOne) hν' hντ' (hτLe.trans hσ)
  let θ := min δF (1/5)
  have hθ : 0 < θ := lt_min hδF (by norm_num : (0 : ℝ) < 1/5)
  obtain ⟨δ,N,hδ,hPack⟩ := hReduce θ hθ
  refine ⟨δ,max N NF,hδ,?_⟩
  intro V Q _ _ _ _ g U k a n G hn hEven hDensity hReg hNo hLo hHi hExc hDis hSize ha₁ ha hMin hExp
  obtain ⟨count,H,h,r₀,W,hHP,hHD,hR,hRNo,hSimple,hR₀,hR₁,hError,hWDis,hCover,hContain,hWMin,
    hWExp,hReserved⟩ := hPack g U k a ((le_max_left _ _).trans hn) hDensity hReg hNo hHi
      hExc hDis hSize ha₁ ha hMin hExp
  let I := OrdinaryPatternColor count
  let L : Finset (Copies G) := univ \ univ.biUnion H
  let R := boundaryGraphOfCopies G L
  have hN : α*n ≤ (r₀ : ℝ) := by
    calc
      α*n = (β*n)/(3*B) := by dsimp [α]; ring
      _ ≤ _ := (div_le_div_of_nonneg_right hDensity (show 0 ≤ 3*B by positivity)).trans hR₀
  have hkn : k ≤ n := by
    let v : V := Classical.choice inferInstance
    have hD := g.degree_lt_card_verts v
    rw [← degree_ofSimpleGraph,hReg] at hD
    exact hD.le
  have hℓ : Fintype.card I ≤ k := by
    let v : V := Classical.choice inferInstance
    have hCount := boundary_removed_vertex_incidence_card (ends G) H hHP hHD v
    have hLe := card_le_card (filter_subset_filter (fun e => Incident (ends G) e v)
      (subset_univ (univ.biUnion H)))
    change (quotientIncidences (ends G) (univ.biUnion H) v).card ≤
      (quotientIncidences (ends G) univ v).card at hLe
    rw [hCount,← boundary_graph_of_copies_degree] at hLe
    have he : boundaryGraphOfCopies G univ = G := MultiGraph.ext_mult (edge_fibre_card G)
    rwa [he,hReg] at hLe
  have hDegree : h = k-Fintype.card I := by
    let v : V := Classical.choice inferInstance
    have hRegL := boundary_residual_regular G k hReg H hHP hHD v
    exact (hR v).symm.trans hRegL
  have hEff : (max a (h-r₀) : ℕ) ≤ h-r₀+a := by omega
  have hErr : (max a (h-r₀) : ℕ) ≤ δF*n := by
    have he : ((max a (h-r₀) : ℕ) : ℝ) ≤ (h : ℝ)-r₀+a := by
      exact (Nat.cast_le.mpr hEff).trans_eq (by rw [Nat.cast_add,Nat.cast_sub hR₁])
    have hh : (h : ℝ) ≤ n := by exact_mod_cast (by omega : h ≤ n)
    exact he.trans (hError.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hh hδF.le)))
  have hMass : 4*h ≤ 5*r₀ := by
    have hθ₀ : θ ≤ 1/5 := min_le_right _ _
    have hh := mul_le_mul_of_nonneg_right hθ₀ (Nat.cast_nonneg (α := ℝ) h)
    exact_mod_cast (show (4:ℝ)*h ≤ 5*r₀ by linarith only [hError,hh,Nat.cast_nonneg (α := ℝ) a])
  have hParts (i : Q) : α*n ≤ (W i).card :=
    (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)).trans
      ((hSize i).trans (by exact_mod_cast card_le_card (hContain i)))
  obtain ⟨C,_⟩ := hFactor R W h (max a (h-r₀)) r₀ ((le_max_right _ _).trans hn) hEven
    (hN.trans (by exact_mod_cast hR₁)) hErr hR hRNo hSimple hLo hHi hWDis hCover hParts
    hWMin hWExp hMass hReserved
  exact boundary_restore_deleted_palette G k hReg hℓ H hHP hHD
    (by rw [← hDegree]; exact (⟨C⟩ : Nonempty (R.EdgeColoring h)))

set_option linter.style.haveILetI false in
/-- Restore a sequence of simple perfect-matching deletions, adding
one fresh color at every step of the reversed sequence. -/
theorem lemma531_restore_matching_deletions {V : Type u} [Fintype V]
    (G F : SimpleGraph V) (hTrace : Relation.ReflTransGen ClusterPerfectMatchingDeletion G F) :
    ∀ k, (ofSimpleGraph F).IsRegularOfDegree k → Nonempty ((ofSimpleGraph F).EdgeColoring k) →
      ∃ h, (ofSimpleGraph G).IsRegularOfDegree h ∧ Nonempty ((ofSimpleGraph G).EdgeColoring h) := by
  induction hTrace with
  | refl => exact fun k hR hC => ⟨k,hR,hC⟩
  | @tail A B _ hStep ih =>
    intro k hR hC
    obtain ⟨M,hMA,hM,rfl⟩ := hStep
    letI : DecidableRel (A \ M).Adj := fun a b => Classical.propDecidable ((A \ M).Adj a b)
    have hDegree (v : V) : M.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr (hM v)
    obtain ⟨C⟩ := hC
    let D : (ofSimpleGraph M).EdgeColoring 1 :=
      { col := fun e _ => (ofSimpleGraph M).mult e
        sum_col := by intro e; simp
        proper := by
          intro v _
          change (ofSimpleGraph M).degree v ≤ 1
          rw [degree_ofSimpleGraph,hDegree] }
    have hG : (ofSimpleGraph (A \ M)).addCopies (ofSimpleGraph M) = ofSimpleGraph A := by
      apply ext_mult
      intro e
      induction e using Sym2.inductionOn with
      | _ v w =>
        change (if A.Adj v w ∧ ¬ M.Adj v w then 1 else 0) + (if M.Adj v w then 1 else 0) =
          if A.Adj v w then 1 else 0
        by_cases hm : M.Adj v w
        · simp [hm,hMA hm]
        · simp [hm]
    have hOld : (ofSimpleGraph A).IsRegularOfDegree (k+1) := by
      intro v
      calc
        _ = ((ofSimpleGraph (A \ M)).addCopies (ofSimpleGraph M)).degree v :=
          (congrArg (fun K : MultiGraph V => K.degree v) hG).symm
        _ = k+1 := by rw [degree_addCopies,hR,degree_ofSimpleGraph,hDegree]
    let Colour (K : MultiGraph V) := Nonempty (K.EdgeColoring (k+1))
    exact ih (k+1) hOld ((congrArg Colour hG).mp ⟨C.addCopies D⟩)

end OverfullWork.ChenShan
