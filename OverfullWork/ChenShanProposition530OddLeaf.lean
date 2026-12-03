module

public import OverfullWork.ChenShanProposition530Central

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies KLOS ShannonColouring
open scoped Classical

variable {V Q : Type*} [Fintype V]

noncomputable local instance (priority := high) oddLeafCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

/-- Every unselected path contributes exactly one boundary copy at
each of the two odd parts. -/
theorem lemma530_two_odd_leaf_boundary_card
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G))
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hInc : ∀ c q, let deg := (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card
      deg ≤ 2 ∧ deg % 2 = if q = P.join.1 ∨ q = P.join.2 then 1 else 0)
    (q : Q) (hq : q = P.join.1 ∨ q = P.join.2) :
    (crossingCopies (ends G) F (P.shore {q})).card = k := by
  let g := fun e : Copies G => (P.part (ends G e).1,P.part (ends G e).2)
  let U := univ.biUnion L
  have hEq : crossingCopies (ends G) F (P.shore {q}) = quotientIncidences g U q := by
    ext e
    have hC (x : Copies G) : CopyCrosses (P.shore {q}) (ends G x) ↔
        (g x).1 = q ∧ (g x).2 ≠ q ∨ (g x).2 = q ∧ (g x).1 ≠ q := by
      simp only [CopyCrosses,QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton,g]
    constructor
    · intro hx
      obtain ⟨he,hC'⟩ := mem_filter.mp hx
      have hC₀ := (hC e).mp hC'
      have hR : e ∈ P.real G := (P.mem_real_iff G e).mpr (by
        intro h
        rcases hC₀ with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact hb (h.symm.trans ha)
        · exact hb (h.trans ha))
      exact mem_filter.mpr ⟨(hCover e).mp ⟨he,hR⟩,hC₀.imp And.left And.left⟩
    · intro hx
      obtain ⟨he,hI⟩ := mem_filter.mp hx
      obtain ⟨hF,hR⟩ := (hCover e).mpr he
      have hn := (P.mem_real_iff G e).mp hR
      exact mem_filter.mpr ⟨hF,(hC e).mpr (hI.elim (fun h => Or.inl ⟨h,fun hx => hn (h.trans hx.symm)⟩)
        (fun h => Or.inr ⟨h,fun hx => hn (hx.trans h.symm)⟩))⟩
  have hOne (c : Fin k) : (quotientIncidences g (L c) q).card = 1 := by
    obtain ⟨hle,hpar⟩ := hInc c q
    change (quotientIncidences g (L c) q).card ≤ 2 at hle
    change (quotientIncidences g (L c) q).card % 2 = _ at hpar
    rw [ite_eq_left hq] at hpar
    omega
  have hCard : (quotientIncidences g U q).card = ∑ c, (quotientIncidences g (L c) q).card := by
    unfold quotientIncidences U
    rw [filter_biUnion]
    exact card_biUnion (fun _ _ _ _ h => (hDis h).mono (filter_subset _ _) (filter_subset _ _))
  rw [hEq,hCard]
  simp [hOne]

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
/-- Factor an odd residual part with its boundary contracted to one vertex,
using the one-core instance of Corollary 5.20. -/
theorem lemma530_odd_leaf_factorization (α ν τ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type*} [Fintype V] (G : MultiGraph V) (F : Finset (Copies G))
        (S : Finset V) (k a : ℕ),
      let W := Option ↥S
      let M := boundaryContractedPiece G F S
      let R := boundaryGraphOfCopies G F
      let K := R.supportGraph.induce (S : Set V)
      Odd S.card → R.IsRegularOfDegree k →
      (crossingCopies (ends G) F S).card = k →
      0 < k → 10*a ≤ k →
      N ≤ Fintype.card W → α * (Fintype.card W : ℝ) ≤ k →
      α * (Fintype.card W : ℝ) ≤ S.card → (a : ℝ) + 1 ≤ ε * Fintype.card W →
      (∀ v, k-a ≤ K.degree v) → ExpandsInside K ν τ univ →
      τ * S.card ≤ (k : ℝ)/10 → (k : ℝ) < (ν*S.card)^2 →
      ∃ C : M.EdgeColoring k, C.IsFactorization := by
  obtain ⟨ε,N,hε,hFactor⟩ := corollary520_factorization_few_exceptions α ν τ hα hαOne hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro V _ G F S k a W M R K hOdd hReg hCut hk ha hN hDensity hSize hError hMin hExp hRange hScale
  have hRegM := boundary_contracted_regular G F S k hReg hCut
  have hτ₀ : τ ≤ 1/2 := by linarith only [hτ,hαOne]
  let A : Finset W := univ.erase none
  obtain ⟨hCard,hComp,hMin',hExp',hOdd'⟩ := lemma528_contracted_core_ready G F S k a ν τ
    hOdd hRegM hMin hExp hk ha hν.le hτ₀ hRange hScale
  have hPos : A.Nonempty := card_pos.mp (by
    rw [show A.card = S.card from hCard]
    exact Odd.pos hOdd)
  have hD : (inferInstance : DecidableEq W) = Classical.decEq W := Subsingleton.elim _ _
  have hFactorM : Nonempty (@MultiGraph.EdgeColoring W _ (Classical.decEq W) M k) := by
    letI : DecidableEq W := Classical.decEq W
    have hReg' : @MultiGraph.IsRegularOfDegree W _ (Classical.decEq W) M k := by
      rw [← hD]
      exact hRegM
    have hOddCuts (X : Finset W) (hX : Odd X.card) :
        k ≤ @MultiGraph.cutSize W _ (Classical.decEq W) M X := by
      rw [← hD]
      exact hOdd' X hX
    have hComp' : (@compl (Finset W) (@BooleanAlgebra.toCompl _
        (@Finset.booleanAlgebra W _ (Classical.decEq W))) A).card = 1 := by
      rw [← hD]
      exact hComp
    have hSize' : α * (Fintype.card W : ℝ) ≤ A.card := by
      rw [show A.card = S.card from hCard]
      exact hSize
    obtain ⟨C,_⟩ := hFactor M k a A ∅ (by simp) hPos
      (Or.inl ⟨rfl,by simpa only [union_empty,hComp'] using (show 1 ≤ 3 by decide)⟩)
      hN hDensity hReg' hOddCuts hError (by
        intro b
        cases b
        · dsimp only
          intro _
          exact ⟨hSize',_,le_rfl,hMin',lemma530_expansion_instances hExp'⟩
        · simp)
    exact ⟨C⟩
  rw [← hD] at hFactorM
  obtain ⟨C⟩ := hFactorM
  exact ⟨C,C.isFactorization_of_regular hRegM⟩

/-- Match the colors of a factored leaf to a palette assigning one
original boundary copy to each color. -/
theorem lemma530_align_odd_leaf_palette
    (G : MultiGraph V) (F : Finset (Copies G)) (S : Finset V) (k : ℕ)
    (B : Fin k → Finset (Copies G))
    (hSingle : ∀ c, (B c).card = 1)
    (hDis : Pairwise fun c d => Disjoint (B c) (B d))
    (hCross : crossingCopies (ends G) F S = univ.biUnion B)
    (hReg : (boundaryContractedPiece G F S).IsRegularOfDegree k)
    (hFactor : Nonempty ((boundaryContractedPiece G F S).EdgeColoring k)) :
    ∃ J : Fin k → Finset (Copies G),
      (∀ c, J c ⊆ boundaryShoreCopies G F S) ∧
      (∀ c v, v ∈ S → (quotientIncidences (ends G) (J c) v).card = 1) ∧
      (Pairwise fun c d => Disjoint (J c) (J d)) ∧
      ∀ c, crossingCopies (ends G) (J c) S = B c := by
  let D := singletonBoundaryColors B
  have hD : D = univ := by
    ext c
    simp [D,singletonBoundaryColors,hSingle]
  have hK : D.card = k := by rw [hD,card_univ,Fintype.card_fin]
  have hR : (boundaryContractedPiece G F S).IsRegularOfDegree D.card := by rwa [hK]
  have hF : Nonempty ((boundaryContractedPiece G F S).EdgeColoring D.card) := by rwa [hK]
  have hB : crossingCopies (ends G) F S = D.biUnion B := by rwa [hD]
  obtain ⟨J,hJ,hPerfect,hJD,hAgree⟩ := lemma528_relabel_contracted_singletons G S F k B hDis hB hR hF
  let lift (c : Fin k) : ↥D := ⟨c,hD.symm ▸ mem_univ c⟩
  exact ⟨J ∘ lift,fun c => hJ (lift c),fun c => hPerfect (lift c),
    fun c d hn => hJD (fun h => hn (congrArg Subtype.val h)),fun c => hAgree (lift c)⟩

end OverfullWork.ChenShan
