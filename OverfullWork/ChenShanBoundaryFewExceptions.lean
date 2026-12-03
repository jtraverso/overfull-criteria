module

public import OverfullWork.ChenShanBoundaryFactorization

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

variable {V : Type u} [Fintype V]

/-- Each internal exceptional pair occupies two distinct vertices
and pairs from one perfect matching are disjoint. -/
theorem boundary_matching_internal_pair_count (M : SimpleGraph V)
    (A B Z : Finset V) (hPerfect : ∀ v, ∃! w, M.Adj v w) :
    2 * (boundaryPatternOfMatching M A B Z).internalPairs.card ≤ Z.card := by
  let p := boundaryPatternOfMatching M A B Z
  let footprint (e : {q : Sym2 ↥Z // ¬ q.IsDiag}) := e.val.toFinset
  have hDis : (↑p.internalPairs : Set {q : Sym2 ↥Z // ¬ q.IsDiag}).PairwiseDisjoint footprint := by
    intro e he f hf hn
    apply Finset.disjoint_left.mpr
    intro z hz hfz
    exact hn (matching_internal_edges_disjoint M A B Z hPerfect he hf
      (Sym2.mem_toFinset.mp hz) (Sym2.mem_toFinset.mp hfz))
  have hCard (e : {q : Sym2 ↥Z // ¬ q.IsDiag}) : (footprint e).card = 2 := by
    simp [footprint,Sym2.card_toFinset,e.property]
  have hAll : (p.internalPairs.biUnion footprint).card = 2 * p.internalPairs.card := by
    rw [card_biUnion hDis]
    simp [hCard,Nat.mul_comm]
  rw [← hAll]
  exact (card_le_univ _).trans_eq (Fintype.card_coe Z)

/-- Corollary 5.19. With at most five exceptional vertices each
realized pattern has at most four parts, so a pattern of maximum
weight suffices. Edmonds's law supplies the mixture. -/
theorem corollary519_factorization_five_exceptions (α ν τ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type u} [Fintype V] (G : MultiGraph V) (k a : ℕ)
        (A B : Finset V), Disjoint A B → A.Nonempty →
        ((A ∪ B)ᶜ : Finset V).card ≤ 5 →
        N ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ k →
        G.IsRegularOfDegree k → (∀ X : Finset V, Odd X.card → k ≤ G.cutSize X) →
        (a : ℝ) + 1 ≤ ε * Fintype.card V →
        (∀ b : Bool, let S := if b then B else A
          S.Nonempty → α * (Fintype.card V : ℝ) ≤ S.card ∧
            ∃ Q : SimpleGraph ↥S, Q ≤ G.supportGraph.induce (S : Set V) ∧
              (∀ v, k - a ≤ Q.degree v) ∧ ExpandsInside Q ν τ univ) →
        ∃ C : G.EdgeColoring k, C.IsFactorization := by
  let c : ℝ := 1 / boundaryPatternBound 5
  have hDen : 0 < boundaryPatternBound 5 := by unfold boundaryPatternBound; positivity
  have hc : 0 < c := div_pos zero_lt_one (by exact_mod_cast hDen)
  obtain ⟨ε,N,hε,hFactor⟩ := lemma518_boundary_factorization.{u,u} α c ν τ 5
    hα hαOne hc hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro V _ G k a A B hAB hA hZ hN hk hReg hOdd ha hCore
  have hkPos : 0 < k := by
    have hPos : (0 : ℝ) < Fintype.card V := by
      obtain ⟨v,_⟩ := hA
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨v⟩ : 0 < Fintype.card V)
    exact_mod_cast (mul_pos hα hPos).trans_le hk
  obtain ⟨S,w,hw,hPerfect,hTotal,hMarg⟩ :=
    regular_multigraph_scaled_perfect_matching_law G k hkPos hReg hOdd
  let Z := (A ∪ B)ᶜ
  let pat (i : ↥S) := boundaryPatternOfMatching i.val A B Z
  obtain ⟨p,hp⟩ := exists_boundaryPattern_weight_ge_average pat w
  rw [hTotal,Fintype.card_coe] at hp
  have hW : c * k ≤ boundaryPatternWeight pat w p := by
    refine le_trans ?_ hp
    have hSmall := boundaryPatternBound_mono hZ
    have hPos : 0 < boundaryPatternBound Z.card := by unfold boundaryPatternBound; positivity
    dsimp [c]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hPos)
      (by exact_mod_cast hSmall)
  have hRealized : ∃ i, pat i = p := by
    by_contra! hn
    have hz : boundaryPatternWeight pat w p = 0 := by
      unfold boundaryPatternWeight
      rw [filter_eq_empty_iff.mpr (fun i _ => hn i),sum_empty]
    have hh := (mul_pos hc (by exact_mod_cast hkPos)).trans_le hW
    exact hh.ne' hz
  obtain ⟨i,hi⟩ := hRealized
  have hPairs := boundary_matching_internal_pair_count i.val A B Z (hPerfect i)
  change 2 * (pat i).internalPairs.card ≤ Z.card at hPairs
  rw [hi] at hPairs
  have hZ' : Z.card ≤ 5 := hZ
  have hParts : p.internalPairs.card + (if B.Nonempty then 2 else 1) ≤ 4 := by
    split <;> omega
  exact hFactor G k a Subtype.val w A B hAB hA p hN hk hReg hOdd
    (fun i => (hw i).le) hTotal hMarg hPerfect hZ ha hW hParts hCore

/-- Corollary 5.20. The one-core and two-core cases needed after
contracting odd parts follow with the same uniform thresholds. -/
theorem corollary520_factorization_few_exceptions (α ν τ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type u} [Fintype V] (G : MultiGraph V) (k a : ℕ)
        (A B : Finset V), Disjoint A B → A.Nonempty →
        ((B = ∅ ∧ ((A ∪ B)ᶜ : Finset V).card ≤ 3) ∨
          (B.Nonempty ∧ ((A ∪ B)ᶜ : Finset V).card ≤ 2)) →
        N ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ k →
        G.IsRegularOfDegree k → (∀ X : Finset V, Odd X.card → k ≤ G.cutSize X) →
        (a : ℝ) + 1 ≤ ε * Fintype.card V →
        (∀ b : Bool, let S := if b then B else A
          S.Nonempty → α * (Fintype.card V : ℝ) ≤ S.card ∧
            ∃ Q : SimpleGraph ↥S, Q ≤ G.supportGraph.induce (S : Set V) ∧
              (∀ v, k - a ≤ Q.degree v) ∧ ExpandsInside Q ν τ univ) →
        ∃ C : G.EdgeColoring k, C.IsFactorization := by
  obtain ⟨ε,N,hε,hFactor⟩ := corollary519_factorization_five_exceptions.{u}
    α ν τ hα hαOne hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro V _ G k a A B hAB hA hZ
  exact hFactor G k a A B hAB hA (hZ.elim (fun hz => hz.2.trans (by decide))
    (fun hz => hz.2.trans (by decide)))

end OverfullWork.ChenShan
