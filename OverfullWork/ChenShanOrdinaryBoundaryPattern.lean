module

public import OverfullWork.ChenShanBoundaryPatternSelection

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

/-- The information retained from a matching in Section 5.4.1.
The joining edges are recorded as unordered pairs of distinct cores. -/
structure OrdinaryBoundaryPattern (I Z : Type*) where
  internalPairs : Finset {e : Sym2 Z // ¬ e.IsDiag}
  assignedCore : Z → I
  joiningPairs : Finset {e : Sym2 I // ¬ e.IsDiag}

def OrdinaryBoundaryPattern.encoding (I Z : Type*) :
    OrdinaryBoundaryPattern I Z ≃
      Finset {e : Sym2 Z // ¬ e.IsDiag} × (Z → I) × Finset {e : Sym2 I // ¬ e.IsDiag} where
  toFun P := (P.internalPairs,P.assignedCore,P.joiningPairs)
  invFun P := ⟨P.1,P.2.1,P.2.2⟩
  left_inv := by intro P; cases P; rfl
  right_inv := by rintro ⟨_,_,_⟩; rfl

noncomputable instance {I Z : Type*} [Fintype I] [Fintype Z] :
    Fintype (OrdinaryBoundaryPattern I Z) :=
  Fintype.ofEquiv _ (OrdinaryBoundaryPattern.encoding I Z).symm

/-- The bound denoted by (b_4(t)) in (5.22). -/
def ordinaryBoundaryPatternBound (t : ℕ) : ℕ := 2^(t.choose 2) * 4^t * 2^6

theorem ordinary_boundary_pattern_card (I Z : Type*) [Fintype I] [Fintype Z] :
    Fintype.card (OrdinaryBoundaryPattern I Z) =
      2^((Fintype.card Z).choose 2) * Fintype.card I ^ Fintype.card Z * 2^((Fintype.card I).choose 2) := by
  rw [Fintype.card_congr (OrdinaryBoundaryPattern.encoding I Z)]
  simp only [Fintype.card_prod,Fintype.card_finset,Sym2.card_subtype_not_diag,Fintype.card_fun,mul_assoc]

theorem ordinary_boundary_pattern_card_le (I Z : Type*) [Fintype I] [Fintype Z]
    (hI : Fintype.card I ≤ 4) (t : ℕ) (ht : Fintype.card Z ≤ t) :
    Fintype.card (OrdinaryBoundaryPattern I Z) ≤ ordinaryBoundaryPatternBound t := by
  rw [ordinary_boundary_pattern_card]
  have hPairsZ : (Fintype.card Z).choose 2 ≤ t.choose 2 := Nat.choose_le_choose _ ht
  have hPairsI : (Fintype.card I).choose 2 ≤ 6 :=
    (Nat.choose_le_choose _ hI).trans (by decide : (4 : ℕ).choose 2 ≤ 6)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hPairsZ)
    ((Nat.pow_le_pow_left hI _).trans (Nat.pow_le_pow_right (by decide) ht)))
    (Nat.pow_le_pow_right (by decide) hPairsI)

section Weights

variable {I Z J V : Type*} [Fintype I] [Fintype Z] [Fintype J]

/-- The total scaled mass of one ordinary-core pattern. -/
noncomputable def ordinaryBoundaryPatternWeight (pattern : J → OrdinaryBoundaryPattern I Z)
    (weight : J → ℝ) (p : OrdinaryBoundaryPattern I Z) : ℝ :=
  ∑ j ∈ univ.filter (fun j => pattern j = p), weight j

theorem sum_ordinary_boundary_pattern_weight (pattern : J → OrdinaryBoundaryPattern I Z)
    (weight : J → ℝ) :
    (∑ p, ordinaryBoundaryPatternWeight pattern weight p) = ∑ j, weight j := by
  simp only [ordinaryBoundaryPatternWeight,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [eq_comm]

theorem ordinary_boundary_pattern_weighted_statistic (pattern : J → OrdinaryBoundaryPattern I Z)
    (weight : J → ℝ) (stat : OrdinaryBoundaryPattern I Z → ℝ) :
    (∑ p, ordinaryBoundaryPatternWeight pattern weight p * stat p) =
      ∑ j, weight j * stat (pattern j) := by
  simp only [ordinaryBoundaryPatternWeight,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [ite_mul,zero_mul]
  simp [eq_comm]

omit [Fintype I] [Fintype Z] in
/-- An internal exceptional pair pins each realizing matching to one
physical edge. Simplicity caps the scaled weight of its pattern at one. -/
theorem ordinary_boundary_pattern_internal_pair_weight_le_one [Fintype V]
    (pattern : J → OrdinaryBoundaryPattern I Z) (weight : J → ℝ)
    (M : J → SimpleGraph V) (G : SimpleGraph V) (embed : Z ↪ V)
    (hw : ∀ j, 0 ≤ weight j)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then weight j else 0) =
      (MultiGraph.ofSimpleGraph G).mult e)
    (hPair : ∀ j (e : {p : Sym2 Z // ¬ p.IsDiag}),
      e ∈ (pattern j).internalPairs → Sym2.map embed e.val ∈ (M j).edgeFinset)
    (p : OrdinaryBoundaryPattern I Z) (hp : p.internalPairs.Nonempty) :
    ordinaryBoundaryPatternWeight pattern weight p ≤ 1 := by
  obtain ⟨pair,hpair⟩ := hp
  let e := Sym2.map embed pair.val
  have hLe : ordinaryBoundaryPatternWeight pattern weight p ≤
      ∑ j, if e ∈ (M j).edgeFinset then weight j else 0 := by
    unfold ordinaryBoundaryPatternWeight
    rw [sum_filter]
    apply sum_le_sum
    intro j _
    by_cases he : pattern j = p
    · have hm : e ∈ (M j).edgeFinset := hPair j pair (he.symm ▸ hpair)
      simp [he,hm]
    · simp only [ite_eq_right he]
      split
      · exact hw j
      · exact le_rfl
  rw [hMarg] at hLe
  exact hLe.trans (by
    change ((if e ∈ G.edgeSet then 1 else 0 : ℕ) : ℝ) ≤ 1
    split <;> norm_num)

set_option maxHeartbeats 900000 in
/-- Select the frequent pattern in Lemma 5.27 and reserve half of
its weight. At the stated order the pattern has no internal pair,
and its reserved integer weight is at least a third of the average. -/
theorem exists_frequent_ordinary_boundary_pattern [Nonempty I]
    (pattern : J → OrdinaryBoundaryPattern I Z) (weight : J → ℝ)
    (k t : ℕ) (hI : Fintype.card I ≤ 4) (ht : Fintype.card Z ≤ t)
    (hk : 6 * ordinaryBoundaryPatternBound t ≤ k) (hTotal : ∑ j, weight j = k)
    (hInternal : ∀ p, p.internalPairs.Nonempty → ordinaryBoundaryPatternWeight pattern weight p ≤ 1) :
    ∃ (p : OrdinaryBoundaryPattern I Z) (r₀ : ℕ),
      (∀ p', ordinaryBoundaryPatternWeight pattern weight p' ≤ ordinaryBoundaryPatternWeight pattern weight p) ∧
      p.internalPairs = ∅ ∧
      (k : ℝ) / ordinaryBoundaryPatternBound t ≤ ordinaryBoundaryPatternWeight pattern weight p ∧
      r₀ = ⌊ordinaryBoundaryPatternWeight pattern weight p / 2⌋₊ ∧
      (k : ℝ) / (3 * ordinaryBoundaryPatternBound t) ≤ r₀ ∧
      (r₀ : ℝ) ≤ ordinaryBoundaryPatternWeight pattern weight p := by
  let W := ordinaryBoundaryPatternWeight pattern weight
  let b := ordinaryBoundaryPatternBound t
  let pEmpty : OrdinaryBoundaryPattern I Z := ⟨∅,fun _ => Classical.choice inferInstance,∅⟩
  have hNonempty : (univ : Finset (OrdinaryBoundaryPattern I Z)).Nonempty := ⟨pEmpty,mem_univ _⟩
  obtain ⟨p,_,hMax⟩ := exists_max_image univ W hNonempty
  have hMax' (p' : OrdinaryBoundaryPattern I Z) : W p' ≤ W p := hMax p' (mem_univ _)
  have hSum : (∑ p', W p') = k := (sum_ordinary_boundary_pattern_weight pattern weight).trans hTotal
  have hb : 0 < (b : ℝ) := by dsimp [b,ordinaryBoundaryPatternBound]; positivity
  have hK : (6 : ℝ) * b ≤ k := by exact_mod_cast hk
  have hWpos : 0 < W p := by
    by_contra! hn
    have he : (∑ p', W p') ≤ 0 := sum_nonpos (fun q _ => (hMax' q).trans hn)
    rw [hSum] at he
    linarith only [hK,hb,he]
  have hAvg : (k : ℝ) / b ≤ W p := by
    apply (div_le_iff₀ hb).mpr
    have hp : (k : ℝ) ≤ (Fintype.card (OrdinaryBoundaryPattern I Z) : ℝ) * W p := by
      rw [← hSum]
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        (sum_le_sum (s := univ) (fun q _ => hMax' q))
    have hc : (Fintype.card (OrdinaryBoundaryPattern I Z) : ℝ) ≤ b := by
      exact_mod_cast ordinary_boundary_pattern_card_le I Z hI t ht
    simpa only [mul_comm (W p)] using hp.trans (mul_le_mul_of_nonneg_right hc hWpos.le)
  have hSix : (6 : ℝ) ≤ W p := ((le_div_iff₀ hb).mpr hK).trans hAvg
  have hInternal' : p.internalPairs = ∅ := by
    by_contra hn
    have he := hInternal p (nonempty_iff_ne_empty.mpr hn)
    change W p ≤ 1 at he
    linarith only [hSix,he]
  let r := ⌊W p / 2⌋₊
  have hrUpper : (r : ℝ) ≤ W p / 2 := Nat.floor_le (by positivity)
  have hrLower : W p / 2 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hThird : W p / 3 ≤ r := by linarith only [hSix,hrLower]
  have hAvgThird : (k : ℝ) / (3*b) ≤ W p / 3 := by
    rw [mul_comm (3:ℝ),← div_div]
    exact div_le_div_of_nonneg_right hAvg (by norm_num)
  exact ⟨p,r,hMax',hInternal',hAvg,rfl,hAvgThird.trans hThird,by linarith only [hWpos,hrUpper]⟩

end Weights

end OverfullWork.ChenShan
