module

public import OverfullWork.ChenShanPerfectMatchingDecomposition

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies
open scoped Classical

private theorem sum_uniform_pi_at {I : Type*} [Fintype I]
    (F : I → Type*) [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)] (i : I) (j : F i) :
    (∑ f : (∀ i, F i), if f i = j then (1:ℝ)/Fintype.card (∀ u, F u) else 0) =
      (1:ℝ)/Fintype.card (F i) := by
  let E := Equiv.piSplitAt i F
  let R := ∀ k : {k // k ≠ i}, F k.val
  have hCard : Fintype.card (∀ u, F u) = Fintype.card (F i) * Fintype.card R := by
    rw [Fintype.card_congr E,Fintype.card_prod]
  have hp : (Fintype.card R:ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card R).ne'
  have hSum := Fintype.sum_equiv E
    (fun f => if f i = j then (1:ℝ)/Fintype.card (∀ u, F u) else 0)
    (fun f => if f.1 = j then (1:ℝ)/Fintype.card (∀ u, F u) else 0) (fun _ => rfl)
  rw [hSum,Fintype.sum_prod_type,sum_eq_single j]
  · simp only [eq_self,ite_true,sum_const,card_univ,nsmul_eq_mul,hCard,Nat.cast_mul]
    field_simp [hp] <;> rfl
  · intro k _ hk
    simp [hk]
  · simp

variable {V : Type*} [Fintype V]

/-- Label every edge of a simple matching by one of the copies in the
original multigraph. -/
abbrev MatchingCopyLabels (G : MultiGraph V) (M : SimpleGraph V) :=
  (e : M.edgeSet) → Fin (G.mult e.val)

/-- The indicated edge copy occurs in the labelled matching. -/
def matchingUsesCopy (G : MultiGraph V) {M : SimpleGraph V}
    (f : MatchingCopyLabels G M) (e : Copies G) : Prop :=
  ∃ h : e.1 ∈ M.edgeSet, f ⟨e.1,h⟩ = e.2

omit [Fintype V] in
private theorem matchingUsesCopy_iff {G : MultiGraph V} {M : SimpleGraph V}
    (f : MatchingCopyLabels G M) (e : Copies G) (h : e.1 ∈ M.edgeSet) :
    matchingUsesCopy G f e ↔ f ⟨e.1,h⟩ = e.2 := by
  constructor
  · rintro ⟨h',he⟩
    exact he
  · intro he
    exact ⟨h,he⟩

/-- The form of Theorem 3.8 used for regular multigraphs, with unit
marginal weight on each actual edge copy. -/
theorem regular_multigraph_scaled_labelled_matching_law
    (G : MultiGraph V) (k : ℕ) (hk : 0 < k)
    (hReg : G.IsRegularOfDegree k) (hCut : ∀ S : Finset V, Odd S.card → k ≤ G.cutSize S) :
    ∃ (S : Finset (SimpleGraph V))
      (w : (Σ M : ↥S, MatchingCopyLabels G M.val) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ M : ↥S, ∀ v, ∃! u, M.val.Adj v u) ∧
      (∑ i, w i) = k ∧ ∀ e : Copies G,
        (∑ i, if matchingUsesCopy G i.2 e then w i else 0) = 1 := by
  obtain ⟨S,p,hp,hPerfect,hSum,hMarg⟩ := regular_multigraph_scaled_perfect_matching_law G k hk hReg hCut
  have hPos (M : ↥S) (e : M.val.edgeSet) : 0 < G.mult e.val := by
    have hmem : e.val ∈ M.val.edgeFinset := by simpa only [mem_edgeFinset] using e.property
    have h := single_le_sum (s := univ) (f := fun N : ↥S =>
      if e.val ∈ N.val.edgeFinset then p N else 0)
      (fun N _ => by by_cases he : e.val ∈ N.val.edgeFinset <;> simp [he,(hp N).le]) (mem_univ M)
    rw [hMarg,ite_eq_left hmem] at h
    exact_mod_cast (hp M).trans_le h
  let w (i : Σ M : ↥S, MatchingCopyLabels G M.val) :=
    p i.1 * ((1:ℝ)/Fintype.card (MatchingCopyLabels G i.1.val))
  refine ⟨S,w,fun i => mul_nonneg (hp i.1).le (by positivity),hPerfect,?_,?_⟩
  · rw [Fintype.sum_sigma,← hSum]
    apply sum_congr rfl
    intro M _
    have : Nonempty (MatchingCopyLabels G M.val) := ⟨fun e => ⟨0,hPos M e⟩⟩
    have hc : (Fintype.card (MatchingCopyLabels G M.val):ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr this : 0 < Fintype.card (MatchingCopyLabels G M.val)).ne'
    change (∑ _ : MatchingCopyLabels G M.val, p M*((1:ℝ)/Fintype.card (MatchingCopyLabels G M.val))) = p M
    simp only [sum_const,card_univ,nsmul_eq_mul]
    field_simp [hc]
  · intro e
    rw [Fintype.sum_sigma]
    have hSingle (M : ↥S) :
        (∑ f : MatchingCopyLabels G M.val,
          if matchingUsesCopy G f e then w ⟨M,f⟩ else 0) =
          (if e.1 ∈ M.val.edgeFinset then p M else 0)/(G.mult e.1:ℝ) := by
      by_cases hm : e.1 ∈ M.val.edgeSet
      · have hm' : e.1 ∈ M.val.edgeFinset := by simpa only [mem_edgeFinset] using hm
        rw [ite_eq_left hm']
        letI (a : M.val.edgeSet) : Nonempty (Fin (G.mult a.val)) := ⟨⟨0,hPos M a⟩⟩
        simp only [matchingUsesCopy_iff _ e hm,w]
        have hAct := sum_uniform_pi_at (fun a : M.val.edgeSet => Fin (G.mult a.val))
          (⟨e.1,hm⟩ : M.val.edgeSet) e.2
        have hAct' : (∑ f : MatchingCopyLabels G M.val, if f ⟨e.1,hm⟩ = e.2
            then (1:ℝ)/Fintype.card (MatchingCopyLabels G M.val) else 0) =
            (1:ℝ)/G.mult e.1 := by
          simp only [Fintype.card_fin] at hAct
          convert hAct
        rw [← mul_one_div,← hAct',mul_sum]
        apply sum_congr rfl
        intro f _
        split_ifs <;> simp
      · have hm' : e.1 ∉ M.val.edgeFinset := by simpa only [mem_edgeFinset] using hm
        simp [matchingUsesCopy,hm,hm']
    simp_rw [hSingle]
    rw [← sum_div,hMarg]
    apply div_self
    exact_mod_cast (Nat.zero_lt_of_lt e.2.isLt).ne'

end OverfullWork.ChenShan
