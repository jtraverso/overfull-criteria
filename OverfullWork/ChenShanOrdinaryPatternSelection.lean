module

public import OverfullWork.ChenShanOrdinaryPatternCuts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies
open scoped Classical

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J] [Nonempty I]

/-- The bundles of Lemma 5.27 are exceptional-to-core and core-to-core
edge sets. Patterns with internal pairs will receive zero colors. -/
abbrev OrdinaryPatternBundle (I Z : Type*) :=
  (Z × I) ⊕ {p : Sym2 I // ¬p.IsDiag}

noncomputable def ordinaryPatternUses {Z : Type*} (j : OrdinaryPatternBundle I Z)
    (p : OrdinaryBoundaryPattern I Z) : Bool :=
  match j with
  | .inl (z,i) => decide (¬p.paired z ∧ p.assignedCore z = i)
  | .inr e => decide (e ∈ p.joiningPairs)

noncomputable def ordinaryPatternBundleEdges (G : SimpleGraph V) (U : I → Finset V)
    (j : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)) : Finset (Sym2 V) :=
  match j with
  | .inl (z,i) => (G.neighborFinset z.val ∩ U i).map (Sym2.mkEmbedding z.val)
  | .inr e => ordinaryJoiningBundle G U e.val

theorem ordinary_pattern_bundle_card_le (U : I → Finset V) (t : ℕ)
    (hI : Fintype.card I ≤ 4) (ht : ((univ.biUnion U)ᶜ : Finset V).card ≤ t) :
    Fintype.card (OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V)) ≤ 4*t+6 := by
  simp only [OrdinaryPatternBundle,Fintype.card_sum,Fintype.card_prod,Sym2.card_subtype_not_diag,
    Fintype.card_coe]
  have hPair : (Fintype.card I).choose 2 ≤ 6 :=
    (Nat.choose_le_choose _ hI).trans (by decide)
  exact (Nat.add_le_add (Nat.mul_le_mul ht hI) hPair).trans_eq (by rw [Nat.mul_comm t 4])

theorem ordinary_pattern_bundle_has_witness (G M : SimpleGraph V) (U : I → Finset V)
    (C : CompressedOrdinaryMatching M U) (hM : ∀ v, ∃! w, M.Adj v w) (hMG : M ≤ G)
    (j : OrdinaryPatternBundle I ↥((univ.biUnion U)ᶜ : Finset V))
    (hj : ordinaryPatternUses j C.pattern = true) :
    ∃ e ∈ ordinaryPatternBundleEdges G U j, e ∈ M.edgeFinset := by
  rcases j with ⟨z,i⟩ | p
  · have hj' : ¬ C.pattern.paired z ∧ C.pattern.assignedCore z = i := by
      simpa only [ordinaryPatternUses,decide_eq_true_eq] using hj
    obtain ⟨v,hv,hAdj⟩ := C.exception_in_assigned_core hM z (by
      intro w hw he
      exact hj'.1 ((C.paired_iff_has_exceptional_partner z).mpr ⟨w,hw,he⟩))
    rw [hj'.2] at hv
    exact ⟨s(z.val,v),
      mem_map.mpr ⟨v,mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (hMG hAdj),hv⟩,rfl⟩,
      mem_edgeFinset.mpr hAdj⟩
  · have hp : p ∈ C.pattern.joiningPairs := by simpa only [ordinaryPatternUses,decide_eq_true_eq] using hj
    obtain ⟨e,⟨he,hPair⟩,_⟩ := C.joining_pair_unique_copy p hp
    have hNo : e ∉ ordinaryBoundaryFixedCopies M U := (mem_sdiff.mp he).2
    have heM : e.1 ∈ M.edgeSet := by
      by_contra he'
      have he'' := e.2.isLt
      change e.2.val < (ofSimpleGraph M).mult e.1 at he''
      simp [ofSimpleGraph,he'] at he''
    have eM := mem_edgeFinset.mpr heM
    refine ⟨e.1,mem_filter.mpr ⟨edgeFinset_mono hMG eM,?_,?_⟩,eM⟩
    · intro v hv
      by_contra hv'
      apply hNo
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← endpoints_eq e.1,Sym2.mem_iff] at hv
      exact hv.elim (fun hh => Or.inl (hh ▸ mem_compl.mpr hv')) (fun hh => Or.inr (hh ▸ mem_compl.mpr hv'))
    · rw [← endpoints_eq e.1,Sym2.map_mk]
      exact hPair

set_option maxHeartbeats 1800000 in
/-- The rounded and filtered selection of Lemma 5.27, specialized to
the actual ordinary-core bundles and whole cuts. It supplies both
the lower bounds for odd whole cuts and the reserved forest bound. -/
theorem exists_selected_ordinary_boundary_patterns (G : SimpleGraph V) (U : I → Finset V)
    (M : J → SimpleGraph V) (C : ∀ j, CompressedOrdinaryMatching (M j) U) (w : J → ℝ)
    (k t a r₀ : ℕ) (hI : Fintype.card I ≤ 4) (hExc : ((univ.biUnion U)ᶜ : Finset V).card ≤ t)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hM : ∀ j v, ∃! u, (M j).Adj v u)
    (hw : ∀ j, 0 < w j) (hTotal : (∑ j, w j) = k)
    (hMarg : ∀ e : Sym2 V, (∑ j, if e ∈ (M j).edgeFinset then w j else 0) = (ofSimpleGraph G).mult e)
    (p₀ : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V))
    (hReserve : (r₀ : ℝ) ≤ ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w p₀)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let weight := ordinaryBoundaryPatternWeight (fun j => (C j).pattern) w
    let cap := fun j => ((ordinaryPatternBundleEdges G U j).card : ℝ)
    let cross := fun S p => p.cutCrossings S
    let cut := fun S => ((ofSimpleGraph G).cutSize (ordinaryPatternWholeCut U S) : ℝ)
    ∃ count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ,
      (∀ p, (count p : ℝ) ≤ (1 - η) * unreservedPatternWeight weight p₀ r₀ p) ∧
      (∀ p, 0 < count p → p.internalPairs = ∅) ∧
      (∀ p, 0 < count p → p.joiningPairs.card ≤ 3) ∧
      (∀ p, 0 < count p → ∃ j, (C j).pattern = p) ∧
      (∀ j, patternDemand ordinaryPatternUses (fun p => count p) j ≤ (1 - η) * cap j) ∧
      (∀ j, ordinaryPatternUses j p₀ = true →
        (r₀ : ℝ) + patternDemand ordinaryPatternUses (fun p => count p) j ≤ cap j) ∧
      (∀ j p, 0 < count p → ordinaryPatternUses j p = true → (t+8 : ℝ) * a ≤ η * cap j) ∧
      (∀ S, Even (ordinaryPatternWholeCut U S).card →
        (2 : ℝ)*a ≤ patternResidualCut cross cut count S ∨
          ∀ p, 0 < count p → cross S p = 0) ∧
      (∀ S, Odd (ordinaryPatternWholeCut U S).card →
        (k : ℝ) - ∑ p, (count p : ℝ) ≤ patternResidualCut cross cut count S) ∧
      (∀ S, (r₀ : ℝ) * cross S p₀ ≤ patternResidualCut cross cut count S) ∧
      r₀ + (∑ p, count p) ≤ k ∧
      (k : ℝ) - ∑ p, (count p : ℝ) ≤
        r₀ + (η*k + ordinaryBoundaryPatternBound t +
          (((4*t+6 : ℕ) : ℝ) * ((t+8 : ℝ) * a) + (2^(t+4) : ℕ) * ((2 : ℝ) * a)) / η) := by
  intro weight cap cross cut
  let Z : Finset V := (univ.biUnion U)ᶜ
  let evenCuts : Finset (Finset (I ⊕ ↥Z)) := univ.filter (fun S => Even (ordinaryPatternWholeCut U S).card)
  have hW (p : OrdinaryBoundaryPattern I ↥Z) : 0 ≤ weight p :=
    sum_nonneg (fun j _ => (hw j).le)
  have hSum : (∑ p, weight p) = k :=
    (sum_ordinary_boundary_pattern_weight _ w).trans hTotal
  have hCap (b : OrdinaryPatternBundle I ↥Z) : patternDemand ordinaryPatternUses weight b ≤ cap b := by
    unfold patternDemand
    have h := ordinary_boundary_pattern_demand_le_bundle_card (fun j => (C j).pattern) w G M
      (fun j => (hw j).le) hMarg (fun p => ordinaryPatternUses b p = true) (ordinaryPatternBundleEdges G U b)
      (fun j hj => ordinary_pattern_bundle_has_witness G (M j) U (C j) (hM j)
        (ordinary_pattern_support_le G M w hw hMarg j) b hj)
    convert h using 1
    apply sum_congr rfl
    intro p _
    by_cases hp : ordinaryPatternUses b p = true <;> simp [hp,weight]
  have hCross (S : Finset (I ⊕ ↥Z)) : (∑ p, weight p * cross S p) ≤ cut S :=
    ordinary_pattern_weighted_cut_le (ofSimpleGraph G) U M C w hDis hM (fun j => (hw j).le) hMarg S
  obtain ⟨count,hCount,hDemand,hReserve',hThinBundle,hEven,hDegree,hErr⟩ :=
    exists_boundary_pattern_selection weight p₀ k r₀ hW hSum hReserve η ((t+8 : ℝ)*a)
      ((2 : ℝ)*a) hη hη₁ (by positivity) (by positivity) univ evenCuts ordinaryPatternUses cap
      cross cut hCap hCross
  have hBelow (p : OrdinaryBoundaryPattern I ↥Z) : (count p : ℝ) ≤ unreservedPatternWeight weight p₀ r₀ p := by
    have hNonneg : 0 ≤ unreservedPatternWeight weight p₀ r₀ p := by
      by_cases hp : p = p₀
      · subst p
        simpa [unreservedPatternWeight] using sub_nonneg.mpr hReserve
      · simp [unreservedPatternWeight,hp,hW p]
    exact (hCount p).trans (mul_le_of_le_one_left hNonneg (by linarith only [hη]))
  have hBelowW (p : OrdinaryBoundaryPattern I ↥Z) : (count p : ℝ) ≤ weight p :=
    (hBelow p).trans (sub_le_self _ (by split <;> positivity))
  have hNoPair (p : OrdinaryBoundaryPattern I ↥Z) (hp : 0 < count p) : p.internalPairs = ∅ := by
    by_contra hn
    have he := ordinary_boundary_pattern_internal_pair_weight_le_one (fun j => (C j).pattern) w M G
      (Function.Embedding.subtype fun z => z ∈ Z) (fun j => (hw j).le) hMarg
      (fun j e he => (C j).internal_pair_in_matching e he) p (nonempty_iff_ne_empty.mpr hn)
    change weight p ≤ 1 at he
    have hU : unreservedPatternWeight weight p₀ r₀ p ≤ 1 :=
      (sub_le_self _ (by split <;> positivity)).trans he
    have hc := (hCount p).trans (mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hη₁))
    have hpos : (1 : ℝ) ≤ count p := by exact_mod_cast hp
    linarith only [hc,hpos,hη]
  have hFound (p : OrdinaryBoundaryPattern I ↥Z) (hp : 0 < count p) :
      ∃ j, (C j).pattern = p := by
    have hPos : 0 < weight p := lt_of_lt_of_le (by exact_mod_cast hp) (hBelowW p)
    by_contra! hn
    have he : weight p = 0 := by simp [weight,ordinaryBoundaryPatternWeight,hn]
    exact hPos.ne' he
  have hJoins (p : OrdinaryBoundaryPattern I ↥Z) (hp : 0 < count p) : p.joiningPairs.card ≤ 3 := by
    obtain ⟨j,rfl⟩ := hFound p hp
    have h := (C j).pattern_join_pairs_card.trans_le (C j).joining_card_le
    omega
  refine ⟨count,hCount,hNoPair,hJoins,hFound,hDemand,hReserve',fun j p hp hUse => hThinBundle j (mem_univ _) p hp hUse,
    fun S hS => hEven S (mem_filter.mpr ⟨mem_univ _,hS⟩),?_,?_,hDegree,?_⟩
  · intro S hOdd
    rw [← hSum]
    exact residual_odd_whole_cut_of_patterns weight count cross cut S hBelowW
      (fun p hp => ordinary_positive_pattern_crosses_odd_whole_cut U M C w hDis hM S hOdd p hp)
      (hCross S)
  · intro S
    exact ordinary_reserved_pattern_residual_cut weight p₀ r₀ count (cross S) (cut S) hBelow (hCross S)
  · have hPat : (Fintype.card (OrdinaryBoundaryPattern I ↥Z) : ℝ) ≤ ordinaryBoundaryPatternBound t := by
      exact_mod_cast ordinary_boundary_pattern_card_le I ↥Z hI t (by rw [Fintype.card_coe]; exact hExc)
    have hBundles : ((univ : Finset (OrdinaryPatternBundle I ↥Z)).card : ℝ) ≤ ((4*t+6 : ℕ) : ℝ) := by
      rw [card_univ]
      exact_mod_cast ordinary_pattern_bundle_card_le U t hI hExc
    have hTest : (evenCuts.card : ℝ) ≤ (2^(t+4) : ℕ) := by
      have hct : Fintype.card (I ⊕ ↥Z) ≤ t+4 := by
        rw [Fintype.card_sum,Fintype.card_coe]
        exact (Nat.add_le_add hI hExc).trans_eq (Nat.add_comm 4 t)
      have hCe : evenCuts.card ≤ 2^(Fintype.card (I ⊕ ↥Z)) :=
        (card_le_univ _).trans_eq (Fintype.card_finset)
      exact_mod_cast hCe.trans (Nat.pow_le_pow_right (by decide) hct)
    have hDiv := div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right hBundles (by positivity : 0 ≤ (t+8 : ℝ)*a))
      (mul_le_mul_of_nonneg_right hTest (by positivity : 0 ≤ (2 : ℝ)*a))) hη.le
    exact hErr.trans (by linarith only [hPat,hDiv])

end OverfullWork.ChenShan
