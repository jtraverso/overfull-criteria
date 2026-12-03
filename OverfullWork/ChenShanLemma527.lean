module

public import OverfullWork.ChenShanOrdinaryBoundaryParameters

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies KLOS ShannonColouring
open scoped Classical

universe u w l

noncomputable local instance (priority := high) lemma527CopyDecidableEq {V : Type*} (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 2600000 in
/-- Lemma 5.27 with robust parameters chosen before the target
relative boundary error. -/
theorem chen_shan_lemma527_uniform (t : ℕ) (α σ ν : ℝ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hν : 0 < ν) (hνσ : ν ≤ σ)
    (hσα : σ ≤ α/8) :
    ∃ (νout τout : ℝ), 0 < νout ∧ 0 < τout ∧ νout ≤ τout ∧ τout ≤ σ ∧
      ∀ θ : ℝ, 0 < θ → ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {I : Type l} [Fintype I] [Nonempty I]
        (G : SimpleGraph V) (U : I → Finset V) (k a : ℕ),
      let n := Fintype.card V
      let g := ofSimpleGraph G
      N ≤ n → α*n ≤ (k : ℝ) →
      g.IsRegularOfDegree k → g.NoOddOverfull k →
      Fintype.card I ≤ 4 →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, α*n ≤ ((U i).card : ℝ)) →
      1 ≤ a → (a : ℝ) ≤ δ*n →
      (∀ i (v : ↥(U i)), k-a ≤ (g.supportGraph.induce (U i : Set V)).degree v) →
      (∀ i, ExpandsInside (g.supportGraph.induce (U i : Set V)) ν σ univ) →
      ∃ (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
        (H : OrdinaryPatternColor count → Finset (Copies g)) (h r₀ : ℕ) (W : I → Finset V),
      let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
      (∀ c v, (quotientIncidences (ends g) (H c) v).card = 1) ∧
      (Pairwise fun c c' => Disjoint (H c) (H c')) ∧
      R.IsRegularOfDegree h ∧ R.NoOddOverfull h ∧ (∀ e, R.mult e ≤ 1) ∧
      (k : ℝ) / (3 * ordinaryBoundaryPatternBound t) ≤ r₀ ∧ r₀ ≤ h ∧
      (h : ℝ) - r₀ + a ≤ θ*h ∧ (Pairwise fun i j => Disjoint (W i) (W j)) ∧ univ.biUnion W = univ ∧
      (∀ i, U i ⊆ W i) ∧
      (∀ i (v : ↥(W i)), h - max a (h-r₀) ≤ (R.supportGraph.induce (W i : Set V)).degree v) ∧
      (∀ i, ExpandsInside (R.supportGraph.induce (W i : Set V)) νout τout univ) ∧
      (Fintype.card I = 4 → (∀ i, Odd (W i).card) →
        ∃ F : SimpleGraph I,
          ((∀ i, ∃! j, F.Adj i j) ∨ ∃ center, ∀ x y, F.Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center)) ∧
          (∀ A : Finset I, r₀ * OddCutDeficit.cutEdges F A ≤ R.cutSize (A.biUnion W)) ∧
          ∀ b : Sym2 I, b ∈ F.edgeFinset → r₀ ≤ (ordinaryJoiningBundle R.supportGraph W b).card) := by
  let B : ℝ := ordinaryBoundaryPatternBound t
  have hB : 0 < B := by dsimp [B,ordinaryBoundaryPatternBound]; positivity
  let γ := α/(3*B)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let τ₀ := min (σ/2) (α/(60*B))
  have hσ : 0 < σ := hν.trans_le hνσ
  have hτ₀ : 0 < τ₀ := lt_min (by positivity) (by positivity)
  have hτBase : τ₀ ≤ α/(60*B) := min_le_right _ _
  have hτOutput : 2*τ₀ ≤ σ := by
    have h := min_le_left (σ/2) (α/(60*B))
    change τ₀ ≤ σ/2 at h
    linarith only [h]
  have hB₁ : 1 ≤ B := by
    change (1 : ℝ) ≤ (ordinaryBoundaryPatternBound t : ℝ)
    have hp : 0 < ordinaryBoundaryPatternBound t := by unfold ordinaryBoundaryPatternBound; positivity
    exact_mod_cast (show 1 ≤ ordinaryBoundaryPatternBound t from hp)
  have hτHalf : τ₀ ≤ 1/2 := by
    apply hτBase.trans
    apply (div_le_iff₀ (by positivity : 0 < 60*B)).mpr
    linarith only [hα₁,hB₁]
  obtain ⟨εP,νP,NP,hεP,hνP,hPack⟩ :=
    exists_ordinary_completed_boundary_colors.{u,l,max u l} α γ ν σ τ₀
      hα hα₁ hγ hν hνσ hσα hτ₀
  let ν₀ := min νP τ₀
  have hν₀ : 0 < ν₀ := lt_min hνP hτ₀
  have hντOut : ν₀/2 ≤ 2*τ₀ := by
    have hb : ν₀ ≤ τ₀ := min_le_right _ _
    linarith only [hb,hτ₀]
  refine ⟨ν₀/2,2*τ₀,by positivity,by positivity,hντOut,hτOutput,?_⟩
  intro θ hθ
  let θ' := min θ (1/10 : ℝ)
  have hθ' : 0 < θ' := lt_min hθ (by norm_num)
  obtain ⟨η,ε,K,hη,hη₁,hε,_,hError⟩ :=
    exists_ordinary_boundary_error_parameters t θ' hθ'
  let δ := α*min ε εP
  have hδ : 0 < δ := mul_pos hα (lt_min hε hεP)
  obtain ⟨N,hOrder⟩ := exists_ordinary_boundary_order_threshold t NP α εP τ₀ ν₀
    hα hεP hτ₀ hν₀ (max K (6*B))
  refine ⟨δ,N,hδ,?_⟩
  intro V _ _ I _ _ G U k a n g hn hk hg hNo hI ht hDis hSize ha haδ hMin hExp
  have hkn : k ≤ n := by
    let v : V := Classical.choice inferInstance
    have hd := hg v
    rw [degree_ofSimpleGraph] at hd
    rw [← hd,← card_neighborFinset_eq_degree]
    exact card_le_univ _
  have hOrders (i : I) := hOrder n (U i).card k hn (hSize i) hk hkn
  have hK : max K (6*B) ≤ (k : ℝ) := (hOrders (Classical.choice ‹Nonempty I›)).2.1
  have hkLarge : 6 * ordinaryBoundaryPatternBound t ≤ k := by
    have hh := (le_max_right K (6*B)).trans hK
    dsimp [B] at hh
    exact_mod_cast hh
  have haε : (a : ℝ) ≤ ε*k := by
    have hh : δ*n ≤ ε*(α*n) := by
      dsimp [δ]
      rw [mul_comm α, mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact haδ.trans (hh.trans (mul_le_mul_of_nonneg_left hk hε.le))
  have haP (i : I) : (a : ℝ) ≤ εP*(U i).card := by
    have hh : δ*n ≤ εP*(α*n) := by
      dsimp [δ]
      rw [mul_comm α,mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    exact haδ.trans (hh.trans (mul_le_mul_of_nonneg_left (hSize i) hεP.le))
  have hOutside (i) (v : V) (hv : v ∈ U i) : (G.neighborFinset v \ U i).card ≤ a := by
    have hc := (boundary_core_support_degree_and_exterior g (U i) k a hg _ le_rfl
      (hMin i) ⟨v,hv⟩).2
    rw [crossingIncidence,ite_eq_left hv] at hc
    have he : G.neighborFinset v \ U i = (U i)ᶜ.filter (fun w => G.Adj v w) := by
      ext w
      simp [mem_neighborFinset,and_comm]
    rw [he,card_filter]
    simpa [g,ofSimpleGraph,mem_edgeSet] using hc
  obtain ⟨L,w,C,p₀,r₀,hw,hM,hSum,hMarg,⟨j₀,hj₀⟩,hEmpty,_,hR₀,hMass⟩ :=
    exists_frequent_pattern_of_regular_graph G U k t hDis hI ht hkLarge hg hNo
  obtain ⟨count,_,hNoPairs,hJoins,hFound,hDemand,hReserve,hMargin,hEven,hOdd,hTrees,hCount,hErr⟩ :=
    exists_selected_ordinary_boundary_patterns G U Subtype.val C w k t a r₀
      hI ht hDis hM hw hSum hMarg p₀ hMass η hη hη₁
  obtain ⟨A,hA,hMatch,hPair,hUse,hExc,hCross,hCovered,hLoad⟩ :=
    exists_ordinary_boundary_completion_data G U hDis t a ha ht hOutside Subtype.val C hM
      count hNoPairs hJoins hFound η hDemand hMargin
  let h := k - ∑ p, count p
  have hSumLe : (∑ p, count p) ≤ k := by omega
  have hhr : r₀ ≤ h := by dsimp [h]; omega
  have hh : (h : ℝ) = k - ∑ p, (count p : ℝ) := by
    simp [h,Nat.cast_sub hSumLe,Nat.cast_sum]
  have hError' : (h : ℝ) - r₀ + a ≤ θ'*h := by
    apply hError k h a r₀ ((le_max_left _ _).trans hK) haε hR₀ hhr
    rw [hh]
    refine hErr.trans_eq ?_
    congr 2
    unfold ordinaryDiscardCoefficient
    push_cast
    ring
  have hPos : 0 < h := by
    have hkPos : 0 < k := (show 0 < 6 * ordinaryBoundaryPatternBound t by
      unfold ordinaryBoundaryPatternBound
      positivity).trans_le hkLarge
    have hp : 0 < (k : ℝ) / (3*B) := div_pos (Nat.cast_pos.mpr hkPos) (by positivity)
    have hh' := hp.trans_le (hR₀.trans (show (r₀ : ℝ) ≤ h by exact_mod_cast hhr))
    exact_mod_cast hh'
  have hSmall : 10*a ≤ h := by
    have hh' : (r₀ : ℝ) ≤ h := by exact_mod_cast hhr
    have hθh := mul_le_mul_of_nonneg_right (min_le_right θ (1/10)) (Nat.cast_nonneg h)
    have he : (10 : ℝ)*a ≤ h := by linarith only [hError',hh',hθh]
    exact_mod_cast he
  have hPalette (i : I) : (Fintype.card (OrdinaryPatternColor count) : ℝ) ≤ k - γ*(U i).card := by
    have hm := mul_le_mul_of_nonneg_left (show ((U i).card : ℝ) ≤ n by
      exact_mod_cast (card_le_univ (U i))) hα.le
    exact ordinary_boundary_palette_margin count t k r₀ (U i).card α (hm.trans hk) hR₀ hCount
  have hDense (i : I) : α * ((U i).card : ℝ) ≤ k := by
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (U i) :
      ((U i).card : ℝ) ≤ n) hα.le).trans hk
  have hDeg (i : I) (v : ↥(U i)) :
      |((g.supportGraph.induce (U i : Set V)).degree v : ℝ) - k| ≤ εP * (U i).card :=
    ((boundary_core_support_degree_and_exterior g (U i) k a hg _ le_rfl (hMin i) v).1).trans (haP i)
  obtain ⟨H,hPerfect,hHDis,hCuts,hRobust,hBundles⟩ :=
    hPack G U k A Sigma.fst t a hDis hA hMatch hExc hPair hCross
      (fun i => (hOrders i).1) hDense hPalette hDeg hExp hCovered hLoad
      (fun i => (hOrders i).2.2.1) haP
  let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
  have hRobust' (i : I) : ExpandsInside (R.supportGraph.induce (U i : Set V)) ν₀ τ₀ univ :=
    expandsInside_mono_margin _ (min_le_left _ _) (hRobust i)
  have hRange (i : I) : τ₀ * (U i).card ≤ (h : ℝ)/10 := by
    have hm : ((U i).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (U i)
    have hhR : (k : ℝ)/(3*B) ≤ h := hR₀.trans (by exact_mod_cast hhr)
    have hp := div_le_div_of_nonneg_right (hDense i) (by positivity : 0 ≤ 3*B)
    apply (mul_le_mul_of_nonneg_right hτBase (Nat.cast_nonneg (U i).card)).trans
    have he : (α/(60*B)) * (U i).card = (α*(U i).card/(3*B))/20 := by ring
    rw [he]
    linarith only [hp,hhR,Nat.cast_nonneg (α := ℝ) h]
  have hScale (i : I) : (h : ℝ) < (ν₀*(U i).card)^2 :=
    (show (h : ℝ) ≤ k by exact_mod_cast Nat.sub_le k (∑ p, count p)).trans_lt (hOrders i).2.2.2.2.2
  obtain ⟨hReg,hNoR,hMinR,hTreeR⟩ :=
    ordinary_boundary_residual_verified g U hDis k a hg hNo hMin count H hPerfect hHDis hCuts
      ν₀ τ₀ hν₀.le hτHalf p₀ r₀ hSumLe hPos hSmall hRobust' hRange hScale hOdd hEven hTrees
  have hSimple (e) : R.mult e ≤ 1 := by
    apply (boundary_graph_of_copies_mult_le g _ e).trans
    by_cases he : e ∈ G.edgeSet <;> simp [g,ofSimpleGraph,he]
  have hReserved (b) (hb : ordinaryPatternUses b (C j₀).pattern = true) :
      r₀ ≤ (ordinaryPatternBundleEdges R.supportGraph U b).card := by
    rw [hj₀] at hb
    exact (ordinary_boundary_matching_bundle_reserve G U count A hPair hUse b r₀ (hReserve b hb)).trans
      (card_le_card (hBundles b))
  have hWindow (i : I) : 4 * (((univ.biUnion U)ᶜ : Finset V).card : ℝ) ≤ τ₀ * (U i).card :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by norm_num)).trans (hOrders i).2.2.2.1
  have hSurplus (i : I) : 8 * (((univ.biUnion U)ᶜ : Finset V).card : ℝ) ≤ ν₀ * (U i).card :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by norm_num)).trans (hOrders i).2.2.2.2.1
  obtain ⟨hW,hCover,hContain,hWMin,hWExp⟩ :=
    ordinary_boundary_absorb_reserved_exceptions (C j₀) hDis (hj₀.symm ▸ hEmpty)
      R h a r₀ hReg hSimple hMinR hReserved ν₀ τ₀ hν₀.le ((min_le_right _ _).trans (hτHalf.trans (by norm_num))) hτ₀.le hτHalf
      hRobust' hWindow hSurplus
  refine ⟨count,H,h,r₀,(C j₀).patternCore,hPerfect,hHDis,hReg,hNoR,hSimple,hR₀,hhr,
    hError'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg h)),
    hW,hCover,hContain,hWMin,hWExp,?_⟩
  intro hFour hOddW
  refine ⟨(C j₀).pattern.joinGraph,(C j₀).pattern_join_matching_or_star hDis (hM j₀)
    (hj₀.symm ▸ hEmpty) hFour hOddW,?_,?_⟩
  · exact (C j₀).enlarged_union_joining_cut_le R r₀ (by simpa [hj₀] using hTreeR)
  · intro b hb
    have he := mem_edgeFinset.mp hb
    change b ∈ (fromEdgeSet (Subtype.val '' ((C j₀).pattern.joiningPairs :
      Set {e : Sym2 I // ¬e.IsDiag}))).edgeSet at he
    rw [edgeSet_fromEdgeSet] at he
    obtain ⟨b',hb',rfl⟩ := he.1
    exact (hReserved (.inr b') (decide_eq_true hb')).trans
      (card_le_card ((C j₀).joining_bundle_le_enlarged R.supportGraph b'.val))


/-- Lemma 5.27, including the reserved joining matching or star when
the four enlarged parts all have odd order. -/
theorem chen_shan_lemma527 (t : ℕ) (α σ ν θ : ℝ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hν : 0 < ν) (hνσ : ν ≤ σ)
    (hσα : σ ≤ α/8) (hθ : 0 < θ) :
    ∃ (δ νout τout : ℝ) (N : ℕ), 0 < δ ∧ 0 < νout ∧ 0 < τout ∧ τout ≤ σ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] {I : Type l} [Fintype I] [Nonempty I]
        (G : SimpleGraph V) (U : I → Finset V) (k a : ℕ),
      let n := Fintype.card V
      let g := ofSimpleGraph G
      N ≤ n → α*n ≤ (k : ℝ) →
      g.IsRegularOfDegree k → g.NoOddOverfull k →
      Fintype.card I ≤ 4 →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, α*n ≤ ((U i).card : ℝ)) →
      1 ≤ a → (a : ℝ) ≤ δ*n →
      (∀ i (v : ↥(U i)), k-a ≤ (g.supportGraph.induce (U i : Set V)).degree v) →
      (∀ i, ExpandsInside (g.supportGraph.induce (U i : Set V)) ν σ univ) →
      ∃ (count : OrdinaryBoundaryPattern I ↥((univ.biUnion U)ᶜ : Finset V) → ℕ)
        (H : OrdinaryPatternColor count → Finset (Copies g)) (h r₀ : ℕ) (W : I → Finset V),
      let R := boundaryGraphOfCopies g (univ \ univ.biUnion H)
      (∀ c v, (quotientIncidences (ends g) (H c) v).card = 1) ∧
      (Pairwise fun c c' => Disjoint (H c) (H c')) ∧
      R.IsRegularOfDegree h ∧ R.NoOddOverfull h ∧ (∀ e, R.mult e ≤ 1) ∧
      (k : ℝ) / (3 * ordinaryBoundaryPatternBound t) ≤ r₀ ∧ r₀ ≤ h ∧
      (h : ℝ) - r₀ + a ≤ θ*h ∧ (Pairwise fun i j => Disjoint (W i) (W j)) ∧ univ.biUnion W = univ ∧
      (∀ i, U i ⊆ W i) ∧
      (∀ i (v : ↥(W i)), h - max a (h-r₀) ≤ (R.supportGraph.induce (W i : Set V)).degree v) ∧
      (∀ i, ExpandsInside (R.supportGraph.induce (W i : Set V)) νout τout univ) ∧
      (Fintype.card I = 4 → (∀ i, Odd (W i).card) →
        ∃ F : SimpleGraph I,
          ((∀ i, ∃! j, F.Adj i j) ∨ ∃ center, ∀ x y, F.Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center)) ∧
          (∀ A : Finset I, r₀ * OddCutDeficit.cutEdges F A ≤ R.cutSize (A.biUnion W)) ∧
          ∀ b : Sym2 I, b ∈ F.edgeFinset → r₀ ≤ (ordinaryJoiningBundle R.supportGraph W b).card) := by
  obtain ⟨νout,τout,hνout,hτout,_,hτle,hReduce⟩ :=
    chen_shan_lemma527_uniform.{u,l} t α σ ν hα hα₁ hν hνσ hσα
  obtain ⟨δ,N,hδ,hResult⟩ := hReduce θ hθ
  exact ⟨δ,νout,τout,N,hδ,hνout,hτout,hτle,hResult⟩

end OverfullWork.ChenShan
