module

public import OverfullWork.ChenShanTightCutContraction
public import OverfullWork.ChenShanFractionalMatchingSupport

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The incidence vector of a matching support. -/
noncomputable def perfectMatchingIndicator (M : SimpleGraph V) (e : Sym2 V) : ℝ :=
  if e ∈ M.edgeSet then 1 else 0

theorem perfectMatchingIndicator_feasible (M : SimpleGraph V)
    (hM : ∀ v, M.degree v = 1) : FractionalPerfectMatching (perfectMatchingIndicator M) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    unfold perfectMatchingIndicator
    split_ifs <;> norm_num
  · intro e he
    have hn : e ∉ M.edgeSet := fun hm => M.not_isDiag_of_mem_edgeSet hm he
    simp [perfectMatchingIndicator,hn]
  · intro v
    simp only [perfectMatchingIndicator,mem_edgeSet,← sum_filter]
    rw [← neighborFinset_eq_filter, sum_const,nsmul_eq_mul,mul_one,
      card_neighborFinset_eq_degree,hM]
    norm_num
  · intro S hOdd
    let G := MultiGraph.ofSimpleGraph M
    have hCut : fractionalCutMass (perfectMatchingIndicator M) S = G.cutSize S := by
      unfold fractionalCutMass MultiGraph.cutSize
      simp only [Nat.cast_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      change perfectMatchingIndicator M s(u,v) = ((G.mult s(u,v)):ℝ)
      by_cases h : s(u,v) ∈ M.edgeSet <;> simp [G,MultiGraph.ofSimpleGraph,perfectMatchingIndicator,h]
    change 1 ≤ fractionalCutMass (perfectMatchingIndicator M) S
    rw [hCut]
    have hReg : G.IsRegularOfDegree 1 := fun v => (MultiGraph.degree_ofSimpleGraph M v).trans (hM v)
    have h := G.regular_cut_identity hReg S
    rw [G.twiceInternal_eq,one_mul] at h
    obtain ⟨n,hn⟩ := hOdd
    exact_mod_cast (show 1 ≤ G.cutSize S by omega)

theorem FractionalPerfectMatching.singleton_cutMass {x : Sym2 V → ℝ}
    (h : FractionalPerfectMatching x) (v : V) : fractionalCutMass x {v} = 1 := by
  unfold fractionalCutMass
  rw [sum_singleton]
  have hEq : ({v} : Finset V)ᶜ = univ.erase v := by ext w; simp
  rw [hEq,sum_erase_eq_sub (mem_univ v),h.degree,h.loopless _ (by simp),sub_zero]

/-- A feasible vector has unit cut mass on the two trivial odd cuts. -/
theorem FractionalPerfectMatching.trivial_cutMass {x : Sym2 V → ℝ}
    (h : FractionalPerfectMatching x) (S : Finset V)
    (hs : S.card = 1 ∨ Sᶜ.card = 1) : fractionalCutMass x S = 1 := by
  rcases hs with hs | hs
  · obtain ⟨v,rfl⟩ := card_eq_one.mp hs
    exact h.singleton_cutMass v
  · obtain ⟨v,hv⟩ := card_eq_one.mp hs
    rw [← fractionalCutMass_compl x S,hv]
    exact h.singleton_cutMass v

/-- The set of upper bounds on how much of one integral vector can
be subtracted before a bound becomes tight. -/
private noncomputable def pivotBounds
    (x z : Sym2 V → ℝ) : Finset ℝ :=
  insert 1
    (((univ.filter (fun e => z e = 1)).image x) ∪
      ((univ.filter fun S : Finset V => Odd S.card ∧ 1 < fractionalCutMass z S).image
        (fun S => (fractionalCutMass x S-1)/(fractionalCutMass z S-1))))

/-- With slack on every nontrivial odd cut, subtract a positive
multiple of a support matching until an edge vanishes, a nontrivial
odd cut becomes tight, or the matching accounts for all the mass. -/
theorem exists_maximal_matching_subtraction
    {x : Sym2 V → ℝ} (hx : FractionalPerfectMatching x) (M : SimpleGraph V)
    (hM : ∀ v, M.degree v = 1) (hSupport : ∀ e ∈ M.edgeSet, 0 < x e)
    (hSlack : ∀ S : Finset V, Odd S.card → 1 < S.card → 1 < Sᶜ.card →
      1 < fractionalCutMass x S) :
    let z := perfectMatchingIndicator M
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ e, t*z e ≤ x e) ∧
      (∀ S : Finset V, Odd S.card → t*(fractionalCutMass z S-1) ≤ fractionalCutMass x S-1) ∧
      (t = 1 ∨ (∃ e ∈ M.edgeSet, t = x e) ∨
        ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧
          1 < fractionalCutMass z S ∧ t*(fractionalCutMass z S-1) = fractionalCutMass x S-1) := by
  intro z
  have hz := perfectMatchingIndicator_feasible M hM
  let Q := pivotBounds x z
  have hNe : Q.Nonempty := ⟨1,mem_insert_self _ _⟩
  have hZ (e : Sym2 V) : z e = 1 ↔ e ∈ M.edgeSet := by
    by_cases h : e ∈ M.edgeSet <;> simp [z,perfectMatchingIndicator,h]
  have hNontrivial (S : Finset V) (hOdd : Odd S.card) (hMass : 1 < fractionalCutMass z S) :
      1 < S.card ∧ 1 < Sᶜ.card := by
    have hOdd' := SimpleGraph.MultiGraph.odd_card_compl
      (FractionalPerfectMatching.even_order hx) hOdd
    have hne₁ : S.card ≠ 1 := fun h => hMass.ne' (hz.trivial_cutMass S (Or.inl h))
    have hne₂ : Sᶜ.card ≠ 1 := fun h => hMass.ne' (hz.trivial_cutMass S (Or.inr h))
    obtain ⟨k,hk⟩ := hOdd
    obtain ⟨l,hl⟩ := hOdd'
    omega
  have hCases {t : ℝ} (ht : t ∈ Q) :
      t = 1 ∨ (∃ e ∈ M.edgeSet, t = x e) ∨
        ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧
          1 < fractionalCutMass z S ∧ t*(fractionalCutMass z S-1) = fractionalCutMass x S-1 := by
    rcases mem_insert.mp ht with hi | hi
    · exact Or.inl hi
    · rcases mem_union.mp hi with he | hc
      · obtain ⟨e,heFilter,hxEq⟩ := mem_image.mp he
        exact Or.inr (Or.inl ⟨e,(hZ e).mp (mem_filter.mp heFilter).2,hxEq.symm⟩)
      · obtain ⟨S,hS,rfl⟩ := mem_image.mp hc
        obtain ⟨hOdd,hMass⟩ := (mem_filter.mp hS).2
        obtain ⟨hA,hB⟩ := hNontrivial S hOdd hMass
        exact Or.inr (Or.inr ⟨S,hOdd,hA,hB,hMass,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hMass.ne')⟩)
  let t := Q.min' hNe
  have htMem : t ∈ Q := min'_mem Q hNe
  have ht₀ : 0 < t := by
    rcases hCases htMem with h | ⟨e,he,h⟩ | ⟨S,ho,ha,hb,hz',ht⟩
    · rw [h]; norm_num
    · rw [h]; exact hSupport e he
    · have hPos : 0 < fractionalCutMass x S - 1 := sub_pos.mpr (hSlack S ho ha hb)
      have ht' : 0 < t*(fractionalCutMass z S-1) := ht ▸ hPos
      exact pos_of_mul_pos_left ht' (sub_nonneg.mpr hz'.le)
  refine ⟨t,ht₀,min'_le _ _ (mem_insert_self _ _),?_,?_,hCases htMem⟩
  · intro e
    by_cases he : e ∈ M.edgeSet
    · rw [(hZ e).mpr he,mul_one]
      apply min'_le
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(hZ e).mpr he⟩,rfl⟩))
    · have h0 : z e = 0 := by simp [z,perfectMatchingIndicator,he]
      rw [h0,mul_zero]
      exact hx.nonneg _
  · intro S hOdd
    by_cases hCut : 1 < fractionalCutMass z S
    · apply (le_div_iff₀ (sub_pos.mpr hCut)).mp
      apply min'_le
      exact mem_insert_of_mem (mem_union_right _
        (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hOdd,hCut⟩,rfl⟩))
    · have hLower : 1 ≤ fractionalCutMass x S := hx.odd_cut S hOdd
      exact (mul_nonpos_of_nonneg_of_nonpos ht₀.le (sub_nonpos.mpr (le_of_not_gt hCut))).trans
        (sub_nonneg.mpr hLower)

/-- Rescale the mass left after peeling a matching from the vector. -/
noncomputable def matchingPivotResidual (x z : Sym2 V → ℝ) (t : ℝ) (e : Sym2 V) : ℝ :=
  (x e-t*z e)/(1-t)

theorem fractionalCutMass_pivotResidual (x z : Sym2 V → ℝ) (t : ℝ) (S : Finset V) :
    fractionalCutMass (matchingPivotResidual x z t) S =
      (fractionalCutMass x S-t*fractionalCutMass z S)/(1-t) := by
  simp only [fractionalCutMass,matchingPivotResidual,← sum_div,sum_sub_distrib,← mul_sum]

/-- Nonnegativity and the maximum subtraction inequalities give
feasibility of the normalized remainder. -/
theorem FractionalPerfectMatching.pivotResidual {x z : Sym2 V → ℝ}
    (hx : FractionalPerfectMatching x) (hz : FractionalPerfectMatching z) (t : ℝ) (ht : t < 1)
    (hEdges : ∀ e, t*z e ≤ x e)
    (hCuts : ∀ S : Finset V, Odd S.card → t*(fractionalCutMass z S-1) ≤ fractionalCutMass x S-1) :
    FractionalPerfectMatching (matchingPivotResidual x z t) := by
  have hDen : 0 < 1-t := sub_pos.mpr ht
  refine ⟨fun e => div_nonneg (sub_nonneg.mpr (hEdges e)) hDen.le,?_,?_,?_⟩
  · intro e he
    simp [matchingPivotResidual,hx.loopless e he,hz.loopless e he]
  · intro v
    simp only [matchingPivotResidual,← sum_div,sum_sub_distrib,← mul_sum,hx.degree,hz.degree,mul_one]
    exact div_self hDen.ne'
  · intro S ho
    change 1 ≤ fractionalCutMass (matchingPivotResidual x z t) S
    rw [fractionalCutMass_pivotResidual]
    apply (le_div_iff₀ hDen).mpr
    linarith only [hCuts S ho]

theorem matching_pivot_reconstruct {x z : Sym2 V → ℝ} {t : ℝ} (ht : t < 1) (e : Sym2 V) :
    x e = t*z e+(1-t)*matchingPivotResidual x z t e := by
  unfold matchingPivotResidual
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ht.ne')]
  ring

/-- If the entire vector can be subtracted, equality of all row
sums forces the initial vector to be that matching. -/
private theorem fractionalPerfectMatching_eq_of_pointwise_le {x z : Sym2 V → ℝ}
    (hx : FractionalPerfectMatching x) (hz : FractionalPerfectMatching z)
    (hLe : ∀ e, z e ≤ x e) : x = z := by
  funext e
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hSum : (∑ w, z s(u,w)) = ∑ w, x s(u,w) := by rw [hz.degree,hx.degree]
    exact ((sum_eq_sum_iff_of_le (fun w _ => hLe s(u,w))).mp hSum v (mem_univ _)).symm

/-- A natural measure for iteration on the same vertex set. -/
noncomputable def positiveMatchingSupport (x : Sym2 V → ℝ) : Finset (Sym2 V) :=
  univ.filter (fun e => 0 < x e)

/-- A feasible vector with no nontrivial tight odd cut is integral
or decomposes into a support matching and a feasible residual. In the
second case the support decreases or some nontrivial odd cut is tight. -/
theorem FractionalPerfectMatching.pivot_of_no_tight_cut {x : Sym2 V → ℝ}
    (hx : FractionalPerfectMatching x)
    (hSlack : ∀ S : Finset V, Odd S.card → 1 < S.card → 1 < Sᶜ.card →
      1 < fractionalCutMass x S) :
    ∃ M : SimpleGraph V, (∀ v, M.degree v = 1) ∧
      let z := perfectMatchingIndicator M
      x = z ∨
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧
          let y := matchingPivotResidual x z t
          FractionalPerfectMatching y ∧
          (∀ e, x e = t*z e+(1-t)*y e) ∧
          positiveMatchingSupport y ⊆ positiveMatchingSupport x ∧
          ((positiveMatchingSupport y).card < (positiveMatchingSupport x).card ∨
            ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧
              fractionalCutMass y S = 1) := by
  obtain ⟨N,hN⟩ := hx.exists_perfect_matching_in_support
  let M := N.spanningCoe
  have hM (v : V) : M.degree v = 1 := by
    obtain ⟨w,hw,hUniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN v
    rw [← card_neighborFinset_eq_degree,card_eq_one]
    refine ⟨w,?_⟩
    ext u
    simp only [mem_neighborFinset,mem_singleton]
    exact ⟨fun hu => hUniq u hu,fun hu => hu.symm ▸ hw⟩
  have hSupport (e : Sym2 V) (he : e ∈ M.edgeSet) : 0 < x e := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hE : N.Adj u v := by simpa only [M,SimpleGraph.Subgraph.spanningCoe_adj,mem_edgeSet] using he
      exact N.adj_sub hE
  refine ⟨M,hM,?_⟩
  let z := perfectMatchingIndicator M
  have hz := perfectMatchingIndicator_feasible M hM
  obtain ⟨t,ht,ht₁,hEdges,hCuts,hHit⟩ :=
    exists_maximal_matching_subtraction hx M hM hSupport hSlack
  by_cases hOne : t = 1
  · left
    exact fractionalPerfectMatching_eq_of_pointwise_le hx hz
      (fun e => by simpa only [hOne,one_mul] using hEdges e)
  · right
    have ht' := lt_of_le_of_ne ht₁ hOne
    let y := matchingPivotResidual x z t
    have hy := hx.pivotResidual hz t ht' hEdges hCuts
    have hRe (e : Sym2 V) : x e = t*z e+(1-t)*y e := matching_pivot_reconstruct ht' e
    have hSub : positiveMatchingSupport y ⊆ positiveMatchingSupport x := by
      intro e he
      have he' : 0 < y e := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [hRe e]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (hz.nonneg e)) (mul_pos (sub_pos.mpr ht') he')
    refine ⟨t,ht,ht',hy,hRe,hSub,?_⟩
    rcases hHit with h | ⟨e,he,hEq⟩ | ⟨S,ho,hA,hB,_,hEq⟩
    · exact (hOne h).elim
    · left
      apply card_lt_card
      apply (ssubset_iff_of_subset hSub).mpr
      refine ⟨e,mem_filter.mpr ⟨mem_univ _,hSupport e he⟩,?_⟩
      have hz₁ : z e = 1 := by simp [z,perfectMatchingIndicator,he]
      have hy₀ : y e = 0 := by simp [y,matchingPivotResidual,hEq,hz₁]
      simp [positiveMatchingSupport,hy₀]
    · right
      refine ⟨S,ho,hA,hB,?_⟩
      rw [fractionalCutMass_pivotResidual]
      apply (div_eq_iff (sub_ne_zero.mpr ht'.ne')).mpr
      linarith only [hEq]

/-- A convex law on simple matching supports. Indexing by all simple
graphs fixes a finite ambient type throughout the support induction. -/
def PerfectMatchingConvexLaw (x : Sym2 V → ℝ) : Prop :=
  ∃ p : SimpleGraph V → ℝ,
    (∀ M, 0 ≤ p M) ∧ (∀ M, 0 < p M → ∀ v, M.degree v = 1) ∧
    (∑ M, p M) = 1 ∧ ∀ e, (∑ M, p M * perfectMatchingIndicator M e) = x e

theorem perfectMatchingConvexLaw_indicator (M : SimpleGraph V) (hM : ∀ v, M.degree v = 1) :
    PerfectMatchingConvexLaw (perfectMatchingIndicator M) := by
  let p (N : SimpleGraph V) : ℝ := if N = M then 1 else 0
  refine ⟨p,fun _ => by unfold p; split_ifs <;> norm_num,?_,?_,?_⟩
  · intro N h
    by_cases hEq : N = M
    · exact hEq.symm ▸ hM
    · simp [p,hEq] at h
  · simp [p]
  · intro e
    simp [p,ite_mul,eq_comm]

theorem PerfectMatchingConvexLaw.mix {x y : Sym2 V → ℝ}
    (hx : PerfectMatchingConvexLaw x) (hy : PerfectMatchingConvexLaw y)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    PerfectMatchingConvexLaw (fun e => t*x e+(1-t)*y e) := by
  obtain ⟨p,hp,hPM,hpSum,hpMarg⟩ := hx
  obtain ⟨q,hq,hQM,hqSum,hqMarg⟩ := hy
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  let w (M : SimpleGraph V) := t*p M+(1-t)*q M
  refine ⟨w,fun M => add_nonneg (mul_nonneg ht (hp M)) (mul_nonneg hu (hq M)),?_,?_,?_⟩
  · intro M h
    by_cases hPos : 0 < p M
    · exact hPM M hPos
    · have hp₀ : p M = 0 := le_antisymm (le_of_not_gt hPos) (hp M)
      have hqPos : 0 < (1-t)*q M := by simpa only [w,hp₀,mul_zero,zero_add] using h
      exact hQM M (pos_of_mul_pos_right hqPos hu)
  · simp only [w,sum_add_distrib,← mul_sum,hpSum,hqSum,mul_one]
    ring
  · intro e
    simp only [w,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hpMarg,hqMarg]

/-- Aggregate a finite indexed matching law by its graph. This
lets a law indexed by pairs of contracted matchings feed the same
convex-law interface as the support induction. -/
theorem perfectMatchingConvexLaw_of_indexed {I : Type*} [Fintype I]
    (x : Sym2 V → ℝ) (M : I → SimpleGraph V) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hM : ∀ i, 0 < w i → ∀ u, (M i).degree u = 1)
    (hSum : (∑ i, w i) = 1)
    (hMarg : ∀ e, (∑ i, w i * perfectMatchingIndicator (M i) e) = x e) :
    PerfectMatchingConvexLaw x := by
  let p (N : SimpleGraph V) := ∑ i ∈ univ.filter (fun i => M i = N), w i
  refine ⟨p,fun N => sum_nonneg (fun i _ => hw i),?_,?_,?_⟩
  · intro N hN
    have hWitness : ∃ i ∈ univ.filter (fun i => M i = N), 0 < w i := by
      by_contra! hn
      exact (not_lt_of_ge (sum_nonpos hn)) hN
    obtain ⟨i,hi,hiPos⟩ := hWitness
    rw [← (mem_filter.mp hi).2]
    exact hM i hiPos
  · simp only [p,sum_filter]
    rw [sum_comm,← hSum]
    exact sum_congr rfl (fun i _ => by simp)
  · intro e
    rw [← hMarg e]
    simp only [p,sum_mul,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single (M i)]
    · simp
    · intro N _ h
      simp [Ne.symm h]
    · simp

/-- Present a convex law on its positive support, where all the
indexed graphs are perfect matchings. -/
theorem PerfectMatchingConvexLaw.restrict_support {x : Sym2 V → ℝ}
    (h : PerfectMatchingConvexLaw x) :
    ∃ (S : Finset (SimpleGraph V)) (w : ↥S → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i : ↥S, ∀ v, i.val.degree v = 1) ∧
      (∑ i, w i) = 1 ∧ ∀ e, (∑ i, w i * perfectMatchingIndicator i.val e) = x e := by
  obtain ⟨p,hp,hPM,hSum,hMarg⟩ := h
  let S := (univ : Finset (SimpleGraph V)).filter (fun M => 0 < p M)
  have hZero (M : SimpleGraph V) (hm : M ∉ S) : p M = 0 :=
    le_antisymm (le_of_not_gt fun hPos => hm (mem_filter.mpr ⟨mem_univ _,hPos⟩)) (hp M)
  refine ⟨S,fun M => p M.val,fun M => (mem_filter.mp M.property).2,
    fun M => hPM M.val (mem_filter.mp M.property).2,?_,?_⟩
  · rw [← sum_subtype S (fun _ => Iff.rfl),sum_subset (subset_univ S) (fun N _ hn => hZero N hn),hSum]
  · intro e
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun M => p M * perfectMatchingIndicator M e),
      sum_subset (subset_univ S) (fun M _ hm => ?_),hMarg]
    rw [hZero M hm,zero_mul]

/-- On a fixed vertex type, it suffices to handle vectors with a
nontrivial tight odd cut. The other branch iterates the support pivot. -/
theorem fractionalPerfectMatching_convex_of_tight_cut_case
    (hTight : ∀ x : Sym2 V → ℝ, FractionalPerfectMatching x →
      (∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧ fractionalCutMass x S = 1) →
      PerfectMatchingConvexLaw x)
    (x : Sym2 V → ℝ) (hx : FractionalPerfectMatching x) :
    PerfectMatchingConvexLaw x := by
  induction hn : (positiveMatchingSupport x).card using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hCut : ∃ S : Finset V, Odd S.card ∧ 1 < S.card ∧ 1 < Sᶜ.card ∧
        fractionalCutMass x S = 1
    · exact hTight x hx hCut
    have hSlack (S : Finset V) (ho : Odd S.card) (hA : 1 < S.card) (hB : 1 < Sᶜ.card) :
        1 < fractionalCutMass x S :=
      lt_of_le_of_ne (hx.odd_cut S ho) (fun h => hCut ⟨S,ho,hA,hB,h.symm⟩)
    obtain ⟨M,hM,hPivot⟩ := hx.pivot_of_no_tight_cut hSlack
    have hIntegral := perfectMatchingConvexLaw_indicator M hM
    rcases hPivot with hEq | ⟨t,ht,ht',hy,hRe,_,hStep⟩
    · exact hEq.symm ▸ hIntegral
    · let y := matchingPivotResidual x (perfectMatchingIndicator M) t
      have hLaw : PerfectMatchingConvexLaw y := by
        rcases hStep with hSmall | hNew
        · exact ih (positiveMatchingSupport y).card (by rw [← hn]; exact hSmall) y hy rfl
        · exact hTight y hy hNew
      have hMix := hIntegral.mix hLaw t ht.le ht'.le
      exact (funext hRe).symm ▸ hMix

end OverfullWork.ChenShan
