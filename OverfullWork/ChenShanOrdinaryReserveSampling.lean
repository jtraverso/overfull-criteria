module

public import OverfullWork.ChenShanOrdinaryRange
public import OverfullWork.ChenShanNormalizationSampling

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The deterministic part of sparse ordinary reserve sampling. A
uniform additive lower estimate on incidences gives robust expansion
even for tested rectangles whose sides overlap. -/
theorem ordinary_reserve_expands_of_incidence_error (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (p ν τ : ℝ)
    (hp : 0 < p) (hpOne : p ≤ 1) (hν : 0 < ν)
    (hExpand : ExpandsInside G ν τ univ)
    (hSample : ∀ S T : Finset V, p*(incidences G S T:ℝ)-
      (p*ν^2/4)*(Fintype.card V:ℝ)^2 ≤ (incidences H S T:ℝ)) :
    ExpandsInside H (p*ν/4) τ univ := by
  intro S hS hLo hHi
  by_cases hn : Fintype.card V = 0
  · have hS₀ : S.card = 0 := Nat.eq_zero_of_le_zero (hn ▸ card_le_univ S)
    rw [card_univ,hn,hS₀]
    simp
  let n := (Fintype.card V:ℝ)
  let R := robustNeighbourhoodIn G ν univ S
  let Q := robustNeighbourhoodIn H (p*ν/4) univ S
  let Z := R \ Q
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast Nat.pos_of_ne_zero hn
  have hGrow : (S.card:ℝ)+ν*n ≤ R.card := by
    simpa only [R,n,card_univ] using hExpand S hS hLo hHi
  change (S.card:ℝ)+(p*ν/4)*n ≤ Q.card
  by_contra! hFail
  have hMass : (R.card:ℝ) ≤ (Z.card:ℝ)+(Q.card:ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s := R) (t := Q)
  have hFactor : (p*ν/4)*n ≤ ν*n/4 := by
    have h := mul_le_mul_of_nonneg_right hpOne (show 0 ≤ ν*n from mul_nonneg hν.le hn'.le)
    nlinarith only [h]
  have hLarge : ν*n/2 ≤ (Z.card:ℝ) := by
    linarith only [hMass,hGrow,hFail,hFactor,mul_nonneg hν.le hn'.le]
  have hOriginal : ν*n*(Z.card:ℝ) ≤ (incidences G S Z:ℝ) := by
    unfold incidences
    push_cast
    calc
      _ = ∑ _ ∈ Z, ν*n := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        have h := (mem_filter.mp (mem_sdiff.mp hv).1).2
        simpa only [card_univ] using h
  have hRemaining : (incidences H S Z:ℝ) ≤ (p*ν/4)*n*(Z.card:ℝ) := by
    unfold incidences
    push_cast
    calc
      _ ≤ ∑ _ ∈ Z, (p*ν/4)*n := by
        apply sum_le_sum
        intro v hv
        have h : ¬ (p*ν/4)*n ≤ (neighboursIn H S v:ℝ) := by
          intro hCount
          apply (mem_sdiff.mp hv).2
          exact mem_filter.mpr ⟨mem_univ _, by simpa only [card_univ] using hCount⟩
        exact (lt_of_not_ge h).le
      _ = _ := by simp [mul_comm]
  have hOld := mul_le_mul_of_nonneg_left hOriginal hp.le
  have hCost := mul_le_mul_of_nonneg_left hLarge (show 0 ≤ p*ν*n by positivity)
  have hPositive : 0 < p*ν^2*n^2 := by positivity
  have hCompare := hSample S Z
  change p*(incidences G S Z:ℝ)-(p*ν^2/4)*n^2 ≤ (incidences H S Z:ℝ) at hCompare
  nlinarith only [hOld,hCost,hRemaining,hCompare,hPositive]

private theorem ordered_rectangles_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] (S T : Finset V) :
    (((S ×ˢ T).filter fun e => G.Adj e.1 e.2 ∧ e.1 < e.2).card) +
      (((S ×ˢ T).filter fun e => G.Adj e.1 e.2 ∧ e.2 < e.1).card) =
      KLOS.incidences G S T := by
  let R := (S ×ˢ T).filter (fun e => G.Adj e.1 e.2)
  have hLeft : R.filter (fun e => e.1 < e.2) =
      (S ×ˢ T).filter (fun e => G.Adj e.1 e.2 ∧ e.1 < e.2) := by
    rw [filter_filter]
  have hRight : R.filter (fun e => ¬ e.1 < e.2) =
      (S ×ˢ T).filter (fun e => G.Adj e.1 e.2 ∧ e.2 < e.1) := by
    ext e
    simp only [R,mem_filter]
    constructor
    · rintro ⟨⟨he,ha⟩,hlt⟩
      exact ⟨he,ha,lt_of_le_of_ne (le_of_not_gt hlt) ha.ne.symm⟩
    · rintro ⟨he,ha,hlt⟩
      exact ⟨⟨he,ha⟩,not_lt_of_ge hlt.le⟩
  rw [← hLeft,← hRight,card_filter_add_card_filter_not]
  have hRect := card_filter_product_adj (retainedDigraph G) S T
  rw [show R = ((S ×ˢ T).filter fun e => (retainedDigraph G).Adj e.1 e.2) by
    ext e
    rw [mem_filter,mem_filter]
    rfl]
  rw [hRect]
  unfold DirectedRobustExpansion.incidences KLOS.incidences
  apply sum_congr rfl
  intro v _
  rw [DirectedRobustExpansion.inNeighbours,RobustExpansion.neighboursIn_eq_filter_card]
  congr 1
  ext w
  rw [mem_filter,mem_filter]
  change w ∈ S ∧ G.Adj w v ↔ w ∈ S ∧ G.Adj v w
  exact and_congr_right (fun _ => ⟨fun h => h.symm,fun h => h.symm⟩)

/-- One Bernoulli variable is used per unordered edge. Splitting an
ordered incidence rectangle by the two endpoint orders gives two tests
that each count an edge at most once. This handles overlapping sets
with the same sample used for all degree tests. -/
theorem exists_ordinary_incidence_sample (p ε : ℝ)
    (hp : 0 ≤ p) (hpOne : p ≤ 1) (hε : 0 < ε) (hεOne : ε ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W →
      ∃ H : SimpleGraph W, H ≤ G ∧
        (∀ v, |(H.degree v:ℝ)-p*(G.degree v:ℝ)| < ε*Fintype.card W) ∧
        (∀ X Y : Finset W, |(KLOS.incidences H X Y:ℝ)-p*(KLOS.incidences G X Y:ℝ)| <
          2*ε*(Fintype.card W:ℝ)^2) := by
  refine ⟨reserveTestOrder 2 ε,?_⟩
  intro W _ G _ hN
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  let _ : DecidableEq W := fun x y => Classical.propDecidable (x = y)
  let n := Fintype.card W
  let K := Finset W × Finset W × Bool
  let P : W ⊕ K → Finset (W × W) := Sum.elim
    (fun v => ({v} ×ˢ (univ : Finset W)).filter (fun e => G.Adj e.1 e.2))
    (fun (X,Y,b) => (X ×ˢ Y).filter (fun e => G.Adj e.1 e.2 ∧
      if b then e.1 < e.2 else e.2 < e.1))
  let M : W ⊕ K → ℝ := Sum.elim (fun _ => (n:ℝ)) (fun _ => (n:ℝ)^2)
  have hK : (Fintype.card K:ℝ) ≤ 2*(4:ℝ)^n := by
    simp only [K,Fintype.card_prod,Fintype.card_finset,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    nlinarith only
  obtain ⟨hn,hBudget⟩ := ordered_test_budget 2 ε (by norm_num) hε n hN
    (J := W) (K := K) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hK
  have hM (j : W ⊕ K) : 0 < M j := by cases j <;> dsimp [M] <;> positivity
  have hCard (j : W ⊕ K) : ((P j).card:ℝ) ≤ M j := by
    rcases j with v|⟨X,Y,b⟩
    · have h := card_filter_le ({v} ×ˢ (univ : Finset W)) (fun e => G.Adj e.1 e.2)
      rw [card_product,card_singleton,one_mul,card_univ] at h
      change ((P (.inl v)).card:ℝ) ≤ (n:ℝ)
      exact_mod_cast h
    · have h := card_filter_le (X ×ˢ Y)
        (fun e => G.Adj e.1 e.2 ∧ if b then e.1 < e.2 else e.2 < e.1)
      rw [card_product] at h
      change ((P (.inr (X,Y,b))).card:ℝ) ≤ (n:ℝ)^2
      have hProd : X.card*Y.card ≤ n^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul X.card_le_univ Y.card_le_univ
      exact_mod_cast h.trans hProd
  have hEdges : ∀ j e, e ∈ P j → G.Adj e.1 e.2 := by
    rintro (v|⟨X,Y,b⟩) e he
    · exact (mem_filter.mp he).2
    · exact (mem_filter.mp he).2.1
  have hInjective : ∀ j, Set.InjOn (fun e : W × W => s(e.1,e.2)) (↑(P j) : Set (W × W)) := by
    intro j x hx y hy hxy
    rcases Sym2.eq_iff.mp hxy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exfalso
      rcases j with v|⟨X,Y,b⟩
      · have hx' : x.1 = v := mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1
        have hy' : y.1 = v := mem_singleton.mp (mem_product.mp (mem_filter.mp hy).1).1
        exact (hEdges _ _ hx).ne (hx'.trans (hy'.symm.trans h₂.symm))
      · have hx' : if b then x.1 < x.2 else x.2 < x.1 := (mem_filter.mp hx).2.2
        have hy' : if b then y.1 < y.2 else y.2 < y.1 := (mem_filter.mp hy).2.2
        rw [← h₁,← h₂] at hy'
        cases b <;> simp at hx' hy' <;> exact lt_asymm hx' hy'
  obtain ⟨H,hHG,hSample⟩ := exists_original_edge_sample_of_ordered_tests G (fun _ => p)
    (fun _ => hp) (fun _ => hpOne) P hEdges hInjective M (fun j => ε*M j) hM
    (fun j => by
      simp only [sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_left hpOne (Nat.cast_nonneg (α := ℝ) (P j).card)
      rw [mul_one] at h
      exact h.trans (hCard j)) (fun j => mul_nonneg hε.le (hM j).le)
    (fun j => mul_le_mul_of_nonneg_right (by linarith only [hεOne]) (hM j).le) hBudget
  have hStable (j : W ⊕ K) :
      |(((P j).filter (fun e => H.Adj e.1 e.2)).card:ℝ)-p*(P j).card| < ε*M j := by
    simpa only [sum_const,nsmul_eq_mul,mul_comm p] using hSample j
  refine ⟨H,hHG,?_,?_⟩
  · intro v
    have hCount (F : SimpleGraph W) [DecidableRel F.Adj] :
        (({v} ×ˢ (univ : Finset W)).filter (fun e => F.Adj e.1 e.2)).card = F.degree v := by
      have hMap : (F.neighborFinset v).map
          (⟨fun w => (v,w),fun _ _ h => congrArg Prod.snd h⟩ : W ↪ W × W) =
          ({v} ×ˢ (univ : Finset W)).filter (fun e => F.Adj e.1 e.2) := by
        ext e
        rcases e with ⟨x,y⟩
        simp only [mem_map,mem_neighborFinset,mem_filter,mem_product,mem_singleton,mem_univ,and_true]
        exact ⟨fun ⟨w,hw,he⟩ => by cases he; exact ⟨rfl,hw⟩,
          fun ⟨he,hw⟩ => by subst x; exact ⟨y,hw,rfl⟩⟩
      rw [← hMap,card_map,card_neighborFinset_eq_degree]
    have hh := hStable (.inl v)
    change |((((({v} : Finset W) ×ˢ (univ : Finset W)).filter (fun e => G.Adj e.1 e.2)).filter
      (fun e => H.Adj e.1 e.2)).card:ℝ)-p*((({v} : Finset W) ×ˢ (univ : Finset W)).filter
        (fun e => G.Adj e.1 e.2)).card| < ε*n at hh
    rw [filter_filter,filter_congr (fun _ _ => and_iff_right_of_imp (@hHG _ _)),hCount H,hCount G] at hh
    exact hh
  · intro X Y
    let rect (F : SimpleGraph W) [DecidableRel F.Adj] (b : Bool) := (X ×ˢ Y).filter (fun e =>
      F.Adj e.1 e.2 ∧ if b then e.1 < e.2 else e.2 < e.1)
    have hTest (b : Bool) :
        |((rect H b).card:ℝ)-p*(rect G b).card| < ε*(n:ℝ)^2 := by
      have hh := hStable (.inr (X,Y,b))
      change |(((rect G b).filter (fun e => H.Adj e.1 e.2)).card:ℝ)-p*(rect G b).card| < ε*(n:ℝ)^2 at hh
      have hFilter : (rect G b).filter (fun e => H.Adj e.1 e.2) = rect H b := by
        ext e
        simp only [rect,mem_filter]
        constructor
        · rintro ⟨⟨he,_,hOrder⟩,hH⟩
          exact ⟨he,hH,hOrder⟩
        · rintro ⟨he,hH,hOrder⟩
          exact ⟨⟨he,hHG hH,hOrder⟩,hH⟩
      rw [hFilter] at hh
      exact hh
    have hCount (F : SimpleGraph W) [DecidableRel F.Adj] : ((rect F true).card:ℝ)+(rect F false).card = KLOS.incidences F X Y := by
      exact_mod_cast (show (rect F true).card+(rect F false).card = KLOS.incidences F X Y by
        simpa only [rect,ite_true,ite_false,Bool.false_eq_true] using ordered_rectangles_sum F X Y)
    have hSum := abs_add_le (((rect H true).card:ℝ)-p*(rect G true).card)
      (((rect H false).card:ℝ)-p*(rect G false).card)
    have hEq : (KLOS.incidences H X Y:ℝ)-p*(KLOS.incidences G X Y:ℝ) =
        (((rect H true).card:ℝ)-p*(rect G true).card)+
          (((rect H false).card:ℝ)-p*(rect G false).card) := by
      rw [← hCount H,← hCount G]
      ring
    rw [hEq]
    exact hSum.trans_lt (by linarith only [hTest true,hTest false])

/-- The sampling step of Lemma 3.22 at a fixed host range. The
sample has near-nominal degrees, a linear minimum degree, and robust
expansion simultaneously. -/
theorem exists_sampled_ordinary_reserve (p ν τ α δ : ℝ)
    (hp : 0 < p) (hpOne : p ≤ 1) (hν : 0 < ν) (_hα : 0 < α)
    (hδ : 0 < δ) (hδSmall : 2*δ ≤ p*α/2) :
    ∃ N : ℕ, ∀ {W : Type*} [Fintype W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (Δ : ℝ), N ≤ Fintype.card W →
      α*(Fintype.card W:ℝ) ≤ Δ →
      (∀ v, |(G.degree v:ℝ)-Δ| ≤ δ*(Fintype.card W:ℝ)) →
      ExpandsInside G ν τ univ →
      ∃ H : SimpleGraph W, H ≤ G ∧ ExpandsInside H (p*ν/4) τ univ ∧
        (∀ v, |(H.degree v:ℝ)-p*Δ| ≤ 2*δ*(Fintype.card W:ℝ)) ∧
        (∀ v, (p*α/2)*(Fintype.card W:ℝ) ≤ H.degree v) := by
  let ε := min 1 (min δ (p*ν^2/8))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hδ (by positivity))
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεBound : ε ≤ p*ν^2/8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N,hSample⟩ := exists_ordinary_incidence_sample p ε hp.le hpOne hε (min_le_left _ _)
  refine ⟨N,?_⟩
  intro W _ G _ Δ hN hDense hNominal hExpand
  obtain ⟨H,hHG,hDegree,hRect⟩ := hSample G hN
  let n := (Fintype.card W:ℝ)
  have hMass := mul_le_mul_of_nonneg_right hεBound (sq_nonneg n)
  have hExpand' := ordinary_reserve_expands_of_incidence_error G H p ν τ hp hpOne hν hExpand
    (fun S T => by
      have h := (abs_lt.mp (hRect S T)).1
      change -(2*ε*n^2) < (KLOS.incidences H S T:ℝ)-p*(KLOS.incidences G S T:ℝ) at h
      nlinarith only [h,hMass])
  have hD (v : W) : |(H.degree v:ℝ)-p*Δ| ≤ 2*δ*n := by
    have hSplit : (H.degree v:ℝ)-p*Δ =
        ((H.degree v:ℝ)-p*(G.degree v:ℝ))+p*((G.degree v:ℝ)-Δ) := by ring
    rw [hSplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp.le]
    have h₁ := mul_le_mul_of_nonneg_right hεδ (Nat.cast_nonneg (α := ℝ) (Fintype.card W))
    have h₂ := mul_le_mul_of_nonneg_left (hNominal v) hp.le
    have h₃ := mul_le_mul_of_nonneg_right hpOne (show 0 ≤ δ*n by positivity)
    linarith only [(hDegree v).le,h₁,h₂,h₃]
  refine ⟨H,hHG,hExpand',hD,fun v => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hDense hp.le
  have h₂ := mul_le_mul_of_nonneg_right hδSmall (Nat.cast_nonneg (α := ℝ) (Fintype.card W))
  have h₃ := (abs_le.mp (hD v)).1
  nlinarith only [h₁,h₂,h₃]

/-- Step 1 of Lemma 3.22. The sparse reserve can be sampled at the
smaller range selected for the matching iteration. -/
theorem exists_sampled_ordinary_reserve_at_range (p ν τ σ α δ : ℝ)
    (hp : 0 < p) (hpOne : p ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hτ : τ ≤ α/8)
    (hσ : 0 < σ) (hστ : σ ≤ τ) (hδ : 0 < δ) (hδSmall : 2*δ ≤ p*α/2) :
    ∃ N : ℕ, ∀ {W : Type*} [Fintype W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (Δ : ℝ), N ≤ Fintype.card W →
      α*(Fintype.card W:ℝ) ≤ Δ →
      (∀ v, |(G.degree v:ℝ)-Δ| ≤ δ*(Fintype.card W:ℝ)) →
      ExpandsInside G ν τ univ →
      ∃ H : SimpleGraph W, H ≤ G ∧ ExpandsInside H (p*min ν (α*σ/8)/4) σ univ ∧
        (∀ v, |(H.degree v:ℝ)-p*Δ| ≤ 2*δ*(Fintype.card W:ℝ)) ∧
        (∀ v, (p*α/2)*(Fintype.card W:ℝ) ≤ H.degree v) := by
  have hr : 0 < min ν (α*σ/8) := lt_min hν (by positivity)
  obtain ⟨N,hSample⟩ := exists_sampled_ordinary_reserve p (min ν (α*σ/8)) σ α δ
    hp hpOne hr hα hδ hδSmall
  refine ⟨N,?_⟩
  intro W _ G _ Δ hn hDense hDegrees hExpand
  have hMinimum (v : W) : (α/2)*(Fintype.card W:ℝ) ≤ G.degree v := by
    have h₁ := mul_le_mul_of_nonneg_right hpOne hα.le
    have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ α/2 by linarith only [h₁,hδSmall,hα])
      (Nat.cast_nonneg (α := ℝ) (Fintype.card W))
    have h₃ := (abs_le.mp (hDegrees v)).1
    nlinarith only [h₂,h₃,hDense]
  have hR := ordinary_expansion_shrink_range G (α/2) ν τ σ (by positivity)
    (by linarith only [hαOne]) hν hντ (by linarith only [hτ]) hσ hστ hMinimum hExpand
  apply hSample G Δ hn hDense hDegrees
  simpa only [show α/2*σ/4 = α*σ/8 by ring] using hR

end OverfullWork.ChenShan
