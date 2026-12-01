module

public import OverfullWork.ChenShanPhysicalRecutBatches
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedClusterQuotient DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

/-- Bound the exceptional pool relative to the retained ordinary
mass, using the shore order rather than the upper bound on the
number of clusters in the coefficient of the exceptional error. -/
theorem FixedDensityRecut.extra_fraction
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hSide : Fintype.card (Side a false) = m₀) (tol : ℝ)
    (hθ : 8*θMax ≤ 1/4) (hθtol : 16*θMax ≤ tol/2) (hθpos : 0 ≤ θMax) :
    let visits := 2*(L+1)
    let base := q*(3*visits)*R.cell
    let rounding := bOther*(12*K*q*visits)+6*q*visits
    (rounding:ℝ) ≤ min (1/2) (tol/2)*base →
    (R.extra:ℝ) ≤ tol*(R.h:ℝ)*base := by
  intro visits base rounding hRound
  have hh : R.h ≤ K := by
    have hs := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hs
    have hK := R.cluster_upper
    omega
  have hLoss : R.oldSize-base ≤ rounding := R.rounding_loss.le.trans (by dsimp [rounding]; gcongr)
  let A := (univ : Finset V).filter (fun v => a v = false)
  have hCard : A.card = m₀ := by
    let e : ↥A ≃ Side a false := Equiv.subtypeEquivRight (by intro v; simp [A])
    exact (Fintype.card_coe A).symm.trans ((Fintype.card_congr e).trans hSide)
  have hSize : m₀ = R.h*base+(R.extra+(R.del false).card) := by
    have hDel : R.del false ⊆ A := (R.deleted false).1
    have hPart := card_sdiff_add_card_eq_card hDel
    have hs : (A \ R.del false).card = R.m := R.shore_card false
    rw [hs,hCard] at hPart
    exact hPart.symm.trans (by rw [R.recut_mass]; simp only [base,visits,add_assoc])
  have hExtra : ((R.extra+(R.del false).card:ℕ):ℝ) ≤
      8*θMax*m₀ + (R.h:ℝ)*rounding := by
    have hExc := R.old_exception false
    have hLossR : ((R.oldSize-base:ℕ):ℝ) ≤ rounding := by exact_mod_cast hLoss
    rw [R.exception_mass false,Nat.cast_add,Nat.cast_mul]
    exact add_le_add hExc (mul_le_mul_of_nonneg_left hLossR (Nat.cast_nonneg _))
  have hHalf : (rounding:ℝ) ≤ (1/2)*(base:ℝ) :=
    hRound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hM : (m₀:ℝ) ≤ 2*((R.h:ℝ)*base) := by
    have hEq : (m₀:ℝ) = (R.h:ℝ)*base + ((R.extra+(R.del false).card:ℕ):ℝ) := by
      exact_mod_cast hSize
    have hExc := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) m₀)
    have hR := mul_le_mul_of_nonneg_left hHalf (Nat.cast_nonneg (α := ℝ) R.h)
    linarith only [hEq,hExtra,hExc,hR]
  have hQuarter : (rounding:ℝ) ≤ (tol/2)*(base:ℝ) :=
    hRound.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hE := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8*θMax by positivity)
  have hEtol := mul_le_mul_of_nonneg_right hθtol
    (show 0 ≤ (R.h:ℝ)*base by positivity)
  have hR := mul_le_mul_of_nonneg_left hQuarter (Nat.cast_nonneg (α := ℝ) R.h)
  push_cast at hExtra
  nlinarith only [hExtra,hE,hEtol,hR,Nat.cast_nonneg (α := ℝ) (R.del false).card]

/-- Once regularity bounds the number of clusters, increasing the
shore threshold pays for all integer trimming and cell-size costs. -/
theorem exists_shore_threshold_for_physical_routes
    (K q L bOther N : ℕ) (tol : ℝ) (htol : 0 < tol) (hK : 0 < K) (hq : 0 < q) :
    let visits := 2*(L+1)
    let rounding := bOther*(12*K*q*visits)+6*q*visits
    ∃ Nshore : ℕ,
    ∀ {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
      {ν τ α d ε θMax : ℝ} {kMin f cellMin m₀ : ℕ}
      (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀),
      Nshore ≤ m₀ →
      (rounding:ℝ) ≤ min (1/2) (tol/2)*(q*(3*visits)*R.cell:ℕ) ∧ N ≤ visits*R.cell := by
  intro visits rounding
  let room : ℝ := min (1/2) (tol/2)
  have hRoom : 0 < room := lt_min (by norm_num) (by positivity)
  let n := max (3*q*N) ⌈(rounding:ℝ)/room⌉₊
  refine ⟨4*K*n,?_⟩
  intro V I _ _ D a ν τ α d ε θMax kMin f cellMin m₀ R hN
  let base := q*(3*visits)*R.cell
  have hbase : n ≤ base := Nat.le_of_mul_le_mul_left (hN.trans R.order_le_cell) (by positivity)
  constructor
  · have h := (Nat.le_ceil _).trans (show (⌈(rounding:ℝ)/room⌉₊:ℝ) ≤ base by
      exact_mod_cast (le_max_right _ _).trans hbase)
    change (rounding:ℝ) ≤ room*(base:ℝ)
    rw [mul_comm room]
    exact (div_le_iff₀ hRoom).mp h
  · have hn : 3*q*N ≤ 3*q*(visits*R.cell) := by
      rw [show 3*q*(visits*R.cell) = base by dsimp [base]; ring]
      exact (le_max_left _ _).trans hbase
    exact Nat.le_of_mul_le_mul_left hn (by positivity)

/-- Instantiate the common transfer margins on the actual cleaned
recut, with the uniform route-length bound used by its certificates. -/
theorem FixedDensityRecut.common_physical_route_bounds
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hq : 0 < q) (hSide : Fintype.card (Side a false) = m₀)
    (labels cells cleaningFactor N : ℕ)
    (β μ σ ηMax γMax weightError η εTest γ tol : ℝ)
    (hθ : 8*θMax ≤ 1/4) (hθtol : 16*θMax ≤ tol/2) (hθpos : 0 ≤ θMax) :
    let visits := 2*(L+1)
    let congestion := ⌈3/(ν/4)⌉₊
    let base := q*(3*visits)*R.cell
    let rounding := bOther*(12*K*q*visits)+6*q*visits
    (rounding:ℝ) ≤ min (1/2) (tol/2)*base →
    RoutedTransferScales labels f cells congestion (congestion+3) visits cleaningFactor
      β μ σ ηMax γMax weightError η εTest γ tol N →
    N ≤ visits*R.cell →
    ∀ lost growth : ℕ, lost ≤ R.cell → (lost:ℝ) ≤ tol*R.cell →
      R.m/(3*R.h*q) = visits*((R.cell-lost)+growth) →
      let startCap := ⌈4*((3*R.h*(visits*growth):ℕ):ℝ)/(β*R.h)⌉₊ + 1
      RoutedTransferBounds congestion visits (congestion+3) (R.cell-lost) growth startCap
        μ γ weightError := by
  intro visits congestion base rounding hRound hScales hN lost growth hLost hLoss hTarget startCap
  have hExtra := R.extra_fraction hSide tol hθ hθtol hθpos hRound
  have hnq : base/(3*q) = visits*R.cell := by
    rw [show base = (visits*R.cell)*(3*q) by dsimp only [base]; ring]
    exact Nat.mul_div_cancel _ (by positivity)
  have hDiv : 3*q ∣ base := ⟨visits*R.cell,by dsimp only [base]; ring⟩
  have hE := prelabel_transfer_exception_fraction base R.extra q R.h tol hq hDiv R.extra_div hExtra
  rw [hnq] at hE
  have hMass : (3*R.h)*(visits*((R.cell-lost)+growth)) =
      (3*R.h)*(visits*R.cell)+R.extra/q := by
    obtain ⟨e,he⟩ := R.extra_div
    have hEq : q*((3*R.h)*(visits*((R.cell-lost)+growth))) =
        q*((3*R.h)*(visits*R.cell)+e) := by
      calc
        _ = 3*R.h*q*(R.m/(3*R.h*q)) := by rw [hTarget]; ring
        _ = R.m := R.target_mass.symm
        _ = _ := by rw [R.recut_mass,he]; dsimp [visits]; ring
    rw [he,Nat.mul_comm q e,Nat.mul_div_cancel _ hq]
    exact Nat.eq_of_mul_eq_mul_left hq hEq
  have hBefore : visits*(R.cell-lost) ≤ visits*R.cell :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hClean : (((visits*R.cell-visits*(R.cell-lost):ℕ):ℝ)) ≤
      tol*(visits*R.cell:ℕ)+visits+1 := by
    rw [← Nat.mul_sub_left_distrib,Nat.sub_sub_self hLost]
    push_cast
    have h := mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg (α := ℝ) visits)
    nlinarith only [h,Nat.cast_nonneg (α := ℝ) visits]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hBatches⟩ := hScales
  exact hBatches (visits*R.cell) (R.cell-lost) growth R.h (congestion+3) startCap
    (3*R.h) (R.extra/q) tol tol hN hBefore R.h_pos le_rfl le_rfl hClean
    (by have := R.h_pos; omega) hMass hE le_rfl le_rfl

/-- One fraction of the retained base size suffices for both the
cleaned destination cells and the larger source cells. -/
theorem FixedDensityRecut.cleaned_transfer_slice_bounds
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (σ εTest : ℝ) (lost : ℕ) (hLost : lost ≤ R.cell)
    (hLoss : (lost:ℝ) ≤ (R.cell:ℝ)/2) (hTest : εTest ≤ σ)
    (hSlice : ((q*(3*(2*(L+1))):ℕ):ℝ)*σ ≤ 1/2) :
    ∀ j, ((cluster R.retained j).card:ℝ)*εTest ≤ (R.cell-lost:ℕ) ∧
      ((cluster R.retained j).card:ℝ)*σ ≤ ((2*(L+1):ℕ):ℝ)*(R.cell-lost:ℕ) := by
  have hRetained : (R.cell:ℝ)/2 ≤ (R.cell-lost:ℕ) := by
    rw [Nat.cast_sub hLost]
    linarith only [hLoss]
  intro j
  have hσ : ((cluster R.retained j).card:ℝ)*σ ≤ (R.cell:ℝ)/2 := by
    rw [R.recut_size,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right hSlice (Nat.cast_nonneg (α := ℝ) R.cell)
    linarith only [show
      ((q*(3*(2*(L+1))):ℕ):ℝ)*(R.cell:ℝ)*σ =
        ((q*(3*(2*(L+1))):ℕ):ℝ)*σ*R.cell by ring,h]
  refine ⟨(mul_le_mul_of_nonneg_left hTest (Nat.cast_nonneg _)).trans (hσ.trans hRetained),?_⟩
  exact (hσ.trans hRetained).trans (le_mul_of_one_le_left (by positivity) (by
    exact_mod_cast (show 1 ≤ 2*(L+1) by omega)))

/-- The regularity and density inputs of the destination tests
follow from the tolerances supplied to the recut constructor. -/
theorem FixedDensityRecut.transfer_pair_margins
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (η μ : ℝ) (hε : 0 ≤ ε) (hη : ε ≤ 2*η) (hμ : 2*μ ≤ d) :
    R.reg ≤ η ∧ 2*μ ≤ R.densityFloor := by
  have hReg : 0 ≤ R.reg := by
    by_contra! hNeg
    have hCard : 0 < Fintype.card I := by
      rw [← side_card_add R.side,R.side_card false,R.side_card true]
      have := R.h_pos
      omega
    let j : Fin (Fintype.card I) := ⟨0,hCard⟩
    let A := cluster R.retained (R.order j)
    let B := cluster R.retained (R.order (finRotate (Fintype.card I) j))
    have hU := (R.pairs _ _ (R.cycle j)).1
    have hAbs := hU A (subset_refl A) B (subset_refl B)
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) A.card) hNeg.le).trans
        (Nat.cast_nonneg _))
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) B.card) hNeg.le).trans
        (Nat.cast_nonneg _))
    rw [sub_self,abs_zero] at hAbs
    linarith
  exact ⟨by linarith only [R.reg_double,hη],
    by linarith only [R.density_room,hReg,hε,hμ]⟩

/-- The transfer bounds apply to every batch of every sufficiently
large recut with the same regularity bound and tolerances. -/
theorem exists_common_physical_recut_margins
    (K q L bOther f labels cells cleaningFactor N : ℕ)
    (ν β μ σ ηMax γMax weightError η εTest γ tol θMax : ℝ)
    (hK : 0 < K) (hq : 0 < q) (htol : 0 < tol) (hCleanTol : tol ≤ 1/2)
    (hθ : 8*θMax ≤ 1/4) (hθtol : 16*θMax ≤ tol/2) (hθpos : 0 ≤ θMax)
    (hSlice : ((q*(3*(2*(L+1))):ℕ):ℝ)*σ ≤ 1/2) :
    let visits := 2*(L+1)
    let congestion := ⌈3/(ν/4)⌉₊
    RoutedTransferScales labels f cells congestion (congestion+3) visits cleaningFactor
      β μ σ ηMax γMax weightError η εTest γ tol N →
    ∃ Nshore : ℕ,
    ∀ {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
      {τ α d ε : ℝ} {kMin cellMin m₀ : ℕ}
      (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀),
      Nshore ≤ m₀ → Fintype.card (Side a false) = m₀ →
      0 ≤ ε → ε ≤ 2*η → 2*μ ≤ d →
      ∀ lost growth : ℕ, lost ≤ R.cell → (lost:ℝ) ≤ tol*R.cell →
        R.m/(3*R.h*q) = visits*((R.cell-lost)+growth) →
        let startCap := ⌈4*((3*R.h*(visits*growth):ℕ):ℝ)/(β*R.h)⌉₊ + 1
        RoutedTransferBounds congestion visits (congestion+3) (R.cell-lost) growth startCap
          μ γ weightError ∧ (R.reg ≤ η ∧ 2*μ ≤ R.densityFloor) ∧
        ∀ j, ((cluster R.retained j).card:ℝ)*εTest ≤ (R.cell-lost:ℕ) ∧
          ((cluster R.retained j).card:ℝ)*σ ≤ (visits:ℝ)*(R.cell-lost:ℕ) := by
  intro visits congestion hScales
  obtain ⟨Nshore,hThreshold⟩ := exists_shore_threshold_for_physical_routes K q L bOther N tol
    htol hK hq
  refine ⟨Nshore,?_⟩
  intro V I _ _ D a τ α d ε kMin cellMin m₀ R hN hSide hε hη hμ
    lost growth hLost hLoss hTarget startCap
  obtain ⟨hRounding,hSize⟩ := hThreshold R hN
  have hHalf : (lost:ℝ) ≤ (R.cell:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_right hCleanTol (Nat.cast_nonneg (α := ℝ) R.cell)
    linarith only [h,hLoss]
  exact ⟨R.common_physical_route_bounds hq hSide labels cells cleaningFactor N
      β μ σ ηMax γMax weightError η εTest γ tol hθ hθtol hθpos
      hRounding hScales hSize lost growth hLost hLoss hTarget,
    R.transfer_pair_margins η μ hε hη hμ,
    R.cleaned_transfer_slice_bounds σ εTest lost hLost hHalf hScales.2.2.2.1 hSlice⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
