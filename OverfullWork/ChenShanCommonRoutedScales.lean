module

public import OverfullWork.ChenShanJointTransferBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

/-- Bounds for one batch after computing its integer departure cap. -/
def RoutedTransferBounds (K visits nsteps m u startCap : ℕ)
    (μ γ weightError : ℝ) : Prop :=
  let c := 3*K*nsteps*(visits*u)+1+startCap+2*(visits*u)
  0 < m ∧ 4*c ≤ visits*m ∧
  4*(c:ℝ)/(visits*m) ≤ weightError ∧
  ((visits+2:ℕ):ℝ)*u+2*c ≤ γ*((m:ℝ)+u) ∧
  1 ≤ (μ/4)*m ∧
  visits*u+c ≤ m+u ∧ m+u ≤ 2*m ∧
  (((visits*u+2*c:ℕ):ℝ)+1 ≤ (μ/2)*m)

/-- Numerical conditions on a common choice of scales for the routed
transfers, uniform over all sufficiently large label batches. -/
def RoutedTransferScales
    (labels intervals cells K path visits cleaningFactor : ℕ)
    (β μ σ ηMax γMax weightError η ε γ tol : ℝ) (N : ℕ) : Prop :=
      0 < η ∧ η ≤ ηMax ∧ 0 < ε ∧ ε ≤ σ ∧ ε ≤ 1 ∧
      2*η ≤ ε ∧ η ≤ ε*σ ∧ η+ε ≤ μ ∧
      (labels:ℝ)*(2+3*intervals)*cells*ε ≤ 1/2 ∧
      0 < γ ∧ γ ≤ γMax ∧ γ ≤ 1 ∧ γ ≤ μ/8 ∧ 0 < tol ∧ (cleaningFactor:ℝ)*η ≤ tol ∧ tol ≤ 1/4 ∧
      ∀ (n m u h steps startCap k extra : ℕ) (εexc εclean : ℝ),
        N ≤ n → visits*m ≤ n → 0 < h → εexc ≤ tol → εclean ≤ tol →
        (((n-visits*m:ℕ):ℝ) ≤ εclean*n+visits+1) →
        0 < k → k*(visits*(m+u)) = k*n+extra → (extra:ℝ) ≤ εexc*k*n →
        steps ≤ path →
        startCap ≤ ⌈4*((3*h*(visits*u) : ℕ):ℝ)/(β*h)⌉₊+1 →
        RoutedTransferBounds K visits (steps) m u startCap μ γ weightError

/-- Choose a common regularity tolerance, destination-test error and
transfer budget before the cluster sizes and the routes are known.
The integer departure cap then pays for light moves, marked placement
and the rounded degree tests in every sufficiently large batch. -/
theorem exists_common_routed_transfer_scales {W L Q : Type*}
    [Fintype W] [Fintype L] [Fintype Q]
    (K path visits cleaningFactor : ℕ) (β μ σ ηMax γMax weightError : ℝ)
    (hv : 4 ≤ visits) (hβ : 0 < β) (hμ : 0 < μ) (hσ : 0 < σ) (hσOne : σ ≤ 1)
    (hηMax : 0 < ηMax) (hγMax : 0 < γMax) (hWeight : 0 < weightError) :
    ∃ η ε γ tol : ℝ, ∃ N : ℕ,
      RoutedTransferScales (Fintype.card L) (Fintype.card W) (Fintype.card Q)
        K path visits cleaningFactor β μ σ ηMax γMax weightError η ε γ tol N := by
  let budget := Fintype.card L*(2+3*Fintype.card W)*Fintype.card Q
  obtain ⟨η₁,ε,_,_,hη₁,hε,hεσ,hεOne,hErr,hSlice,hMargin,hBudget,_,_⟩ :=
    exists_test_tolerances budget hμ hσ hσOne
  let γ := min γMax (min (1/4) (μ/8))
  have hγ : 0 < γ := lt_min hγMax (lt_min (by norm_num) (by positivity))
  have hγQuarter : γ ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hγOne : γ ≤ 1 := hγQuarter.trans (by norm_num)
  have hγSmall : γ ≤ μ/8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε₁,hε₁,N₁,hN₁⟩ :=
    exists_joint_transfer_error_scales K path visits β weightError γ hv hβ hWeight hγ
  let tol := min (ε₁/2) (1/4)
  have htol : 0 < tol := lt_min (by positivity) (by norm_num)
  let η := min (min η₁ ηMax) (tol/((cleaningFactor:ℝ)+1))
  have hη : 0 < η := lt_min (lt_min hη₁ hηMax) (by positivity)
  have hCleaning : (cleaningFactor:ℝ)*η ≤ tol := by
    have hDen : 0 < (cleaningFactor:ℝ)+1 := by positivity
    calc
      _ ≤ ((cleaningFactor:ℝ)+1)*η := by gcongr; linarith
      _ ≤ tol := by
        rw [mul_comm]
        exact (le_div_iff₀ hDen).mp (min_le_right _ _)
  obtain ⟨N₂,hN₂⟩ := exists_nat_ge (8*(visits:ℝ)/μ)
  let N := max (max N₁ N₂) (4*(visits+1))
  have hShrink : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hBudget' : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card Q*ε ≤ 1/2 := by
    simpa only [budget,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hBudget
  refine ⟨η,ε,γ,tol,N,?_⟩
  unfold RoutedTransferScales
  refine ⟨hη,(min_le_left _ _).trans (min_le_right _ _),hε,hεσ,hεOne,
    by linarith only [hShrink,hErr],hShrink.trans hSlice,by linarith only [hShrink,hMargin],
    hBudget',hγ,min_le_left _ _,hγOne,hγSmall,htol,hCleaning,min_le_right _ _,?_⟩
  intro n m u h steps startCap k extra εexc εclean hn hOld hh he hc hLoss
    hk hTotal hExtra hPath hStart
  unfold RoutedTransferBounds
  intro c
  obtain ⟨_,_,hDeficit⟩ := walk_cell_deficit_bound n (visits*m) (visits*(m+u)) k
    extra (n-visits*m) 0 εexc hk hOld hTotal (by simp) hExtra
  have hDef : (visits:ℝ)*u ≤ (εexc+εclean)*n+visits+1 := by
    rw [Nat.mul_add,Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_zero,add_zero] at hDeficit
    nlinarith only [hDeficit,hLoss]
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hLarge : 4*((visits:ℝ)+1) ≤ (n:ℝ) := by
    exact_mod_cast (le_max_right (max N₁ N₂) (4*(visits+1))).trans hn
  have hClean : (n:ℝ)/2 ≤ (visits:ℝ)*m := by
    rw [Nat.cast_sub hOld,Nat.cast_mul] at hLoss
    have hc' : εclean ≤ 1/4 := hc.trans (min_le_right _ _)
    have hp := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hLoss,hLarge,hp]
  have hvR : (0:ℝ) < visits := by exact_mod_cast (show 0 < visits by omega)
  have hNReal : 8*(visits:ℝ)/μ ≤ n := hN₂.trans (by exact_mod_cast hn₂)
  have hRound : 1 ≤ (μ/4)*(m:ℝ) := by
    have hPay := (div_le_iff₀ hμ).mp hNReal
    have hMul := mul_le_mul_of_nonneg_right hClean hμ.le
    apply (le_of_mul_le_mul_right ?_ hvR)
    nlinarith only [hPay,hMul]
  have hm : 0 < m := by
    by_contra! hnzero
    have hmzero : m = 0 := by omega
    norm_num [hmzero] at hRound
  have hErrSum : εexc+εclean ≤ ε₁ := by
    have hb : tol ≤ ε₁/2 := min_le_left _ _
    linarith only [he,hc,hb]
  obtain ⟨hError,hRounding⟩ := hN₁ n (εexc+εclean) hn₁ hErrSum
  obtain ⟨hMoved,hEdit⟩ := rounded_transfers_pay_joint_errors_of_steps n m u visits h K steps path startCap
    β (εexc+εclean) weightError γ hv hm hh hβ hγ.le hClean hDef hPath hStart hError hRounding
  obtain ⟨hFit,hSize,hQuota⟩ :=
    marked_capacity_and_rounded_margin_of_edit_budget m u c visits γ μ hγ.le hγOne
      hγSmall hRound hEdit
  have hCap : 4*c ≤ visits*m := by
    have hSizeR : (m:ℝ)+u ≤ 2*m := by exact_mod_cast hSize
    have hEdit' : (2:ℝ)*c ≤ γ*((m:ℝ)+u) := by
      have hNonneg : 0 ≤ (((visits+2:ℕ):ℝ)*u) := by positivity
      linarith only [hEdit,hNonneg]
    have hSmall := mul_le_mul_of_nonneg_right hγQuarter (show 0 ≤ (2:ℝ)*m by positivity)
    have hScale := mul_le_mul_of_nonneg_left hSizeR hγ.le
    have hStrong : 4*(c:ℝ) ≤ m := by linarith only [hSmall,hScale,hEdit']
    have hStrongNat : 4*c ≤ m := by exact_mod_cast hStrong
    exact hStrongNat.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨hm,hCap,hMoved,hEdit,hRound,hFit,hSize,hQuota⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
