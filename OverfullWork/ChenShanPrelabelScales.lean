module

public import OverfullWork.ChenShanCommonRoutedScales
public import OverfullWork.ChenShanReducedTransferInputs
public import OverfullWork.ChenShanPrelabelSampling

@[expose] public section

/-! Choose the transfer tolerances before regularity fixes the reduced
order. The fixed density determines the degree test, and the normalized
radius determines the congestion and length bounds. -/

namespace OverfullWork.ChenShan

open ExpandedCycleVisit BiUniversalWalkPadding
open scoped Classical
universe u

/-- The setup chooses routing and cleaning tolerances first, then invokes
the fixed-density Hamiltonian partition with strictly smaller errors.
In particular the density and error requirements on the pairs after
the pre-label recut use the same choice of parameters. -/
theorem exists_common_prelabel_scales {W L Q : Type*}
    [Fintype W] [Fintype L] [Fintype Q]
    (ν τ α d β σ ηMax γMax weightError : ℝ) (kMin cleaningFactor : ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1)
    (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < d) (hdν : d ≤ ν/16) (hdα : d ≤ α/32)
    (hβ : 0 < β) (hσ : 0 < σ) (hσOne : σ ≤ 1)
    (hηMax : 0 < ηMax) (hγMax : 0 < γMax) (hWeight : 0 < weightError) :
    let ρ := ν/4
    let visits := 2*(⌈72/ρ^4⌉₊+1)
    let congestion := ⌈3/ρ⌉₊
    let k := max kMin ⌈4/ρ⌉₊
    ∃ η ε γ tol θ εreg : ℝ, ∃ N : ℕ,
      RoutedTransferScales (Fintype.card L) (Fintype.card W) (Fintype.card Q)
        congestion (congestion+3) visits cleaningFactor β (d/4) σ ηMax γMax
        weightError η ε γ tol N ∧
      0 < θ ∧ 64*θ ≤ tol ∧ θ ≤ 1/16 ∧
      0 < εreg ∧ 4*εreg ≤ η ∧ 2*(d/4) ≤ d-3*εreg ∧
      HamiltonianPurePartitionSource.{u} ν τ α εreg d θ k
        (fun n => ⌈θ^2*(n:ℝ)⌉₊ + ⌈(d+εreg)*(n:ℝ)⌉₊) := by
  intro ρ visits congestion k
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hv : 4 ≤ visits := by
    have hp : 0 < ⌈72/ρ^4⌉₊ := Nat.ceil_pos.mpr (by positivity)
    dsimp only [visits]
    omega
  obtain ⟨η,ε,γ,tol,N,hScales⟩ := exists_common_routed_transfer_scales
    (W := W) (L := L) (Q := Q) congestion (congestion+3) visits cleaningFactor
    β (d/4) σ ηMax γMax weightError hv hβ (by positivity) hσ hσOne hηMax hγMax hWeight
  have hη : 0 < η := hScales.1
  have htol : 0 < tol := by
    unfold RoutedTransferScales at hScales
    tauto
  obtain ⟨θ,εreg,hθ,hθCap,hθSmall,hεreg,hεCap,_,hPart⟩ :=
    exists_hamiltonian_partition_at_fixed_density.{u}
      ν τ α d (tol/64) (min (η/4) (d/6)) k
      hν hα hαOne hντ hτα hd hdν hdα (by positivity) (lt_min (by positivity) (by positivity))
  have hηCap := hεCap.trans (min_le_left _ _)
  have hdCap := hεCap.trans (min_le_right _ _)
  exact ⟨η,ε,γ,tol,θ,εreg,N,hScales,hθ,by linarith only [hθCap],hθSmall,
    hεreg,by linarith only [hηCap],by linarith only [hdCap],hPart⟩

/-- The lower bound on the cluster count makes the rounded reach large
enough for the two-way split in the routing budgets. -/
theorem prelabel_radius_at_least_two (ρ : ℝ) (h : ℕ)
    (hρ : 0 < ρ) (hCount : ⌈4/ρ⌉₊ ≤ 2*h) :
    2 ≤ ⌈ρ*(h:ℝ)⌉₊ := by
  have hc : (4/ρ:ℝ) ≤ 2*(h:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hCount)
  have hm := (div_le_iff₀ hρ).mp hc
  have hCeil := Nat.le_ceil (ρ*(h:ℝ))
  exact_mod_cast (show (2:ℝ) ≤ (⌈ρ*(h:ℝ)⌉₊:ℝ) by linarith only [hm,hCeil])

/-- A recut shore and the common size of the cleaned product cells
determine the actual insertion quota and the transfer cost. There is
one contribution from the old exceptional label and one from cleaning. -/
theorem routed_transfer_bounds_of_recut
    (labels intervals cells K path visits cleaningFactor : ℕ)
    (β μ σ ηMax γMax weightError η ε γ tol : ℝ) (N : ℕ)
    (scales : RoutedTransferScales labels intervals cells K path visits cleaningFactor
      β μ σ ηMax γMax weightError η ε γ tol N)
    (n e q h m target r : ℕ) (εexc εclean : ℝ)
    (hq : 0 < q) (hh : 0 < h) (hv : 0 < visits)
    (hDivN : 3*q ∣ n) (hDivE : q ∣ e) (hDivTarget : visits ∣ target)
    (hMass : 3*h*q*target = h*n+e)
    (hN : N ≤ n/(3*q)) (hOld : visits*m ≤ n/(3*q))
    (hExc : (e:ℝ) ≤ εexc*(h:ℝ)*(n:ℝ)) (hTolExc : εexc ≤ tol)
    (hLoss : (((n/(3*q)-visits*m:ℕ):ℝ)) ≤ εclean*(n/(3*q):ℕ)+visits+1)
    (hTolClean : εclean ≤ tol) (hPath : h/r+3 ≤ path) :
    ∃ u : ℕ, target = visits*(m+u) ∧
      e/q+3*h*(n/(3*q)-visits*m) = 3*h*(visits*u) ∧
      let startCap := ⌈4*((e/q+3*h*(n/(3*q)-visits*m):ℕ):ℝ)/(β*h)⌉₊+1
      RoutedTransferBounds K visits (h/r+3) m u startCap μ γ weightError := by
  let before := n/(3*q)
  have hLedger := core_label_size_ledger (h*n+e) h q n e target (visits*m)
    hq hh rfl hMass.symm hDivN hOld
  have hOrder : visits*m ≤ target := hOld.trans hLedger.1
  obtain ⟨z,hz⟩ := hDivTarget
  have hmz : m ≤ z := Nat.le_of_mul_le_mul_left (hz ▸ hOrder) hv
  let u := z-m
  have hu : m+u = z := Nat.add_sub_of_le hmz
  have hTarget : target = visits*(m+u) := by rw [hu,hz]
  have hDiff : target-visits*m = visits*u := by rw [hTarget,Nat.mul_add,Nat.add_sub_cancel_left]
  have hQuota : e/q+3*h*(before-visits*m) = 3*h*(visits*u) := hDiff ▸ hLedger.2.2
  have hMass' : (3*h)*(visits*(m+u)) = (3*h)*before+e/q := by
    have hExtra := hLedger.2.1
    have hDiv : e/q = 3*h*(target-before) := by
      rw [hExtra,Nat.mul_comm q,Nat.mul_div_cancel _ hq]
    rw [←hTarget,hDiv,←Nat.mul_add,Nat.add_sub_of_le hLedger.1]
  have hException := prelabel_transfer_exception_fraction n e q h εexc hq hDivN hDivE hExc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hBatches⟩ := scales
  refine ⟨u,hTarget,hQuota,?_⟩
  intro startCap
  exact hBatches before m u h (h/r+3) startCap (3*h) (e/q) εexc εclean
    hN hOld hh hTolExc hTolClean hLoss (by omega) hMass' hException hPath (by
      dsimp only [startCap]
      rw [hQuota])

/-- Choose one bound on the shore order that pays for the recut, the
sampling threshold and the fractional exceptional budget. The cap
bounds the rounding loss uniformly over all allowed reduced orders. -/
theorem exists_prelabel_shore_threshold
    (K cap q N : ℕ) (θ tol : ℝ)
    (hK : 0 < K) (hq : 0 < q) (hθSmall : θ ≤ 1/16)
    (htol : 0 < tol) (hθtol : 64*θ ≤ tol) :
    ∃ Nshore : ℕ, ∀ m₀ h M oldE : ℕ,
      Nshore ≤ m₀ → h ≤ K → m₀ = h*M+oldE → (oldE:ℝ) ≤ 8*θ*(m₀:ℝ) →
      2*cap ≤ M ∧
      ∀ n newE deleted profiles : ℕ, ∀ a : ℝ,
        M-n ≤ cap → newE+deleted = oldE+h*(M-n) →
        0 ≤ a → (profiles:ℝ) ≤ a*(m₀:ℝ) →
        N ≤ n/(3*q) ∧ (profiles:ℝ) ≤ (4*a*(K:ℝ))*(n:ℝ) ∧
          (newE:ℝ) ≤ tol*(h:ℝ)*(n:ℝ) := by
  let required := max (2*cap) (max (3*q*N+cap) ⌈4*(cap:ℝ)/tol⌉₊)
  refine ⟨2*K*required,?_⟩
  intro m₀ h M oldE hN hCount hMass hOldE
  have hOldHalf : 2*oldE ≤ m₀ := by
    have hc := mul_le_mul_of_nonneg_right hθSmall (Nat.cast_nonneg m₀ : (0:ℝ) ≤ _)
    exact_mod_cast (show (2:ℝ)*(oldE:ℝ) ≤ m₀ by linarith only [hc,hOldE])
  have hM : required ≤ M := by
    have hBound := Nat.mul_le_mul_right M hCount
    have hCapM : m₀ ≤ 2*K*M := by
      rw [show 2*K*M = 2*(K*M) by ring]
      omega
    exact Nat.le_of_mul_le_mul_left (hN.trans hCapM) (by omega : 0 < 2*K)
  have hRoom : 2*cap ≤ M := (le_max_left _ _).trans hM
  have hSample : 3*q*N+cap ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hRounding : (4*(cap:ℝ))/tol ≤ (M:ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈4*(cap:ℝ)/tol⌉₊ ≤ M from
        (le_max_right _ _).trans ((le_max_right _ _).trans hM)))
  refine ⟨hRoom,?_⟩
  intro n newE deleted profiles a hLoss hEq ha hProfiles
  have hn : N ≤ n/(3*q) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [Nat.mul_comm N]
    omega)
  have hHalf : M ≤ 2*n := by omega
  have hExc : (oldE:ℝ) ≤ tol*(m₀:ℝ)/8 := by
    have hp := mul_le_mul_of_nonneg_right hθtol (Nat.cast_nonneg m₀ : (0:ℝ) ≤ _)
    linarith only [hp,hOldE]
  have hTrim : ((M-n:ℕ):ℝ) ≤ tol*(M:ℝ)/4 := by
    have hp := (div_le_iff₀ htol).mp hRounding
    have hLossR : ((M-n:ℕ):ℝ) ≤ cap := by exact_mod_cast hLoss
    linarith only [hp,hLossR]
  exact ⟨hn, prelabel_sampling_and_exception_bounds m₀ h M n oldE newE deleted K profiles a tol
    ha htol.le hCount hMass hHalf hOldHalf hExc hTrim hEq hProfiles⟩

/-- A uniform bound for label-preserving cleaning. The ceiling in the
common number of discarded vertices per cell is absorbed by one lower
bound on the coarse cluster size. -/
theorem exists_labelled_walk_cleaning_budget (pieces Δ b : ℕ) (κ tol εMax : ℝ)
    (hPieces : 0 < pieces) (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol) (hεMax : 0 < εMax) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧ ε ≤ 1 ∧
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n = pieces*m →
        ∃ lost : ℕ, lost ≤ m ∧ (lost:ℝ) ≤ tol*(m:ℝ) ∧
          2*(2*ε*n+(Δ:ℝ)*(2*ε*n)+b+1) ≤ (κ/4)*n ∧
          (Δ:ℝ)*(2*ε*n)+b+1 ≤ lost ∧
          (κ/4)*n+2*((pieces*lost:ℕ):ℝ) ≤ κ*(pieces*(m-lost):ℕ) := by
  let factor : ℝ := (pieces:ℝ)*(2*(Δ:ℝ)+1)
  have hFactor : 0 < factor := by
    dsimp only [factor]
    positivity
  let ε := min (min εMax 1)
    (min ((κ/4)/(4*(Δ:ℝ)+6)) (min ((κ/8)/factor) (tol/factor)))
  have hε : 0 < ε := lt_min (lt_min hεMax (by norm_num))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεMax' : ε ≤ εMax := (min_le_left _ _).trans (min_le_left _ _)
  have hεOne : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεMargin : (4*(Δ:ℝ)+6)*ε ≤ κ/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hεPost : factor*ε ≤ κ/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hFactor).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεTol : factor*ε ≤ tol := by
    rw [mul_comm]
    exact (le_div_iff₀ hFactor).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ε,hε,hεMax',hεOne,⌈((b:ℝ)+2)/ε⌉₊,?_⟩
  intro n m hN hSize
  let lost := ⌈(Δ:ℝ)*(2*ε*n)+b+1⌉₊
  have hn : ((b:ℝ)+2)/ε ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hRound : (b:ℝ)+2 ≤ ε*(n:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hn
  have hCeil : (lost:ℝ) < (Δ:ℝ)*(2*ε*n)+b+1+1 := Nat.ceil_lt_add_one (by positivity)
  have hLost : (lost:ℝ) ≤ (2*(Δ:ℝ)+1)*ε*n := by linarith only [hRound,hCeil]
  have hCount : (n:ℝ) = (pieces:ℝ)*(m:ℝ) := by exact_mod_cast hSize
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hLost' : (lost:ℝ) ≤ factor*ε*m := by rw [hCount] at hLost; dsimp only [factor]; nlinarith only [hLost]
  have hPost := hLost'.trans (mul_le_mul_of_nonneg_right hεPost hm)
  have hTol := hLost'.trans (mul_le_mul_of_nonneg_right hεTol hm)
  have hLostLe : lost ≤ m := by
    have hCap := mul_le_mul_of_nonneg_right hκOne hm
    exact_mod_cast (show (lost:ℝ) ≤ m by linarith only [hCap,hPost,hm])
  refine ⟨lost,hLostLe,hTol,?_,Nat.le_ceil _,?_⟩
  · have h := mul_le_mul_of_nonneg_right hεMargin (Nat.cast_nonneg n)
    linarith only [hRound,h]
  · push_cast [Nat.cast_sub hLostLe]
    have hMul := mul_le_mul_of_nonneg_left hPost (Nat.cast_nonneg pieces : (0:ℝ) ≤ _)
    have hSmall := mul_le_mul_of_nonneg_right hκOne (Nat.cast_nonneg lost : (0:ℝ) ≤ _)
    have hControl := mul_le_mul_of_nonneg_left hSmall (Nat.cast_nonneg pieces : (0:ℝ) ≤ _)
    rw [hCount]
    nlinarith only [hMul,hControl,mul_nonneg hκ.le (mul_nonneg (Nat.cast_nonneg pieces) hm)]

end OverfullWork.ChenShan
