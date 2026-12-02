module

public import OverfullWork.ChenShanRecutParityCycles
public import OverfullWork.ChenShanChordCyclesFromHost

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

private noncomputable def recutParityCutoff (d₀ : ℝ) (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (q : ℕ) : ℕ :=
  if hq : 15 ≤ q then (RecutChordCycleCompletion.exists_parity_cycles.{v} q hq d₀ hd₀ hd₀One).choose else 0

private noncomputable def recutParityCellFloor (d₀ : ℝ) (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (f : ℕ) (ρ : ℝ) (K : ℕ) : ℕ :=
  let a := parityRoutingTolerance (d₀/2)/256
  max (max ⌈1/ρ⌉₊ ⌈3/a^2⌉₊)
    ((range (3*f*K+1)).sup (recutParityCutoff.{v} d₀ hd₀ hd₀One))

/-- The same original special paths and their selected exterior copies
are retained through both stages of Hamilton cycle absorption. -/
def RecutSpecialPathsWithParityCycles
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax d₀ : ℝ} {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
    (param : ChordReserveParameters (d₀/2)) (εFinal ξ : ℝ) : Prop :=
  let mB := R.m/(3*R.h*f)
  let retained := (R.shore false).map emb ∪ (R.shore true).map emb
  let e : retained = (retainedᶜ)ᶜ := (compl_compl retained).symm
  ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Unit × Fin f × T)) (2*(L+1)) g mB param.ρ ξ,
  ∃ paths : RecutSpecialPathRealization emb H M R k rounds.r₃ rounds.rDiamond εFinal d₀,
    RecutMarkedParityCycles (Z := retainedᶜ) (r₁ := rounds.r₁) (r₂ := rounds.r₂) (r := rounds.r)
      (paletteWitnessCastCore e paths.finePaths) (paletteWitnessCastCore e paths.coarsePaths)
      (paths.reserve 0)

set_option maxHeartbeats 3500000 in
private theorem parity_cycles_of_host_recut
    {W : Type u} {V : Type v} {I : Type u} [Fintype W] [Fintype V] [Fintype I]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax d₀ : ℝ} {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × Fin f)) L cellMin bOther m₀)
    (param : ChordReserveParameters (d₀/2)) (εFinal ξ : ℝ)
    (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1) (hf : 0 < f) (hSeven : 7 ∣ f) (hOrder : 70 ≤ kMin)
    (hCell : recutParityCellFloor.{v} d₀ hd₀ hd₀One f param.ρ K ≤ cellMin) :
    let a := parityRoutingTolerance (d₀/2)/256
    param.ηB ≤ a → param.ρ ≤ a^2/64 →
    RecutSpecialPathsWithChordCycles (T := Fin f) emb H M R param εFinal ξ (k := k) (g := g) →
    RecutSpecialPathsWithParityCycles (T := Fin f) emb H M R param εFinal ξ (k := k) (g := g) := by
  intro a hEta hRho hChord
  obtain ⟨rounds,paths,hCycles⟩ := hChord
  let t := Fintype.card (Copy (Fin f) I)
  let mB := R.m/(3*R.h*f)
  let retained := (R.shore false).map emb ∪ (R.shore true).map emb
  let e : retained = (retainedᶜ)ᶜ := (compl_compl retained).symm
  let q := t/14
  have hEq : Fintype.card (Unit × Fin f × Fin f) = f*f := by simp
  have hRoundPos : 0 < Fintype.card (Unit × Fin f × Fin f) := hEq ▸ Nat.mul_pos hf hf
  obtain ⟨_,htBound,hParent,_⟩ := R.special_factor_dimensions hf hRoundPos
    (hEq.symm ▸ dvd_mul_right f f)
  have hI : Fintype.card I = 2*R.h := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    omega
  have ht' : t = f*(Fintype.card I*3) := by
    simp [t,show Fintype.card ExpandedCycleVisit = 3 by decide]
  have hSevenMul : 7*(f/7) = f := Nat.mul_div_cancel' hSeven
  have hFine : t/(2*f) = 3*R.h := by
    have h : t = (2*f)*(3*R.h) := by rw [ht',hI]; ring
    rw [h,Nat.mul_div_cancel_left _ (by positivity)]
  have hCoarse : q = (f/7)*(3*R.h) := by
    dsimp only [q]
    have h : t = 14*((f/7)*(3*R.h)) := by
      calc
        t = f*(Fintype.card I*3) := ht'
        _ = (7*(f/7))*(Fintype.card I*3) := congrArg (· * (Fintype.card I*3)) hSevenMul.symm
        _ = _ := by rw [hI]; ring
    rw [h,Nat.mul_div_cancel_left _ (by decide)]
  have hWidth : f*(2*(t/(2*f))) = 7*(2*q) := by
    rw [hFine,hCoarse]
    calc
      f*(2*(3*R.h)) = (7*(f/7))*(2*(3*R.h)) := congrArg (· * (2*(3*R.h))) hSevenMul.symm
      _ = _ := by ring
  have hi : 70 ≤ Fintype.card I := hOrder.trans R.cluster_lower
  have htLower : 210 ≤ t := by
    rw [ht']
    exact (Nat.mul_le_mul_right 3 hi).trans (Nat.le_mul_of_pos_left _ hf)
  have hq : 15 ≤ q := by dsimp only [q]; omega
  have hqBound : q ≤ 3*f*K := (Nat.div_le_self _ _).trans htBound
  have hTwo : 2 ∣ mB := by
    obtain ⟨j,hj⟩ := R.modulus
    let n := 2*bOther*f*(2*(L+1))*j
    have hMass : R.m = (3*R.h*f)*(2*n) := by
      calc
        R.m = bOther*(12*R.h*Fintype.card (Unit × Fin f × Fin f)*(2*(L+1)))*j := hj
        _ = bOther*(12*R.h*(f*f)*(2*(L+1)))*j :=
          congrArg (fun q => bOther*(12*R.h*q*(2*(L+1)))*j) hEq
        _ = _ := by dsimp only [n]; ring
    refine ⟨n,?_⟩
    dsimp only [mB]
    rw [hMass,Nat.mul_div_cancel_left _ (by have := R.h_pos; positivity)]
  have hEven : mB = 2*(mB/2) := (Nat.mul_div_cancel' hTwo).symm
  have ha : 0 < a :=
    div_pos (parityRoutingTolerance_bounds (d₀/2) (by linarith) (by linarith)).1 (by norm_num)
  have hThreshold : max ⌈1/param.ρ⌉₊ ⌈3/a^2⌉₊ ≤ mB :=
    ((le_max_left _ _).trans hCell).trans hParent
  have hCut : recutParityCutoff.{v} d₀ hd₀ hd₀One q ≤ mB :=
    ((le_sup (f := recutParityCutoff.{v} d₀ hd₀ hd₀One) (mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans hCell)).trans hParent
  obtain ⟨hLoss,hPack,hSix,hInt⟩ := parity_reserve_budget_of_chord_rounds rounds
    hRoundPos ha param.rho_pos hRho hThreshold
  have hM : 0 < mB/2 := by
    by_contra! hm
    have hmB : mB = 0 := by omega
    change (3:ℝ) ≤ a^2*(mB:ℝ) at hInt
    have h : (3:ℝ) ≤ 0 := by simpa only [hmB,Nat.cast_zero,mul_zero] using hInt
    norm_num at h
  have hCut' := hCut
  simp only [recutParityCutoff,dite_eq_left hq] at hCut'
  have hCount : rounds.rDiamond + (f*f-1)*rounds.r₃ = rounds.r₁+rounds.r₂+rounds.r :=
    (congrArg (fun n : ℕ => rounds.rDiamond+(n-1)*rounds.r₃) hEq).symm.trans rounds.coarse_eq
  refine ⟨rounds,paths,?_⟩
  apply (RecutChordCycleCompletion.exists_parity_cycles.{v} q hq d₀ hd₀ hd₀One).choose_spec
    hCycles hWidth (by simpa only [Fintype.card_fin] using hCount) hEven
    ((chord_initial_error_le_base_error param).trans hEta) hM (hCut'.trans_eq hEven)
  · simpa only [← hEven] using hLoss
  · simpa only [← hEven] using hPack
  · simpa only [← hEven] using hSix
  · simpa only [← hEven] using hInt


set_option maxHeartbeats 3500000 in
/-- Start at the original host, choose a common parity size threshold
before the recut, and keep the original exterior occurrences through
the two stages of marked-cycle construction. -/
theorem exists_sampled_recut_parity_cycles_from_host
    (ν τ α densityCut : ℝ) (kMin cellMin bClean bOther z g : ℕ) (hg : 802 ≤ g)
    (β θ₀ C degreeRate ηMax d₀ : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hηMax : 0 < ηMax)
    (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40) :
    let L := ⌈72/(ν/4)^4⌉₊
    ∃ f ≥ 1, 7 ∣ f ∧ ∃ param : ChordReserveParameters (d₀/2), param.ρ ≤ 1 ∧
      ∃ εFinal : ℝ, 0 < εFinal ∧
        ∃ Hmin : ℕ, 0 < Hmin ∧
        ∃ θMax ε ξ cap : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < cap ∧
        ∃ N K Nk : ℕ,
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [Nonempty V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ (I : Type u) (hI : Fintype I), letI := hI
            ∃ rMin ≥ kMin, ∃ minCell ≥ cellMin,
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              rMin K f (Fintype.card (Unit × Fin f × Fin f)) L minCell bOther m₀,
            k ≤ 2*R.m ∧
            RecutSpecialPathsWithParityCycles (T := Fin f) emb H M R param εFinal ξ (k := k) (g := g) := by
  intro L
  let a := parityRoutingTolerance (d₀/2)/256
  have ha : 0 < a :=
    div_pos (parityRoutingTolerance_bounds (d₀/2) (by linarith) (by linarith)).1 (by norm_num)
  let ρMax := min (d₀^2/2048) (a^2/64)
  let low := max kMin 70
  obtain ⟨f,hf,hSeven,param,hEta,hRho,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,hHost⟩ :=
    exists_sampled_recut_chord_cycles_from_host.{u,v} ν τ α densityCut low cellMin bClean bOther z g hg
      β θ₀ C degreeRate ηMax d₀ a ρMax ha
      (lt_min (by positivity) (by positivity)) (min_le_left _ _)
      hν hα hαOne hντ hτα hd hdν hdα hbClean hbOther hβ hβOne hθ hθβ hC hDegreeRate hηMax
      hd₀ hd₀One hFloor (recutParityCellFloor.{v} d₀ hd₀ hd₀One)
  have hρOne : param.ρ ≤ 1 := by
    have h := hRho.trans (min_le_left _ _)
    nlinarith only [h,hd₀,hd₀One,sq_nonneg (d₀-1),mul_le_mul_of_nonneg_left hd₀One hd₀.le]
  refine ⟨f,hf,hSeven,param,hρOne,εFinal,hFinal,Hmin,hHmin,θMax,ε,ξ,cap,hε,hξ,hCap,N,K,Nk,?_⟩
  intro W V _ _ _ emb H _ M side m₀ k a₀ special D A
    hm₀ hk ha₀ hSides hCross hExp hMin hUpper hBound hEven hReg hCore hColour hRows hz
  obtain ⟨I,hI,rMin,hLow,minCell,hCell,hCut,R,hDegree,hRun⟩ := hHost emb H M side m₀ k a₀ special
    hm₀ hk ha₀ hSides hCross hExp hMin hUpper hBound hEven hReg hCore hColour hRows hz
  let _ := hI
  refine ⟨I,hI,rMin,(le_max_left _ _).trans hLow,minCell,hCell,R,hDegree,?_⟩
  exact parity_cycles_of_host_recut emb H M R param εFinal ξ hd₀ hd₀One hf hSeven
    ((le_max_right _ _).trans hLow) hCut hEta (hRho.trans (min_le_right _ _)) hRun

end OverfullWork.ChenShan.ExpandedCycleVisit
