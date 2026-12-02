module

public import OverfullWork.ChenShanPaletteSpecialFactors
public import OverfullWork.ChenShanFixedDensityLabelledRecut
public import OverfullWork.ChenShanExteriorPalettePreparation
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

/-- The integer parameters of (5.10), together with the slack in (5.11).
The fine and coarse palettes use twice the corresponding round counts. -/
structure SpecialFactorRounds (t f q visits g mcl : ℕ) (ρ ξ : ℝ) where
  r₁ : ℕ
  r : ℕ
  r₂ : ℕ
  r₃ : ℕ
  rDiamond : ℕ
  r_pos : 0 < r
  r₁_pos : 0 < r₁
  fine_pos : 0 < r₃
  coarse_pos : 0 < rDiamond
  r₁_lower : ρ*mcl ≤ (r₁:ℝ)
  r₁_upper : (r₁:ℝ) ≤ ρ*mcl+1
  r_lower : ξ*mcl ≤ (r:ℝ)
  r_upper : (r:ℝ) ≤ 2*ξ*mcl
  rounding : q / q.gcd (f*t) ∣ r
  second_eq : r₂ = 96*visits*g^2*t*r
  fine_eq : q*r₃ = r*f*t
  coarse_eq : rDiamond+(q-1)*r₃ = r₁+r₂+r
  square_budget : r*t^2 ≤ mcl
  slack : 100*(r₂+r+q*r₃) ≤ r₁

/-- Round the small residual degree to the multiple in §5.1.5.
The lower bound on the cluster size absorbs this rounding, so the fine
round count is integral and the coarse subtraction is positive. -/
theorem exists_special_factor_rounds
    (T f q visits g : ℕ) (hT : 0 < T) (hf : 0 < f) (hq : 0 < q) (ρ ξMax : ℝ)
    (hρ : 0 < ρ) (hξMax : 0 < ξMax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξMax ∧ ∃ N : ℕ, ∀ t, 0 < t → t ≤ T → ∀ mcl ≥ N,
      Nonempty (SpecialFactorRounds t f q visits g mcl ρ ξ) := by
  let scale := 96*visits*g^2*T+1+f*T
  let ξ := min ξMax (min (1/(2*(T:ℝ)^2)) (ρ/(200*(scale:ℝ))))
  have hScale : 0 < (scale:ℝ) := by dsimp [scale]; positivity
  have hξ : 0 < ξ := lt_min hξMax (lt_min (by positivity) (by positivity))
  refine ⟨ξ,hξ,min_le_left _ _,max 1 ⌈(q:ℝ)/ξ⌉₊,?_⟩
  intro t ht htT mcl hmcl
  let c := 96*visits*g^2*t
  let step := q / q.gcd (f*t)
  have hStep : 0 < step := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hm : 0 < mcl := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hmcl)
  have hStepFit : (step:ℝ) ≤ ξ*mcl := by
    have h := (Nat.le_ceil ((q:ℝ)/ξ)).trans
      (show (⌈(q:ℝ)/ξ⌉₊:ℝ) ≤ mcl by exact_mod_cast (le_max_right _ _).trans hmcl)
    rw [div_le_iff₀ hξ] at h
    exact (show (step:ℝ) ≤ q by exact_mod_cast Nat.div_le_self q _).trans
      (by simpa only [mul_comm] using h)
  let r₁ := ⌈ρ*mcl⌉₊
  let r := step*⌈ξ*mcl/step⌉₊
  have hRealStep : 0 < (step:ℝ) := by exact_mod_cast hStep
  have hRlow : ξ*mcl ≤ (r:ℝ) := by
    have h := (div_le_iff₀ hRealStep).mp (Nat.le_ceil (ξ*mcl/step))
    simpa only [r,Nat.cast_mul,mul_comm] using h
  have hRup : (r:ℝ) ≤ 2*ξ*mcl := by
    have h := mul_lt_mul_of_pos_left
      (Nat.ceil_lt_add_one (show 0 ≤ ξ*mcl/step by positivity)) hRealStep
    have hCancel : (step:ℝ)*(ξ*mcl/step) = ξ*mcl := by field_simp
    rw [mul_add,mul_one,hCancel] at h
    simp only [r,Nat.cast_mul]
    linarith only [h,hStepFit]
  have hr : 0 < r := by
    exact_mod_cast (mul_pos hξ (show 0 < (mcl:ℝ) by exact_mod_cast hm)).trans_le hRlow
  have hr₁ : 0 < r₁ := Nat.ceil_pos.mpr (by positivity)
  have hDiv : q ∣ r*f*t := by
    obtain ⟨j,hj⟩ := Nat.gcd_dvd_right q (f*t)
    refine ⟨⌈ξ*mcl/step⌉₊*j,?_⟩
    calc
      r*f*t = r*(q.gcd (f*t)*j) := (mul_assoc r f t).trans (congrArg (r*·) hj)
      _ = (step*(q.gcd (f*t)))*(⌈ξ*mcl/step⌉₊*j) := by
        dsimp only [r]
        ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left q (f*t))]
  let r₂ := c*r
  let r₃ := (r*f*t)/q
  have hFine : q*r₃ = r*f*t := Nat.mul_div_cancel' hDiv
  have hFinePos : 0 < r₃ := by
    by_contra! hn
    have hh := mul_pos (mul_pos hr hf) ht
    rw [← hFine, Nat.eq_zero_of_le_zero hn, mul_zero] at hh
    exact (Nat.lt_irrefl _) hh
  have hSquare : r*t^2 ≤ mcl := by
    have h := (le_div_iff₀ (show 0 < 2*(T:ℝ)^2 by positivity)).mp
      (show ξ ≤ 1/(2*(T:ℝ)^2) from (min_le_right _ _).trans (min_le_left _ _))
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) mcl)
    have h'' := mul_le_mul_of_nonneg_right hRup (sq_nonneg (T:ℝ))
    have hTbudget : r*T^2 ≤ mcl := by
      exact_mod_cast (show (r:ℝ)*(T:ℝ)^2 ≤ mcl by nlinarith only [h',h''])
    exact (Nat.mul_le_mul_left r (Nat.pow_le_pow_left htT 2)).trans hTbudget
  have hCount : r₂+r+q*r₃ ≤ scale*r := by
    rw [hFine]
    calc
      _ = (c+1+f*t)*r := by dsimp only [r₂]; ring
      _ ≤ scale*r := by
        dsimp only [c,scale]
        exact Nat.mul_le_mul_right r (Nat.add_le_add
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ htT) 1) (Nat.mul_le_mul_left _ htT))
  have hR₁low : ρ*mcl ≤ (r₁:ℝ) := Nat.le_ceil _
  have hSlack : 100*(r₂+r+q*r₃) ≤ r₁ := by
    have h := (le_div_iff₀ (show 0 < 200*(scale:ℝ) by positivity)).mp
      (show ξ ≤ ρ/(200*(scale:ℝ)) from (min_le_right _ _).trans (min_le_right _ _))
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) mcl)
    have h'' := mul_le_mul_of_nonneg_right hRup hScale.le
    have hCountR : ((r₂+r+q*r₃:ℕ):ℝ) ≤ (scale:ℝ)*r := by exact_mod_cast hCount
    exact_mod_cast (show 100*((r₂+r+q*r₃:ℕ):ℝ) ≤ r₁ by
      nlinarith only [h',h'',hCountR,hR₁low])
  let rDiamond := r₁+r₂+r-(q-1)*r₃
  have hSub := Nat.mul_le_mul_right r₃ (Nat.sub_le q 1)
  have hCoarse : 0 < rDiamond := by dsimp only [rDiamond]; omega
  exact ⟨⟨r₁,r,r₂,r₃,rDiamond,hr,hr₁,hFinePos,hCoarse,hR₁low,
    (Nat.ceil_lt_add_one (show 0 ≤ ρ*mcl by positivity)).le,hRlow,hRup,
    dvd_mul_right _ _,rfl,hFine,by dsimp only [rDiamond]; omega,hSquare,hSlack⟩⟩

namespace ExpandedCycleVisit

open DirectedRobustExpansion BiUniversalWalkPadding

/-- Bounds and exact size identity for the expanded retained partition. -/
theorem FixedDensityRecut.special_factor_dimensions
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V}
    {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hf : 0 < f) (hq : 0 < q) (hDiv : f ∣ q) :
    let t := Fintype.card (Copy (Fin f) I)
    let mcl := R.m/(3*R.h*f)
    0 < t ∧ t ≤ 3*f*K ∧ cellMin ≤ mcl ∧ 2*R.m = t*mcl := by
  intro t mcl
  have hCard : Fintype.card I = 2*R.h := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    omega
  have ht : t = 6*f*R.h := by
    simp only [t,Fintype.card_prod,Fintype.card_fin,hCard,
      show Fintype.card ExpandedCycleVisit = 3 by decide]
    ring
  have hPos : 0 < t := by rw [ht]; exact Nat.mul_pos (by omega) R.h_pos
  have htBound : t ≤ 3*f*K := by
    simp only [t,Fintype.card_prod,Fintype.card_fin,
      show Fintype.card ExpandedCycleVisit = 3 by decide]
    calc
      _ ≤ f*(K*3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ R.cluster_upper)
      _ = _ := by ring
  have hDivM : 3*R.h*f ∣ R.m := by
    obtain ⟨j,hj⟩ := hDiv
    refine ⟨j*(R.m/(3*R.h*q)),?_⟩
    calc
      R.m = 3*R.h*q*(R.m/(3*R.h*q)) := R.target_mass
      _ = 3*R.h*(f*j)*(R.m/(3*R.h*q)) := by rw [← hj]
      _ = _ := by ring
  have hSize : 3*R.h*f*mcl = R.m := Nat.mul_div_cancel' hDivM
  have hLower : R.cell ≤ mcl := by
    apply (Nat.le_div_iff_mul_le (by exact Nat.mul_pos (Nat.mul_pos (by decide) R.h_pos) hf)).mpr
    have hqf : f ≤ q := Nat.le_of_dvd hq hDiv
    have hqVisits : f ≤ q*(2*(L+1)) :=
      hqf.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmul := Nat.mul_le_mul_right R.cell (Nat.mul_le_mul_left (3*R.h) hqVisits)
    calc
      R.cell*(3*R.h*f) = (3*R.h*f)*R.cell := by ring
      _ ≤ (3*R.h*(q*(2*(L+1))))*R.cell := hmul
      _ = R.h*(q*(3*(2*(L+1)))*R.cell) := by ring
      _ ≤ R.m := by rw [R.recut_mass]; exact Nat.le_add_right _ _
  refine ⟨hPos,htBound,R.cell_lower.trans hLower,?_⟩
  calc
    2*R.m = 2*(3*R.h*f*mcl) := by rw [hSize]
    _ = t*mcl := by rw [ht]; ring

/-- Special-factor rounds for the actual retained recut. The threshold
uses only the upper bound on the number of base clusters. -/
theorem exists_recut_special_factor_rounds
    (K f q L g : ℕ) (hK : 0 < K) (hf : 0 < f) (hq : 0 < q) (hDiv : f ∣ q)
    (ρ ξMax : ℝ) (hρ : 0 < ρ) (hξMax : 0 < ξMax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξMax ∧ ∃ N : ℕ,
    ∀ {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V}
      {a : V → Bool} {ν τ α d ε θMax : ℝ} {kMin cellMin bOther m₀ : ℕ}
      (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀),
      N ≤ cellMin →
      let t := Fintype.card (Copy (Fin f) I)
      let mcl := R.m/(3*R.h*f)
      2*R.m = t*mcl ∧
      Nonempty (SpecialFactorRounds t f q (2*(L+1)) g mcl ρ ξ) := by
  obtain ⟨ξ,hξ,hξUpper,N,hRound⟩ := exists_special_factor_rounds
    (3*f*K) f q (2*(L+1)) g (by positivity) hf hq ρ ξMax hρ hξMax
  refine ⟨ξ,hξ,hξUpper,N,?_⟩
  intro V I _ _ D a ν τ α d ε θMax kMin cellMin bOther m₀ R hN t mcl
  obtain ⟨hPos,htBound,hCell,hSize⟩ := R.special_factor_dimensions hf hq hDiv
  exact ⟨hSize,hRound t hPos htBound mcl (hN.trans hCell)⟩

end ExpandedCycleVisit

/-- The fine round bound follows from r*t² ≤ mcl and the two
divisibility identities relating the fine rounds and subclusters. -/
theorem special_factor_fine_round_bound
    (r t mcl refinement n r₃ : ℕ) (d : ℝ)
    (hRef : 0 < refinement)
    (hSize : refinement*n = mcl) (hRounds : refinement*r₃ = r*t)
    (hSquare : r*t^2 ≤ mcl) (hDensity : 512 ≤ d^2*(t:ℝ)) :
    (r₃:ℝ) ≤ d^2*n/512 := by
  have hNat : r₃*t ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hRef
    calc
      refinement*(r₃*t) = (refinement*r₃)*t := by ac_rfl
      _ = r*t^2 := by rw [hRounds]; ring
      _ ≤ refinement*n := hSquare.trans_eq hSize.symm
  have hCast : (r₃:ℝ)*t ≤ n := by exact_mod_cast hNat
  have hProduct := mul_le_mul_of_nonneg_left hDensity (Nat.cast_nonneg (α := ℝ) r₃)
  have hMono := mul_le_mul_of_nonneg_left hCast (sq_nonneg d)
  nlinarith only [hProduct, hMono]

/-- The coarse rounds lie between 99% and 101% of r₁ under
(5.10) and (5.11). In particular a small upper bound on r₁
gives the filling round bound. -/
theorem special_factor_coarse_round_bounds
    (r₁ r₂ r r₃ rDiamond q mcl : ℕ) (d : ℝ)
    (hRounds : rDiamond+(q-1)*r₃ = r₁+r₂+r)
    (hBudget : 100*(r₂+r+q*r₃) ≤ r₁)
    (hDensity : (r₁:ℝ) ≤ d^2*mcl/1024) :
    (99/100:ℝ)*r₁ ≤ (rDiamond:ℝ) ∧
      (rDiamond:ℝ) ≤ (101/100:ℝ)*r₁ ∧
      (rDiamond:ℝ) ≤ d^2*mcl/512 := by
  have hSub : (q-1)*r₃ ≤ q*r₃ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hSubR : (((q-1)*r₃ : ℕ):ℝ) ≤ (q:ℝ)*r₃ := by exact_mod_cast hSub
  have hEq : (rDiamond:ℝ)+(((q-1)*r₃ : ℕ):ℝ) = (r₁:ℝ)+r₂+r := by exact_mod_cast hRounds
  have hSmall : 100*((r₂:ℝ)+r+(q:ℝ)*r₃) ≤ (r₁:ℝ) := by exact_mod_cast hBudget
  have hNonneg : 0 ≤ (((q-1)*r₃ : ℕ):ℝ) := Nat.cast_nonneg _
  have hProd : 0 ≤ (q:ℝ)*r₃ := by positivity
  have hLower : (99/100:ℝ)*r₁ ≤ (rDiamond:ℝ) := by
    linarith only [hEq,hSubR,hSmall,Nat.cast_nonneg (α := ℝ) r₂,Nat.cast_nonneg (α := ℝ) r]
  have hUpper : (rDiamond:ℝ) ≤ (101/100:ℝ)*r₁ := by
    linarith only [hEq,hSmall,hNonneg,hProd]
  exact ⟨hLower,hUpper,by nlinarith only [hUpper,hDensity,mul_nonneg (sq_nonneg d) (Nat.cast_nonneg mcl)]⟩

/-- Choose the integer b for one scale. Once the number of rounds
has the filling bound, the stronger linear bound d*n/160 also
pays for the quadratic augmentation budget. -/
theorem exists_special_factor_target_of_class_bound
    (ℓ s n mass : ℕ) (d : ℝ)
    (hLocal : (ℓ:ℝ)*(2*(mass:ℝ)/(s*2)+4)+2 ≤ d*n/160)
    (hRounds : (s:ℝ) ≤ d^2*n/512) :
    ∃ b : ℕ,
      (ℓ:ℝ)*(2*(mass:ℝ)/(s*2)+4)+1 ≤ (b:ℝ) ∧
      (b:ℝ) ≤ d*n/100 ∧ (s:ℝ)*b ≤ d^3*(n:ℝ)^2/80000 := by
  let z : ℝ := 2*(mass:ℝ)/(s*2)+4
  let b := ⌈(ℓ:ℝ)*z⌉₊+1
  have hNatCeil := Nat.le_ceil ((ℓ:ℝ)*z)
  have hNatCeil' := Nat.ceil_lt_add_one (show 0 ≤ (ℓ:ℝ)*z by dsimp [z]; positivity)
  have hLower : (ℓ:ℝ)*z+1 ≤ (b:ℝ) := by
    simp only [b, Nat.cast_add, Nat.cast_one]
    linarith only [hNatCeil]
  have hUpper : (b:ℝ) ≤ d*n/160 := by
    change (ℓ:ℝ)*z+2 ≤ d*n/160 at hLocal
    simp only [b, Nat.cast_add, Nat.cast_one]
    linarith only [hLocal,hNatCeil']
  have hn : 0 ≤ d*(n:ℝ) := by linarith only [hUpper,Nat.cast_nonneg (α := ℝ) b]
  have hProd := mul_le_mul hRounds hUpper (Nat.cast_nonneg (α := ℝ) b)
    (div_nonneg (mul_nonneg (sq_nonneg d) (Nat.cast_nonneg n)) (by norm_num : 0 ≤ (512:ℝ)))
  have hVol : 0 ≤ d^3*(n:ℝ)^2 := by
    calc
      _ = (d*n)*(d^2*n) := by ring
      _ ≥ 0 := mul_nonneg hn (mul_nonneg (sq_nonneg d) (Nat.cast_nonneg n))
  exact ⟨b,hLower,by linarith only [hUpper,hn],by nlinarith only [hProd,hVol]⟩

/-- Calculate the class bound in (5.9) from the ratio of the
block's size to its number of rounds. The palette has 2*s colors. -/
theorem special_factor_class_bound_of_ratio
    (block a s mass : ℕ) (ratio : ℝ) (hs : 0 < s)
    (hMass : mass ≤ block*a) (hRatio : (block:ℝ) ≤ ratio*s) :
    2*(mass:ℝ)/(s*2)+4 ≤ ratio*a+4 := by
  apply add_le_add_left
  have hNum : (mass:ℝ) ≤ (block:ℝ)*a := by exact_mod_cast hMass
  apply (div_le_iff₀ (show (0:ℝ) < (s:ℝ)*2 by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hRatio (Nat.cast_nonneg (α := ℝ) a)
  nlinarith only [hNum,h]

/-- A small linear error and a large subcluster absorb the additive
constant in (5.9), with enough margin to round b to an integer. -/
theorem special_factor_class_margin_of_small_error
    (ℓ s n mass block a : ℕ) (d ratio : ℝ)
    (hs : 0 < s)
    (hMass : mass ≤ block*a) (hRatio : (block:ℝ) ≤ ratio*s)
    (hError : 320*((ℓ:ℝ)*ratio+1)*a ≤ d*n)
    (hLarge : 320*(4*(ℓ:ℝ)+2) ≤ d*n) :
    (ℓ:ℝ)*(2*(mass:ℝ)/(s*2)+4)+2 ≤ d*n/160 := by
  have hz := special_factor_class_bound_of_ratio block a s mass ratio hs hMass hRatio
  have h := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) ℓ)
  nlinarith only [h,hError,hLarge,Nat.cast_nonneg (α := ℝ) a]

/-- Feed a block's mass and the paper's block and palette proportions
into the linear class estimate. A positive lower palette fraction
absorbs m from (5.9). -/
theorem special_factor_block_ratio
    (m block s blocks : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hBlocks : 0 < blocks)
    (hBlock : block*blocks ≤ m) (hPalette : ρ*m ≤ (s:ℝ)) :
    (block:ℝ) ≤ (1/((blocks:ℝ)*ρ))*s := by
  have h := mul_le_mul_of_nonneg_right
    (show (block:ℝ)*(blocks:ℝ) ≤ m by exact_mod_cast hBlock) hρ.le
  have hDen : 0 < (blocks:ℝ)*ρ := by positivity
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hDen).mpr
  nlinarith only [h,hPalette]

/-- A common tolerance and order threshold work for both scales,
normalized by the number m of vertices on one side of the core.
The constants L and C bound the interval lengths and the block
size to palette-round ratios in both scales. -/
theorem exists_special_factor_uniform_error_bounds
    (d ν C : ℝ) (L : ℕ) (hd : 0 < d) (hν : 0 < ν) (hC : 0 ≤ C) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ m n ℓ a : ℕ, N ≤ (m:ℝ) → ν*m ≤ (n:ℝ) →
        ℓ ≤ L → (a:ℝ) ≤ δ*m → ∀ ratio : ℝ, ratio ≤ C →
        320*((ℓ:ℝ)*ratio+1)*a ≤ d*n ∧ 320*(4*(ℓ:ℝ)+2) ≤ d*n := by
  let scale : ℝ := 320*((L:ℝ)*C+1)
  let δ : ℝ := d*ν/scale
  let N : ℝ := 320*(4*(L:ℝ)+2)/(d*ν)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hδ : 0 < δ := div_pos (mul_pos hd hν) hScale
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨δ,N,hδ,hN,?_⟩
  intro m n ℓ a hm hn hℓ ha ratio hRatio
  have hℓR : (ℓ:ℝ) ≤ (L:ℝ) := by exact_mod_cast hℓ
  have hSlope : (ℓ:ℝ)*ratio ≤ (L:ℝ)*C :=
    (mul_le_mul_of_nonneg_left hRatio (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hℓR hC)
  have hPoly : 320*((ℓ:ℝ)*ratio+1) ≤ scale := by dsimp [scale]; linarith only [hSlope]
  have hMul : scale*(a:ℝ) ≤ scale*(δ*m) := mul_le_mul_of_nonneg_left ha hScale.le
  have hCancel : scale*δ = d*ν := by dsimp [δ]; field_simp
  rw [← mul_assoc, hCancel] at hMul
  have hSize := mul_le_mul_of_nonneg_left hn hd.le
  constructor
  · calc
      _ ≤ scale*(a:ℝ) := mul_le_mul_of_nonneg_right hPoly (Nat.cast_nonneg _)
      _ ≤ (d*ν)*(m:ℝ) := hMul
      _ ≤ d*n := by nlinarith only [hSize]
  · have hThreshold : 320*(4*(L:ℝ)+2) ≤ (m:ℝ)*(d*ν) :=
      (div_le_iff₀ (mul_pos hd hν)).mp hm
    linarith only [hℓR,hThreshold,hSize,
      show (m:ℝ)*(d*ν) = d*(ν*m) by ring]

/-- Cancel f from the fine-round identity in (5.10)
using q = f*refinement. -/
theorem special_factor_fine_round_identity (r t f refinement r₃ : ℕ) (hf : 0 < f)
    (hRounds : r₃*(f*refinement) = r*f*t) :
    refinement*r₃ = r*t := by
  apply Nat.mul_left_cancel hf
  calc
    _ = r₃*(f*refinement) := by ac_rfl
    _ = r*f*t := hRounds
    _ = _ := by ac_rfl

/-- Lower palette fractions obtained from the rounded parameters
r ≥ ξ*mcl and r₁ ≥ ρ*mcl. The coarse comparison is the lower
inequality supplied by the budget in (5.11). -/
theorem special_factor_palette_lower_fractions
    (m t mcl refinement r r₁ r₃ rDiamond : ℕ) (ξ ρ : ℝ)
    (ht : 0 < t) (hRef : 0 < refinement)
    (hCore : 2*m = t*mcl) (hRounds : refinement*r₃ = r*t)
    (hr : ξ*mcl ≤ (r:ℝ)) (hr₁ : ρ*mcl ≤ (r₁:ℝ))
    (hDiamond : (99/100:ℝ)*r₁ ≤ (rDiamond:ℝ)) :
    (2*ξ/refinement)*m ≤ (r₃:ℝ) ∧
    (((99/100:ℝ)*2*ρ)/t)*m ≤ (rDiamond:ℝ) := by
  have hCoreR : 2*(m:ℝ) = (t:ℝ)*mcl := by exact_mod_cast hCore
  have hRoundsR : (refinement:ℝ)*r₃ = (r:ℝ)*t := by exact_mod_cast hRounds
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (refinement:ℝ) by exact_mod_cast hRef)).mpr
    calc
      _ = ξ*((t:ℝ)*mcl) := by rw [← hCoreR]; ring
      _ ≤ (r:ℝ)*t := by
        have h := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) t)
        nlinarith only [h]
      _ = _ := by rw [← hRoundsR]; ring
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (t:ℝ) by exact_mod_cast ht)).mpr
    have h := mul_le_mul_of_nonneg_left hr₁ (by norm_num : 0 ≤ (99/100:ℝ))
    have hh := mul_le_mul_of_nonneg_right (h.trans hDiamond) (Nat.cast_nonneg (α := ℝ) t)
    calc
      _ = (99/100:ℝ)*(ρ*mcl)*t := by
        calc
          _ = (99/100:ℝ)*ρ*(2*(m:ℝ)) := by ring
          _ = _ := by rw [hCoreR]; ring
      _ ≤ _ := hh

/-- The rounded palettes have positive fractions bounded by the fine
scale and by the coarse scale divided by the number of clusters. -/
theorem SpecialFactorRounds.palette_fraction_bounds
    {t f q visits g mcl m k : ℕ} {ρ ξ α : ℝ}
    (R : SpecialFactorRounds t f q visits g mcl ρ ξ)
    (ht : 0 < t) (hf : 0 < f) (hq : 0 < q) (hk : 0 < k)
    (hρ : 0 < ρ) (hξ : 0 < ξ) (hα : 0 < α)
    (hOrder : 2*m = t*mcl) (hRounding : 1 ≤ ρ*mcl)
    (hDegree : α*m ≤ (k:ℝ)) (hDegreeUpper : k ≤ 2*m) :
    (2*ξ*f/q ≤ (2*(R.r₃:ℝ))/k ∧ (2*(R.r₃:ℝ))/k ≤ 8*ξ*f/(α*q)) ∧
    (ρ/t ≤ (2*(R.rDiamond:ℝ))/k ∧ (2*(R.rDiamond:ℝ))/k ≤ 9*ρ/(α*t)) := by
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hfR : (0:ℝ) < f := by exact_mod_cast hf
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hOrderR : 2*(m:ℝ) = (t:ℝ)*mcl := by exact_mod_cast hOrder
  have hUpperR : (k:ℝ) ≤ 2*m := by exact_mod_cast hDegreeUpper
  have hFine : (q:ℝ)*R.r₃ = (R.r:ℝ)*f*t := by exact_mod_cast R.fine_eq
  have hSlack : (100:ℝ)*((R.r₂:ℝ)+R.r+(q:ℝ)*R.r₃) ≤ R.r₁ := by exact_mod_cast R.slack
  have hSub : (((q-1)*R.r₃:ℕ):ℝ) ≤ (q:ℝ)*R.r₃ := by
    exact_mod_cast Nat.mul_le_mul_right R.r₃ (Nat.sub_le q 1)
  have hCoarse : (R.rDiamond:ℝ)+(((q-1)*R.r₃:ℕ):ℝ) = (R.r₁:ℝ)+R.r₂+R.r := by
    exact_mod_cast R.coarse_eq
  have hCoarseLower : (99/100:ℝ)*ρ*mcl ≤ (R.rDiamond:ℝ) := by
    linarith only [hSlack,hSub,hCoarse,R.r₁_lower,
      Nat.cast_nonneg (α := ℝ) R.r₂,Nat.cast_nonneg (α := ℝ) R.r]
  have hCoarseUpper : (R.rDiamond:ℝ) ≤ (9/4:ℝ)*ρ*mcl := by
    linarith only [hSlack,hCoarse,R.r₁_upper,hRounding,
      Nat.cast_nonneg (α := ℝ) ((q-1)*R.r₃),show 0 ≤ (q:ℝ)*R.r₃ by positivity]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply (le_div_iff₀ hkR).mpr
    apply le_of_mul_le_mul_left _ hqR
    have hCancel : (q:ℝ)*(2*ξ*f/q*k) = (2*ξ*f)*k := by field_simp
    rw [hCancel]
    have h₁ := mul_le_mul_of_nonneg_left hUpperR (show 0 ≤ (2*ξ*(f:ℝ)) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right R.r_lower (show 0 ≤ (f:ℝ)*t by positivity)
    have h₃ := congrArg (fun x : ℝ => (2*ξ*f)*x) hOrderR
    nlinarith only [h₁,h₂,h₃,hFine]
  · apply (div_le_iff₀ hkR).mpr
    apply le_of_mul_le_mul_left _ (show 0 < α*(q:ℝ) by positivity)
    have hCancel : α*(q:ℝ)*(8*ξ*f/(α*q)*k) = (8*ξ*f)*k := by field_simp
    rw [hCancel]
    have h₁ := mul_le_mul_of_nonneg_left hDegree (show 0 ≤ (8*ξ*(f:ℝ)) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right R.r_upper (show 0 ≤ α*(f:ℝ)*t by positivity)
    have h₃ := congrArg (fun x : ℝ => (4*ξ*α*f)*x) hOrderR
    have h₄ := congrArg (fun x : ℝ => α*x) hFine
    nlinarith only [h₁,h₂,h₃,h₄]
  · apply (le_div_iff₀ hkR).mpr
    apply le_of_mul_le_mul_left _ htR
    have hCancel : (t:ℝ)*(ρ/t*k) = ρ*k := by field_simp
    rw [hCancel]
    have h₁ := mul_le_mul_of_nonneg_left hUpperR hρ.le
    have h₂ := mul_le_mul_of_nonneg_right hCoarseLower htR.le
    have h₃ := congrArg (fun x : ℝ => ρ*x) hOrderR
    nlinarith only [h₁,h₂,h₃,mul_nonneg hρ.le (show 0 ≤ (t:ℝ)*mcl by positivity)]
  · apply (div_le_iff₀ hkR).mpr
    apply le_of_mul_le_mul_left _ (show 0 < α*(t:ℝ) by positivity)
    have hCancel : α*(t:ℝ)*(9*ρ/(α*t)*k) = 9*ρ*k := by field_simp
    rw [hCancel]
    have h₁ := mul_le_mul_of_nonneg_left hDegree (show 0 ≤ 9*ρ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hCoarseUpper (show 0 ≤ α*(t:ℝ) by positivity)
    have h₃ := congrArg (fun x : ℝ => (9*ρ*α)*x) hOrderR
    nlinarith only [h₁,h₂,h₃]

/-- Choose ratios before applying the graph-dependent palette selector.
The separate contributions to the total budget each use at most half. -/
theorem SpecialFactorRounds.exterior_palette_sizes
    {t f q visits g mcl m k : ℕ} {ρ ξ α β θmin δ : ℝ}
    (R : SpecialFactorRounds t f q visits g mcl ρ ξ)
    (ht : 0 < t) (hf : 0 < f) (hq : 0 < q) (hk : 0 < k)
    (hρ : 0 < ρ) (hξ : 0 < ξ) (hα : 0 < α)
    (hOrder : 2*m = t*mcl) (hRounding : 1 ≤ ρ*mcl)
    (hDegree : α*m ≤ (k:ℝ)) (hDegreeUpper : k ≤ 2*m)
    (hδ₁ : δ ≤ 2*ξ*f/q) (hδ₂ : δ ≤ ρ/t) :
    let P₁ := 8*ξ*f/(α*q)
    let P₂ := 9*ρ/(α*t)
    P₁ ≤ β*(1/(q:ℝ))^2*θmin/2^18 →
    P₂ ≤ β*(1/7:ℝ)^2*θmin/2^18 →
    (q:ℝ)*P₁ ≤ β*θmin/800 → 7*P₂ ≤ β*θmin/800 →
    (q:ℝ)*P₁ ≤ β*(1/7:ℝ)*θmin/400 →
    (5/4:ℝ)*(q:ℝ)*P₁ ≤ (1/7:ℝ)^2/1024 →
    ExteriorPaletteSizes q k (2*R.r₃) (2*R.rDiamond) β θmin δ := by
  intro P₁ P₂ h₁ h₂ hTotal₁ hTotal₂ hFine hLoss
  obtain ⟨⟨hFineLower,hFineUpper⟩,⟨hCoarseLower,hCoarseUpper⟩⟩ :=
    R.palette_fraction_bounds ht hf hq hk hρ hξ hα hOrder hRounding hDegree hDegreeUpper
  let s₁ := (((2*R.r₃ : ℕ):ℝ)/k)
  let s₂ := (((2*R.rDiamond : ℕ):ℝ)/k)
  have hflo : δ ≤ s₁ := by
    simpa only [s₁,Nat.cast_mul,Nat.cast_ofNat] using hδ₁.trans hFineLower
  have hclo : δ ≤ s₂ := by
    simpa only [s₂,Nat.cast_mul,Nat.cast_ofNat] using hδ₂.trans hCoarseLower
  have hfup : s₁ ≤ P₁ := by
    simpa only [s₁,Nat.cast_mul,Nat.cast_ofNat] using hFineUpper
  have hcup : s₂ ≤ P₂ := by
    simpa only [s₂,Nat.cast_mul,Nat.cast_ofNat] using hCoarseUpper
  refine ⟨Nat.mul_pos (by decide) R.fine_pos,Nat.mul_pos (by decide) R.coarse_pos,
    ⟨R.r₃,by omega⟩,⟨R.rDiamond,by omega⟩,
    hflo,hclo,hfup.trans h₁,hcup.trans h₂,?_,?_,?_⟩
  · have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have h := add_le_add
      ((mul_le_mul_of_nonneg_left hfup (show 0 ≤ (q:ℝ) by positivity)).trans hTotal₁)
      ((mul_le_mul_of_nonneg_left hcup (show 0 ≤ (7:ℝ) by norm_num)).trans hTotal₂)
    have h' : (q:ℝ)*s₁+7*s₂ ≤ β*θmin/400 := by linarith only [h]
    have hPaid := mul_le_mul_of_nonneg_right h' hkR.le
    have hf : s₁*k = ((2*R.r₃:ℕ):ℝ) := by dsimp [s₁]; field_simp
    have hc : s₂*k = ((2*R.rDiamond:ℕ):ℝ) := by dsimp [s₂]; field_simp
    calc
      _ = ((q:ℝ)*s₁+7*s₂)*k := by rw [add_mul,mul_assoc,mul_assoc,hf,hc]
      _ ≤ _ := by linarith only [hPaid]
  · have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have h := (mul_le_mul_of_nonneg_left hfup (show 0 ≤ (q:ℝ) by positivity)).trans hFine
    have hPaid := mul_le_mul_of_nonneg_right h hkR.le
    have hf : s₁*k = ((2*R.r₃:ℕ):ℝ) := by dsimp [s₁]; field_simp
    calc
      _ = ((q:ℝ)*s₁)*k := by rw [mul_assoc,hf]
      _ ≤ _ := by linarith only [hPaid]
  · exact (mul_le_mul_of_nonneg_left hfup (by positivity)).trans hLoss

/-- Minimum number of clusters imposed by the inequalities for the coarse palette. -/
noncomputable def coarsePaletteClusterThreshold (ρ α β θmin : ℝ) : ℕ :=
  ⌈9*ρ/(α*min (β*(1/7:ℝ)^2*θmin/2^18) (β*θmin/(800*7)))⌉₊

/-- Below a given upper bound on the cluster count, one lower palette
fraction and one cluster-size threshold work for both families.
The lower bound on the cluster count pays for the coarse palette. -/
theorem exists_special_factor_rounds_with_palette_sizes
    (T f q visits g : ℕ) (hT : 0 < T) (hf : 0 < f) (hq : 0 < q)
    (ρ α β θmin : ℝ) (hρ : 0 < ρ) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θmin)
    (ξCap : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩) :
    let tMin := coarsePaletteClusterThreshold ρ α β θmin
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ ξCap.val ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ t mcl m k : ℕ, 0 < t → tMin ≤ t → t ≤ T → N ≤ mcl →
        2*m = t*mcl → 0 < k → α*m ≤ (k:ℝ) → k ≤ 2*m →
        ∃ R : SpecialFactorRounds t f q visits g mcl ρ ξ,
          ExteriorPaletteSizes q k (2*R.r₃) (2*R.rDiamond) β θmin δ := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hfR : (0:ℝ) < f := by exact_mod_cast hf
  let F := min (β*(1/(q:ℝ))^2*θmin/2^18)
    (min (β*θmin/(800*q)) (min (β*(1/7:ℝ)*θmin/(400*q))
      ((1/7:ℝ)^2/(1280*q))))
  let C := min (β*(1/7:ℝ)^2*θmin/2^18) (β*θmin/(800*7))
  have hF : 0 < F := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hC : 0 < C := lt_min (by positivity) (by positivity)
  let ξMax := F*(α*q)/(8*f)
  intro tMin
  obtain ⟨ξ,hξ,hξMax,N,hRounds⟩ := exists_special_factor_rounds T f q visits g
    hT hf hq ρ (min ξMax ξCap.val) hρ (lt_min (by dsimp [ξMax]; positivity) ξCap.prop)
  let δ := min (2*ξ*f/q) (ρ/T)
  refine ⟨ξ,δ,hξ,hξMax.trans (min_le_right _ _),lt_min (by positivity) (by positivity),max N ⌈1/ρ⌉₊,?_⟩
  intro t mcl m k ht hMin hMax hN hOrder hk hDegree hUpper
  obtain ⟨R⟩ := hRounds t ht hMax mcl ((le_max_left _ _).trans hN)
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hCoarse : 9*ρ/(α*t) ≤ C := by
    have hh := (Nat.le_ceil (9*ρ/(α*C))).trans
      (show (tMin:ℝ) ≤ t by exact_mod_cast hMin)
    have h := (div_le_iff₀ (mul_pos hα hC)).mp hh
    apply (div_le_iff₀ (mul_pos hα htR)).mpr
    nlinarith only [h]
  have hFine : 8*ξ*f/(α*q) ≤ F := by
    have h := (le_div_iff₀ (show 0 < 8*(f:ℝ) by positivity)).mp (hξMax.trans (min_le_left _ _))
    apply (div_le_iff₀ (mul_pos hα hqR)).mpr
    nlinarith only [h]
  have hRound : 1 ≤ ρ*mcl := by
    have hh := (Nat.le_ceil ((1:ℝ)/ρ)).trans
      (show (⌈(1:ℝ)/ρ⌉₊:ℝ) ≤ mcl by exact_mod_cast (le_max_right _ _).trans hN)
    have h := (div_le_iff₀ hρ).mp hh
    linarith only [h]
  refine ⟨R,R.exterior_palette_sizes ht hf hq hk hρ hξ hα hOrder hRound hDegree hUpper
    (min_le_left _ _) ((min_le_right _ _).trans
      (div_le_div_of_nonneg_left hρ.le htR (by exact_mod_cast hMax))) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact hFine.trans (min_le_left _ _)
  · exact hCoarse.trans (min_le_left _ _)
  · have h := hFine.trans ((min_le_right _ _).trans (min_le_left _ _) :
      F ≤ β*θmin/(800*q))
    have h' := (le_div_iff₀ (show 0 < 800*(q:ℝ) by positivity)).mp h
    nlinarith only [h']
  · have h := hCoarse.trans (min_le_right _ _ : C ≤ β*θmin/(800*7))
    have h' := (le_div_iff₀ (show 0 < (800:ℝ)*7 by norm_num)).mp h
    linarith only [h']
  · have h := hFine.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)) : F ≤ β*(1/7:ℝ)*θmin/(400*q))
    have h' := (le_div_iff₀ (show 0 < 400*(q:ℝ) by positivity)).mp h
    nlinarith only [h']
  · have h := hFine.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)) : F ≤ (1/7:ℝ)^2/(1280*q))
    have h' := (le_div_iff₀ (show 0 < 1280*(q:ℝ) by positivity)).mp h
    nlinarith only [h']

namespace ExpandedCycleVisit

open DirectedRobustExpansion

/-- Select the rounds and their admissible palette sizes on the same
recut. The thresholds are chosen before the retained order is known. -/
theorem exists_recut_special_factor_palettes
    (K f q L g : ℕ) (hK : 0 < K) (hf : 0 < f) (hq : 0 < q) (hDiv : f ∣ q)
    (ρ α β θmin : ℝ) (hρ : 0 < ρ) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θmin)
    (ξCap : {x : ℝ // 0 < x} := ⟨1, by norm_num⟩) :
    let tMin := coarsePaletteClusterThreshold ρ α β θmin
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ ξCap.val ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V}
        {a : V → Bool} {ν τ d ε θMax : ℝ} {kMin cellMin bOther m₀ k : ℕ}
        (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀),
        N ≤ cellMin → 0 < k → α*R.m ≤ (k:ℝ) → k ≤ 2*R.m →
        let t := Fintype.card (Copy (Fin f) I)
        let mcl := R.m/(3*R.h*f)
        tMin ≤ t →
        ∃ rounds : SpecialFactorRounds t f q (2*(L+1)) g mcl ρ ξ,
          ExteriorPaletteSizes q k (2*rounds.r₃) (2*rounds.rDiamond) β θmin δ := by
  intro tMin
  obtain ⟨ξ,δ,hξ,hξCap,hδ,N,hChoose⟩ := exists_special_factor_rounds_with_palette_sizes
    (3*f*K) f q (2*(L+1)) g (by positivity) hf hq ρ α β θmin hρ hα hβ hθ (ξCap := ξCap)
  refine ⟨ξ,δ,hξ,hξCap,hδ,N,?_⟩
  intro V I _ _ D a ν τ d ε θMax kMin cellMin bOther m₀ k R hSize hk hDegree hDegreeUpper t mcl hMin
  obtain ⟨ht,hBound,hCell,hMass⟩ := R.special_factor_dimensions hf hq hDiv
  exact hChoose t mcl R.m k ht hMin hBound (hSize.trans hCell) hMass hk hDegree hDegreeUpper

end ExpandedCycleVisit

/-- The numerical fields needed by the two special-factor
constructions after the sizes and round counts are fixed. -/
structure SpecialFactorTargetBounds (ℓ s n mass b : ℕ) (d : ℝ) : Prop where
  large : 200 ≤ d*n
  rounds : (s:ℝ) ≤ d^2*n/512
  lower : (ℓ:ℝ)*(2*(mass:ℝ)/(s*2)+4)+1 ≤ (b:ℝ)
  upper : (b:ℝ) ≤ d*n/100
  product : (s:ℝ)*b ≤ d^3*(n:ℝ)^2/80000

/-- The quantitative part of (5.12) for the actual fine and coarse
scales. The lower fractions bound the rounded round counts from
below. One threshold works across both families and all reduced orders
up to the supplied bound. -/
theorem exists_uniform_fine_coarse_targets_of_paper_scales
    (T f refinement : ℕ) (d μfine μcoarse : ℝ)
    (hT : 0 < T) (hf : 0 < f) (hRef : 0 < refinement)
    (hd : 0 < d) (hμfine : 0 < μfine) (hμcoarse : 0 < μcoarse) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ t : ℕ, 0 < t → t ≤ T → 512 ≤ d^2*(t:ℝ) →
      ∀ m mcl a r₁ r₂ r r₃ rDiamond blockFine blockCoarse massFine massCoarse : ℕ,
        N ≤ (m:ℝ) → (a:ℝ) ≤ δ*m →
        2*m = t*mcl → refinement ∣ mcl →
        r₃*(f*refinement) = r*f*t → r*t^2 ≤ mcl →
        rDiamond+(f*refinement-1)*r₃ = r₁+r₂+r →
        100*(r₂+r+f*refinement*r₃) ≤ r₁ → (r₁:ℝ) ≤ d^2*mcl/1024 →
        μfine*m ≤ (r₃:ℝ) → μcoarse*m ≤ (rDiamond:ℝ) →
        blockFine*(f*refinement) ≤ m → blockCoarse*7 ≤ m →
        massFine ≤ blockFine*a → massCoarse ≤ blockCoarse*a →
        ∃ bFine bCoarse : ℕ,
          SpecialFactorTargetBounds (t/(2*f)) r₃ (mcl/refinement) massFine bFine d ∧
          SpecialFactorTargetBounds (t/14) rDiamond mcl massCoarse bCoarse d := by
  let ν : ℝ := 2/((T:ℝ)*refinement)
  let cf : ℝ := 1/((f*refinement:ℕ)*μfine)
  let cc : ℝ := 1/(7*μcoarse)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hC : 0 ≤ max cf cc := le_max_of_le_right (by dsimp [cc]; positivity)
  obtain ⟨δ,N,hδ,hN,hUniform⟩ :=
    exists_special_factor_uniform_error_bounds d ν (max cf cc) T hd hν hC
  refine ⟨δ,N,hδ,hN,?_⟩
  intro t ht htBound hFineDensity m mcl a r₁ r₂ r r₃ rDiamond blockFine blockCoarse massFine massCoarse
    hm ha hCore hDiv hR₃ hr hDiamond hBudget hr₁ hLoFine hLoCoarse hBlockF hBlockC hMassF hMassC
  let n := mcl/refinement
  have hSize : refinement*n = mcl := by
    dsimp [n]
    rw [Nat.mul_comm, Nat.div_mul_cancel hDiv]
  have hnExact : (2/((t:ℝ)*refinement))*m = (n:ℝ) := by
    have hCoreR : 2*(m:ℝ) = (t:ℝ)*mcl := by exact_mod_cast hCore
    have hSizeR : (refinement:ℝ)*n = mcl := by exact_mod_cast hSize
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (show (t:ℝ)*refinement ≠ 0 by positivity)).mpr
    rw [hCoreR, ← hSizeR]
    ring
  have htReal : (t:ℝ) ≤ T := by exact_mod_cast htBound
  have hRefReal : (0:ℝ) ≤ refinement := Nat.cast_nonneg _
  have hνLe : ν ≤ 2/((t:ℝ)*refinement) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right htReal hRefReal)
  have hnFine : ν*m ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_right hνLe (Nat.cast_nonneg _)).trans_eq hnExact
  have hnCoarse : ν*m ≤ (mcl:ℝ) :=
    hnFine.trans (by exact_mod_cast Nat.div_le_self mcl refinement)
  have hmPos : 0 < (m:ℝ) := hN.trans_le hm
  have hfPos : 0 < r₃ := by
    exact_mod_cast (mul_pos hμfine hmPos).trans_le hLoFine
  have hcPos : 0 < rDiamond := by
    exact_mod_cast (mul_pos hμcoarse hmPos).trans_le hLoCoarse
  have hRatioF : (blockFine:ℝ) ≤ cf*r₃ :=
    special_factor_block_ratio m blockFine r₃ (f*refinement) μfine
      hμfine (Nat.mul_pos hf hRef) hBlockF hLoFine
  have hRatioC : (blockCoarse:ℝ) ≤ cc*rDiamond :=
    special_factor_block_ratio m blockCoarse rDiamond 7 μcoarse hμcoarse
      (by decide) hBlockC hLoCoarse
  obtain ⟨hErrorF,hLargeF⟩ := hUniform m n (t/(2*f)) a hm hnFine
    ((Nat.div_le_self _ _).trans htBound) ha cf (le_max_left _ _)
  obtain ⟨hErrorC,hLargeC⟩ := hUniform m mcl (t/14) a hm hnCoarse
    ((Nat.div_le_self _ _).trans htBound) ha cc (le_max_right _ _)
  have hRoundsF := special_factor_fine_round_bound r t mcl refinement n r₃ d hRef hSize
    (special_factor_fine_round_identity r t f refinement r₃ hf hR₃) hr hFineDensity
  have hRoundsC := (special_factor_coarse_round_bounds r₁ r₂ r r₃ rDiamond
    (f*refinement) mcl d hDiamond hBudget hr₁).2.2
  obtain ⟨bF,hF₁,hF₂,hF₃⟩ := exists_special_factor_target_of_class_bound (t/(2*f)) r₃ n massFine d
    (special_factor_class_margin_of_small_error (t/(2*f)) r₃ n massFine blockFine a d cf
      hfPos hMassF hRatioF hErrorF hLargeF) hRoundsF
  obtain ⟨bC,hC₁,hC₂,hC₃⟩ := exists_special_factor_target_of_class_bound (t/14) rDiamond mcl massCoarse d
    (special_factor_class_margin_of_small_error (t/14) rDiamond mcl massCoarse blockCoarse a d cc
      hcPos hMassC hRatioC hErrorC hLargeC) hRoundsC
  exact ⟨bF,bC,
    ⟨by linarith only [hLargeF,Nat.cast_nonneg (α := ℝ) (t/(2*f))],hRoundsF,hF₁,hF₂,hF₃⟩,
    ⟨by linarith only [hLargeC,Nat.cast_nonneg (α := ℝ) (t/14)],hRoundsC,hC₁,hC₂,hC₃⟩⟩

/-- The quantitative part of (5.12) for the actual fine and coarse
scales. The lower fractions bound the rounded round counts from
below. The large-order and small-error thresholds are common to
both families once t and the positive parameters are fixed. -/
theorem exists_fine_coarse_targets_of_paper_scales
    (t f refinement : ℕ) (d μfine μcoarse : ℝ)
    (ht : 0 < t) (hf : 0 < f) (hRef : 0 < refinement)
    (hd : 0 < d) (hμfine : 0 < μfine) (hμcoarse : 0 < μcoarse)
    (hFineDensity : 512 ≤ d^2*(t:ℝ)) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ m mcl a r₁ r₂ r r₃ rDiamond blockFine blockCoarse massFine massCoarse : ℕ,
        N ≤ (m:ℝ) → (a:ℝ) ≤ δ*m →
        2*m = t*mcl → refinement ∣ mcl →
        r₃*(f*refinement) = r*f*t → r*t^2 ≤ mcl →
        rDiamond+(f*refinement-1)*r₃ = r₁+r₂+r →
        100*(r₂+r+f*refinement*r₃) ≤ r₁ → (r₁:ℝ) ≤ d^2*mcl/1024 →
        μfine*m ≤ (r₃:ℝ) → μcoarse*m ≤ (rDiamond:ℝ) →
        blockFine*(f*refinement) ≤ m → blockCoarse*7 ≤ m →
        massFine ≤ blockFine*a → massCoarse ≤ blockCoarse*a →
        ∃ bFine bCoarse : ℕ,
          SpecialFactorTargetBounds (t/(2*f)) r₃ (mcl/refinement) massFine bFine d ∧
          SpecialFactorTargetBounds (t/14) rDiamond mcl massCoarse bCoarse d := by
  obtain ⟨δ,N,hδ,hN,h⟩ :=
    exists_uniform_fine_coarse_targets_of_paper_scales t f refinement d μfine μcoarse
      ht hf hRef hd hμfine hμcoarse
  exact ⟨δ,N,hδ,hN,h t ht le_rfl hFineDensity⟩

end OverfullWork.ChenShan
