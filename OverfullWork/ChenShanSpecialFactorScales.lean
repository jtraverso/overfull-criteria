module

public import OverfullWork.ChenShanPaletteSpecialFactors
public import OverfullWork.ChenShanFixedDensityLabelledRecut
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
  refine ⟨?_,hRound t hPos htBound mcl (hN.trans (R.cell_lower.trans hLower))⟩
  calc
    2*R.m = 2*(3*R.h*f*mcl) := by rw [hSize]
    _ = t*mcl := by rw [ht]; ring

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
  let ν : ℝ := 2/((t:ℝ)*refinement)
  let cf : ℝ := 1/((f*refinement:ℕ)*μfine)
  let cc : ℝ := 1/(7*μcoarse)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hC : 0 ≤ max cf cc := le_max_of_le_right (by dsimp [cc]; positivity)
  obtain ⟨δ,N,hδ,hN,hUniform⟩ :=
    exists_special_factor_uniform_error_bounds d ν (max cf cc) t hd hν hC
  refine ⟨δ,N,hδ,hN,?_⟩
  intro m mcl a r₁ r₂ r r₃ rDiamond blockFine blockCoarse massFine massCoarse
    hm ha hCore hDiv hR₃ hr hDiamond hBudget hr₁ hLoFine hLoCoarse hBlockF hBlockC hMassF hMassC
  let n := mcl/refinement
  have hSize : refinement*n = mcl := by
    dsimp [n]
    rw [Nat.mul_comm, Nat.div_mul_cancel hDiv]
  have hnFine : ν*m = (n:ℝ) := by
    have hCoreR : 2*(m:ℝ) = (t:ℝ)*mcl := by exact_mod_cast hCore
    have hSizeR : (refinement:ℝ)*n = mcl := by exact_mod_cast hSize
    dsimp [ν]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (show (t:ℝ)*refinement ≠ 0 by positivity)).mpr
    rw [hCoreR, ← hSizeR]
    ring
  have hnCoarse : ν*m ≤ (mcl:ℝ) := by
    rw [hnFine]
    exact_mod_cast Nat.div_le_self mcl refinement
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
  obtain ⟨hErrorF,hLargeF⟩ := hUniform m n (t/(2*f)) a hm hnFine.le
    (Nat.div_le_self _ _) ha cf (le_max_left _ _)
  obtain ⟨hErrorC,hLargeC⟩ := hUniform m mcl (t/14) a hm hnCoarse
    (Nat.div_le_self _ _) ha cc (le_max_right _ _)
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

end OverfullWork.ChenShan
