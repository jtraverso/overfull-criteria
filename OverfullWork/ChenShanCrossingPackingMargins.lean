module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

/-- Integer parameters for the matching schedule, with a real
exponential envelope for the number of reserve edges used. -/
structure CrossingPackingMargins (m q : ℕ) (Δ p ε τ θ : ℝ) where
  cap : ℕ
  sat : ℕ
  r : ℕ
  step : ℕ
  deficit : ℕ → ℕ
  bound : ℕ → ℝ
  step_pos : 0 < step
  radius_eq : r = ⌈θ*(m:ℝ)/2⌉₊
  radius : r+cap ≤ ⌈θ*(m:ℝ)⌉₊
  start : 0 ≤ bound 0
  saturated : ∀ s < q, bound s < (cap:ℝ)*(sat+1)
  positive : ∀ s < q, 0 < (1-p)*Δ-(s:ℝ)
  dense : ∀ s < q, (sat:ℝ) ≤ (1-p)*Δ-(s:ℝ)-4*(ε*m)
  hall : ∀ s < q, 8*(ε*m)*m+bound s < ((1-p)*Δ-(s:ℝ))*(deficit s+1)
  growth : ∀ s < q, bound s+(deficit s:ℝ)*(m/step+4:ℕ) ≤ bound (s+1)
  room : ∀ s < q, ∀ n : ℕ, (n:ℝ) ≤ ε*m → n+2*sat+deficit s*(m/step+4)+step ≤ r
  reserve : ∀ s < q, ∀ n : ℕ, (n:ℝ) ≤ ε*m →
    ((⌈τ*(m:ℝ)⌉₊+n+2*sat+deficit s*(m/step+4)+cap:ℕ):ℝ) ≤ p*Δ-2*ε*m
  reserve_right : ((⌈τ*(m:ℝ)⌉₊+cap:ℕ):ℝ) ≤ p*Δ-2*ε*m

/-- A single small error and a size threshold suffice for the matching
schedule of Theorem 3.15. The cap and path budget use explicit rounded
values, and the exponential envelope dominates the reserve usage. -/
theorem exists_crossing_packing_margins (α γ p ν τ : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hp : 0 < p) (hpγ : p < γ/8)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ < p*α/100) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ε ≤ α/2 ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ m ≥ N, ∀ (q : ℕ) (Δ : ℝ),
        α*m ≤ Δ → Δ ≤ 2*m → (q:ℝ) ≤ Δ-γ*m →
        Nonempty (CrossingPackingMargins m q Δ p ε τ (p*ν/2)) := by
  let θ := p*ν/2
  let lam := p*α/2
  let μ := min θ lam/100
  let ℓ := 8/θ+4
  let C := 8*(Real.exp (8*ℓ/γ)-1)
  let B := 2*ℓ*(8+C)/γ
  let K := 1+4*C/μ+B
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hLam : 0 < lam := by dsimp [lam]; positivity
  have hμ : 0 < μ := div_pos (lt_min hθ hLam) (by norm_num)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let ε := min (min (1/2) (α/2)) (min (lam/2) (min (γ/(4*(2*C/μ+4))) (min θ lam/(8*K))))
  have he : 0 < ε := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (div_pos (lt_min hθ hLam) (by positivity))))
  have heHalf : ε ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have heα : ε ≤ α/2 := (min_le_left _ _).trans (min_le_right _ _)
  have heLam : ε ≤ lam/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεD : (2*C/μ+4)*ε ≤ γ/4 := by
    have h : ε ≤ γ/(4*(2*C/μ+4)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh := (le_div_iff₀ (show 0 < 4*(2*C/μ+4) by positivity)).mp h
    linarith only [hh]
  have hεK : K*ε ≤ min θ lam/8 := by
    have h : ε ≤ min θ lam/(8*K) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (show 0 < 8*K by positivity)).mp h
    linarith only [hh]
  let N := max 1 ⌈max (8/θ) (max (8/lam) (2/μ))⌉₊
  refine ⟨ε,he,heHalf,heα,N,le_max_left _ _,?_⟩
  intro m hmN q Δ hΔ hΔUpper hRounds
  have hmNat : 0 < m := (le_max_left 1 _).trans hmN
  have hm : (0:ℝ) < m := by exact_mod_cast hmNat
  have hBig : max (8/θ) (max (8/lam) (2/μ)) ≤ (m:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hmN)
  have hθm : 8 ≤ θ*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hθ).mp ((le_max_left _ _).trans hBig)
  have hLamm : 8 ≤ lam*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hLam).mp
      (((le_max_left _ _).trans (le_max_right _ _)).trans hBig)
  have hμm : 2 ≤ μ*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hμ).mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans hBig)
  let cap := ⌊μ*(m:ℝ)⌋₊
  let step := ⌊θ*(m:ℝ)/4⌋₊
  let r := ⌈θ*(m:ℝ)/2⌉₊
  let sat := ⌊C*ε*m^2/cap⌋₊
  let d (s : ℕ) := (1-p)*Δ-(s:ℝ)
  let a := 4*ℓ/(γ*m)
  let bound (s : ℕ) := 8*(ε*m)*m*(Real.exp (a*s)-1)
  let b (s : ℕ) := ⌊(8*(ε*m)*m+bound s)/d s⌋₊
  have hCapFloor : (cap:ℝ) ≤ μ*m := Nat.floor_le (by positivity)
  have hCap : μ*m/2 ≤ (cap:ℝ) := by
    have h := Nat.lt_floor_add_one (μ*(m:ℝ))
    change μ*(m:ℝ) < (cap:ℝ)+1 at h
    linarith only [h,hμm]
  have hCapPos : (0:ℝ) < cap := (by positivity : 0 < μ*(m:ℝ)/2).trans_le hCap
  have hStepFloor : (step:ℝ) ≤ θ*m/4 := Nat.floor_le (by positivity)
  have hStep : θ*m/8 ≤ (step:ℝ) := by
    have h := Nat.lt_floor_add_one (θ*(m:ℝ)/4)
    change θ*(m:ℝ)/4 < (step:ℝ)+1 at h
    linarith only [h,hθm]
  have hStepPos : (0:ℝ) < step := (by positivity : 0 < θ*(m:ℝ)/8).trans_le hStep
  have hStepNat : 0 < step := by exact_mod_cast hStepPos
  have hLen : ((m/step+4:ℕ):ℝ) ≤ ℓ := by
    have hh : ((m/step:ℕ):ℝ)*(step:ℝ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m step
    have hBound : ((m/step:ℕ):ℝ) ≤ 8/θ := by
      apply (le_div_iff₀ hθ).mpr
      have hx := mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg (α := ℝ) (m/step))
      have hMul : (m:ℝ)*(((m/step:ℕ):ℝ)*θ) ≤ (m:ℝ)*8 := by nlinarith only [hx,hh]
      exact (mul_le_mul_iff_of_pos_left hm).mp hMul
    push_cast
    change ((m/step:ℕ):ℝ)+4 ≤ 8/θ+4
    linarith only [hBound]
  have ha : 0 < a := by dsimp [a]; positivity
  have hNonneg (s : ℕ) : 0 ≤ bound s := by
    have hExp : 1 ≤ Real.exp (a*(s:ℝ)) := Real.one_le_exp (by positivity)
    dsimp only [bound]
    positivity
  have hD (s : ℕ) (hs : s < q) : γ*m/2 ≤ d s := by
    have hsq : (s:ℝ) ≤ q := by exact_mod_cast hs.le
    have hP := mul_le_mul_of_nonneg_left hΔUpper hp.le
    have hpSmall := mul_lt_mul_of_pos_right hpγ hm
    dsimp only [d]
    linarith only [hsq,hRounds,hP,hpSmall,mul_pos hγ hm]
  have hBound (s : ℕ) (hs : s < q) : bound s ≤ C*ε*m^2 := by
    have hsq : (s:ℝ) ≤ q := by exact_mod_cast hs.le
    have hsmax : (s:ℝ) ≤ 2*m := by linarith only [hsq,hRounds,hΔUpper,mul_pos hγ hm]
    have hA : a*(2*m) = 8*ℓ/γ := by
      dsimp only [a]
      field_simp
      ring
    have hExp := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsmax ha.le).trans_eq hA)
    have he' := mul_le_mul_of_nonneg_left (sub_le_sub_right hExp 1)
      (by positivity : 0 ≤ 8*(ε*(m:ℝ))*m)
    dsimp only [bound,C]
    linarith only [he']
  have hSatFloor : (sat:ℝ) ≤ C*ε*m^2/cap := Nat.floor_le (by positivity)
  have hSatUpper : (sat:ℝ) ≤ (2*C/μ)*ε*m := by
    have hh := (le_div_iff₀ hCapPos).mp hSatFloor
    have hMul := mul_le_mul_of_nonneg_left hCap (Nat.cast_nonneg (α := ℝ) sat)
    have hDivide : (sat:ℝ)*(μ*m/2) ≤ ((2*C/μ)*ε*m)*(μ*m/2) := by
      calc
        _ ≤ C*ε*m^2 := hMul.trans hh
        _ = _ := by field_simp
    exact (mul_le_mul_iff_of_pos_right (by positivity : 0 < μ*(m:ℝ)/2)).mp hDivide
  have hBFloor (s : ℕ) (hs : s < q) :
      (b s:ℝ) ≤ (8*(ε*m)*m+bound s)/d s := Nat.floor_le
    (div_nonneg (by have := hNonneg s; positivity) ((by positivity : 0 ≤ γ*(m:ℝ)/2).trans (hD s hs)))
  have hRepair (s : ℕ) (hs : s < q) :
      (b s:ℝ)*((m/step+4:ℕ):ℝ) ≤ B*ε*m := by
    have h₁ : (b s:ℝ)*d s ≤ 8*(ε*m)*m+bound s :=
      (le_div_iff₀ ((by positivity : 0 < γ*(m:ℝ)/2).trans_le (hD s hs))).mp (hBFloor s hs)
    have h₂ := mul_le_mul_of_nonneg_left (hD s hs) (Nat.cast_nonneg (α := ℝ) (b s))
    have hNew : (b s:ℝ)*(γ*m/2) ≤ (2*(8+C)/γ*ε*m)*(γ*m/2) := by
      have hb := hBound s hs
      calc
        _ ≤ (8+C)*ε*m^2 := by linarith only [h₁,h₂,hb]
        _ = _ := by field_simp
    have hB' := (mul_le_mul_iff_of_pos_right (by positivity : 0 < γ*(m:ℝ)/2)).mp hNew
    have hL' := mul_le_mul hB' hLen (Nat.cast_nonneg (α := ℝ) (m/step+4)) (by positivity)
    have hEq : (2*(8+C)/γ*ε*m)*ℓ = B*ε*m := by dsimp only [B]; ring
    exact hL'.trans_eq hEq
  have hFoot (s : ℕ) (hs : s < q) (n : ℕ) (hn : (n:ℝ) ≤ ε*m) :
      (n:ℝ)+2*(sat:ℝ)+(b s:ℝ)*((m/step+4:ℕ):ℝ) ≤ (K*ε)*m := by
    have hEq : 2*((2*C/μ)*ε*m)+(B*ε*m)+ε*m = (K*ε)*m := by dsimp only [K]; ring
    linarith only [hn,hSatUpper,hRepair s hs,hEq]
  have hFootLimits (s : ℕ) (hs : s < q) (n : ℕ) (hn : (n:ℝ) ≤ ε*m) :
      (n:ℝ)+2*(sat:ℝ)+(b s:ℝ)*((m/step+4:ℕ):ℝ) ≤ θ*m/8 ∧
      (n:ℝ)+2*(sat:ℝ)+(b s:ℝ)*((m/step+4:ℕ):ℝ) ≤ lam*m/8 := by
    have hx := mul_le_mul_of_nonneg_right hεK hm.le
    have hy := mul_le_mul_of_nonneg_right (min_le_left θ lam) hm.le
    have hz := mul_le_mul_of_nonneg_right (min_le_right θ lam) hm.le
    exact ⟨by linarith only [hFoot s hs n hn,hx,hy],by linarith only [hFoot s hs n hn,hx,hz]⟩
  have hμθ : μ ≤ θ/100 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hμLam : μ ≤ lam/100 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hMu₁ := mul_le_mul_of_nonneg_right hμθ hm.le
  have hMu₂ := mul_le_mul_of_nonneg_right hμLam hm.le
  have hRceil : θ*(m:ℝ)/2 ≤ r := Nat.le_ceil _
  have hRupper : (r:ℝ) < θ*(m:ℝ)/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hTupper : (⌈τ*(m:ℝ)⌉₊:ℝ) < τ*(m:ℝ)+1 := Nat.ceil_lt_add_one (by
    have hτ' := hν.le.trans hντ
    positivity)
  have hTscale : τ*(m:ℝ) ≤ lam*m/50 := by
    have h := mul_lt_mul_of_pos_right hτ hm
    dsimp only [lam]
    linarith only [h]
  have hPdeg : lam*m ≤ p*Δ-2*ε*m := by
    have h₁ := mul_le_mul_of_nonneg_left hΔ hp.le
    have h₂ := mul_le_mul_of_nonneg_right heLam hm.le
    dsimp only [lam] at *
    linarith only [h₁,h₂]
  refine ⟨⟨cap,sat,r,step,b,bound,hStepNat,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have h : ((r+cap:ℕ):ℝ) ≤ θ*m := by
      push_cast
      linarith only [hRupper,hCapFloor,hMu₁,hθm]
    exact_mod_cast h.trans (Nat.le_ceil (θ*(m:ℝ)))
  · simp [bound]
  · intro s hs
    have h := Nat.lt_floor_add_one (C*ε*(m:ℝ)^2/cap)
    change C*ε*(m:ℝ)^2/cap < (sat:ℝ)+1 at h
    exact (hBound s hs).trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ hCapPos).mp h)
  · intro s hs
    exact (by positivity : 0 < γ*(m:ℝ)/2).trans_le (hD s hs)
  · intro s hs
    have h := mul_le_mul_of_nonneg_right hεD hm.le
    linarith only [hSatUpper,h,hD s hs,mul_pos hγ hm]
  · intro s hs
    have h := Nat.lt_floor_add_one ((8*(ε*m)*m+bound s)/d s)
    change (8*(ε*m)*m+bound s)/d s < (b s:ℝ)+1 at h
    change 8*(ε*m)*m+bound s < d s*(b s+1)
    simpa only [mul_comm] using (div_lt_iff₀ ((by positivity : 0 < γ*(m:ℝ)/2).trans_le (hD s hs))).mp h
  · intro s hs
    have h₁ : (b s:ℝ)*d s ≤ 8*(ε*m)*m+bound s :=
      (le_div_iff₀ ((by positivity : 0 < γ*(m:ℝ)/2).trans_le (hD s hs))).mp (hBFloor s hs)
    have h₂ := mul_le_mul_of_nonneg_left (hD s hs) (Nat.cast_nonneg (α := ℝ) (b s))
    have h₃ := mul_le_mul_of_nonneg_left hLen (Nat.cast_nonneg (α := ℝ) (b s))
    have hCost : (b s:ℝ)*((m/step+4:ℕ):ℝ) ≤ a*(8*(ε*m)*m+bound s) := by
      have hR : ((b s:ℝ)*(γ*m/2))*ℓ ≤ (8*(ε*m)*m+bound s)*ℓ :=
        mul_le_mul_of_nonneg_right (h₂.trans h₁) hℓ.le
      have hA : a*(γ*m/2) = 2*ℓ := by
        dsimp only [a]
        field_simp
        ring
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < γ*(m:ℝ)/2)).mp
      rw [mul_right_comm a,hA]
      have hG := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ γ*(m:ℝ)/2)
      nlinarith only [hR,hG,mul_nonneg (show 0 ≤ 8*(ε*(m:ℝ))*m+bound s by
        have := hNonneg s; positivity) hℓ.le]
    have hExp : 1+a ≤ Real.exp a := by simpa only [add_comm] using Real.add_one_le_exp a
    have hExp' := mul_le_mul_of_nonneg_right hExp (by positivity : 0 ≤ 8*(ε*(m:ℝ))*m*Real.exp (a*s))
    change bound s+(b s:ℝ)*((m/step+4:ℕ):ℝ) ≤ bound (s+1)
    have hExpEq : Real.exp (a*((s+1:ℕ):ℝ)) = Real.exp (a*s)*Real.exp a := by
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
    unfold bound at hCost ⊢
    rw [hExpEq]
    linarith only [hCost,hExp']
  · intro s hs n hn
    have h := (hFootLimits s hs n hn).1
    exact_mod_cast (show (n:ℝ)+2*(sat:ℝ)+(b s:ℝ)*((m/step+4:ℕ):ℝ)+(step:ℝ) ≤ r by
      linarith only [h,hStepFloor,hRceil,hθm])
  · intro s hs n hn
    have h := (hFootLimits s hs n hn).2
    push_cast at h ⊢
    linarith only [h,hMu₂,hCapFloor,hTupper,hTscale,hLamm,hPdeg]
  · push_cast
    linarith only [hMu₂,hCapFloor,hTupper,hTscale,hLamm,hPdeg]

end OverfullWork.ChenShan
