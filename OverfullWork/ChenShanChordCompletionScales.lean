module

public import OverfullWork.ChenShanChordRecutScales
public import OverfullWork.KuhnOsthusChordRoundBudgets
public import OverfullWork.ChenShanChordParameterChoice

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open DirectedRobustExpansion

/-- The new density centre can be fixed before the core size is
known. Rounding the base semidegree costs at most the reciprocal
of the cluster size. -/
theorem chord_completion_centre_of_rounds
    {δ : ℝ} (P : ChordReserveParameters δ) (hη : P.ηB ≤ P.ρ/1024)
    {k f q ell g m : ℕ} {ξ : ℝ}
    (R : SpecialFactorRounds k f q ell g m P.ρ ξ)
    (hM : ⌈1024/P.ρ⌉₊ ≤ m) :
    0 ≤ P.ρ/512 ∧ |(R.r₁:ℝ)/m-P.ρ| ≤ P.ρ/512-P.ηB := by
  have hLarge : 1024/P.ρ ≤ (m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
  have hρ := P.rho_pos
  have hm : (0:ℝ) < m := (by positivity : 0 < 1024/P.ρ).trans_le hLarge
  have hRoom : (1:ℝ) ≤ (P.ρ/1024)*(m:ℝ) := by
    have he := (div_le_iff₀ hρ).mp hLarge
    nlinarith only [he]
  have hLo : P.ρ ≤ (R.r₁:ℝ)/m := (le_div_iff₀ hm).mpr R.r₁_lower
  have hHi : (R.r₁:ℝ)/m ≤ P.ρ+P.ρ/1024 := by
    apply (div_le_iff₀ hm).mpr
    linarith only [R.r₁_upper,hRoom,show (P.ρ+P.ρ/1024)*(m:ℝ) =
      P.ρ*(m:ℝ)+(P.ρ/1024)*(m:ℝ) by ring]
  rw [abs_of_nonneg (sub_nonneg.mpr hLo)]
  exact ⟨by positivity,by linarith only [hHi,hη]⟩

/-- The integer batches and size margins used by the chord completion. -/
structure ChordCompletionNumbers (ρ : ℝ) (g visits f k m nF r r₃ N : ℕ) where
  u : ℕ
  t : ℕ
  batches : ℕ
  count : ℕ
  u_pos : 0 < u
  count_pos : 0 < count
  windings : f = g*u
  styles : f*t = k
  fine_rounds : r₃ = r*t
  batch_size : batches*10 = f*k
  pair_count : batches*10 = count*3*g.choose 2
  core_large : 3*count ≤ k*m
  minimum_size : N ≤ m
  rounding_room : ⌈1024/ρ⌉₊ ≤ m
  scale_large : 24*f ≤ 8*g^2*m
  style_small : nF*f ≤ 2*g^2*m
  cycle_budget : r*k*f^2 ≤ m
  footprint : ((((8*g^2*m)/f+2*(visits*(13*((8*g^2*m)/f)))):ℕ):ℝ) ≤ (ρ/512)*(m:ℝ)

/-- The chosen winding and cutoffs work with any reduced order above
the supplied lower bound. -/
def ChordCompletionDimensions (ρ : ℝ) (g visits f floor N : ℕ) : Prop :=
  ∀ (k m nF r r₃ : ℕ), f^2 ≤ k → f ∣ k → floor ≤ m →
    m = f*nF → f*f*r₃ = r*f*k → r*k^2 ≤ m →
    Nonempty (ChordCompletionNumbers ρ g visits f k m nF r r₃ N)

/-- Select the windings before regularity. Taking the number of
styles equal to the number of windings supplies the integer batch
sizes. The core cluster floor and reduced order pay all the
remaining numerical costs of C.1(ii). -/
theorem exists_uniform_chord_completion_scales (ρ : ℝ) (hρ : 0 < ρ)
    (g visits N userFloor : ℕ) (hg : 802 ≤ g) :
    ∃ f floor : ℕ, userFloor ≤ f ∧ 0 < f ∧ 7*g*(g-1) ∣ f ∧
      4*visits*390*(8*g^2) ≤ f ∧ (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) ∧ 300 ≤ f*f ∧
      ChordCompletionDimensions ρ g visits f floor N := by
  let realFloor := max (16/(ρ/128)^2)
    (((1+26*(visits:ℝ))*(8*(g:ℝ)^2))/(ρ/512))
  let fMin := max userFloor (max 300 (max (4*visits*390*(8*g^2)) ⌈realFloor⌉₊))
  obtain ⟨f,hfMin,hf,hDiv,hBatch⟩ := exists_wound_chord_batch_parameters g fMin (by omega)
  let floor := max N (max ⌈1024/ρ⌉₊ (24*f))
  have hUser : userFloor ≤ f := (le_max_left _ _).trans hfMin
  have hFixed : max 300 (max (4*visits*390*(8*g^2)) ⌈realFloor⌉₊) ≤ f :=
    (le_max_right _ _).trans hfMin
  have hReal : realFloor ≤ (f:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hFixed)
  have hW : (16:ℝ) ≤ (ρ/128)^2*(f:ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (ρ/128)^2)).mp ((le_max_left _ _).trans hReal)
      |>.trans_eq (mul_comm _ _)
  have hFoot : (1+26*(visits:ℝ))*(8*(g:ℝ)^2) ≤ (ρ/512)*(f:ℝ) :=
    (div_le_iff₀ (by positivity : 0 < ρ/512)).mp ((le_max_right _ _).trans hReal)
      |>.trans_eq (mul_comm _ _)
  refine ⟨f,floor,hUser,hf,hDiv,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hFixed,hW,
    ((le_max_left _ _).trans hFixed).trans (Nat.le_mul_of_pos_right f hf),?_⟩
  intro k m nF r r₃ hk hFk hm hnF hr₃ hSquare
  have hkPos : 0 < k := (by positivity : 0 < f^2).trans_le hk
  obtain ⟨u,t,b,batch,hu,hBatchPos,hfu,hkt,hr,hBC,hCount⟩ := hBatch k r r₃ hkPos hFk hr₃
  have hN : N ≤ m := (le_max_left _ _).trans hm
  have hM : ⌈1024/ρ⌉₊ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hSize : 24*f ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hG : 0 < g := by omega
  have hG₁ : 1 ≤ 2*g^2 := Nat.succ_le_of_lt (by positivity)
  have hG₂ : 1 ≤ 8*g^2 := Nat.succ_le_of_lt (by positivity)
  have hBatchSize : 3*batch ≤ k*m := by
    calc
      3*batch ≤ (3*batch)*g.choose 2 := Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      _ = f*k := by rw [←hBC,hCount]; ring
      _ = k*f := Nat.mul_comm _ _
      _ ≤ k*m := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left f (by decide : 0 < 24)).trans hSize)
  let scale := (8*g^2*m)/f
  let K := scale+2*(visits*(13*scale))
  have hScale : (scale:ℝ)*(f:ℝ) ≤ 8*(g:ℝ)^2*(m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (8*g^2*m) f
  have hScale' : (scale:ℝ) ≤ (8*(g:ℝ)^2/(f:ℝ))*(m:ℝ) := by
    have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hf').mpr hScale
  have hK : (K:ℝ) ≤ (1+26*(visits:ℝ))*(8*(g:ℝ)^2/(f:ℝ))*(m:ℝ) := by
    have he : (K:ℝ) = (1+26*(visits:ℝ))*(scale:ℝ) := by dsimp only [K]; push_cast; ring
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hScale' (by positivity)
  refine ⟨⟨u,t,b,batch,hu,hBatchPos,hfu,hkt,hr,hBC,hCount,hBatchSize,hN,hM,
    hSize.trans ?_,?_,?_,chord_round_footprint_budget f g visits m K ρ hf hK hFoot⟩⟩
  · simpa only [one_mul] using Nat.mul_le_mul_right m hG₂
  · rw [Nat.mul_comm nF f,←hnF]
    simpa only [one_mul] using Nat.mul_le_mul_right m hG₁
  · exact (Nat.mul_le_mul_left (r*k) hk).trans (by rwa [pow_two,←Nat.mul_assoc] at hSquare)

/-- Apply the uniform chord budgets to the actual reduced order and
cluster sizes. The requirement on the lower bound for the reduced
order is independent of the regularity output. -/
theorem FixedDensityRecut.chord_completion_numbers
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {side : V → Bool}
    {ν τ α d ε θMax ρ ξ : ℝ} {kMin K f q L cellMin bOther m₀ g floor N : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hq : q = f*f) (hf : 0 < f) (hSeven : 7 ∣ f) (hOrder : f ≤ kMin) (hFloor : floor ≤ cellMin)
    (hScales : ChordCompletionDimensions ρ g (2*(L+1)) f floor N) :
    let k := Fintype.card (Copy (Fin f) I)
    let m := R.m/(3*R.h*f)
    let nF := m/f
    ∀ rounds : SpecialFactorRounds k f q (2*(L+1)) g m ρ ξ,
      Nonempty (ChordCompletionNumbers ρ g (2*(L+1)) f k m nF rounds.r rounds.r₃ N) ∧
      m = (4*(2*(L+1)))*(m/(4*(2*(L+1)))) ∧ 2*R.m = k*m := by
  subst q
  intro k m nF rounds
  obtain ⟨_,_,hM,hFine,hCore,_,hCut,_,_⟩ :=
    R.chord_reserve_scales hf hf hSeven floor 0 0 (by simpa only [mul_zero,max_self,max_zero] using hFloor)
  have hk : k = f*(Fintype.card I*3) := by
    simp [k,Fintype.card_prod,Fintype.card_fin,show Fintype.card ExpandedCycleVisit = 3 by decide,
      Nat.mul_assoc]
  have hK : f^2 ≤ k := by
    rw [hk,pow_two]
    exact Nat.mul_le_mul_left f ((hOrder.trans R.cluster_lower).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  exact ⟨hScales k m nF rounds.r rounds.r₃ hK ⟨_,hk⟩ hCut hFine rounds.fine_eq rounds.square_budget,
    hM,hCore⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
