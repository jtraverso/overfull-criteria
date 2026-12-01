module

public import OverfullWork.ChenShanRecutSamplerInputs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset
open scoped Classical

/-- Parameters fixed before the labelled recut and before its transfer
procedure returns the actual edit tolerance. -/
structure RecutReserveTolerances where
  θ : ℝ
  δ : ℝ
  ε₀ : ℝ
  ε : ℝ
  β : ℝ
  α : ℝ
  η : ℝ
  κ : ℝ
  ηProfile : ℝ
  εProduct : ℝ
  δReserve : ℝ
  εProfile : ℝ
  γMax : ℝ
  profileMax : ℝ
  cleanMax : ℝ

/-- The numerical hypotheses of the five-reserve sampler, with all
inequalities involving the transfer error uniform up to its cap. -/
structure RecutReserveTolerances.Valid (p : RecutReserveTolerances)
    (f parts : ℕ) (d d₀ εFinal : ℝ) : Prop where
  theta_pos : 0 < p.θ
  delta_pos : 0 < p.δ
  early_pos : 0 < p.ε₀
  eps_pos : 0 < p.ε
  eps_le_one : p.ε ≤ 1
  early_le : p.ε₀ ≤ p.ε
  degree_nonneg : 0 ≤ p.α
  regularity_pos : 0 < p.η
  cleaning_pos : 0 < p.κ
  cleaning_le_one : p.κ ≤ 1
  profile_nonneg : 0 ≤ p.ηProfile
  density_pos : 0 < d
  density_le_one : d ≤ 1
  reserve_floor : d₀ ≤ d/10
  cleaning_budget : p.ε₀+p.δ ≤ p.ε
  walk_density : p.ηProfile+p.κ ≤ d
  final_le_one : εFinal ≤ 1
  final_order : p.ε ≤ εFinal
  reserve_error_pos : 0 < p.δReserve
  final_error : ∀ i, 2*p.δReserve+specialReserveRate i*p.ε ≤ εFinal
  reduced_error : ∀ i, d₀+p.δReserve ≤ specialReserveRate i*(d-p.ε)
  centered : 2*p.ε ≤ p.εProfile^2
  profile_order : p.ε₀+p.δ ≤ p.εProfile
  profile_final : p.εProfile ≤ εFinal
  ordinary_error : (2+p.ε₀)*p.δ ≤ (p.εProfile-p.ε₀)*p.εProfile
  reserve_threshold : ∀ i, specialReserveRate i*p.εProfile+p.δReserve ≤ εFinal
  reserve_profile_error : (2+p.εProfile)*p.δReserve ≤ (εFinal-p.εProfile)*εFinal
  product_nonneg : 0 ≤ p.εProduct
  product_budget : p.ηProfile*(1+p.κ)+p.κ ≤ p.εProduct
  edit_cap_pos : 0 < p.γMax
  profile_cap_pos : 0 < p.profileMax
  clean_cap_pos : 0 < p.cleanMax
  cleaned_profiles : ∀ err loss : ℝ, err ≤ p.profileMax → loss ≤ p.cleanMax →
    loss ≤ 1/2 ∧ 2*err*(3*(f:ℝ)) ≤ p.ηProfile ∧ 4*(err+loss) ≤ p.ηProfile^2
  transfer_budgets : ∀ γ : ℝ, 0 ≤ γ → γ ≤ p.γMax →
    p.α+p.δ+γ ≤ p.ε ∧
    2*(p.δ+2*γ/p.θ+2*p.θ/p.ε+p.ε₀+p.β) < p.ε ∧
    2*(p.η+2*γ/p.ε₀) ≤ p.ε₀ ∧ p.η+2*γ/p.ε₀ ≤ p.β ∧
    p.κ+p.ηProfile+γ ≤ p.ε₀ ∧ p.ηProfile+2*γ ≤ p.ε₀ ∧
    (2+p.ηProfile)*(2*γ) ≤ (p.ε₀-p.ηProfile)*p.ε₀ ∧
    p.εProduct+γ ≤ p.α ∧
    2*(parts:ℝ)*p.η ≤ p.ε₀-γ

set_option maxHeartbeats 1400000 in
/-- Choose a single hierarchy of errors for cleaning, transfers, normalization
and reserve sampling. The density and requested final error are fixed first. -/
theorem exists_recut_reserve_tolerances (f parts : ℕ) (d d₀ E : ℝ)
    (hf : 0 < f) (hd : 0 < d) (hdOne : d ≤ 1) (hFloor : d₀ ≤ d/40)
    (hE : 0 < E) (hEOne : E ≤ 1) :
    ∃ p : RecutReserveTolerances, p.Valid f parts d d₀ E := by
  let e := min (d/4) (E^2/16)
  let b := e/32
  let t := e^2/64
  let k := b/16
  let η := b/(8*((parts:ℝ)+1))
  let gMax := min (t*e/64) (b^2/64)
  let dr := min (d/100) (E^2/64)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heD : e ≤ d/4 := min_le_left _ _
  have heE : e ≤ E^2/16 := min_le_right _ _
  have hEsq : E^2 ≤ E := by nlinarith only [mul_le_mul_of_nonneg_left hEOne hE.le]
  have heFinal : e ≤ E/16 := by linarith only [heE,hEsq]
  have heOne : e ≤ 1 := by linarith only [heFinal,hEOne]
  have hb : 0 < b := by dsimp only [b]; positivity
  have hbOne : b ≤ 1 := by dsimp only [b]; linarith only [heOne]
  have hbQuarter : b ≤ E/4 := by dsimp only [b]; linarith only [heFinal,hE]
  have ht : 0 < t := by dsimp only [t]; positivity
  have hk : 0 < k := by dsimp only [k]; positivity
  have hkOne : k ≤ 1 := by dsimp only [k]; linarith only [hbOne]
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηCap : η ≤ b/8 := by
    dsimp only [η]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) parts)
    nlinarith only [hh]
  have hηParts : 2*(parts:ℝ)*η ≤ b/4 := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hb.le]
  have hγMax : 0 < gMax := lt_min (by positivity) (by positivity)
  have hdr : 0 < dr := lt_min (by positivity) (by positivity)
  have hdrD : dr ≤ d/100 := min_le_left _ _
  have hdrE : dr ≤ E^2/64 := min_le_right _ _
  have hRate (i : Fin 5) : 1/10 ≤ specialReserveRate i ∧ specialReserveRate i ≤ 1/5 := by
    unfold specialReserveRate
    split_ifs <;> norm_num
  obtain ⟨profileMax,cleanMax,hProf,hClean,hCleaned⟩ := exists_recut_profile_error_caps f k hf hk
  refine ⟨⟨t,b,b,e,b,e/4,η,k,k,e/8,dr,E/2,gMax,profileMax,cleanMax⟩,?_⟩
  refine ⟨ht,hb,hb,he,heOne,?_,by positivity,hη,hk,hkOne,hk.le,hd,hdOne,?_,?_,?_,
    hEOne,?_,hdr,?_,?_,?_,?_,?_,?_,?_,?_,by positivity,?_,hγMax,hProf,hClean,hCleaned,?_⟩
  · dsimp only [b]; linarith only [he.le]
  · linarith only [hFloor,hd.le]
  · dsimp only [b]; linarith only [he.le]
  · dsimp only [k,b]; linarith only [heD,hd.le]
  · linarith only [heFinal,hE.le]
  · intro i
    have h := mul_le_mul_of_nonneg_right (hRate i).2 he.le
    linarith only [hdrE,hEsq,heFinal,h,hE.le]
  · intro i
    have h := mul_le_mul_of_nonneg_right (hRate i).1 (by linarith only [heD,hd.le] : 0 ≤ d-e)
    linarith only [h,hFloor,hdrD,heD,hd.le]
  · nlinarith only [heE,sq_nonneg E]
  · dsimp only [b]; linarith only [heFinal,hE.le]
  · linarith only [hE.le]
  · have hLeft : (2+b)*b ≤ 3*b := by
      nlinarith only [mul_le_mul_of_nonneg_right hbOne hb.le]
    have hRight : E^2/8 ≤ (E/2-b)*(E/2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hbQuarter (show 0 ≤ E/2 by positivity)]
    have hSmall : 3*b ≤ E^2/8 := by dsimp only [b]; linarith only [heE,sq_nonneg E]
    exact hLeft.trans (hSmall.trans hRight)
  · intro i
    have h := mul_le_mul_of_nonneg_right (hRate i).2 (show 0 ≤ E/2 by positivity)
    linarith only [hdrE,hEsq,h,hE.le]
  · have h := mul_le_mul_of_nonneg_right (show 2+E/2 ≤ 3 by linarith only [hEOne]) hdr.le
    nlinarith only [h,hdrE,sq_nonneg E]
  · have h := mul_le_mul_of_nonneg_left (show 1+k ≤ 2 by linarith only [hkOne]) hk.le
    dsimp only [k,b] at h ⊢
    nlinarith only [h,he.le]
  · intro γ hγ hγCap
    have hγT : γ ≤ t*e/64 := hγCap.trans (min_le_left _ _)
    have hγB : γ ≤ b^2/64 := hγCap.trans (min_le_right _ _)
    have hSquare : b^2 ≤ b := by nlinarith only [mul_le_mul_of_nonneg_right hbOne hb.le]
    have hγSmall : γ ≤ b/64 := by linarith only [hγB,hSquare]
    have hγDivT : 2*γ/t ≤ e/32 := by
      apply (div_le_iff₀ ht).mpr
      nlinarith only [hγT]
    have hγDivB : 2*γ/b ≤ b/32 := by
      apply (div_le_iff₀ hb).mpr
      nlinarith only [hγB]
    have htDivE : 2*t/e ≤ e/32 := by
      apply (div_le_iff₀ he).mpr
      dsimp only [t]
      ring_nf
      exact le_rfl
    have hEditLeft : (2+k)*(2*γ) ≤ 6*γ := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 2+k ≤ 3 by linarith only [hkOne])
        (show 0 ≤ 2*γ by positivity)]
    have hEditRight : b^2/2 ≤ (b-k)*b := by
      dsimp only [k]
      nlinarith only [sq_nonneg b]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp only [b] at hγSmall ⊢; linarith only [hγSmall,he.le]
    · dsimp only [b] at hγDivT ⊢; linarith only [hγDivT,htDivE,he]
    · linarith only [hηCap,hγDivB,hb.le]
    · linarith only [hηCap,hγDivB,hb.le]
    · dsimp only [k]; linarith only [hγSmall,hb.le]
    · dsimp only [k]; linarith only [hγSmall,hb.le]
    · nlinarith only [hEditLeft,hEditRight,hγB,sq_nonneg b]
    · dsimp only [b] at hγSmall; linarith only [hγSmall,he.le]
    · linarith only [hηParts,hγSmall,hb.le]

end OverfullWork.ChenShan.ExpandedCycleVisit
