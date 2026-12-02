module

public import OverfullWork.KahnRevealHistory
public import OverfullWork.KahnRevealPerturbation

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

/-- The scalar normalization in the last step of Lemma 6.2. The
unconditional extended marginal includes the forced contribution;
the survival, forcing and unconditional errors are charged separately. -/
theorem conditional_posterior_error_le
    (p win ideal survival conditional extended a b c : ℝ)
    (hp : 0 ≤ p) (hSurvival : 0 < survival)
    (hDecomp : extended = p*win + survival*conditional)
    (hExtended : |extended-p| ≤ a*p)
    (hWin : |win-ideal| ≤ b)
    (hSurv : |survival-(1-ideal)| ≤ c) :
    |conditional-p| ≤ p*(a+b+c)/survival := by
  have hEq : survival*(conditional-p) =
      (extended-p)-p*(win-ideal)-p*(survival-(1-ideal)) := by
    rw [hDecomp]
    ring
  have hPay : |survival*(conditional-p)| ≤ p*(a+b+c) := by
    rw [hEq]
    refine (abs_sub ((extended-p)-p*(win-ideal)) (p*(survival-(1-ideal)))).trans ?_
    refine (add_le_add (abs_sub (extended-p) (p*(win-ideal))) (le_refl |p*(survival-(1-ideal))|)).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    have hw := mul_le_mul_of_nonneg_left hWin hp
    have hs := mul_le_mul_of_nonneg_left hSurv hp
    nlinarith only [hExtended,hw,hs]
  rw [abs_mul,abs_of_nonneg hSurvival.le] at hPay
  exact (le_div_iff₀ hSurvival).mpr (by simpa only [mul_comm] using hPay)

/-- The contribution of a sampled queried edge must account for
forcing, which has value one. An error in the forcing probability
and the bounded unforced marginal together control the expected
difference in this branch. -/
theorem sampled_edge_posterior_error_le
    (forceReal forceIdeal realRest idealRest activity δ : ℝ)
    (hForce : |forceReal-forceIdeal| ≤ δ)
    (hReal : realRest ∈ Set.Icc (0:ℝ) activity)
    (hIdeal : idealRest ∈ Set.Icc (0:ℝ) activity) :
    |(forceReal+realRest)-(forceIdeal+idealRest)| ≤ δ+activity := by
  rw [show (forceReal+realRest)-(forceIdeal+idealRest) =
    (forceReal-forceIdeal)+(realRest-idealRest) by ring]
  have h : |realRest-idealRest| ≤ activity := by
    apply abs_le.mpr
    constructor <;> linarith only [hReal.1,hReal.2,hIdeal.1,hIdeal.2]
  exact (abs_add_le _ _).trans (add_le_add hForce h)

/-- The relative error for the unconditional posterior after
combining the sampled and unsampled branches. -/
theorem extended_posterior_error_le
    (p activity K ε δ realIn idealIn realOut idealOut : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hε : 0 ≤ ε)
    (hActivity : activity ≤ (1+K)^2*p)
    (hIn : |realIn-idealIn| ≤ δ+activity)
    (hOut : |realOut-idealOut| ≤ ε*activity) :
    |(p*realIn+(1-p)*realOut)-(p*idealIn+(1-p)*idealOut)| ≤
      (δ+activity+ε*(1+K)^2)*p := by
  rw [show (p*realIn+(1-p)*realOut)-(p*idealIn+(1-p)*idealOut) =
    p*(realIn-idealIn)+(1-p)*(realOut-idealOut) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg (sub_nonneg.mpr hp.2)]
  have hOne : (1-p)*|realOut-idealOut| ≤ |realOut-idealOut| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (sub_le_self 1 hp.1) (abs_nonneg (realOut-idealOut))
  have hIn' := mul_le_mul_of_nonneg_left hIn hp.1
  have hOut' := mul_le_mul_of_nonneg_left hActivity hε
  nlinarith only [hOne,hIn',hOut,hOut']

/-- Corollary 4.2 for an actual simple support. The two vacancy
probabilities each cost at most a factor `1+K`. -/
theorem activity_le_marginal_mul_incident_cap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (activity : G.edgeSet → ℝ) (hAct : ∀ f, 0 ≤ activity f)
    (U : Finset G.edgeSet) (K : ℝ) (hK : 0 ≤ K) (hU : IncidentActivityBound G activity U K)
    (e : G.edgeSet) (he : e ∈ U) :
    activity e ≤ (1+K)^2*marginal (edgeConflict G) activity U e := by
  obtain ⟨v,hv⟩ : ∃ v, v ∈ e.val := by
    induction e.val using Sym2.inductionOn with
    | hf x y => exact ⟨x,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  let w := Sym2.Mem.other hv
  have hOne (S : Finset G.edgeSet) (x : V) (hS : IncidentActivityBound G activity S K) :
      1 ≤ (1+K)*vacancy G activity S x := by
    have h := (truncatedVacancy_relative G activity hAct K hK 0 S x hS).1
    simpa only [truncatedVacancy,pow_zero,mul_one] using h
  have hV := hOne U v hU
  have hW := hOne (deleteVertexEdges G U v) w (incidentActivityBound_delete G activity hAct U K hU v)
  have hF : (1+K)^2*(vacancy G activity U v*vacancy G activity (deleteVertexEdges G U v) w) ≥ 1 := by
    have hMul := mul_le_mul hV hW (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hV)
    nlinarith only [hMul]
  rw [marginal_eq_vacancy_product G activity hAct U e he v hv]
  have h := mul_le_mul_of_nonneg_left hF (hAct e)
  change activity e ≤ (1+K)^2*(activity e *
    (vacancy G activity U v*vacancy G activity (deleteVertexEdges G U v) w))
  nlinarith only [h]


/-- The survival normalization with the actual competing-color
formulas. A cap on the total-marginal error controls both the
winning probability and the probability of survival. -/
theorem conditional_posterior_error_of_competitors {C : Type*} [DecidableEq C]
    (S : Finset C) (m : C → ℝ) (hm : ∀ i ∈ S, m i ∈ Set.Icc (0:ℝ) 1)
    (p conditional extended a : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) :
    let b := |(∑ i ∈ S, m i)-1|+∑ i ∈ S, (m i)^2
    let survival := (1-p)*(1-competitorHit S m)
    b+p < Real.exp (-1) →
    extended = p*competitorWin S m+survival*conditional →
    |extended-p| ≤ a*p →
    |conditional-p| ≤ p*(a+2*b+p)/(Real.exp (-1)-b-p) := by
  intro b survival hSmall hDecomp hExtended
  let ideal := 1-Real.exp (-1)
  have hHit : |competitorHit S m-ideal| ≤ b := competitor_hit_approx S m hm
  have hWin : |competitorWin S m-ideal| ≤ b := tie_break_expectation_approx S m hm
  have hH := revealChance_mem_Icc S m hm false
  change competitorHit S m ∈ Set.Icc (0:ℝ) 1 at hH
  have hS : |survival-(1-ideal)| ≤ b+p := by
    have hEq : survival-(1-ideal) = -(competitorHit S m-ideal)-p*(1-competitorHit S m) := by
      dsimp [survival]
      ring
    rw [hEq]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg (sub_nonneg.mpr hH.2)]
    have h := mul_le_mul_of_nonneg_left (sub_le_self 1 hH.1) hp.1
    linarith only [hHit,h]
  have hLower : Real.exp (-1)-b-p ≤ survival := by
    have h := (abs_le.mp hS).1
    dsimp [ideal] at h
    linarith only [h]
  have hPos : 0 < Real.exp (-1)-b-p := by linarith only [hSmall]
  have hB : 0 ≤ b := (abs_nonneg _).trans hHit
  have hProof := conditional_posterior_error_le p (competitorWin S m) ideal survival conditional extended
    a b (b+p) hp.1 (hPos.trans_le hLower) hDecomp hExtended hWin hS
  refine hProof.trans ?_
  rw [show a+b+(b+p) = a+2*b+p by ring]
  exact div_le_div_of_nonneg_left (mul_nonneg hp.1 (by linarith only [ha,hB,hp.1])) hPos hLower

end OverfullWork.Kahn
