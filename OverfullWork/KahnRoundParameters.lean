module

public import OverfullWork.KahnRoundMarginal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

section Support

variable {E : Type*} [DecidableEq E]

omit [DecidableEq E] in
private theorem weight_congr_support {conflict : E → E → Prop}
    {a b : E → ℝ} {U M : Finset E} (h : ∀ e ∈ U, a e = b e)
    (hM : M ∈ matchings conflict U) : weight a M = weight b M := by
  exact prod_congr rfl fun e he => h e ((mem_matchings.mp hM).1 he)

omit [DecidableEq E] in
private theorem partition_congr_support {conflict : E → E → Prop}
    {a b : E → ℝ} {U : Finset E} (h : ∀ e ∈ U, a e = b e) :
    partition conflict a U = partition conflict b U := by
  unfold partition
  exact sum_congr rfl fun _ hm => weight_congr_support h hm

/-- A hard-core marginal depends only on activities of edges in its
support. In particular, padding activities of unavailable colors
does not change the competing marginal mass. -/
theorem marginal_congr_support {conflict : E → E → Prop}
    {a b : E → ℝ} {U : Finset E} (h : ∀ e ∈ U, a e = b e) (e : E) :
    marginal conflict a U e = marginal conflict b U e := by
  unfold marginal
  rw [partition_congr_support h]
  congr 1
  exact sum_congr rfl fun _ hm => weight_congr_support h (mem_filter.mp hm).1

private theorem marginal_zero_absent {conflict : E → E → Prop}
    (a : E → ℝ) (U : Finset E) (e : E) (he : e ∉ U) :
    marginal conflict a U e = 0 := by
  have hEmpty : (matchings conflict U).filter (fun M => e ∈ M) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro M hm
    exact he ((mem_matchings.mp (mem_filter.mp hm).1).1 (mem_filter.mp hm).2)
  simp [marginal,hEmpty]

omit [DecidableEq E] in
private theorem historyMatchingMass_congr_support {conflict : E → E → Prop}
    {a b : E → ℝ} {U : Finset E} (h : ∀ e ∈ U, a e = b e) :
    historyMatchingMass conflict a U = historyMatchingMass conflict b U := by
  funext M
  simp only [historyMatchingMass,weight_congr_support h M.property,partition_congr_support h]

end Support

section RealRound

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] {n : ℕ}

/-- Changing the unused activities leaves the full conditioned
round marginal unchanged. -/
theorem realConditionedMarginal_congr_support (G : SimpleGraph V)
    (U : C → Finset G.edgeSet) {a b : C → G.edgeSet → ℝ} {a₀ b₀ : G.edgeSet → ℝ}
    (S : Finset G.edgeSet) (edge : Fin n → G.edgeSet) (i : Fin n)
    (h : ∀ c f, f ∈ U c → a c f = b c f)
    (h₀ : ∀ f ∈ S, a₀ f = b₀ f) :
    realConditionedMarginal G U a a₀ S edge i = realConditionedMarginal G U b b₀ S edge i := by
  have hMass : (fun c => historyMatchingMass (edgeConflict G) (a c) (U c)) =
      fun c => historyMatchingMass (edgeConflict G) (b c) (U c) := by
    funext c
    exact historyMatchingMass_congr_support (h c)
  have hReal : realRoundMass G U a edge = realRoundMass G U b edge := by
    unfold realRoundMass
    simp only [congrFun hMass]
  have hPost (M R : Finset G.edgeSet) : marginal (edgeConflict G) a₀
      (revealedSupport G S M R (M \ R)) (edge i) =
      marginal (edgeConflict G) b₀ (revealedSupport G S M R (M \ R)) (edge i) :=
    marginal_congr_support (fun f hf => h₀ f (revealedSupport_subset G S M R (M \ R) hf)) _
  unfold realConditionedMarginal
  simp only [historyMatchingMass_congr_support h₀,hReal,hPost]

/-- A positive extension of an activity assignment outside its
available support. The total padding across unavailable colors
can be bounded independently of the palette size. -/
noncomputable def paddedActivity (G : SimpleGraph V) (U : Finset G.edgeSet)
    (a : G.edgeSet → ℝ) (tiny : ℝ) (f : G.edgeSet) : ℝ :=
  if f ∈ U then a f else tiny

theorem paddedActivity_pos (G : SimpleGraph V) (U : Finset G.edgeSet)
    (a : G.edgeSet → ℝ) (tiny : ℝ) (ht : 0 < tiny)
    (ha : ∀ f ∈ U, 0 < a f) (f : G.edgeSet) :
    0 < paddedActivity G U a tiny f := by
  unfold paddedActivity
  split
  · rename_i hf
    exact ha f hf
  · exact ht

private theorem paddedActivity_cap (G : SimpleGraph V) (U : Finset G.edgeSet)
    (a : G.edgeSet → ℝ) (tiny bound : ℝ) (ht : tiny ≤ bound)
    (ha : ∀ f ∈ U, a f ≤ bound) (f : G.edgeSet) :
    paddedActivity G U a tiny f ≤ bound := by
  unfold paddedActivity
  split
  · rename_i hf
    exact ha f hf
  · exact ht

private theorem marginal_of_paddedActivity (G : SimpleGraph V) (U : Finset G.edgeSet)
    (a : G.edgeSet → ℝ) (tiny : ℝ) (e : G.edgeSet) :
    marginal (edgeConflict G) (paddedActivity G U a tiny) U e =
      marginal (edgeConflict G) a U e :=
  marginal_congr_support (fun f hf => by rw [paddedActivity,ite_eq_left hf]) e


private theorem activity_bound_on_subsupport (G : SimpleGraph V) (a : G.edgeSet → ℝ)
    (A U : Finset G.edgeSet) (hU : U ⊆ A) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 < D)
    (hCap : ∀ f ∈ U, a f ≤ K/D) (hDegree : ∀ v, residualDegree G A v ≤ D) :
    IncidentActivityBound G a U K := by
  refine incidentActivityBound_of_round_caps G a U K D hK hD hCap ?_
  intro v
  have hSub : U.filter (fun e => v ∈ e.val) ⊆ A.filter (fun e => v ∈ e.val) :=
    filter_subset_filter _ hU
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hDegree v)

omit [DecidableEq C] in
/-- The sum of competing activities on an edge is controlled by its
total marginal. The padding contributes at most one per-edge cap,
independently of how many colors are unavailable on that edge. -/
theorem padded_competing_activity_sum (G : SimpleGraph V)
    (U : C → Finset G.edgeSet) (a : C → G.edgeSet → ℝ)
    (K cap : ℝ) (hK : 0 ≤ K) (hcap : 0 < cap)
    (hPos : ∀ c f, f ∈ U c → 0 < a c f)
    (hInc : ∀ c, IncidentActivityBound G (a c) (U c) K) (e : G.edgeSet) :
    let tiny := cap/((Fintype.card C:ℝ)+1)
    (∑ c, paddedActivity G (U c) (a c) tiny e) ≤
      (1+K)^2*(∑ c, marginal (edgeConflict G) (a c) (U c) e)+cap := by
  intro tiny
  have ht : 0 < tiny := by dsimp [tiny]; positivity
  have hEach (c : C) :
      paddedActivity G (U c) (a c) tiny e ≤
        (1+K)^2*marginal (edgeConflict G) (a c) (U c) e+tiny := by
    by_cases he : e ∈ U c
    · rw [paddedActivity,ite_eq_left he]
      let a' := paddedActivity G (U c) (a c) tiny
      have hInc' : IncidentActivityBound G a' (U c) K := by
        intro v
        refine (Eq.le ?_).trans (hInc c v)
        apply sum_congr rfl
        intro f hf
        change paddedActivity G (U c) (a c) tiny f = a c f
        rw [paddedActivity,ite_eq_left (mem_filter.mp hf).1]
      have h := activity_le_marginal_mul_incident_cap G a'
        (fun f => (paddedActivity_pos G (U c) (a c) tiny ht (hPos c) f).le) (U c) K hK hInc' e he
      change paddedActivity G (U c) (a c) tiny e ≤ _ at h
      rw [paddedActivity,ite_eq_left he,marginal_of_paddedActivity] at h
      exact h.trans (le_add_of_nonneg_right ht.le)
    · rw [paddedActivity,ite_eq_right he,marginal_zero_absent (a c) (U c) e he,mul_zero,zero_add]
  have hTinySum : (∑ _c : C, tiny) ≤ cap := by
    simp only [sum_const,nsmul_eq_mul,card_univ]
    dsimp [tiny]
    have hN : 0 ≤ (Fintype.card C : ℝ) := by positivity
    have hD : 0 < (Fintype.card C : ℝ)+1 := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hcap]
  have h := sum_le_sum (s := (univ : Finset C)) (fun c _ => hEach c)
  rw [sum_add_distrib,← mul_sum] at h
  exact h.trans (add_le_add le_rfl hTinySum)

end RealRound

universe u v

/-- Kahn's Lemma 6.2 for a simple host. The fixed color support is
`S`; the remaining colors have supports contained in the same
round. The threshold and radius precede the graph and palette. -/
theorem simple_round_expected_marginal (K ζ : ℝ) (hK : 0 < K) (hζ : 0 < ζ) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r : ℕ,
    ∀ (V : Type u) (C : Type v) [DecidableEq V] [Fintype C] [DecidableEq C] (n : ℕ)
      (G : SimpleGraph V) (A S : Finset G.edgeSet) (U : C → Finset G.edgeSet)
      (a : C → G.edgeSet → ℝ) (a₀ : G.edgeSet → ℝ)
      (edge : Fin n → G.edgeSet) (_hInject : Function.Injective edge)
      (i : Fin n) (D : ℝ),
      D₀ < D → S ⊆ A → (∀ c, U c ⊆ A) →
      (∀ f ∈ S, 0 < a₀ f ∧ a₀ f ≤ K/D) →
      (∀ c f, f ∈ U c → 0 < a c f ∧ a c f ≤ K/D) →
      (∀ v, residualDegree G A v ≤ D) →
      edge i ∈ S → (∀ f ∈ S, ∃ j, edge j = f) →
      (∀ f ∈ S, (∃ v ∈ (edge i).val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) →
        let total := marginal (edgeConflict G) a₀ S f+∑ c, marginal (edgeConflict G) (a c) (U c) f
        Real.exp (-ξ) < total ∧ total < Real.exp ξ) →
      let p := marginal (edgeConflict G) a₀ S (edge i)
      let value := realConditionedMarginal G U a a₀ S edge i
      Real.exp (-ζ)*p < value ∧ value < Real.exp ζ*p := by
  have hNeg : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hζ)
  have hPos : 1 < Real.exp ζ := Real.one_lt_exp_iff.mpr hζ
  let η := min ((1-Real.exp (-ζ))/2) ((Real.exp ζ-1)/2)
  have hη : 0 < η := lt_min (half_pos (sub_pos.mpr hNeg)) (half_pos (sub_pos.mpr hPos))
  let L := 2*(1+K)^2+1
  have hL : 1 ≤ L := by dsimp [L]; nlinarith only [sq_nonneg (1+K)]
  obtain ⟨r,δ,hδ,b,hb,hRound⟩ := exists_realConditionedMarginal_relative.{u,v} K L η hK hL hη
  let t := min 1 (δ/4)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  let ξ := Real.log (1+t)
  have ht1 : 1 < 1+t := by linarith only [ht]
  have hξ : 0 < ξ := Real.log_pos ht1
  let s := min b t
  have hs : 0 < s := lt_min hb ht
  have hst : s ≤ t := min_le_right _ _
  have htL : t ≤ 1 := min_le_left _ _
  let D₀ := 1+K/s
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  refine ⟨ξ,hξ,D₀,hD₀,r,?_⟩
  intro V C _ _ _ n G A S U a a₀ edge hInject i D hD hSA hUA hAct₀ hAct hDegree he hCover hLocal p value
  have hDpos := hD₀.trans hD
  let cap := K/D
  let tiny := cap/((Fintype.card C:ℝ)+1)
  have hcap : 0 < cap := div_pos hK hDpos
  have hcapS : cap ≤ s := by
    apply (div_le_iff₀ hDpos).mpr
    have h := (div_lt_iff₀ hs).mp (show K/s < D by dsimp [D₀] at hD; linarith only [hD])
    simpa only [mul_comm] using h.le
  have hCapB : cap ≤ b := hcapS.trans (min_le_left _ _)
  have hCapT : cap ≤ t := hcapS.trans hst
  have htiny : 0 < tiny := by dsimp [tiny]; positivity
  have htinyCap : tiny ≤ cap := by
    dsimp [tiny]
    apply div_le_self hcap.le
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let a' := fun c => paddedActivity G (U c) (a c) tiny
  let a₀' := paddedActivity G S a₀ tiny
  have hPosC : ∀ c f, 0 < a' c f :=
    fun c f => paddedActivity_pos G (U c) (a c) tiny htiny (fun f hf => (hAct c f hf).1) f
  have hPos₀ : ∀ f, 0 < a₀' f :=
    paddedActivity_pos G S a₀ tiny htiny (fun f hf => (hAct₀ f hf).1)
  have hEachC : ∀ c f, a' c f ≤ cap :=
    fun c f => paddedActivity_cap G (U c) (a c) tiny cap htinyCap (fun f hf => (hAct c f hf).2) f
  have hEach₀ : ∀ f, a₀' f ≤ cap :=
    paddedActivity_cap G S a₀ tiny cap htinyCap (fun f hf => (hAct₀ f hf).2)
  have hInc₀ : IncidentActivityBound G a₀' S K :=
    activity_bound_on_subsupport G a₀' A S hSA K D hK.le hDpos (fun f _ => hEach₀ f) hDegree
  have hIncC : ∀ c, IncidentActivityBound G (a c) (U c) K :=
    fun c => activity_bound_on_subsupport G (a c) A (U c) (hUA c) K D hK.le hDpos
      (fun f hf => (hAct c f hf).2) hDegree
  have hExp : Real.exp ξ = 1+t := Real.exp_log (zero_lt_one.trans ht1)
  have hInv : 1-t ≤ Real.exp (-ξ) := by
    rw [Real.exp_neg,hExp,← one_div]
    apply (le_div_iff₀ (zero_lt_one.trans ht1)).mpr
    nlinarith only [sq_nonneg t]
  have hMis (f : G.edgeSet) (hf : f ∈ S)
      (hNear : ∃ v ∈ (edge i).val, ∃ z ∈ f.val, G.edist v z < ((r+1:ℕ):ℕ∞)) :
      (∑ c, a' c f) ≤ L ∧ (∀ c, a' c f ≤ b) ∧
        |(∑ c, marginal (edgeConflict G) (a' c) (U c) f)-1| ≤ δ := by
    let q := marginal (edgeConflict G) a₀ S f
    let m := ∑ c, marginal (edgeConflict G) (a c) (U c) f
    obtain ⟨hLo,hHi⟩ := hLocal f hf hNear
    change Real.exp (-ξ) < q+m at hLo
    change q+m < Real.exp ξ at hHi
    have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
    have hPos : 0 ≤ q := by
      change 0 ≤ marginal (edgeConflict G) a₀ S f
      rw [← marginal_of_paddedActivity G S a₀ tiny f]
      unfold marginal
      exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun z _ => (hPos₀ z).le)
        (partition_pos _ _ _ (fun z => (hPos₀ z).le)).le
    have hq : q ≤ t := by
      change marginal (edgeConflict G) a₀ S f ≤ t
      rw [← marginal_of_paddedActivity G S a₀ tiny f]
      exact (marginal_le_activity hSymm a₀' (fun z => (hPos₀ z).le) S f).trans ((hEach₀ f).trans hCapT)
    rw [hExp] at hHi
    have hM : m ≤ 2 := by linarith only [hHi,hPos,htL]
    have hErr : |m-1| ≤ δ := by
      have htδ : t ≤ δ/4 := min_le_right _ _
      apply abs_le.mpr
      constructor <;> linarith only [hLo,hHi,hInv,hq,hPos,htδ,hδ]
    refine ⟨?_,fun c => (hEachC c f).trans hCapB,?_⟩
    · have hSum := padded_competing_activity_sum G U a K cap hK.le hcap (fun c f hf => (hAct c f hf).1) hIncC f
      change (∑ c, a' c f) ≤ (1+K)^2*m+cap at hSum
      have hBnd := mul_le_mul_of_nonneg_left hM (sq_nonneg (1+K))
      dsimp [L]
      nlinarith only [hSum,hBnd,hCapT,htL]
    · simp only [a',marginal_of_paddedActivity]
      exact hErr
  have hCmp := hRound V C n G U a' hPosC a₀' hPos₀ S edge hInject i he hCover hInc₀
    (fun f _ => (hEach₀ f).trans hCapB) hMis
  have hEq := realConditionedMarginal_congr_support G U (a := a') (b := a)
    (a₀ := a₀') (b₀ := a₀) S edge i
    (fun c f hf => by
      change paddedActivity G (U c) (a c) tiny f = a c f
      rw [paddedActivity,ite_eq_left hf])
    (fun f hf => by
      change paddedActivity G S a₀ tiny f = a₀ f
      rw [paddedActivity,ite_eq_left hf])
  rw [hEq,marginal_of_paddedActivity] at hCmp
  change |value-p| ≤ η*p at hCmp
  have hp : 0 < p := by
    obtain ⟨v,hv⟩ : ∃ v, v ∈ (edge i).val := by
      induction (edge i).val using Sym2.inductionOn with
      | hf x y => exact ⟨x,Sym2.mem_iff.mpr (Or.inl rfl)⟩
    change 0 < marginal (edgeConflict G) a₀ S (edge i)
    rw [← marginal_of_paddedActivity G S a₀ tiny (edge i)]
    rw [marginal_eq_vacancy_product G a₀' (fun f => (hPos₀ f).le) S (edge i) he v hv]
    exact mul_pos (hPos₀ _) (mul_pos (vacancy_pos G a₀' (fun f => (hPos₀ f).le) _ _)
      (vacancy_pos G a₀' (fun f => (hPos₀ f).le) _ _))
  have hEta₁ : η ≤ (1-Real.exp (-ζ))/2 := min_le_left _ _
  have hEta₂ : η ≤ (Real.exp ζ-1)/2 := min_le_right _ _
  have hPay₁ := mul_le_mul_of_nonneg_right hEta₁ hp.le
  have hPay₂ := mul_le_mul_of_nonneg_right hEta₂ hp.le
  constructor
  · nlinarith only [(abs_le.mp hCmp).1,hPay₁,mul_pos (sub_pos.mpr hNeg) hp]
  · nlinarith only [(abs_le.mp hCmp).2,hPay₂,mul_pos (sub_pos.mpr hPos) hp]

end OverfullWork.Kahn
