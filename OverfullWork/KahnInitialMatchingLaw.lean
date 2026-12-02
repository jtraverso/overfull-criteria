module

public import OverfullWork.KahnHardCore
public import LeanPool.Vizing.Main
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

variable {E : Type*} [DecidableEq E]

/-- Initial uniform marginals on the available edges of one list
color. Empty and singleton matchings have separate, positive mass. -/
theorem exists_initial_matching_law_of_colouring
    (conflict : E → E → Prop) (U : Finset E) (d : ℕ) (t : ℝ)
    (ht : 0 < t) (hdt : (d:ℝ) < t) (c : E → Fin d)
    (hProper : ∀ e ∈ U, ∀ f ∈ U, e ≠ f → conflict e f → c e ≠ c f) :
    ∃ (M : Option (Fin d ⊕ ↥U) → Finset E) (p : Option (Fin d ⊕ ↥U) → ℝ),
      (∀ i, M i ∈ matchings conflict U) ∧ (∀ i, 0 < p i) ∧
      ∑ i, p i = 1 ∧
      M none = ∅ ∧ (∀ e : ↥U, M (some (.inr e)) = {e.val}) ∧
      ∀ e ∈ U, ∑ i, (if e ∈ M i then p i else 0) = 1/t := by
  let q := min (1/(2*t)) ((1-(d:ℝ)/t)/(2*((U.card:ℝ)+1)))
  have hSlack : 0 < 1-(d:ℝ)/t := sub_pos.mpr ((div_lt_one ht).mpr hdt)
  have hq : 0 < q := lt_min (by positivity) (div_pos hSlack (by positivity))
  have hqD : q ≤ 1/(2*t) := min_le_left _ _
  have hqHalf : q ≤ (1/t)/2 := by
    convert hqD using 1
    ring
  have hqS := (le_div_iff₀ (show 0 < 2*((U.card:ℝ)+1) by positivity)).mp
    (show q ≤ (1-(d:ℝ)/t)/(2*((U.card:ℝ)+1)) from min_le_right _ _)
  let classMass := 1/t-q
  let emptyMass := 1-(d:ℝ)*classMass-(U.card:ℝ)*q
  let M : Option (Fin d ⊕ ↥U) → Finset E := fun i =>
    i.elim ∅ (Sum.elim (fun j => U.filter (fun e => c e = j)) (fun e => {e.val}))
  let p : Option (Fin d ⊕ ↥U) → ℝ := fun i =>
    i.elim emptyMass (Sum.elim (fun _ => classMass) (fun _ => q))
  refine ⟨M,p,?_,?_,?_,rfl,fun _ => rfl,?_⟩
  · rintro (_ | (j | e))
    · simp [M,matchings]
    · refine mem_matchings.mpr ⟨filter_subset _ _,?_⟩
      intro e he f hf hne hConf
      exact hProper e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hne hConf
        ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
    · refine mem_matchings.mpr ⟨singleton_subset_iff.mpr e.property,?_⟩
      intro f hf g hg hne
      exact (hne ((mem_singleton.mp hf).trans (mem_singleton.mp hg).symm)).elim
  · rintro (_ | (j | e))
    · change 0 < emptyMass
      dsimp [emptyMass,classMass]
      have hPay : 0 ≤ (d:ℝ)*q := by positivity
      have hUse : 0 ≤ (U.card:ℝ)*q := by positivity
      simp only [div_eq_mul_inv] at hqS hSlack ⊢
      nlinarith only [hqS,hPay,hUse,hq,hSlack]
    · change 0 < classMass
      dsimp [classMass]
      have hInv : 0 < 1/t := by positivity
      linarith only [hqHalf,hInv]
    · exact hq
  · simp [Fintype.sum_option,Fintype.sum_sum_type,p]
    dsimp [emptyMass]
    ring
  · intro e he
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp only [M,p,Option.elim_none,Option.elim_some,Sum.elim_inl,Sum.elim_inr,notMem_empty,ite_false,
      zero_add,mem_filter,he,true_and,mem_singleton]
    have hClass : (∑ j : Fin d, if c e = j then classMass else 0) = classMass := by
      rw [sum_eq_single (c e)]
      · simp
      · intro j _ hj
        exact ite_eq_right (Ne.symm hj)
      · simp
    have hSingle : (∑ f : ↥U, if e = f.val then q else 0) = q := by
      rw [sum_eq_single (⟨e,he⟩ : ↥U)]
      · simp
      · intro f _ hf
        exact ite_eq_right (fun h => hf (Subtype.ext h.symm))
      · simp
    rw [hClass,hSingle]
    dsimp [classMass]
    ring

/-- Vizing supplies the fractional initialization needed for the simple
graphs in Chen–Shan's Lemma 5.14(2), even when only the edges admitting
one particular list color are considered. -/
theorem exists_initial_simple_matching_law {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset G.edgeSet)
    (t : ℝ) (ht : (G.maxDegree:ℝ)+1 < t) :
    ∃ (M : Option (Fin (G.maxDegree+1) ⊕ ↥U) → Finset G.edgeSet)
      (p : Option (Fin (G.maxDegree+1) ⊕ ↥U) → ℝ),
      (∀ i, M i ∈ matchings (fun e f : G.edgeSet => ∃ v : V, v ∈ e.val ∧ v ∈ f.val) U) ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ M none = ∅ ∧
      (∀ e : ↥U, M (some (.inr e)) = {e.val}) ∧
      ∀ e ∈ U, ∑ i, (if e ∈ M i then p i else 0) = 1/t := by
  obtain ⟨c⟩ := LeanPool.Vizing.lineGraph_colorable G
  apply exists_initial_matching_law_of_colouring _ U _ t (lt_of_le_of_lt (by positivity) ht) (by exact_mod_cast ht) c
  intro e _ f _ hne hConf
  exact c.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne,hConf⟩)

private theorem average_matching_score {I : Type*} [Fintype I]
    (U : Finset E) (M : I → Finset E) (p : I → ℝ) (g : E → ℝ)
    (hSub : ∀ i, M i ⊆ U) (t : ℝ)
    (hMarginal : ∀ e ∈ U, ∑ i, (if e ∈ M i then p i else 0) = 1/t) :
    (∑ i, p i * (∑ e ∈ M i, g e)) = (∑ e ∈ U, g e)/t := by
  have hScore (i : I) :
      p i * (∑ e ∈ M i, g e) = ∑ e ∈ U, g e * (if e ∈ M i then p i else 0) := by
    have hFilter : U.filter (fun e => e ∈ M i) = M i := by
      ext e
      exact ⟨fun he => (mem_filter.mp he).2,fun he => mem_filter.mpr ⟨hSub i he,he⟩⟩
    rw [← hFilter,mul_sum,sum_filter]
    apply sum_congr rfl
    intro e heU
    by_cases he : e ∈ M i <;> simp [he,heU,mul_comm]
  simp_rw [hScore]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply Eq.trans (sum_congr rfl fun e he => by rw [hMarginal e he])
  simp only [div_eq_mul_inv,one_mul,sum_mul]

/-- Positive mass on the empty and singleton matchings yields a
uniform strict margin in every edge coordinate. This is the
coercivity estimate for the finite exponential-family objective. -/
theorem matching_score_margin {I : Type*} [Fintype I] [Nonempty I]
    (conflict : E → E → Prop) (U : Finset E) (M : I → Finset E) (p : I → ℝ)
    (hMatch : ∀ i, M i ∈ matchings conflict U)
    (hPos : ∀ i, 0 < p i) (hTotal : ∑ i, p i = 1)
    (iEmpty : I) (hEmpty : M iEmpty = ∅)
    (iSingle : ↥U → I) (hSingle : ∀ e : ↥U, M (iSingle e) = {e.val}) (t : ℝ)
    (hMarginal : ∀ e ∈ U, ∑ i, (if e ∈ M i then p i else 0) = 1/t) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ g : E → ℝ, ∃ Q ∈ matchings conflict U,
        ∀ e ∈ U, γ*|g e| ≤ (∑ f ∈ Q, g f)-(∑ f ∈ U, g f)/t := by
  obtain ⟨iMin,_,hiMin⟩ := (univ : Finset I).exists_min_image p univ_nonempty
  refine ⟨p iMin/2,div_pos (hPos iMin) (by norm_num),?_⟩
  intro g
  let score (i : I) := ∑ f ∈ M i, g f
  obtain ⟨j,_,hj⟩ := (univ : Finset I).exists_max_image score univ_nonempty
  let b := score j
  let μ := (∑ f ∈ U, g f)/t
  have hAvg : (∑ i, p i * score i) = μ :=
    average_matching_score U M p g (fun i => (mem_matchings.mp (hMatch i)).1) t hMarginal
  have hSum : (∑ i, p i * (b-score i)) = b-μ := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hTotal,one_mul,hAvg]
  have hGap (i : I) : p iMin * (b-score i) ≤ b-μ := by
    have h : 0 ≤ b-score i := sub_nonneg.mpr (hj i (mem_univ i))
    have hTerm := single_le_sum (s := (univ : Finset I))
      (f := fun i => p i*(b-score i))
      (fun i _ => mul_nonneg (hPos i).le (sub_nonneg.mpr (hj i (mem_univ i)))) (mem_univ i)
    rw [hSum] at hTerm
    exact (mul_le_mul_of_nonneg_right (hiMin i (mem_univ i)) h).trans hTerm
  refine ⟨M j,hMatch j,?_⟩
  intro e he
  have h₀ : score iEmpty = 0 := by simp [score,hEmpty]
  have h₁ : score (iSingle ⟨e,he⟩) = g e := by simp [score,hSingle]
  have hb : 0 ≤ b := by
    have h := hj iEmpty (mem_univ iEmpty)
    rwa [h₀] at h
  have hb' : g e ≤ b := by
    have h := hj (iSingle ⟨e,he⟩) (mem_univ _)
    rwa [h₁] at h
  have hAbs : |g e| ≤ b+(b-g e) := by
    apply abs_le.mpr
    constructor <;> linarith only [hb,hb']
  have hPay := mul_le_mul_of_nonneg_left hAbs (hPos iMin).le
  have hE := hGap iEmpty
  have hS := hGap (iSingle ⟨e,he⟩)
  rw [h₀] at hE
  rw [h₁] at hS
  change p iMin/2*|g e| ≤ b-μ
  nlinarith only [hPay,hE,hS]

end OverfullWork.Kahn
