module

public import OverfullWork.KahnInitialMatchingLaw
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

private noncomputable def centredScore (U : Finset E) (t : ℝ) (x : E → ℝ) (M : Finset E) : ℝ :=
  (∑ e ∈ M, x e) - (∑ e ∈ U, x e)/t

private noncomputable def objective (conflict : E → E → Prop) (U : Finset E) (t : ℝ) (x : E → ℝ) : ℝ :=
  ∑ M ∈ matchings conflict U, Real.exp (centredScore U t x M)

private theorem objective_attains_minimum (conflict : E → E → Prop) (U : Finset E) (t γ : ℝ)
    (hγ : 0 < γ)
    (hMargin : ∀ x : E → ℝ, ∃ Q ∈ matchings conflict U,
      ∀ e ∈ U, γ*|x e| ≤ centredScore U t x Q) :
    ∃ x : E → ℝ, ∀ y, objective conflict U t x ≤ objective conflict U t y := by
  have hCont : Continuous (objective (E := E) conflict U t) := by
    unfold objective centredScore
    fun_prop
  let radius := max (objective (E := E) conflict U t 0) 0 / γ + 1
  have hRadius : 0 < radius := by dsimp [radius]; positivity
  let box : Set (E → ℝ) := Set.Icc (fun _ => -radius) (fun _ => radius)
  have hBox : IsCompact box := isCompact_Icc
  have hZero : (0 : E → ℝ) ∈ box := by
    change (∀ e, -radius ≤ (0:ℝ)) ∧ (∀ e, (0:ℝ) ≤ radius)
    exact ⟨fun _ => by linarith only [hRadius],fun _ => hRadius.le⟩
  obtain ⟨x,hx,hMin⟩ := hBox.exists_isMinOn ⟨0,hZero⟩ hCont.continuousOn
  suffices h : ∀ y : E → ℝ, (∀ e ∉ U, y e = 0) →
      objective conflict U t x ≤ objective conflict U t y by
    refine ⟨x,fun y => ?_⟩
    let y' (e : E) := if e ∈ U then y e else 0
    have hSame : objective conflict U t y' = objective conflict U t y := by
      apply sum_congr rfl
      intro Q hQ
      have hQu := (mem_matchings.mp hQ).1
      have hEq (W : Finset E) (hSub : W ⊆ U) : (∑ e ∈ W, y' e) = ∑ e ∈ W, y e :=
        sum_congr rfl fun e he => ite_eq_left (hSub he)
      unfold centredScore
      rw [hEq Q hQu,hEq U Subset.rfl]
    rw [← hSame]
    exact h y' (fun e he => ite_eq_right he)
  intro y hyZero
  by_cases hy : y ∈ box
  · exact hMin hy
  · have hOutside : ∃ e ∈ U, radius < |y e| := by
      by_contra! h
      apply hy
      have hAll (e : E) : |y e| ≤ radius := by
        by_cases he : e ∈ U
        · exact h e he
        · simpa only [hyZero e he,abs_zero] using hRadius.le
      exact ⟨fun e => (abs_le.mp (hAll e)).1,fun e => (abs_le.mp (hAll e)).2⟩
    obtain ⟨e,heU,he⟩ := hOutside
    obtain ⟨Q,hQ,hQMargin⟩ := hMargin y
    have hLower := (mul_lt_mul_of_pos_left he hγ).trans_le (hQMargin e heU)
    have hObjective : Real.exp (centredScore U t y Q) ≤ objective conflict U t y :=
      single_le_sum (s := matchings conflict U) (fun _ _ => (Real.exp_pos _).le) hQ
    have hPay : objective (E := E) conflict U t 0 ≤ γ*radius := by
      have h := le_max_left (objective (E := E) conflict U t 0) 0
      dsimp only [radius]
      rw [mul_add,mul_div_cancel₀ _ hγ.ne',mul_one]
      linarith only [h,hγ]
    have hLarge := Real.add_one_le_exp (centredScore U t y Q)
    exact (hMin hZero).trans (by linarith only [hPay,hLower,hLarge,hObjective])

omit [Fintype E] in
private theorem matching_score_shift (U : Finset E) (t : ℝ) (x : E → ℝ) (M : Finset E) (e : E) (heU : e ∈ U) (s : ℝ) :
    centredScore U t (fun f => x f + if f = e then s else 0) M =
      centredScore U t x M + s*((if e ∈ M then 1 else 0)-1/t) := by
  unfold centredScore
  simp only [sum_add_distrib,Finset.sum_ite_eq',heU,ite_true]
  by_cases he : e ∈ M <;> simp only [he,ite_true,ite_false] <;> ring

/-- The existence direction of Kahn's Theorem 2.1 for a uniform
marginal vector witnessed by a positive lottery that includes the
empty and singleton matchings. -/
theorem exists_hard_core_activities_of_matching_law {I : Type*} [Fintype I]
    (conflict : E → E → Prop) (U : Finset E) (M : I → Finset E) (p : I → ℝ)
    (hMatch : ∀ i, M i ∈ matchings conflict U)
    (hPos : ∀ i, 0 < p i) (hTotal : ∑ i, p i = 1)
    (iEmpty : I) (hEmpty : M iEmpty = ∅)
    (iSingle : ↥U → I) (hSingle : ∀ e : ↥U, M (iSingle e) = {e.val}) (t : ℝ)
    (hMarginal : ∀ e ∈ U, ∑ i, (if e ∈ M i then p i else 0) = 1/t) :
    ∃ activity : E → ℝ, (∀ e, 0 < activity e) ∧
      ∀ e ∈ U, marginal conflict activity U e = 1/t := by
  let _ : Nonempty I := ⟨iEmpty⟩
  obtain ⟨γ,hγ,hMargin⟩ := matching_score_margin conflict U M p hMatch hPos hTotal
    iEmpty hEmpty iSingle hSingle t hMarginal
  obtain ⟨x,hx⟩ := objective_attains_minimum conflict U t γ hγ hMargin
  let activity (e : E) := Real.exp (x e)
  refine ⟨activity,fun e => Real.exp_pos _,?_⟩
  intro e heU
  let slope (M : Finset E) : ℝ := (if e ∈ M then 1 else 0)-1/t
  let f (s : ℝ) := ∑ M ∈ matchings conflict U,
    Real.exp (centredScore U t x M + s*slope M)
  have hMin : IsMinOn f Set.univ 0 := by
    intro s _
    change f 0 ≤ f s
    have h := hx (fun g => x g + if g = e then s else 0)
    simpa only [objective,matching_score_shift U t x _ e heU,f,slope,zero_mul,add_zero] using h
  have hDeriv : HasDerivAt f
      (∑ M ∈ matchings conflict U, Real.exp (centredScore U t x M)*slope M) 0 := by
    have hEach (M : Finset E) : HasDerivAt
        (fun s : ℝ => Real.exp (centredScore U t x M+s*slope M))
        (Real.exp (centredScore U t x M)*slope M) 0 := by
      have hA : HasDerivAt (fun s : ℝ => centredScore U t x M+s*slope M) (slope M) 0 :=
        by
        simpa only [id_eq,one_mul] using
          (((hasDerivAt_id (0:ℝ)).mul_const (slope M)).const_add (centredScore U t x M))
      simpa only [zero_mul,add_zero] using hA.exp
    simpa only [f,Finset.sum_fn] using
      (HasDerivAt.sum (u := matchings conflict U) (fun M _ => hEach M))
  have hZero := hMin.isLocalMin (by simp) |>.hasDerivAt_eq_zero hDeriv
  let μ := (∑ e ∈ U, x e)/t
  have hExp (M : Finset E) : Real.exp (centredScore U t x M) = Real.exp (-μ)*weight activity M := by
    unfold centredScore weight
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_sum,mul_comm]
  simp_rw [hExp,mul_assoc,← mul_sum] at hZero
  have hSum : (∑ M ∈ matchings conflict U, weight activity M*slope M) = 0 :=
    (mul_eq_zero.mp hZero).resolve_left (Real.exp_ne_zero _)
  simp only [slope,mul_sub,sum_sub_distrib,← sum_mul] at hSum
  have hFilter : (∑ M ∈ matchings conflict U, weight activity M*(if e ∈ M then 1 else 0)) =
      ∑ M ∈ (matchings conflict U).filter (fun M => e ∈ M), weight activity M := by
    simp only [sum_filter]
    apply sum_congr rfl
    intro M _
    by_cases he : e ∈ M <;> simp [he]
  rw [hFilter] at hSum
  apply (div_eq_iff (partition_pos conflict activity U (fun _ => (Real.exp_pos _).le)).ne').mpr
  unfold partition
  linarith only [hSum]

/-- For a simple host, initialize the hard-core law of each list
color with the prescribed uniform marginals. The same activities
give total marginal mass one at every edge with a list of size `t`. -/
theorem exists_initial_hard_core_activities_for_simple_lists
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C) (t : ℕ)
    (ht : G.maxDegree+1 < t) (hSize : ∀ e, (L e).card = t) :
    let conflict := fun e f : G.edgeSet => ∃ v : V, v ∈ e.val ∧ v ∈ f.val
    let U := fun c : C => univ.filter (fun e : G.edgeSet => c ∈ L e)
    ∃ activity : C → G.edgeSet → ℝ, (∀ c e, 0 < activity c e) ∧
      (∀ e c, c ∈ L e → marginal conflict (activity c) (U c) e = 1/(t:ℝ)) ∧
      ∀ e, ∑ c ∈ L e, marginal conflict (activity c) (U c) e = 1 := by
  intro conflict U
  have hReal : (G.maxDegree:ℝ)+1 < t := by exact_mod_cast ht
  have hOne (c : C) : ∃ activity : G.edgeSet → ℝ, (∀ e, 0 < activity e) ∧
      ∀ e ∈ U c, marginal conflict activity (U c) e = 1/(t:ℝ) := by
    obtain ⟨M,p,hM,hp,hTotal,hEmpty,hSingle,hMarginal⟩ :=
      exists_initial_simple_matching_law G (U c) t hReal
    exact exists_hard_core_activities_of_matching_law conflict (U c) M p hM hp hTotal
      none hEmpty (fun e => some (.inr e)) hSingle t hMarginal
  choose activity hAct hMarginal using hOne
  have hPer (e : G.edgeSet) (c : C) (hc : c ∈ L e) :
      marginal conflict (activity c) (U c) e = 1/(t:ℝ) :=
    hMarginal c e (mem_filter.mpr ⟨mem_univ _,hc⟩)
  refine ⟨activity,hAct,hPer,?_⟩
  intro e
  calc
    _ = ∑ _ ∈ L e, 1/(t:ℝ) := sum_congr rfl (hPer e)
    _ = 1 := by
      simp only [sum_const,nsmul_eq_mul,hSize]
      have hT : (0:ℝ) < t := lt_of_le_of_lt (by positivity) hReal
      exact mul_one_div_cancel hT.ne'

end OverfullWork.Kahn
