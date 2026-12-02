module

public import OverfullWork.KahnRoundExtraction

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u

private theorem degree_tolerances (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ η > 0, ∃ ℓ > 0, ℓ ≤ 4*Real.exp (2*η) ∧
      Real.exp (-Real.exp (-2*η))+ℓ ≤ ((1+ζ)/(1+ζ/2))*Real.exp (-1) := by
  let target := ((1+ζ)/(1+ζ/2))*Real.exp (-1)
  have htarget : Real.exp (-1) < target := by
    change Real.exp (-1) < ((1+ζ)/(1+ζ/2))*Real.exp (-1)
    have h : 1 < (1+ζ)/(1+ζ/2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    simpa only [one_mul] using mul_lt_mul_of_pos_right h (Real.exp_pos (-1))
  let f (x : ℝ) := Real.exp (-Real.exp (-2*x))
  have hf : Continuous f := by fun_prop
  have hzero : f 0 < target := by simpa [f] using htarget
  have hball := (Metric.isOpen_iff.mp (isOpen_lt hf continuous_const)) 0 hzero
  obtain ⟨δ,hδ,hδball⟩ := hball
  let η := δ/2
  have hη : 0 < η := half_pos hδ
  have hηball : η ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη]
    dsimp [η]
    linarith
  have ht : f η < target := hδball hηball
  let ℓ := min ((target-f η)/2) 1
  have hℓ : 0 < ℓ := lt_min (by linarith) zero_lt_one
  have hℓ₁ : ℓ ≤ 1 := min_le_right ..
  have hExp : 1 ≤ Real.exp (2*η) := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨η,hη,ℓ,hℓ,by linarith,?_⟩
  have hgap : ℓ ≤ (target - f η)/2 := min_le_left ..
  exact (show f η+ℓ ≤ target by linarith)

private theorem marginal_tolerances (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ β > 0, β ≤ 1/2 ∧ ∀ x : ℝ, |x-1| < 4*β →
      Real.exp (-ζ) < x ∧ x < Real.exp ζ := by
  have h₁ : 0 < 1-Real.exp (-ζ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hζ))
  have h₂ : 0 < Real.exp ζ-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hζ)
  let β := min (1/4) ((min (1-Real.exp (-ζ)) (Real.exp ζ-1))/8)
  have hβ : 0 < β := lt_min (by norm_num) (div_pos (lt_min h₁ h₂) (by norm_num))
  have hβ₁ : β ≤ 1/4 := min_le_left ..
  refine ⟨β,hβ,by linarith,?_⟩
  intro x hx
  have hβ₂ : β ≤ min (1-Real.exp (-ζ)) (Real.exp ζ-1)/8 := min_le_right ..
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  exact ⟨by linarith [min_le_left (1-Real.exp (-ζ)) (Real.exp ζ-1)],
    by linarith [min_le_right (1-Real.exp (-ζ)) (Real.exp ζ-1)]⟩

/-- The multiplicative form of the legal round for a finite indexed palette.
The bounds on ambient degree and list size are explicit. -/
theorem bounded_multiplicative_round (K L A ζ : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (hA : 0 ≤ A) (hζ : 0 < ζ) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ),
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (n : ℕ)
      (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset G.edgeSet) (list : G.edgeSet → Finset (Fin n))
      (a : Fin n → G.edgeSet → ℝ) (D : ℝ) (B : ℕ),
      D₀ < D → (B : ℝ) ≤ A*D → (∀ v, G.degree v ≤ B) →
      (∀ v, residualDegree G S v ≤ D) →
      (∀ f ∈ S, ((list f).card : ℝ) ≤ L*D) →
      (∀ j f, f ∈ S → j ∈ list f → 0 < a j f ∧ a j f ≤ K/D) →
      (∀ f ∈ S, Real.exp (-ξ) < marginalMass G S list a f ∧
        marginalMass G S list a f < Real.exp ξ) →
      ∃ F : Fin n → Finset G.edgeSet,
        (∀ j, F j ∈ matchings (edgeConflict G) (S.filter fun f => j ∈ list f)) ∧
        let S' := edgesAfterRound S F
        let L' := listsAfterRound (edgeConflict G) list F
        (∀ v, residualDegree G S' v ≤ ((1+ζ)/(1+ξ))*Real.exp (-1)*D) ∧
        ∀ f ∈ S', Real.exp (-ζ) < marginalMass G S' L' a f ∧ marginalMass G S' L' a f < Real.exp ζ := by
  obtain ⟨η,hη,ℓ,hℓ,hℓ₂,hDegree⟩ := degree_tolerances ζ hζ
  obtain ⟨β,hβ,hβ₂,hMarginal⟩ := marginal_tolerances ζ hζ
  obtain ⟨ξ₀,hξ₀,D₀,hD₀,hRound⟩ := legal_matching_round.{u} K L A η β ℓ hK hL hA hη hβ hβ₂ hℓ hℓ₂
  let ξ := min ξ₀ (ζ/2)
  have hξ : 0 < ξ := lt_min hξ₀ (half_pos hζ)
  refine ⟨ξ,hξ,D₀,hD₀,?_⟩
  intro V _ _ n G _ S list a D B hD hB hG hDeg hList ha hMass
  have hDpos := hD₀.trans hD
  let U := fun j => S.filter fun f => j ∈ list f
  let a' := fun j => paddedActivity G (U j) (a j) (K/D)
  have hEq (j : Fin n) (f : G.edgeSet) (hf : f ∈ U j) : a' j f = a j f := by
    simp only [a',paddedActivity,ite_eq_left hf]
  have hAct (j : Fin n) (f : G.edgeSet) (hf : f ∈ U j) :
      0 < a j f ∧ a j f ≤ K/D := ha j f (mem_filter.mp hf).1 (mem_filter.mp hf).2
  have hApos (j : Fin n) (f : G.edgeSet) : 0 < a' j f :=
    paddedActivity_pos G (U j) (a j) (K/D) (div_pos hK hDpos) (fun f hf => (hAct j f hf).1) f
  have hCap (j : Fin n) (f : G.edgeSet) : 0 ≤ a' j f ∧ a' j f ≤ K/D := by
    refine ⟨(hApos j f).le,?_⟩
    by_cases hf : f ∈ U j
    · rw [hEq j f hf]
      exact (hAct j f hf).2
    · simp only [a',paddedActivity,ite_eq_right hf,le_rfl]
  have hMassEq (T : Finset G.edgeSet) (A' : G.edgeSet → Finset (Fin n))
      (hTS : T ⊆ S) (hLists : ∀ f, A' f ⊆ list f) (f : G.edgeSet) :
      marginalMass G T A' a' f = marginalMass G T A' a f := by
    unfold marginalMass
    apply sum_congr rfl
    intro j _
    apply marginal_congr_support _ f
    intro e he
    exact hEq j e (mem_filter.mpr ⟨hTS (mem_filter.mp he).1,hLists e (mem_filter.mp he).2⟩)
  have hMass' (f : G.edgeSet) (hf : f ∈ S) :
      Real.exp (-ξ₀) ≤ marginalMass G S list a' f ∧ marginalMass G S list a' f ≤ Real.exp ξ₀ := by
    rw [hMassEq S list Subset.rfl (fun _ => Subset.rfl)]
    exact ⟨(Real.exp_le_exp.mpr (neg_le_neg (min_le_left ..))).trans (hMass f hf).1.le,
      (hMass f hf).2.le.trans (Real.exp_le_exp.mpr (min_le_left ..))⟩
  obtain ⟨F,hF,_,hAfter,hMarg⟩ := hRound V n G S list a' D B hD hB (fun v => by
      convert hG v using 1
      unfold SimpleGraph.degree
      congr 1
      ext z
      simp only [mem_neighborFinset]) hDeg hList hCap (fun j f _ _ => hApos j f) hMass'
  refine ⟨F,hF,?_⟩
  constructor
  · intro v
    apply (hAfter v).le.trans
    have hBase : Real.exp (-Real.exp (-2*η))*residualDegree G S v + ℓ*D ≤
        (Real.exp (-Real.exp (-2*η))+ℓ)*D := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hDeg v) (Real.exp_pos _).le) le_rfl
    apply hBase.trans
    apply (mul_le_mul_of_nonneg_right hDegree hDpos.le).trans
    have hRatio : (1+ζ)/(1+ζ/2) ≤ (1+ζ)/(1+ξ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add le_rfl (min_le_right ..))
    gcongr
  · intro f hf
    have h := hMarginal _ (hMarg f hf)
    have hSub (e : G.edgeSet) : listsAfterRound (edgeConflict G) list F e ⊆ list e := by
      intro j hj
      simp only [listsAfterRound,mem_filter] at hj
      exact hj.1
    rw [hMassEq (edgesAfterRound S F) (listsAfterRound (edgeConflict G) list F)
      sdiff_subset hSub f] at h
    exact h

end OverfullWork.Kahn
