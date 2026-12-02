module

public import OverfullWork.KahnFullPalettePosterior

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u

private theorem remoteFrom_of_near (G : SimpleGraph V) (v z : V) (S : Finset G.edgeSet)
    (s r : ℕ) (hz : G.edist v z < (s : ℕ∞)) (h : RemoteFrom G v (s+r) S) :
    RemoteFrom G z r S := by
  intro f hf w hw
  by_contra! hzw
  have hlt : G.edist v z + G.edist z w < ((s+r : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact ENat.add_lt_add_of_lt_of_le (ne_of_lt (hzw.trans (by simp))) hz hzw.le
  exact (not_lt_of_ge (h f hf w hw)) (G.edist_triangle.trans_lt hlt)

private theorem exp_window_transfer {ξ p q : ℝ}
    (hp : Real.exp (-ξ) ≤ p ∧ p ≤ Real.exp ξ)
    (hpq : p ≤ Real.exp ξ*q ∧ q ≤ Real.exp ξ*p) :
    Real.exp (-(2*ξ)) ≤ q ∧ q ≤ Real.exp (2*ξ) := by
  constructor
  · have h := hp.1.trans hpq.1
    have h' : Real.exp (-ξ) / Real.exp ξ ≤ q := (div_le_iff₀ (Real.exp_pos ξ)).mpr
      (by simpa [mul_comm] using h)
    rwa [← Real.exp_sub, show -ξ-ξ = -(2*ξ) by ring] at h'
  · calc
      q ≤ Real.exp ξ*p := hpq.2
      _ ≤ Real.exp ξ*Real.exp ξ := mul_le_mul_of_nonneg_left hp.2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, two_mul]

/-- Equation (50) under distant sample and assignment specifications and survival
of the queried edge. The radius and tolerances are fixed before the host. -/
theorem remoteSurvivingStatisticMean_near_one (K θ : ℝ) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r R₀ : ℕ, r+2 ≤ R₀ ∧
    ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V)
      (S : Finset G.edgeSet) (R : Finset ↥S) (n : ℕ) (Q : Finset (Fin n))
      (U F : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
      (e : G.edgeSet) (v : V) (_hv : v ∈ e.val) (t : ↥S → Option (Fin n)) (D : ℝ),
      D₀ < D → (∀ z, residualDegree G S z ≤ D) → (∀ c, U c ⊆ S) →
      (∀ c f, 0 ≤ a c f) → (∀ c f, f ∈ U c → 0 < a c f ∧ a c f ≤ K/D) →
      (∀ f ∈ S, let p := ∑ c, marginal (edgeConflict G) (a c) (U c) f
        Real.exp (-ξ) ≤ p ∧ p ≤ Real.exp ξ) →
      e ∈ S → (∀ c, c ∈ Q ↔ e ∈ U c) →
      (∀ z ∈ e.val, RemoteFrom G z R₀ (remoteEdges G S R)) →
      (∀ c, F c ⊆ remoteEdges G S R) →
      (∀ c, F c ∈ matchings (edgeConflict G) (U c \ (remoteEdges G S R \ F c))) →
      (∀ c, 0 < weight (a c) (F c)) →
      (∏ d ∈ R, uniformAssignmentMass (univ.filter fun c => d.val ∈ F c) (t d)) ≠ 0 →
      let μ := remoteSurvivingStatisticMean G S R Q U F a r e v t id
      Real.exp (-θ) ≤ μ ∧ μ ≤ Real.exp θ := by
  let ζ := θ/4
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨η,hη,D₀,hD₀,r₆,hColor⟩ := simple_fullUniform_expected_marginal.{u,0} K ζ hK hζ
  let ξ := min (η/3) (θ/8)
  have hξ : 0 < ξ := lt_min (by positivity) (by positivity)
  have hξη : 2*ξ < η := by have := min_le_left (η/3) (θ/8); dsimp [ξ]; linarith
  have hBudget : ζ+ζ+2*ξ ≤ θ := by
    have := min_le_right (η/3) (θ/8)
    dsimp [ζ,ξ]
    linarith
  obtain ⟨r,hr⟩ := exists_spatial_mixing_radius K ζ hK hζ
  obtain ⟨rₘ,hMix⟩ := remote_static_round_marginalMass_comparison.{u} K ξ hK hξ
  let R₀ := max (r+2) ((r₆+2)+(rₘ+2))
  refine ⟨ξ,hξ,D₀,hD₀,r,R₀,le_max_left ..,?_⟩
  intro V _ G S R n Q U F a e v hv t D hD hDegree hU ha haCap hOrig he hQ hRemote hSub hF hWeight hTie μ
  let B := fun c => remoteEdges G S R \ F c
  let W := fun c => residual (edgeConflict G) (U c \ B c) (F c)
  have hWU (c : Fin n) : W c ⊆ U c := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have hRemoteMono (z : V) (s : ℕ) (hs : s ≤ R₀) (hz : z ∈ e.val) :
      RemoteFrom G z s (remoteEdges G S R) :=
    fun f hf w hw => (show (s : ℕ∞) ≤ (R₀ : ℕ∞) by exact_mod_cast hs).trans (hRemote z hz f hf w hw)
  have hCap (c : Fin n) : IncidentActivityBound G (a c) (U c) K := by
    apply incidentActivityBound_of_round_caps G (a c) (U c) K D hK.le (hD₀.trans hD)
      (fun f hf => (haCap c f hf).2)
    exact fun z => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hU c)))).trans (hDegree z)
  have hMem (c : Fin n) : e ∈ W c ↔ e ∈ U c :=
    mem_residual_iff_of_remote G (U c) (F c) (B c) e v hv
      (fun f hf z hz => hRemoteMono v 2 ((show 2 ≤ r+2 by omega).trans (le_max_left ..)) hv f
        (union_subset (hSub c) sdiff_subset hf) z hz)
  have hLocal (f : G.edgeSet) (hf : f ∈ S)
      (hNear : ∃ x ∈ e.val, ∃ z ∈ f.val, G.edist x z < ((r₆+1 : ℕ) : ℕ∞)) :
      let q := ∑ c, marginal (edgeConflict G) (a c) (W c) f
      Real.exp (-(2*ξ)) ≤ q ∧ q ≤ Real.exp (2*ξ) := by
    obtain ⟨x,hx,z,hz,hxz⟩ := hNear
    apply exp_window_transfer (hOrig f hf)
    apply hMix V n G U F B a f ha hCap
    intro c y hy
    have h := remoteFrom_of_near G x y (remoteEdges G S R) (r₆+2) (rₘ+2)
      (endpoints_close G x z (r₆+1) f hz hxz y hy)
      (hRemoteMono x _ (le_max_right ..) hx)
    exact fun g hg w hw => h g (union_subset (hSub c) sdiff_subset hg) w hw
  have hEach (c : Fin n) (hc : c ∈ Q) :=
    hColor V (Fin n) G S W a c e D hD (fun j => (hWU j).trans (hU j))
      (fun j f hf => haCap j f (hWU j hf)) hDegree ((hMem c).mpr ((hQ c).mp hc))
      (fun f hf hn => by
        obtain ⟨hl,hu⟩ := hLocal f (hU c (hWU c hf)) hn
        exact ⟨(Real.exp_lt_exp.mpr (by linarith [hξη])).trans_le hl,
          hu.trans_lt (Real.exp_lt_exp.mpr hξη)⟩)
  have hNearE : ∃ x ∈ e.val, ∃ z ∈ e.val, G.edist x z < ((r₆+1 : ℕ) : ℕ∞) :=
    ⟨v,hv,v,hv,by simp⟩
  obtain ⟨hpL,hpU⟩ := hLocal e he hNearE
  have hEstimate := uniformTruncatedMean_from_full_means G S W a Q K ζ ζ hK.le ha
    (fun c _ => incidentActivityBound_mono G (a c) (ha c) (U c) (W c) K (hCap c) (hWU c))
    r e v hv (fun c => (hQ c).trans (hMem c).symm) hr
    (fun c hc => ⟨(hEach c hc).1.le,(hEach c hc).2.le⟩)
  have hEq := conditioned_edge_statistic_eq_residual_round G S R Q U F a ha r e v hv
    (fun z => hRemoteMono z _ (le_max_left ..)) hSub hF hWeight t hTie id
  change μ = _ at hEq
  obtain ⟨hLo,hHi⟩ := hEstimate
  rw [hEq]
  constructor
  · calc
      _ ≤ Real.exp (-(ζ+ζ+2*ξ)) := Real.exp_le_exp.mpr (by linarith [hBudget])
      _ = Real.exp (-(ζ+ζ))*Real.exp (-(2*ξ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpL (Real.exp_pos _).le).trans hLo
  · calc
      _ ≤ Real.exp (ζ+ζ)*_ := hHi
      _ ≤ Real.exp (ζ+ζ)*Real.exp (2*ξ) := mul_le_mul_of_nonneg_left hpU (Real.exp_pos _).le
      _ = Real.exp (ζ+ζ+2*ξ) := (Real.exp_add ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr hBudget

private theorem remoteSurvivingStatisticMean_mono
    [DecidableEq V] (G : SimpleGraph V) (S : Finset G.edgeSet)
    (R : Finset ↥S) {n : ℕ} (Q : Finset (Fin n))
    (U F : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
    (ha : ∀ j f, 0 ≤ a j f) (r : ℕ) (e : G.edgeSet) (v : V)
    (t : ↥S → Option (Fin n)) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    remoteSurvivingStatisticMean G S R Q U F a r e v t f ≤
      remoteSurvivingStatisticMean G S R Q U F a r e v t g := by
  unfold remoteSurvivingStatisticMean
  dsimp only
  have hWeight (j : Fin n) (M : Finset G.edgeSet) : 0 ≤ weight (a j) M :=
    prod_nonneg fun d _ => ha j d
  have hAssign (P : Finset (Fin n)) (c : Option (Fin n)) : 0 ≤ uniformAssignmentMass P c := by
    cases c <;> simp only [uniformAssignmentMass] <;> split <;> positivity
  apply div_le_div_of_nonneg_right
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg
        (prod_nonneg fun j _ => hWeight j _) (prod_nonneg fun d _ => hAssign _ _))
    · exact le_rfl
  · refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    split
    · exact mul_nonneg (prod_nonneg fun j _ => hWeight j _) (prod_nonneg fun d _ => hAssign _ _)
    · exact le_rfl

private theorem abs_sub_one_of_exp_window {β μ : ℝ} (hβ : 0 < β)
    (h : Real.exp (-Real.log (1+β)) ≤ μ ∧ μ ≤ Real.exp (Real.log (1+β))) :
    |μ-1| ≤ β := by
  have hp : 0 < 1+β := by positivity
  rw [Real.exp_neg, Real.exp_log hp] at h
  have hl : 1-β ≤ (1+β)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg β]
  rw [abs_le]
  exact ⟨by linarith [hl.trans h.1], by linarith [h.2]⟩

/-- Exponential bound for the deviation of the truncated edge statistic
from one. The truncation radius, remote radius, and degree threshold are
independent of the host and of the fixed remote pattern. -/
theorem remoteSurvivingStatistic_bad_event (K L β : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (hβ : 0 < β) (hβ₂ : β ≤ 2) :
    ∃ ξ > (0:ℝ), ∃ D₀ > (0:ℝ), ∃ r R₀ : ℕ, r+2 ≤ R₀ ∧
    ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V)
      (S : Finset G.edgeSet) (R : Finset ↥S) (n m : ℕ)
      (U F : Fin n → Finset G.edgeSet) (a : Fin n → G.edgeSet → ℝ)
      (e : G.edgeSet) (v : V) (_hv : v ∈ e.val) (t : ↥S → Option (Fin n)) (D : ℝ),
      D₀ < D → (∀ z, residualDegree G S z ≤ D) → (m : ℝ) ≤ L*D →
      (∀ c, U c ⊆ S) → (∀ c f, 0 ≤ a c f ∧ a c f ≤ K/D) →
      (∀ c f, f ∈ U c → 0 < a c f) →
      (∀ f ∈ S, let p := ∑ c, marginal (edgeConflict G) (a c) (U c) f
        Real.exp (-ξ) ≤ p ∧ p ≤ Real.exp ξ) →
      e ∈ S → (∀ c : Fin n, c.val < m ↔ e ∈ U c) →
      (∀ z ∈ e.val, RemoteFrom G z R₀ (remoteEdges G S R)) →
      (∀ c, F c ⊆ remoteEdges G S R) →
      (∀ c, F c ∈ matchings (edgeConflict G) (U c \ (remoteEdges G S R \ F c))) →
      (∀ c, 0 < weight (a c) (F c)) →
      (∏ d ∈ R, uniformAssignmentMass (univ.filter fun c => d.val ∈ F c) (t d)) ≠ 0 →
      let Q := univ.filter (fun c : Fin n => c.val < m)
      let C := priorityRoundMomentConstant K L ((1+K)^2*Real.exp ξ) r
      remoteSurvivingStatisticMean G S R Q U F a r e v t
        (fun x => if 2*β ≤ |x-1| then 1 else 0) ≤ 2*Real.exp (-β^2*D/(4*C)) := by
  have hlog : 0 < Real.log (1+β) := Real.log_pos (by linarith)
  obtain ⟨ξ,hξ,D₀,hD₀,r,R₀,hR,hMean⟩ :=
    remoteSurvivingStatisticMean_near_one.{u} K (Real.log (1+β)) hK hlog
  refine ⟨ξ,hξ,D₀,hD₀,r,R₀,hR,?_⟩
  intro V _ G S R n m U F a e v hv t D hD hDeg hm hU ha hPos hOrig he hAvail hRemote hSub hF hWeight hTie Q C
  let μ := remoteSurvivingStatisticMean G S R Q U F a r e v t id
  have hQ (c : Fin n) : c ∈ Q ↔ e ∈ U c := by simpa [Q] using hAvail c
  have hμ : |μ-1| ≤ β :=
    abs_sub_one_of_exp_window hβ (hMean V G S R n Q U F a e v hv t D hD hDeg hU
      (fun c f => (ha c f).1) (fun c f hf => ⟨hPos c f hf,(ha c f).2⟩)
      hOrig he hQ hRemote hSub hF hWeight hTie)
  have hFar (z : V) (hz : z ∈ e.val) : RemoteFrom G z (r+2) (remoteEdges G S R) :=
    fun f hf w hw => (show ((r+2 : ℕ) : ℕ∞) ≤ (R₀ : ℕ∞) by exact_mod_cast hR).trans
      (hRemote z hz f hf w hw)
  have hUpper (f : G.edgeSet) :
      (∑ c, marginal (edgeConflict G) (a c) (U c) f) ≤ Real.exp ξ := by
    by_cases hf : f ∈ S
    · exact (hOrig f hf).2
    · have hzero (c : Fin n) : marginal (edgeConflict G) (a c) (U c) f = 0 :=
        marginal_zero_absent _ _ _ fun h => hf (hU c h)
      simp [hzero, (Real.exp_pos ξ).le]
  apply le_trans (remoteSurvivingStatisticMean_mono G S R Q U F a
    (fun c f => (ha c f).1) r e v t (g := fun x => if β ≤ |x-μ| then 1 else 0) ?_)
    (remoteSurvivingStatistic_tail G S R U F a r m e v hv K L (Real.exp ξ) D
      hK hL (Real.exp_pos _).le (hD₀.trans hD) hDeg hm hU ha hUpper
      (fun c => (hAvail c).mp) hFar hSub hF hWeight t hTie β hβ.le hβ₂)
  intro x
  by_cases hx : 2*β ≤ |x-1|
  · have htri : |x-1| ≤ |x-μ|+|μ-1| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (x-μ) (μ-1)
    have hx' : β ≤ |x-μ| := by linarith
    simp [hx,hx']
  · simp only [ite_eq_right hx]
    split <;> norm_num

end OverfullWork.Kahn
