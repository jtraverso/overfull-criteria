module

public import OverfullWork.KahnBoundedIteration
public import OverfullWork.KahnKayllUniform
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace OverfullWork.Kahn

open Finset SimpleGraph
open scoped Classical

universe u w

/-- The joint endpoint avoidance estimate needed from Kahn–Kayll.
Only uniform marginals on a subset of a simple host are needed here. -/
def UniformSimpleAvoidance : Prop :=
  ∀ η : ℝ, 0 < η → ∃ q > (0:ℝ),
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : Finset G.edgeSet) (activity : G.edgeSet → ℝ) (t : ℕ),
      (1+η)*((G.maxDegree:ℝ)+1) ≤ (t:ℝ) →
      (∀ e, 0 < activity e) →
      (∀ e ∈ U, marginal (edgeConflict G) activity U e = 1/(t:ℝ)) →
      ∀ e ∈ U, q ≤ partition (edgeConflict G) activity (residual (edgeConflict G) U {e}) /
        partition (edgeConflict G) activity U

/-- The initial avoidance estimate may be restricted to lists
above a constant threshold, since the application is asymptotic. -/
def UniformSimpleAvoidanceAbove : Prop :=
  ∀ η : ℝ, 0 < η → ∃ q > (0:ℝ), ∃ t₀ : ℕ,
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : Finset G.edgeSet) (activity : G.edgeSet → ℝ) (t : ℕ),
      t₀ ≤ t → (1+η)*((G.maxDegree:ℝ)+1) ≤ (t:ℝ) →
      (∀ e, 0 < activity e) →
      (∀ e ∈ U, marginal (edgeConflict G) activity U e = 1/(t:ℝ)) →
      ∀ e ∈ U, q ≤ partition (edgeConflict G) activity (residual (edgeConflict G) U {e}) /
        partition (edgeConflict G) activity U

private theorem residualDegree_univ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    residualDegree G univ v = G.degree v := by
  unfold residualDegree
  rw [← G.card_incidenceFinset_eq_degree]
  congr 1
  refine card_bij (fun (e : G.edgeSet) _ => e.val) ?_ ?_ ?_
  · intro e he
    exact mem_incidenceFinset.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨hEdge,hV⟩ := mem_incidenceFinset.mp he
    exact ⟨⟨e,hEdge⟩,mem_filter.mpr ⟨mem_univ _,hV⟩,rfl⟩

/-- Chen–Shan Lemma 5.14(2) follows from the restricted joint
avoidance estimate and the stochastic round. This form allows lists
of unequal sizes and gives an integral threshold on maximum degree. -/
theorem asymptotic_simple_list_colouring (hAvoidance : UniformSimpleAvoidance.{u})
    (hRound : SimpleListRound.{u,w}) (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C),
        Δ₀ ≤ G.maxDegree →
        (∀ e, (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ)) →
        ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e := by
  classical
  obtain ⟨q,hq,hJoint⟩ := hAvoidance η hη
  have hK : 0 < 1/q := by positivity
  obtain ⟨T₀,hT₀,hColour⟩ := simple_list_colouring_of_single_round hRound (1/q) hK
  refine ⟨⌈T₀⌉₊,Nat.ceil_pos.mpr hT₀,?_⟩
  intro V C _ _ _ _ G _ L hΔ hLists
  let T : ℝ := G.maxDegree
  have hT : T₀ ≤ T := (Nat.le_ceil T₀).trans (by dsimp [T]; exact_mod_cast hΔ)
  have hTpos := hT₀.trans_le hT
  let t := ⌈(1+η)*(T+1)⌉₊
  have hPalette : (1+η)*(T+1) ≤ (t:ℝ) := Nat.le_ceil _
  have hTOne : 0 < T+1 := by linarith only [hTpos]
  have ht : G.maxDegree+1 < t := by
    have hLt : T+1 < (t:ℝ) :=
      (by nlinarith only [mul_pos hη hTOne] : T+1 < (1+η)*(T+1)).trans_le hPalette
    dsimp [T] at hLt
    exact_mod_cast hLt
  have hSub (e : G.edgeSet) := exists_subset_card_eq (Nat.ceil_le.mpr (hLists e))
  choose A hA hCard using hSub
  obtain ⟨activity,hActivity,hCap,hMass⟩ :=
    exists_initial_simple_list_activities_with_cap G A t ht hCard q hq
      (fun c weights hWeights hMarginals => hJoint V G (univ.filter fun e => c ∈ A e) weights t hPalette hWeights hMarginals)
  have hCompare : 1/(q*(t:ℝ)) ≤ (1/q)/T := by
    rw [div_div]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hq hTpos)
    apply mul_le_mul_of_nonneg_left _ hq.le
    have hLt : T+1 < (t:ℝ) := by dsimp [T]; exact_mod_cast ht
    linarith only [hLt]
  obtain ⟨D,hD⟩ := hColour V C G A activity T hT
    (fun v => by rw [residualDegree_univ]; dsimp [T]; exact_mod_cast G.degree_le_maxDegree v)
    hActivity (fun e c hc => (hCap e c hc).trans hCompare) hMass
  exact ⟨D,fun e => hA e (hD e)⟩

/-- Apply the verified stochastic iteration with initial avoidance above a fixed threshold. -/
theorem asymptotic_simple_list_colouring_of_avoidance_above
    (hAvoidance : UniformSimpleAvoidanceAbove.{u}) (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C),
        Δ₀ ≤ G.maxDegree →
        (∀ e, (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ)) →
        ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e := by
  classical
  obtain ⟨q,hq,t₀,hJoint⟩ := hAvoidance η hη
  have hK : 0 < 1/q := by positivity
  let P := 3+2*η
  obtain ⟨T₀,hT₀,hColour⟩ := simple_list_colouring_of_bounded_lists.{u} (1/q) P hK (by dsimp [P]; positivity)
  let T₁ := max T₀ (t₀ : ℝ)
  have hT₁pos : 0 < T₁ := hT₀.trans_le (le_max_left ..)
  refine ⟨⌈T₁⌉₊,Nat.ceil_pos.mpr hT₁pos,?_⟩
  intro V C _ _ _ _ G _ L hΔ hLists
  let T : ℝ := G.maxDegree
  have hT₁Bound : T₁ ≤ T := (Nat.le_ceil T₁).trans (by dsimp [T]; exact_mod_cast hΔ)
  have hT : T₀ ≤ T := (le_max_left ..).trans hT₁Bound
  have hTpos := hT₀.trans_le hT
  have hT₁ : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast (Nat.ceil_pos.mpr hT₁pos).trans_le hΔ
  let t := ⌈(1+η)*(T+1)⌉₊
  have hPalette : (1+η)*(T+1) ≤ (t:ℝ) := Nat.le_ceil _
  have ht : G.maxDegree+1 < t := by
    have hLt : T+1 < (t:ℝ) :=
      (by nlinarith only [mul_pos hη (by positivity : 0 < T+1)] :
        T+1 < (1+η)*(T+1)).trans_le hPalette
    dsimp [T] at hLt
    exact_mod_cast hLt
  have ht₀ : t₀ ≤ t := by
    have hLt : T+1 < (t:ℝ) := by dsimp [T]; exact_mod_cast ht
    have h := (le_max_right T₀ (t₀:ℝ)).trans hT₁Bound
    exact_mod_cast (show (t₀:ℝ) ≤ (t:ℝ) by linarith)
  have hSize : (t:ℝ) ≤ P*T := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ (1+η)*(T+1) by positivity)).le
    dsimp [P]
    linarith only [h,mul_nonneg (by positivity : 0 ≤ 2+η) (sub_nonneg.mpr hT₁)]
  have hSub (e : G.edgeSet) := exists_subset_card_eq (Nat.ceil_le.mpr (hLists e))
  choose A hA hCard using hSub
  let σ := Fintype.equivFin C
  let A' (e : G.edgeSet) := (A e).map σ.toEmbedding
  have hCard' (e : G.edgeSet) : (A' e).card = t := (card_map _).trans (hCard e)
  obtain ⟨activity,hActivity,hCap,hMass⟩ :=
    exists_initial_simple_list_activities_with_cap G A' t ht hCard' q hq
      (fun c weights hWeights hMarginals =>
        hJoint V G (univ.filter fun e => c ∈ A' e) weights t ht₀ hPalette hWeights hMarginals)
  have hCompare : 1/(q*(t:ℝ)) ≤ (1/q)/T := by
    rw [div_div]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hq hTpos)
    apply mul_le_mul_of_nonneg_left _ hq.le
    have hLt : T+1 < (t:ℝ) := by dsimp [T]; exact_mod_cast ht
    linarith
  obtain ⟨D,hD⟩ := hColour V (Fintype.card C) G A' activity T hT le_rfl
    (fun v => by rw [residualDegree_univ]; dsimp [T]; exact_mod_cast G.degree_le_maxDegree v)
    (fun e => by rw [hCard']; exact hSize)
    (fun e c hc => ⟨hActivity c e,(hCap e c hc).trans hCompare⟩) hMass
  refine ⟨G.lineGraph.recolorOfEquiv σ.symm D,?_⟩
  intro e
  obtain ⟨c,hc,he⟩ := mem_map.mp (hD e)
  have hEq : σ c = D e := he
  change σ.symm (D e) ∈ L e
  rw [← hEq,σ.symm_apply_apply]
  exact hA e hc

theorem asymptotic_simple_list_colouring_of_avoidance
    (hAvoidance : UniformSimpleAvoidance.{u}) (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C),
        Δ₀ ≤ G.maxDegree →
        (∀ e, (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ)) →
        ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e := by
  apply asymptotic_simple_list_colouring_of_avoidance_above
    (show UniformSimpleAvoidanceAbove.{u} from ?_) η hη
  intro ε hε
  obtain ⟨q,hq,hJoint⟩ := hAvoidance ε hε
  exact ⟨q,hq,0,fun V _ _ G _ U a t _ => hJoint V G U a t⟩

/-- Kahn's asymptotic list-edge-coloring theorem in the simple-graph
form needed by Chen–Shan Lemma 5.14(2). -/
theorem asymptotic_simple_list_colouring_verified
    (η : ℝ) (hη : 0 < η) :
    ∃ Δ₀ : ℕ, 0 < Δ₀ ∧
      ∀ (V : Type u) (C : Type w) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (G : SimpleGraph V) [DecidableRel G.Adj] (L : G.edgeSet → Finset C),
        Δ₀ ≤ G.maxDegree →
        (∀ e, (1+η)*((G.maxDegree:ℝ)+1) ≤ ((L e).card:ℝ)) →
        ∃ D : G.lineGraph.Coloring C, ∀ e : G.edgeSet, D e ∈ L e :=
  asymptotic_simple_list_colouring_of_avoidance_above
    uniform_simple_avoidance_for_large_t η hη

end OverfullWork.Kahn
