module

public import OverfullWork.ChenShanBoundaryWeights
public import OverfullWork.ChenShanMarkedVisitCapacity
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- The final boundary is charged to the same vertex moves that
produced the labelled clusters. Within a boundary cluster, a vertex
present before the transfer is already in the original base cluster. -/
theorem labelled_boundary_subset_of_arrivals {V K L T : Type*}
    [Fintype L] [Fintype T] {M : L × T → Type*} [∀ j, Fintype (M j)]
    (B P : L → K × T → Finset V) (S : Finset K) (original : Finset V)
    (moved : ∀ j, M j → V)
    (hBefore : ∀ l a t, a ∈ S → B l (a,t) ⊆ original)
    (hArrives : ∀ l a t x, x ∈ P l (a,t) \ B l (a,t) → ∃ e, moved (l,t) e = x) :
    (S.biUnion (fun a => univ.biUnion (fun t => labelledCell P (a,t)))) ⊆
      original ∪ univ.biUnion (fun j => univ.image (moved j)) := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
  by_cases hb : x ∈ B l (a,t)
  · exact mem_union_left _ (hBefore l a t ha hb)
  · obtain ⟨e,he⟩ := hArrives l a t x (mem_sdiff.mpr ⟨hl,hb⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨(l,t),mem_univ _,mem_image.mpr ⟨e,mem_univ _,he⟩⟩)

/-- Use (5.7) on the precise batches of transfers defining the
boundary clusters, with a common bound on the congestion fraction. -/
theorem labelled_boundary_weight_after_transfers {V K L T : Type*}
    [Fintype L] [Fintype T] {M : L × T → Type*} [∀ j, Fintype (M j)]
    (B P : L → K × T → Finset V) (S : Finset K) (original core : Finset V)
    (moved : ∀ j, M j → V) (sources : L × T → Finset V)
    (ω : V → ℝ) (hω : ∀ x, 0 ≤ ω x)
    (hBefore : ∀ l a t, a ∈ S → B l (a,t) ⊆ original)
    (hArrives : ∀ l a t x, x ∈ P l (a,t) \ B l (a,t) → ∃ e, moved (l,t) e = x)
    (hInj : ∀ j, Function.Injective (moved j))
    (hSources : ∀ j, sources j ⊆ core)
    (hDis : Pairwise (fun i j => Disjoint (sources i) (sources j)))
    (clean : L → ℕ) (c : L → T → ℕ)
    (mass share η : ℝ) (hη : 0 ≤ η)
    (hMass : (∑ x ∈ core, ω x) ≤ mass) (hOriginal : (∑ x ∈ original, ω x) ≤ share)
    (hRatio : ∀ j : L × T, 4*(c j.1 j.2:ℝ)/clean j.1 ≤ η)
    (hLight : ∀ j : L × T, (∑ e, ω (moved j e)) ≤
      (4*(c j.1 j.2:ℝ)/clean j.1)*(∑ x ∈ sources j, ω x)) :
    (∑ x ∈ S.biUnion (fun a => univ.biUnion (fun t => labelledCell P (a,t))), ω x) ≤
      share+η*mass := by
  refine final_boundary_weight_of_light_transfers original _ core sources moved ω hω hInj
    hSources hDis (labelled_boundary_subset_of_arrivals B P S original moved hBefore hArrives)
    mass share η hη hMass hOriginal ?_
  intro j
  exact (hLight j).trans (mul_le_mul_of_nonneg_right (hRatio j) (sum_nonneg fun x _ => hω x))

/-- The departure and arrival terms used in the edit estimate are
paid by the same common bound that controls the moved weight. The
mark can be charged at every cell, so this estimate is independent
of its location in the walk. -/
theorem joint_transfer_edit_budget {L T : Type*} [Fintype L]
    (m u : L → ℕ) (c : L → T → ℕ) (visits : ℕ) (γ : ℝ)
    (hBudget : ∀ l t, ((visits+2:ℕ):ℝ)*u l+2*c l t ≤ γ*((m l:ℝ)+u l)) :
    ∀ t, (∑ l : L, (((c l t + (visits*u l+c l t) : ℕ):ℝ)+2*u l)) ≤
      γ*(∑ l : L, ((m l:ℝ)+u l)) := by
  intro t
  rw [mul_sum]
  refine sum_le_sum (fun l _ => ?_)
  have h := hBudget l t
  push_cast at h ⊢
  nlinarith only [h]

/-- Simultaneously pay for the (5.7) transfer fraction and the product
cell edit budget using a bound on deficit plus departures. The
cleaned coarse size is the number of visits times the cleaned
product cell size. -/
theorem joint_transfer_fractions (m u c visits : ℕ) (η γ : ℝ)
    (hv : 4 ≤ visits) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hTight : (visits:ℝ)*u+c ≤ min η (γ/2)*m) :
    4*(c:ℝ)/(visits*m) ≤ η ∧
      ((visits+2:ℕ):ℝ)*u+2*c ≤ γ*((m:ℝ)+u) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hvR : (4:ℝ) ≤ visits := by exact_mod_cast hv
  have hPos : (0:ℝ) < visits*m := by positivity
  have hW := hTight.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmR.le)
  have hE := hTight.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmR.le)
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left (by linarith only [hW,show 0 ≤ (visits:ℝ)*u+c by positivity]) hmR
  constructor
  · apply (div_le_iff₀ hPos).mpr
    have h₁ := mul_le_mul_of_nonneg_right hvR (mul_nonneg hη hmR.le)
    nlinarith only [h₁,hW,show 0 ≤ (visits:ℝ)*u by positivity]
  · push_cast
    have h₁ := mul_le_mul_of_nonneg_right hvR (show 0 ≤ (u:ℝ) by positivity)
    nlinarith only [h₁,hE,mul_nonneg hγ (Nat.cast_nonneg u : (0:ℝ) ≤ u)]

/-- The transfer edit budget also pays for fitting all arrivals into
the marked visit and for the rounded destination test. The latter
charges the worst loss over all visits and one unit of rounding. -/
theorem marked_capacity_and_rounded_margin_of_edit_budget
    (m u c visits : ℕ) (γ μ : ℝ) (hγ : 0 ≤ γ) (hγOne : γ ≤ 1)
    (hγSmall : γ ≤ μ/8) (hRound : 1 ≤ (μ/4)*m)
    (hBudget : ((visits+2:ℕ):ℝ)*u+2*c ≤ γ*((m:ℝ)+u)) :
    visits*u+c ≤ m+u ∧ m+u ≤ 2*m ∧
      (((visits*u+2*c : ℕ):ℝ)+1 ≤ (μ/2)*m) := by
  have hUnit := hBudget.trans (mul_le_of_le_one_left (by positivity) hγOne)
  have hCost : (visits:ℝ)*u+2*c ≤ γ*((m:ℝ)+u) := by
    push_cast at hBudget
    nlinarith only [hBudget, Nat.cast_nonneg (α := ℝ) u]
  have hU : (u:ℝ) ≤ m := by
    push_cast at hUnit
    have hPos : 0 ≤ (visits:ℝ)*u := by positivity
    nlinarith only [hUnit,hPos,Nat.cast_nonneg (α := ℝ) c]
  have hFit : ((visits:ℝ)*u)+c ≤ (m:ℝ)+u := by
    push_cast at hUnit
    nlinarith only [hUnit,Nat.cast_nonneg (α := ℝ) u,Nat.cast_nonneg (α := ℝ) c]
  have hScaled := mul_le_mul_of_nonneg_left (show (m:ℝ)+u ≤ 2*m by linarith) hγ
  have hSmall := mul_le_mul_of_nonneg_right hγSmall (show 0 ≤ (2:ℝ)*m by positivity)
  refine ⟨by exact_mod_cast hFit,by exact_mod_cast (show (m:ℝ)+u ≤ 2*m by linarith),?_⟩
  push_cast
  linarith only [hCost,hScaled,hSmall,hRound]

/-- The actual rounded departure bound can satisfy any prescribed
positive joint tolerance. The cluster order absorbs the additive
cost of rounding and the insertion cap. -/
theorem rounded_transfers_pay_joint_errors_of_steps
    (n m u visits h K steps path startCap : ℕ) (β ε η γ : ℝ)
    (hv : 4 ≤ visits) (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hγ : 0 ≤ γ)
    (hClean : (n:ℝ)/2 ≤ (visits:ℝ)*m)
    (hDef : (visits:ℝ)*u ≤ ε*n+visits+1)
    (hPath : steps ≤ path)
    (hStart : startCap ≤ ⌈4*((3*h*(visits*u) : ℕ):ℝ)/(β*h)⌉₊+1)
    (hError : 4*(3*(K:ℝ)*path+12/β+3)*visits*ε ≤ min η (γ/2))
    (hRound : 4*(visits:ℝ)*((3*(K:ℝ)*path+12/β+3)*(visits+1)+3) ≤ min η (γ/2)*n) :
    let c := 3*K*(steps)*(visits*u)+1+startCap+2*(visits*u)
    4*(c:ℝ)/(visits*m) ≤ η ∧
      ((visits+2:ℕ):ℝ)*u+2*c ≤ γ*((m:ℝ)+u) := by
  intro c
  let A : ℝ := 3*(K:ℝ)*path+12/β+3
  let tol := min η (γ/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hvR : (0:ℝ) < visits := by exact_mod_cast (show 0 < visits by omega)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hTol : 0 ≤ tol := by
    by_contra! ht
    have hNeg := mul_nonpos_of_nonpos_of_nonneg ht.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hStrict : 0 < 4*(visits:ℝ)*(A*(visits+1)+3) := by positivity
    nlinarith only [hStrict,hNeg,hRound]
  have hC : (visits:ℝ)*u+c ≤ A*(visits*u)+3 := by
    have hStartR := initial_insertion_cap_after_deficit h (visits*u) startCap β hh hβ hStart
    have hPathR : ((steps:ℕ):ℝ) ≤ path := by exact_mod_cast hPath
    have hQ := mul_le_mul_of_nonneg_right hPathR
      (show 0 ≤ 3*(K:ℝ)*(visits*u) by positivity)
    dsimp [c,A]
    push_cast at hQ hStartR ⊢
    nlinarith only [hQ,hStartR]
  have hTight : (visits:ℝ)*u+c ≤ tol*m := by
    change 4*A*visits*ε ≤ tol at hError
    change 4*(visits:ℝ)*(A*(visits+1)+3) ≤ tol*n at hRound
    have h₁ := mul_le_mul_of_nonneg_right hDef (show 0 ≤ 4*A*visits by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hError (show (0:ℝ) ≤ n by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hC (show 0 ≤ 4*(visits:ℝ) by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hClean (show 0 ≤ 4*tol by positivity)
    apply (mul_le_mul_iff_of_pos_right (show 0 < 4*(visits:ℝ) by positivity)).mp
    nlinarith only [h₁,h₂,h₃,h₄,hRound]
  exact joint_transfer_fractions m u c visits η γ hv hm hγ hTight

theorem rounded_transfers_pay_joint_errors
    (n m u visits h K r path startCap : ℕ) (β ε η γ : ℝ)
    (hv : 4 ≤ visits) (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hγ : 0 ≤ γ)
    (hClean : (n:ℝ)/2 ≤ (visits:ℝ)*m)
    (hDef : (visits:ℝ)*u ≤ ε*n+visits+1)
    (hPath : h/r+3 ≤ path)
    (hStart : startCap ≤ ⌈4*((3*h*(visits*u) : ℕ):ℝ)/(β*h)⌉₊+1)
    (hError : 4*(3*(K:ℝ)*path+12/β+3)*visits*ε ≤ min η (γ/2))
    (hRound : 4*(visits:ℝ)*((3*(K:ℝ)*path+12/β+3)*(visits+1)+3) ≤ min η (γ/2)*n) :
    let c := 3*K*(h/r+3)*(visits*u)+1+startCap+2*(visits*u)
    4*(c:ℝ)/(visits*m) ≤ η ∧
      ((visits+2:ℕ):ℝ)*u+2*c ≤ γ*((m:ℝ)+u) :=
  rounded_transfers_pay_joint_errors_of_steps n m u visits h K (h/r+3) path startCap β ε η γ
    hv hm hh hβ hγ hClean hDef hPath hStart hError hRound

/-- Fix the allowable error and minimum cluster size before the
labelled transfer batches are chosen. -/
theorem exists_joint_transfer_error_scales (K path visits : ℕ) (β η γ : ℝ)
    (hv : 4 ≤ visits) (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N : ℕ, ∀ (n : ℕ) (ε : ℝ), N ≤ n → ε ≤ ε₀ →
      4*(3*(K:ℝ)*path+12/β+3)*visits*ε ≤ min η (γ/2) ∧
      4*(visits:ℝ)*((3*(K:ℝ)*path+12/β+3)*(visits+1)+3) ≤ min η (γ/2)*n := by
  let A : ℝ := 3*(K:ℝ)*path+12/β+3
  let tol := min η (γ/2)
  have ht : 0 < tol := lt_min hη (by positivity)
  have hvR : (0:ℝ) < visits := by exact_mod_cast (show 0 < visits by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  let ε₀ := tol/(4*A*visits)
  have hD : 0 < 4*A*(visits:ℝ) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (4*(visits:ℝ)*(A*(visits+1)+3)/tol)
  refine ⟨ε₀,by dsimp [ε₀]; positivity,N,?_⟩
  intro n ε hn he
  constructor
  · change 4*A*visits*ε ≤ tol
    exact (mul_le_mul_of_nonneg_left he hD.le).trans_eq
      (by dsimp [ε₀]; field_simp [hD.ne'])
  · change 4*(visits:ℝ)*(A*(visits+1)+3) ≤ tol*n
    have hOrder : (N:ℝ) ≤ n := by exact_mod_cast hn
    simpa only [mul_comm (n:ℝ) tol] using (div_le_iff₀ ht).mp (hN.trans hOrder)

end OverfullWork.ChenShan
