module

public import OverfullWork.KahnRemoteRound
public import OverfullWork.KahnPriorityRound
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace OverfullWork.Kahn

open Finset Filter
open scoped Classical Topology

section OneEdge

variable {C R : Type*} [DecidableEq C] [LinearOrder R]

/-- A sampled color wins when its score strictly exceeds all other
sampled scores. Ties for the highest score leave the edge unassigned. -/
def strictWinner (S : Finset C) (rank : C → R) (c : C) : Prop :=
  c ∈ S ∧ ∀ d ∈ S, d ≠ c → rank d < rank c

theorem strictWinner_unique {S : Finset C} {rank : C → R} {c d : C}
    (hc : strictWinner S rank c) (hd : strictWinner S rank d) : c = d := by
  by_contra h
  exact (not_lt_of_gt (hc.2 d hd.1 (Ne.symm h))) (hd.2 c hc.1 h)

noncomputable def rankAssignment (S : Finset C) (rank : C → R) : Option C :=
  if h : ∃ c, strictWinner S rank c then some (Classical.choose h) else none

theorem rankAssignment_eq_some {S : Finset C} {rank : C → R} {c : C} :
    rankAssignment S rank = some c ↔ strictWinner S rank c := by
  unfold rankAssignment
  split
  next h =>
    have hChosen : strictWinner S rank (Classical.choose h) := Classical.choose_spec h
    constructor
    · intro he
      exact (Option.some.inj he) ▸ hChosen
    · intro hc
      exact congrArg some (strictWinner_unique hChosen hc)
  next h =>
    constructor
    · intro he
      cases he
    · intro hc
      exact (h ⟨c,hc⟩).elim

private theorem rankAssignment_none_of_injective {S : Finset C} {rank : C → R}
    (hr : Function.Injective rank) : rankAssignment S rank = none ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hS
    let A := S.image rank
    have hA : A.Nonempty := (nonempty_iff_ne_empty.mpr hS).image rank
    obtain ⟨c,hc,hmax⟩ := mem_image.mp (max'_mem A hA)
    have hRank : strictWinner S rank c := by
      refine ⟨hc,fun d hd hne => ?_⟩
      have hd' : rank d ∈ A := mem_image_of_mem rank hd
      have hle : rank d ≤ rank c := by rw [hmax]; exact A.le_max' _ hd'
      exact lt_of_le_of_ne hle (fun he => hne (hr he))
    have hs := rankAssignment_eq_some.mpr hRank
    rw [h] at hs
    cases hs
  · intro h
    subst S
    unfold rankAssignment
    exact dite_eq_right (by simp [strictWinner])

variable [Fintype C] [Fintype R]

omit [Fintype C] in
private theorem swap_mem_sample {S : Finset C} {c d : C} (hc : c ∈ S) (hd : d ∈ S) (i : C) :
    Equiv.swap c d i ∈ S ↔ i ∈ S := by
  by_cases h : i = c
  · subst i
    simp [hc,hd]
  by_cases h' : i = d
  · subst i
    simp [hc,hd]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

private theorem good_winner_count_same (S : Finset C) (c d : C) (hc : c ∈ S) (hd : d ∈ S) :
    (∑ rank : C → R, if Function.Injective rank ∧ rankAssignment S rank = some c then (1:ℝ) else 0) =
      ∑ rank : C → R, if Function.Injective rank ∧ rankAssignment S rank = some d then (1:ℝ) else 0 := by
  let τ := Equiv.swap c d
  let φ : (C → R) ≃ (C → R) := Equiv.arrowCongr τ (Equiv.refl R)
  apply Fintype.sum_equiv φ
  intro rank
  have hφ (i : C) : φ rank i = rank (τ i) := by simp [φ,τ]
  have hInj : Function.Injective (φ rank) ↔ Function.Injective rank := by
    constructor
    · intro h i j hij
      have hh : φ rank (τ i) = φ rank (τ j) := by simpa [hφ,τ] using hij
      exact τ.injective (h hh)
    · intro h i j hij
      rw [hφ,hφ] at hij
      exact τ.injective (h hij)
  have hWin : strictWinner S rank c ↔ strictWinner S (φ rank) d := by
    constructor
    · intro h
      refine ⟨hd,fun i hi hne => ?_⟩
      have hn : τ i ≠ c := fun he => hne (τ.injective (he.trans (by simp [τ])))
      simpa only [hφ,show τ d = c by simp [τ]] using h.2 (τ i) ((swap_mem_sample hc hd i).mpr hi) hn
    · intro h
      refine ⟨hc,fun i hi hne => ?_⟩
      have hn : τ i ≠ d := fun he => hne (τ.injective (he.trans (by simp [τ])))
      have hv := h.2 (τ i) ((swap_mem_sample hc hd i).mpr hi) hn
      simpa [hφ,τ] using hv
  simp only [hInj,rankAssignment_eq_some,hWin]

/-- On collision-free score vectors, the winner has the uniform
law on the sampled colors. The factor outside this law is exactly
the mass of the collision-free event, independent of the sample. -/
theorem rankAssignment_good_mass (S : Finset C) (t : Option C) :
    (∑ rank : C → R, if Function.Injective rank ∧ rankAssignment S rank = t then (1:ℝ) else 0) =
      (∑ rank : C → R, if Function.Injective rank then (1:ℝ) else 0)*uniformAssignmentMass S t := by
  let Z := ∑ rank : C → R, if Function.Injective rank then (1:ℝ) else 0
  cases t with
  | none =>
    by_cases hS : S = ∅
    · have h (rank : C → R) (hr : Function.Injective rank) := (rankAssignment_none_of_injective hr).mpr hS
      simp [hS,rankAssignment,uniformAssignmentMass,strictWinner]
    · have h (rank : C → R) : ¬ (Function.Injective rank ∧ rankAssignment S rank = none) :=
        fun hh => hS ((rankAssignment_none_of_injective hh.1).mp hh.2)
      simp [h,hS,uniformAssignmentMass]
  | some c =>
    by_cases hc : c ∈ S
    · let b (i : C) := ∑ rank : C → R,
        if Function.Injective rank ∧ rankAssignment S rank = some i then (1:ℝ) else 0
      have hSum : (∑ i ∈ S, b i) = Z := by
        dsimp only [b,Z]
        rw [sum_comm]
        apply sum_congr rfl
        intro rank _
        by_cases hr : Function.Injective rank
        · simp only [hr,true_and,ite_true]
          have hN : rankAssignment S rank ≠ none :=
            fun h => (nonempty_iff_ne_empty.mp (show S.Nonempty from ⟨c,hc⟩))
              ((rankAssignment_none_of_injective hr).mp h)
          obtain ⟨i,hi⟩ : ∃ i, rankAssignment S rank = some i := by
            cases hh : rankAssignment S rank with
            | none => exact (hN hh).elim
            | some i => exact ⟨i,rfl⟩
          have hiS : i ∈ S := (rankAssignment_eq_some.mp hi).1
          rw [sum_eq_single_of_mem i hiS]
          · simp [hi]
          · intro j _ hj
            simp [hi,Ne.symm hj]
        · simp [hr]
      have hCard : (S.card:ℝ) ≠ 0 := by
        exact_mod_cast card_ne_zero.mpr (show S.Nonempty from ⟨c,hc⟩)
      have hEq : (S.card:ℝ)*b c = Z := by
        rw [← hSum,← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun d hd => good_winner_count_same S c d hc hd
      simp only [uniformAssignmentMass,hc,ite_true]
      change b c = Z*(1/(S.card:ℝ))
      rw [← hEq]
      field_simp
    · have h (rank : C → R) : ¬(Function.Injective rank ∧ rankAssignment S rank = some c) :=
        fun hh => hc (rankAssignment_eq_some.mp hh.2).1
      simp [h,hc,uniformAssignmentMass]

end OneEdge

section Collision

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Mass of a score vector in the independent uniform finite grid. -/
noncomputable def uniformRankMass (N : ℕ) (_rank : C → Fin N) : ℝ :=
  ∏ _c : C, (1/(N:ℝ))

theorem uniformRankMass_sum (N : ℕ) (hN : 0 < N) :
    ∑ rank : C → Fin N, uniformRankMass N rank = 1 := by
  have h : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold uniformRankMass
  rw [← Fintype.prod_sum (fun (_ : C) (_ : Fin N) => (1/(N:ℝ)))]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel h,prod_const_one]

private theorem uniformRankMass_equal_pair (N : ℕ) (hN : 0 < N) (i j : C) (hij : i ≠ j) :
    (∑ rank : C → Fin N, if rank i = rank j then uniformRankMass N rank else 0) = 1/(N:ℝ) := by
  let u := (1/(N:ℝ))
  have hNz : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hItem (x : C → Fin N) :
      (if x i = x j then uniformRankMass N x else 0) =
      ∑ b : Fin N, if x i = b ∧ x j = b then uniformRankMass N x else 0 := by
    rw [sum_eq_single (x i)]
    · simp [eq_comm]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hProduct (b : Fin N) :
      (∑ rank : C → Fin N, if rank i = b ∧ rank j = b then uniformRankMass N rank else 0) = u^2 := by
    let P (k : C) (a : Fin N) : Prop := k ∈ ({i,j}:Finset C) → a = b
    have hP (x : C → Fin N) : (x i = b ∧ x j = b) ↔ ∀ k, P k (x k) := by
      constructor
      · rintro ⟨hi,hj⟩ k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hj
      · intro h
        exact ⟨h i (by simp),h j (by simp)⟩
    simp_rw [hP,uniformRankMass]
    rw [product_restriction_mass (A := fun _ : C => Fin N) (fun _ _ => u) P]
    have hFactor (k : C) :
        (∑ a : Fin N, if P k a then u else 0) = if k ∈ ({i,j}:Finset C) then u else 1 := by
      by_cases hk : k ∈ ({i,j}:Finset C)
      · simp only [P,hk,true_implies,ite_true]
        rw [sum_eq_single b]
        · simp
        · intro a _ ha
          simp [ha]
        · simp
      · simp only [P,hk,false_implies,ite_true,ite_false,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,u]
        exact mul_one_div_cancel hNz
    simp_rw [hFactor]
    rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one,
      prod_insert (by simpa only [mem_singleton] using hij),prod_singleton,pow_two]
  simp_rw [hItem]
  rw [sum_comm]
  simp_rw [hProduct,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [u]
  field_simp

/-- The total collision mass is at most the number of ordered pairs
of colors divided by the grid size. -/
theorem uniformRankMass_collision_le (N : ℕ) (hN : 0 < N) :
    (∑ rank : C → Fin N, if ¬ Function.Injective rank then uniformRankMass N rank else 0) ≤
      (Fintype.card C:ℝ)^2/(N:ℝ) := by
  let u := (1/(N:ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hPt (x : C → Fin N) : 0 ≤ uniformRankMass N x := prod_nonneg fun _ _ => hu
  have hTerm (x : C → Fin N) :
      (if ¬ Function.Injective x then uniformRankMass N x else 0) ≤
        ∑ i : C, ∑ j : C, if i ≠ j ∧ x i = x j then uniformRankMass N x else 0 := by
    split
    next h =>
      have h' : ∃ i j, i ≠ j ∧ x i = x j := by
        by_contra h'
        exact h fun i j he => by
          by_contra hne
          exact h' ⟨i,j,hne,he⟩
      obtain ⟨i,j,hne,he⟩ := h'
      have hOne := single_le_sum (s := univ) (f := fun j => if i ≠ j ∧ x i = x j
        then uniformRankMass N x else 0) (fun j _ => by split <;> first | exact hPt x | exact le_rfl) (mem_univ j)
      have hAll := single_le_sum (s := univ) (f := fun i : C => ∑ j : C, if i ≠ j ∧ x i = x j
        then uniformRankMass N x else 0) (fun i _ => sum_nonneg fun j _ => by
          split <;> first | exact hPt x | exact le_rfl) (mem_univ i)
      rw [ite_eq_left ⟨hne,he⟩] at hOne
      exact hOne.trans hAll
    next =>
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> first | exact hPt x | exact le_rfl
  refine (sum_le_sum fun x _ => hTerm x).trans ?_
  conv_lhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  calc
    _ ≤ ∑ _i : C, ∑ _j : C, u := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · simp [h,hu]
      · simp_rw [show ∀ x : C → Fin N, (i ≠ j ∧ x i = x j) ↔ x i = x j from
          fun _ => and_iff_right h]
        exact (uniformRankMass_equal_pair N hN i j h).le
    _ = _ := by simp only [u,sum_const,card_univ,nsmul_eq_mul,pow_two]; ring

/-- In the independent grid, restricting to collision-free scores
and then recording the winner gives a scalar multiple of the
uniform tie law. -/
theorem uniformRankMass_good_assignment (N : ℕ) (S : Finset C) (t : Option C) :
    (∑ x : C → Fin N, if rankAssignment S x = t then
      (if Function.Injective x then uniformRankMass N x else 0) else 0) =
      (∑ x : C → Fin N, if Function.Injective x then uniformRankMass N x else 0) *
        uniformAssignmentMass S t := by
  let u := ∏ _c : C, (1/(N:ℝ))
  have hTerm (x : C → Fin N) :
      (if rankAssignment S x = t then
        (if Function.Injective x then uniformRankMass N x else 0) else 0) =
      u*(if Function.Injective x ∧ rankAssignment S x = t then (1:ℝ) else 0) := by
    by_cases hi : Function.Injective x <;> by_cases ht : rankAssignment S x = t <;>
      simp [hi,ht,u,uniformRankMass]
  have hZ (x : C → Fin N) :
      (if Function.Injective x then uniformRankMass N x else 0) =
        u*(if Function.Injective x then (1:ℝ) else 0) := by
    by_cases h : Function.Injective x <;> simp [h,u,uniformRankMass]
  calc
    _ = u * (∑ x : C → Fin N,
      if Function.Injective x ∧ rankAssignment S x = t then (1:ℝ) else 0) := by
        simp_rw [hTerm,← mul_sum]
    _ = _ := by
      rw [rankAssignment_good_mass]
      simp_rw [hZ,← mul_sum,mul_assoc]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean of every bounded test of the full assignment vector
converges to its uniform-tie mean. The bound is uniform over the
sampled-color sets on the edges. -/
theorem uniformRank_expectation_error (N : ℕ) (hN : 0 < N) (S : I → Finset C)
    (X : (I → Option C) → ℝ) (b : ℝ) (hb : 0 ≤ b) (hX : ∀ x, |X x| ≤ b) :
    |productMean (fun _ : I => (uniformRankMass (C := C) N))
        (fun x => X (fun i => rankAssignment (S i) (x i))) -
      productMean (fun i => uniformAssignmentMass (S i)) X| ≤
      2*b*((Fintype.card I:ℝ)*(Fintype.card C:ℝ)^2/(N:ℝ)) := by
  let p := fun x : C → Fin N => uniformRankMass N x
  let g := fun x : C → Fin N => if Function.Injective x then p x else 0
  let z := ∑ x, g x
  let Z := z^(Fintype.card I)
  let Y (x : I → C → Fin N) := X (fun i => rankAssignment (S i) (x i))
  let U := productMean (fun i => uniformAssignmentMass (S i)) X
  have hp (x : C → Fin N) : 0 ≤ p x :=
    prod_nonneg fun _ _ => by positivity
  have hg (x : C → Fin N) : 0 ≤ g x ∧ g x ≤ p x := by
    dsimp only [g]
    split
    · exact ⟨hp x,le_rfl⟩
    · exact ⟨le_rfl,hp x⟩
  have hz₀ : 0 ≤ z := sum_nonneg fun x _ => (hg x).1
  have hz₁ : z ≤ 1 := (sum_le_sum fun x _ => (hg x).2).trans_eq (uniformRankMass_sum N hN)
  have hZ : Z ≤ 1 := pow_le_one₀ hz₀ hz₁
  have hGood : productMean (fun _ : I => g) Y = Z*U := by
    change productMean (fun _ : I => g) (fun x => X (fun i => rankAssignment (S i) (x i))) = _
    rw [productMean_map]
    have hOne (i : I) (t : Option C) :
        (∑ x, if rankAssignment (S i) x = t then g x else 0) =
          z * uniformAssignmentMass (S i) t := uniformRankMass_good_assignment N (S i) t
    simp_rw [hOne,productMean,prod_mul_distrib,prod_const]
    unfold U productMean
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Z,card_univ]
    ring
  have hU : |U| ≤ b := by
    unfold U productMean
    have hPoint (x : I → Option C) : 0 ≤ ∏ i, uniformAssignmentMass (S i) (x i) :=
      prod_nonneg fun i _ => by
        cases h : x i <;> simp only [uniformAssignmentMass] <;> split <;> positivity
    calc
      _ ≤ ∑ x : I → Option C, |(∏ i, uniformAssignmentMass (S i) (x i))*X x| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : I → Option C, (∏ i, uniformAssignmentMass (S i) (x i))*b := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul,abs_of_nonneg (hPoint x)]
        exact mul_le_mul_of_nonneg_left (hX x) (hPoint x)
      _ = _ := by
        rw [← sum_mul,← Fintype.prod_sum (fun i => uniformAssignmentMass (S i))]
        simp only [uniformAssignmentMass_sum,prod_const_one,one_mul]
  have hDiff : |productMean (fun _ : I => p) Y-productMean (fun _ : I => g) Y| ≤ (1-Z)*b := by
    unfold productMean
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul]
    calc
      _ ≤ ∑ x : I → C → Fin N, |((∏ i, p (x i))-(∏ i, g (x i)))*Y x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : I → C → Fin N, ((∏ i, p (x i))-(∏ i, g (x i)))*b := by
        refine sum_le_sum fun x _ => ?_
        have hNonneg : 0 ≤ (∏ i, p (x i))-(∏ i, g (x i)) := sub_nonneg.mpr
          (prod_le_prod₀ (fun i _ => (hg (x i)).1) (fun i _ => (hg (x i)).2))
        rw [abs_mul,abs_of_nonneg hNonneg]
        exact mul_le_mul_of_nonneg_left (hX _) hNonneg
      _ = _ := by
        rw [← sum_mul,sum_sub_distrib,← Fintype.prod_sum (fun _ : I => p),
          ← Fintype.prod_sum (fun _ : I => g)]
        simp only [p,uniformRankMass_sum N hN,prod_const_one,prod_const,card_univ,Z,z]
  have hPow (m : ℕ) : 1-z^m ≤ (m:ℝ)*(1-z) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hBound := pow_le_one₀ (n := m) hz₀ hz₁
      have hMul := mul_le_mul_of_nonneg_right hBound (sub_nonneg.mpr hz₁)
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [ih,hMul]
  have hBad : 1-z ≤ (Fintype.card C:ℝ)^2/(N:ℝ) := by
    have hEq : 1-z = ∑ x : C → Fin N, if ¬Function.Injective x then p x else 0 := by
      rw [← uniformRankMass_sum (C := C) N hN]
      change (∑ x, p x)-(∑ x, g x) = _
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : Function.Injective x <;> simp [g,h]
    rw [hEq]
    exact uniformRankMass_collision_le N hN
  have hRate : 1-Z ≤ (Fintype.card I:ℝ)*(Fintype.card C:ℝ)^2/(N:ℝ) := by
    exact (hPow _).trans ((mul_le_mul_of_nonneg_left hBad (Nat.cast_nonneg _)).trans_eq (by ring))
  change |productMean (fun _ : I => p) Y-U| ≤ _
  refine (abs_sub_le _ (productMean (fun _ : I => g) Y) _).trans ?_
  rw [hGood] at hDiff ⊢
  have hScaled : |Z*U-U| ≤ (1-Z)*b := by
    rw [show Z*U-U = -((1-Z)*U) by ring,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hZ)]
    exact mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hZ)
  have hPay := mul_le_mul_of_nonneg_right hRate hb
  linarith only [hDiff,hScaled,hPay]

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a joint test on a sample and its grid assignments. -/
noncomputable def gridRoundMean (w : Ω → ℝ) (S : Ω → I → Finset C)
    (N : ℕ) (X : Ω → (I → Option C) → ℝ) : ℝ :=
  ∑ x, w x * productMean (fun _ : I => uniformRankMass (C := C) N)
    (fun r => X x (fun i => rankAssignment (S x i) (r i)))

/-- Expectation using independent uniform assignment conditional on
each sampled color set. The sample law can itself be conditioned. -/
noncomputable def uniformRoundMean (w : Ω → ℝ) (S : Ω → I → Finset C)
    (X : Ω → (I → Option C) → ℝ) : ℝ :=
  ∑ x, w x * productMean (fun i => uniformAssignmentMass (S x i)) (X x)

theorem gridRoundMean_tendsto (w : Ω → ℝ) (S : Ω → I → Finset C)
    (X : Ω → (I → Option C) → ℝ) (hw : ∀ x, 0 ≤ w x) (hNorm : ∑ x, w x = 1) :
    Tendsto (fun N => gridRoundMean w S N X) atTop (𝓝 (uniformRoundMean w S X)) := by
  let b := ∑ x : Ω, ∑ t : I → Option C, |X x t|
  have hb : 0 ≤ b := sum_nonneg fun x _ => sum_nonneg fun t _ => abs_nonneg _
  have hX (x : Ω) (t : I → Option C) : |X x t| ≤ b :=
    (single_le_sum (fun a _ => abs_nonneg (X x a)) (mem_univ t)).trans
      (single_le_sum (fun x _ => sum_nonneg fun t _ => abs_nonneg (X x t)) (mem_univ x))
  let k := 2*b*((Fintype.card I:ℝ)*(Fintype.card C:ℝ)^2)
  have hDiff (N : ℕ) (hN : 0 < N) :
      |gridRoundMean w S N X-uniformRoundMean w S X| ≤ k/(N:ℝ) := by
    unfold gridRoundMean uniformRoundMean
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hPoint (x : Ω) :
        |productMean (fun _ : I => uniformRankMass (C := C) N)
          (fun r => X x (fun i => rankAssignment (S x i) (r i))) -
            productMean (fun i => uniformAssignmentMass (S x i)) (X x)| ≤ k/(N:ℝ) :=
      (uniformRank_expectation_error N hN (S x) (X x) b hb (hX x)).trans_eq (by dsimp [k]; ring)
    calc
      _ ≤ ∑ x, w x*(k/(N:ℝ)) := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul,abs_of_nonneg (hw x)]
        exact mul_le_mul_of_nonneg_left (hPoint x) (hw x)
      _ = _ := by rw [← sum_mul,hNorm,one_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 (k/ε))
  filter_upwards [eventually_ge_atTop A] with N hN
  have hn : 0 < N := by
    exact_mod_cast (zero_lt_one.trans ((le_max_left _ _).trans_lt
      (hA.trans_le (show (A:ℝ) ≤ N from Nat.cast_le.mpr hN))))
  have hSmall : k/(N:ℝ) < ε := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt
      (hA.trans_le (show (A:ℝ) ≤ N from Nat.cast_le.mpr hN)))
    simpa only [mul_comm] using h
  rw [Real.dist_eq]
  exact (hDiff N hn).trans_lt hSmall

/-- A centered exponential moment bound uniform in grid size
passes to the exact uniform assignment law. -/
theorem uniformRound_centered_moment_le (w : Ω → ℝ) (S : Ω → I → Finset C)
    (X : Ω → (I → Option C) → ℝ) (hw : ∀ x, 0 ≤ w x) (hNorm : ∑ x, w x = 1)
    (η B : ℝ)
    (hGrid : ∀ N : ℕ, 0 < N →
      gridRoundMean w S N (fun x t => Real.exp (η*(X x t-gridRoundMean w S N X))) ≤ B) :
    uniformRoundMean w S (fun x t => Real.exp (η*(X x t-uniformRoundMean w S X))) ≤ B := by
  let Y := fun x t => Real.exp (η*X x t)
  have hGridFactor (N : ℕ) :
      gridRoundMean w S N (fun x t => Real.exp (η*(X x t-gridRoundMean w S N X))) =
        Real.exp (-(η*gridRoundMean w S N X)) * gridRoundMean w S N Y := by
    unfold gridRoundMean productMean
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm (Real.exp _) (w x)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← mul_left_comm _ (Real.exp _),← Real.exp_add]
    congr 2
    dsimp only [Y,gridRoundMean,productMean]
    ring
  have hUniformFactor :
      uniformRoundMean w S (fun x t => Real.exp (η*(X x t-uniformRoundMean w S X))) =
        Real.exp (-(η*uniformRoundMean w S X))*uniformRoundMean w S Y := by
    unfold uniformRoundMean productMean
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm (Real.exp _) (w x)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [← mul_left_comm _ (Real.exp _),← Real.exp_add]
    congr 2
    dsimp only [Y,uniformRoundMean,productMean]
    ring
  have hX := gridRoundMean_tendsto w S X hw hNorm
  have hY := gridRoundMean_tendsto w S Y hw hNorm
  have hExp := (Real.continuous_exp.continuousAt.tendsto).comp
    ((tendsto_const_nhds.mul hX).neg : Tendsto
      (fun N => -(η*gridRoundMean w S N X)) atTop (𝓝 (-(η*uniformRoundMean w S X))))
  rw [hUniformFactor]
  apply le_of_tendsto (hExp.mul hY)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact (hGridFactor N).symm.le.trans (hGrid N hN)

/-- The same grid can be sampled by independent color states or by
independent edge scores after the samples are fixed. This equality
keeps the complete sample and assignment vector in the test. -/
theorem gridRoundMean_eq_product_colors {A : C → Type*} [∀ c, Fintype (A c)]
    (q : ∀ c, A c → ℝ) (S : (∀ c, A c) → I → Finset C)
    (N : ℕ) (X : (∀ c, A c) → (I → Option C) → ℝ) :
    gridRoundMean (fun x => ∏ c, q c (x c)) S N X =
      productMean
        (fun (c : C) (z : A c × (I → Fin N)) => q c z.1 * ∏ _i : I, (1/(N:ℝ)))
        (fun z => X (fun c => (z c).1)
          (fun i => rankAssignment (S (fun c => (z c).1) i) (fun c => (z c).2 i))) := by
  let φ : ((∀ c, A c) × (I → C → Fin N)) ≃ (∀ c, A c × (I → Fin N)) :=
    ⟨fun z c => (z.1 c,fun i => z.2 i c),
      fun z => (fun c => (z c).1,fun i c => (z c).2 i),
      fun _ => rfl,fun z => funext (fun c => Prod.eta (z c))⟩
  let f (z : (∀ c, A c) × (I → C → Fin N)) :=
    (∏ c, q c (z.1 c))*((∏ _i : I, ∏ _c : C, (1/(N:ℝ))) *
      X z.1 (fun i => rankAssignment (S z.1 i) (z.2 i)))
  unfold gridRoundMean productMean
  simp_rw [mul_sum]
  change (∑ x, ∑ r, f (x,r)) = _
  rw [← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv φ
  intro z
  change (∏ c, q c (z.1 c))*((∏ _i : I, ∏ _c : C, (1/(N:ℝ))) *
      X z.1 (fun i => rankAssignment (S z.1 i) (z.2 i))) =
    (∏ c, q c (z.1 c) * ∏ _i : I, (1/(N:ℝ))) *
      X z.1 (fun i => rankAssignment (S z.1 i) (z.2 i))
  rw [prod_mul_distrib,Finset.prod_comm (f := fun (_ : I) (_ : C) => (1/(N:ℝ))),← mul_assoc]

end Collision

/-- Recording the winner of each score vector gives exactly the
assigned edges of the strict-priority round. -/
theorem priorityAssigned_iff_rankAssignment {V C R : Type*} [DecidableEq V]
    [DecidableEq C] [LinearOrder R] (G : SimpleGraph V) (Q : Finset C)
    (M : C → Finset G.edgeSet) (score : C → G.edgeSet → R) (c : C) (hc : c ∈ Q)
    (e : G.edgeSet) :
    e ∈ priorityAssigned G Q M score c ↔
      rankAssignment (Q.filter fun i => e ∈ M i) (fun i => score i e) = some c := by
  rw [rankAssignment_eq_some]
  simp only [priorityAssigned,strictWinner,mem_filter,hc,true_and]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,fun d hd hn => h d hd.1 hn hd.2⟩
  · rintro ⟨he,h⟩
    exact ⟨he,fun d hd hn hd' => h d ⟨hd,hd'⟩ hn⟩

end OverfullWork.Kahn
