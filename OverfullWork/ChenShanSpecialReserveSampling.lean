module

public import OverfullWork.ChenShanSpecialReservePairs
public import OverfullWork.IndependentReserveLabels
public import OverfullWork.ChenShanNestedSamplingBudget
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open IndependentBernoulliSampling IndependentReserveLabels
open scoped Classical

variable {V : Type*}

/-- The second coordinate determines the direction only in the absorber.
For each other reserve both outcomes of the bit are accepted. -/
def specialReserveAccept (i : Fin 5) (forward : Bool) (a : Fin 5 × Bool) : Bool :=
  decide (a.1 = i ∧ (i = 0 → a.2 = forward))

/-- The rates used in §5.1.3 for an ordered absorber arc and for an
unoriented edge of any one of the four other reserves. -/
noncomputable def specialReserveRate (i : Fin 5) : ℝ := if i = 0 then 1/10 else 1/5

theorem rate_specialReserveAccept (i : Fin 5) (b : Bool) :
    rate (specialReserveAccept i b) = specialReserveRate i := by
  have h (i : Fin 5) (b : Bool) :
      (univ.filter (fun a : Fin 5 × Bool => specialReserveAccept i b a = true)).card =
        if i = 0 then 1 else 2 := by
    revert i b
    decide
  simp only [rate,sum_const,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,h]
  by_cases hi : i = 0 <;> norm_num [hi,specialReserveRate]

/-- Each ordered representative of an undirected edge has a
canonically determined bit. Opposite representatives have opposite bits. -/
def specialReserveDirection [LinearOrder V] (x y : V) : Bool := decide (x < y)

def orientedSpecialAbsorber [LinearOrder V] (retained : SimpleGraph V)
    (w : Sym2 V → Fin 5 × Bool) : Digraph V :=
  ⟨fun x y => retained.Adj x y ∧
    (w s(x,y)).1 = 0 ∧ (w s(x,y)).2 = specialReserveDirection x y⟩

def sampledSpecialReserves [LinearOrder V] (retained : SimpleGraph V)
    (w : Sym2 V → Fin 5 × Bool) (i : Fin 5) : Digraph V :=
  specialReservesFromLabels retained (fun e => (w e).1) (orientedSpecialAbsorber retained w) i

theorem sampledSpecialReserves_adj [LinearOrder V] (retained : SimpleGraph V)
    (w : Sym2 V → Fin 5 × Bool) (i : Fin 5) (x y : V) :
    (sampledSpecialReserves retained w i).Adj x y ↔
      retained.Adj x y ∧ specialReserveAccept i (specialReserveDirection x y) (w s(x,y)) = true := by
  by_cases hi : i = 0
  · subst i
    simp [sampledSpecialReserves,specialReservesFromLabels,orientedSpecialAbsorber,specialReserveAccept]
  · simp [sampledSpecialReserves,specialReservesFromLabels,specialReserveAccept,hi]

theorem orientedSpecialAbsorber_exactly_one [LinearOrder V] (retained : SimpleGraph V)
    (w : Sym2 V → Fin 5 × Bool) {x y : V} (hxy : retained.Adj x y)
    (hLabel : (w s(x,y)).1 = 0) :
    Xor ((orientedSpecialAbsorber retained w).Adj x y)
      ((orientedSpecialAbsorber retained w).Adj y x) := by
  have hBits : specialReserveDirection x y ≠ specialReserveDirection y x := by
    rcases lt_or_gt_of_ne hxy.ne with h | h
    · simp [specialReserveDirection,h,h.asymm]
    · simp [specialReserveDirection,h,h.asymm]
  have hSwap : w s(y,x) = w s(x,y) := congrArg w (Sym2.eq_swap)
  simp only [orientedSpecialAbsorber,hxy,hxy.symm,hSwap,hLabel,true_and]
  cases hx : specialReserveDirection x y <;> cases hy : specialReserveDirection y x <;>
    cases hw : (w s(x,y)).2 <;> simp_all [Xor]

/-- All tests on the five reserves can be imposed on a single edge
labeling. The support of a test contains each undirected edge at most
once. Its direction map specifies the ordered representative when
testing absorber arcs. -/
theorem exists_specialReserveLabels_of_count_budget {J : Type*} [Fintype J]
    [Fintype V]
    (S : J → Finset (Sym2 V)) (i : J → Fin 5) (dir : J → Sym2 V → Bool)
    (M D : J → ℝ) (hM : ∀ j, 0 < M j)
    (hMean : ∀ j, specialReserveRate (i j) * (S j).card ≤ M j)
    (hD : ∀ j, 0 ≤ D j) (hD' : ∀ j, D j ≤ 2 * M j)
    (hUnion : (∑ j, 2 * Real.exp (-(D j ^ 2 / (4 * M j)))) < 1) :
    ∃ w : Sym2 V → Fin 5 × Bool, ∀ j,
      |count (S j) (fun e => specialReserveAccept (i j) (dir j e) (w e)) -
        specialReserveRate (i j) * (S j).card| < D j := by
  have hCenter (j : J) :
      mean (fun e => rate (specialReserveAccept (i j) (dir j e))) (S j) =
        specialReserveRate (i j) * (S j).card := by
    simp [mean,rate_specialReserveAccept,mul_comm]
  obtain ⟨w,hw⟩ := exists_labels_of_count_budget S
    (fun j e => specialReserveAccept (i j) (dir j e)) M D hM
    (fun j => (hCenter j).trans_le (hMean j)) hD hD' hUnion
  exact ⟨w,fun j => by simpa only [hCenter] using hw j⟩


/-- A degree or cut test is indexed by the ordered retained edges it
counts. Disjoint cluster sides ensure that each unordered edge occurs
at most once in a cut test. -/
theorem unorderedPair_injOn_product (A B : Finset V) (hAB : Disjoint A B) :
    Set.InjOn (fun p : V × V => s(p.1,p.2)) (↑(A ×ˢ B) : Set (V × V)) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact False.elim (Finset.disjoint_left.mp hAB (mem_product.mp hp).1 (mem_product.mp hq).2)

/-- One collection of real reserves simultaneously controls the ordered
edge counts of all specified tests, under their joint tail budget. -/
theorem exists_sampledSpecialReserves_of_ordered_tests {J : Type*} [Fintype J]
    [Fintype V] [LinearOrder V] (retained : SimpleGraph V)
    (P : J → Finset (V × V)) (i : J → Fin 5)
    (hEdge : ∀ j p, p ∈ P j → retained.Adj p.1 p.2)
    (hInj : ∀ j, Set.InjOn (fun p : V × V => s(p.1,p.2)) (↑(P j) : Set (V × V)))
    (M D : J → ℝ) (hM : ∀ j, 0 < M j)
    (hMean : ∀ j, specialReserveRate (i j) * (P j).card ≤ M j)
    (hD : ∀ j, 0 ≤ D j) (hD' : ∀ j, D j ≤ 2 * M j)
    (hUnion : (∑ j, 2 * Real.exp (-(D j ^ 2 / (4 * M j)))) < 1) :
    ∃ w : Sym2 V → Fin 5 × Bool, ∀ j,
      |((P j).filter (fun p => (sampledSpecialReserves retained w (i j)).Adj p.1 p.2)).card -
        specialReserveRate (i j) * (P j).card| < D j := by
  let f (p : V × V) := s(p.1,p.2)
  let S j := (P j).image f
  let dir j e := decide (∃ p ∈ P j, f p = e ∧ p.1 < p.2)
  have hDir (j : J) (p : V × V) (hp : p ∈ P j) :
      dir j (f p) = specialReserveDirection p.1 p.2 := by
    simp only [dir,specialReserveDirection,decide_eq_decide]
    constructor
    · rintro ⟨q,hq,he,hl⟩
      rwa [hInj j hq hp he] at hl
    · intro hl
      exact ⟨p,hp,rfl,hl⟩
  have hCard (j : J) : (S j).card = (P j).card := card_image_of_injOn (hInj j)
  obtain ⟨w,hw⟩ := exists_specialReserveLabels_of_count_budget S i dir M D hM
    (fun j => by simpa only [hCard] using hMean j) hD hD' hUnion
  refine ⟨w,fun j => ?_⟩
  have hTest :
      ((S j).filter (fun e => specialReserveAccept (i j) (dir j e) (w e))).card =
        ((P j).filter (fun p => (sampledSpecialReserves retained w (i j)).Adj p.1 p.2)).card := by
    have hImage :
        (S j).filter (fun e => specialReserveAccept (i j) (dir j e) (w e)) =
          ((P j).filter (fun p => (sampledSpecialReserves retained w (i j)).Adj p.1 p.2)).image f := by
      unfold S
      rw [filter_image]
      congr 1
      ext p
      simp only [mem_filter]
      exact and_congr_right fun hp => by
        rw [hDir j p hp,sampledSpecialReserves_adj]
        simp [hEdge j p hp,f]
    rw [hImage]
    exact card_image_of_injOn ((hInj j).mono (fun _ hp => (mem_filter.mp hp).1))
  simpa only [count,hTest,hCard] using hw j


/-- Linear many degree tests and at most a constant times four to the
order cut tests have a joint tail budget below one for large orders.
The constant can account for all five labels and a fixed collection
of partitions and refinements. -/
theorem eventual_specialReserve_test_budget (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2*C*(n:ℝ)*Real.exp (-(η^2*n/4)) +
        2*C*(4:ℝ)^n*Real.exp (-(η^2*(n:ℝ)^2/4)) < 1 := by
  let a := η^2/4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N,hN⟩ := exists_nested_sampling_budget (4*C) a 1 (by positivity) ha (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 ((2+a)/a))
  refine ⟨max N K,fun n hn => ?_⟩
  have hnK : (K:ℝ) ≤ n := by exact_mod_cast ((le_max_right N K).trans hn)
  have hn1 := (le_max_left (1:ℝ) ((2+a)/a)).trans (hK.le.trans hnK)
  have hnLarge := (div_le_iff₀ ha).mp
    ((le_max_right (1:ℝ) ((2+a)/a)).trans (hK.le.trans hnK))
  have hTwo : (2:ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1:ℝ)
    norm_num at h ⊢
    exact h
  have hFour : (4:ℝ) ≤ Real.exp 2 := by
    have h := mul_le_mul hTwo hTwo (by norm_num : (0:ℝ) ≤ 2) (Real.exp_pos _).le
    rw [← Real.exp_add] at h
    norm_num at h ⊢
    exact h
  have hPow : (4:ℝ)^n ≤ Real.exp (2*n) := by
    simpa only [← Real.exp_nat_mul,mul_comm] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hFour n
  have hCut : (4:ℝ)^n * Real.exp (-a*(n:ℝ)^2) ≤ Real.exp (-a*n) := by
    calc
      _ ≤ Real.exp (2*n) * Real.exp (-a*(n:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le
      _ = Real.exp (2*n-a*(n:ℝ)^2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hnLarge (Nat.cast_nonneg n)
        nlinarith only [h]
  have hSum := hN {n} (by simpa using (le_max_left N K).trans hn)
  rw [sum_singleton] at hSum
  have hScaled := mul_le_mul_of_nonneg_left hCut (show 0 ≤ 2*C by positivity)
  have hLinear := mul_le_mul_of_nonneg_right hn1
    (show 0 ≤ 2*C*Real.exp (-a*n) by positivity)
  have hEq₁ : -(η^2*(n:ℝ)/4) = -a*n := by dsimp [a]; ring
  have hEq₂ : -(η^2*(n:ℝ)^2/4) = -a*(n:ℝ)^2 := by dsimp [a]; ring
  rw [hEq₁,hEq₂]
  nlinarith only [hSum,hScaled,hLinear]


/-- A common host order for degree and cut tests, depending only on
their counting constant and the allowed discrepancy. -/
noncomputable def reserveTestOrder (C η : ℝ) : ℕ :=
  if h : 0 ≤ C ∧ 0 < η then max 1 (Classical.choose (eventual_specialReserve_test_budget C η h.1 h.2))
  else 0

theorem reserveTestOrder_spec (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) (n : ℕ)
    (hn : reserveTestOrder C η ≤ n) :
    0 < n ∧
      2*C*(n:ℝ)*Real.exp (-(η^2*n/4)) +
        2*C*(4:ℝ)^n*Real.exp (-(η^2*(n:ℝ)^2/4)) < 1 := by
  let h := eventual_specialReserve_test_budget C η hC hη
  have hN : max 1 (Classical.choose h) ≤ n := by
    simpa only [reserveTestOrder,dif_pos (And.intro hC hη),h] using hn
  exact ⟨(le_max_left _ _).trans hN,Classical.choose_spec h n ((le_max_right _ _).trans hN)⟩

/-- Relative cell discrepancies reduce to a single absolute discrepancy. -/
noncomputable def reserveAbsoluteError (τ ε δ : ℝ) : ℝ :=
  min 1 (min (δ*τ) (δ*(τ*ε)^2))

noncomputable def coarseSamplingOrder (cellsMax : ℕ) (τ ε δ : ℝ) : ℕ :=
  reserveTestOrder (max (cellsMax:ℝ) 1) (reserveAbsoluteError τ ε δ)

noncomputable def specialSamplingOrder (cellsMax : ℕ) (τ ε δ : ℝ) : ℕ :=
  reserveTestOrder (max (10*(cellsMax:ℝ)) 5) (reserveAbsoluteError τ ε δ)

/-- At large order, one sample meets all prescribed degree and cut
tolerances using only cardinal bounds on the two test families.
Here the ambient order bounds the degree test size and its square
bounds the cut test size. -/
theorem exists_sampledSpecialReserves_of_bounded_tests
    (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) (hηTwo : η ≤ 2) :
    ∀ (n : ℕ), reserveTestOrder C η ≤ n →
      ∀ {V : Type*} [Fintype V] [LinearOrder V]
        {J K : Type*} [Fintype J] [Fintype K]
        (retained : SimpleGraph V) (P : J ⊕ K → Finset (V × V)) (i : J ⊕ K → Fin 5),
      (∀ j p, p ∈ P j → retained.Adj p.1 p.2) →
      (∀ j, Set.InjOn (fun p : V × V => s(p.1,p.2)) (↑(P j) : Set (V × V))) →
      (∀ j : J, (P (.inl j)).card ≤ n) →
      (∀ k : K, (P (.inr k)).card ≤ n^2) →
      (Fintype.card J : ℝ) ≤ C*n → (Fintype.card K : ℝ) ≤ C*(4:ℝ)^n →
      ∃ w : Sym2 V → Fin 5 × Bool, ∀ j,
        |((P j).filter (fun p => (sampledSpecialReserves retained w (i j)).Adj p.1 p.2)).card -
          specialReserveRate (i j) * (P j).card| <
          η*(j.elim (fun _ => (n:ℝ)) (fun _ => (n:ℝ)^2)) := by
  intro n hn V _ _ J K _ _ retained P i hEdge hInj hDegree hCut hJ hK
  obtain ⟨hnPosNat,hBudget⟩ := reserveTestOrder_spec C η hC hη n hn
  have hnPos : (0:ℝ) < n := by exact_mod_cast hnPosNat
  let M : J ⊕ K → ℝ := Sum.elim (fun _ => (n:ℝ)) (fun _ => (n:ℝ)^2)
  have hM (j : J ⊕ K) : 0 < M j := by cases j <;> dsimp [M] <;> positivity
  have hCard (j : J ⊕ K) : ((P j).card : ℝ) ≤ M j := by
    cases j with
    | inl j =>
      change ((P (.inl j)).card : ℝ) ≤ (n:ℝ)
      exact_mod_cast hDegree j
    | inr k =>
      change ((P (.inr k)).card : ℝ) ≤ (n:ℝ)^2
      exact_mod_cast hCut k
  have hMean (j : J ⊕ K) : specialReserveRate (i j) * (P j).card ≤ M j := by
    refine (mul_le_of_le_one_left (Nat.cast_nonneg _) ?_).trans (hCard j)
    unfold specialReserveRate
    split_ifs <;> norm_num
  refine exists_sampledSpecialReserves_of_ordered_tests retained P i hEdge hInj M
    (fun j => η*M j) hM hMean
    (fun j => mul_nonneg hη.le (hM j).le)
    (fun j => mul_le_mul_of_nonneg_right hηTwo (hM j).le) ?_
  have hRatio (j : J ⊕ K) : (η*M j)^2/(4*M j) = η^2*M j/4 := by
    field_simp [(hM j).ne']
  simp only [hRatio,Fintype.sum_sum_type,M,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,nsmul_eq_mul]
  have hLeft := mul_le_mul_of_nonneg_right hJ
    (show 0 ≤ 2*Real.exp (-(η^2*n/4)) by positivity)
  have hRight := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ 2*Real.exp (-(η^2*(n:ℝ)^2/4)) by positivity)
  exact (show _ ≤ _ from by nlinarith only [hLeft,hRight]).trans_lt
    hBudget

end OverfullWork.ChenShan
