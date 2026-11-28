module

public import OverfullWork.ChenShanOriginalEdgeSampling
public import OverfullWork.ChenShanSpecialReserveDiscrepancies
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

private theorem ordered_test_budget (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ {J K : Type*} [Fintype J] [Fintype K],
      (Fintype.card J : ℝ) ≤ C*n → (Fintype.card K : ℝ) ≤ C*(4:ℝ)^n →
      let M : J ⊕ K → ℝ := Sum.elim (fun _ => (n:ℝ)) (fun _ => (n:ℝ)^2)
      (0:ℝ) < n ∧ (∑ j, 2*Real.exp (-((η*M j)^2/(4*M j)))) < 1 := by
  obtain ⟨N,hN⟩ := eventual_specialReserve_test_budget C η hC hη
  refine ⟨max 1 N,?_⟩
  intro n hn J K _ _ hJ hK M
  have hnPos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (le_max_left 1 N).trans hn)
  refine ⟨hnPos,?_⟩
  have hRatio (j : J ⊕ K) : (η*M j)^2/(4*M j) = η^2*M j/4 := by
    have hM : 0 < M j := by cases j <;> dsimp [M] <;> positivity
    field_simp [hM.ne']
  simp only [hRatio,Fintype.sum_sum_type,M,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul]
  have hL := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 2*Real.exp (-(η^2*n/4)) by positivity)
  have hR := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ 2*Real.exp (-(η^2*(n:ℝ)^2/4)) by positivity)
  exact (show _ ≤ _ from by nlinarith only [hL,hR]).trans_lt (hN n ((le_max_right 1 N).trans hn))

variable {I : Type*} [Fintype I]

/-- Sample original edges with an arbitrary rate on each unordered edge.
One sample controls the degree into every listed opposite cell and
the edge count on every disjoint rectangle. For blocks of a coarse
pair the rates will be constant, so the weighted sum is a scaled
host count. -/
theorem exists_normalization_sample
    (η : ℝ) (hη : 0 < η) (hηTwo : η ≤ 2) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (O : SimpleGraph V) (A : I → Finset V) (p : Sym2 V → ℝ),
      (∀ e, 0 ≤ p e) → (∀ e, p e ≤ 1) →
      ∃ S : SimpleGraph V, S ≤ O ∧
        (∀ x i, x ∉ A i →
          |(((A i).filter (S.Adj x)).card : ℝ) -
            ∑ y ∈ (A i).filter (O.Adj x), p s(x,y)| < η*Fintype.card V) ∧
        (∀ X Y : Finset V, Disjoint X Y →
          |(incidences (retainedDigraph S) X Y : ℝ) -
            ∑ q ∈ (X ×ˢ Y).filter (fun q => O.Adj q.1 q.2), p s(q.1,q.2)| <
              η*(Fintype.card V : ℝ)^2) := by
  let C : ℝ := max (Fintype.card I : ℝ) 1
  obtain ⟨N,hN⟩ := ordered_test_budget C η (zero_le_one.trans (le_max_right _ _)) hη
  refine ⟨N,?_⟩
  intro V _ hn O A p hp hpOne
  let J := V × I
  let K := Finset V × Finset V
  let n := Fintype.card V
  let rect (X Y : Finset V) := (X ×ˢ Y).filter (fun q => O.Adj q.1 q.2)
  let X : J ⊕ K → Finset V := Sum.elim (fun q => {q.1}) Prod.fst
  let Y : J ⊕ K → Finset V := Sum.elim (fun q => A q.2) Prod.snd
  let P (j : J ⊕ K) := if Disjoint (X j) (Y j) then rect (X j) (Y j) else ∅
  let M : J ⊕ K → ℝ := Sum.elim (fun _ => (n:ℝ)) (fun _ => (n:ℝ)^2)
  have hSub (j : J ⊕ K) : P j ⊆ X j ×ˢ Y j := by
    unfold P
    split_ifs
    · exact filter_subset _ _
    · exact empty_subset _
  have hJ : (Fintype.card J : ℝ) ≤ C*n := by
    simp only [J,Fintype.card_prod,Nat.cast_mul]
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hK : (Fintype.card K : ℝ) ≤ C*(4:ℝ)^n := by
    simp only [K,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_right (Fintype.card I : ℝ) 1)
        (show 0 ≤ (2:ℝ)^n*2^n by positivity)
  obtain ⟨hnPos,hBudget⟩ := hN n hn hJ hK
  have hM (j : J ⊕ K) : 0 < M j := by cases j <;> dsimp [M] <;> positivity
  have hCard (j : J ⊕ K) : ((P j).card : ℝ) ≤ M j := by
    have h := card_le_card (hSub j)
    rw [card_product] at h
    cases j with
    | inl j =>
      change ((P (.inl j)).card : ℝ) ≤ (n:ℝ)
      apply Nat.cast_le.mpr
      simpa [X,Y] using h.trans (show (({j.1} : Finset V).card)*(A j.2).card ≤ n by
        simpa using card_le_univ (A j.2))
    | inr k =>
      change ((P (.inr k)).card : ℝ) ≤ (n:ℝ)^2
      exact_mod_cast h.trans (by rw [pow_two]; exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _))
  have hMean (j : J ⊕ K) : (∑ q ∈ P j, p s(q.1,q.2)) ≤ M j := by
    calc
      _ ≤ ∑ _q ∈ P j, (1:ℝ) := sum_le_sum fun q _ => hpOne _
      _ = ((P j).card : ℝ) := by simp
      _ ≤ _ := hCard j
  obtain ⟨S,hSO,hS⟩ := exists_original_edge_sample_of_ordered_tests O p hp hpOne P
    (fun j q hq => by
      unfold P at hq
      split_ifs at hq
      · exact (mem_filter.mp hq).2
      · exact (notMem_empty _ hq).elim)
    (fun j => by
      unfold P
      split_ifs with h
      · exact (unorderedPair_injOn_product _ _ h).mono (filter_subset _ _)
      · simp)
    M (fun j => η*M j) hM hMean (fun j => mul_nonneg hη.le (hM j).le)
    (fun j => mul_le_mul_of_nonneg_right hηTwo (hM j).le) hBudget
  have hFilter (B D : Finset V) :
      (rect B D).filter (fun q => S.Adj q.1 q.2) =
        (B ×ˢ D).filter (fun q => S.Adj q.1 q.2) := by
    ext q
    simp only [rect,mem_filter,and_assoc]
    exact and_congr_right fun _ => ⟨And.right,fun h => ⟨hSO h,h⟩⟩
  refine ⟨S,hSO,?_,?_⟩
  · intro x i hx
    have hDis : Disjoint ({x} : Finset V) (A i) := by simpa using hx
    have h := hS (.inl (x,i))
    change |(((if Disjoint ({x} : Finset V) (A i) then rect {x} (A i) else ∅).filter
      (fun q => S.Adj q.1 q.2)).card : ℝ) -
      ∑ q ∈ (if Disjoint ({x} : Finset V) (A i) then rect {x} (A i) else ∅), p s(q.1,q.2)| <
      η*(n:ℝ) at h
    rw [ite_eq_left hDis,hFilter] at h
    simp only [rect,card_eq_sum_ones,sum_filter,sum_product,sum_singleton] at h ⊢
    exact h
  · intro B D hDis
    have h := hS (.inr (B,D))
    change |(((if Disjoint B D then rect B D else ∅).filter (fun q => S.Adj q.1 q.2)).card : ℝ) -
      ∑ q ∈ (if Disjoint B D then rect B D else ∅), p s(q.1,q.2)| < η*(n:ℝ)^2 at h
    rw [ite_eq_left hDis,hFilter] at h
    have hInc := card_filter_product_adj (retainedDigraph S) B D
    change ((B ×ˢ D).filter (fun q => S.Adj q.1 q.2)).card =
      incidences (retainedDigraph S) B D at hInc
    rwa [hInc] at h

end OverfullWork.ChenShan
