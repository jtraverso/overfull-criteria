module

public import OverfullWork.ChenShanOriginalEdgeSampling
public import OverfullWork.ChenShanSpecialReserveDiscrepancies
public import OverfullWork.ChenShanSpecialReserveTransfer
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

private theorem ordered_test_budget (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ (n : ℕ), reserveTestOrder C η ≤ n →
      ∀ {J K : Type*} [Fintype J] [Fintype K],
      (Fintype.card J : ℝ) ≤ C*n → (Fintype.card K : ℝ) ≤ C*(4:ℝ)^n →
      let M : J ⊕ K → ℝ := Sum.elim (fun _ => (n:ℝ)) (fun _ => (n:ℝ)^2)
      (0:ℝ) < n ∧ (∑ j, 2*Real.exp (-((η*M j)^2/(4*M j)))) < 1 := by
  intro n hn J K _ _ hJ hK M
  obtain ⟨hnPosNat,hBudget⟩ := reserveTestOrder_spec C η hC hη n hn
  have hnPos : (0:ℝ) < n := by exact_mod_cast hnPosNat
  refine ⟨hnPos,?_⟩
  have hRatio (j : J ⊕ K) : (η*M j)^2/(4*M j) = η^2*M j/4 := by
    have hM : 0 < M j := by cases j <;> dsimp [M] <;> positivity
    field_simp [hM.ne']
  simp only [hRatio,Fintype.sum_sum_type,M,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul]
  have hL := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 2*Real.exp (-(η^2*n/4)) by positivity)
  have hR := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ 2*Real.exp (-(η^2*(n:ℝ)^2/4)) by positivity)
  exact (show _ ≤ _ from by nlinarith only [hL,hR]).trans_lt hBudget

variable {I : Type*} [Fintype I]

/-- Sample original edges with an arbitrary rate on each unordered edge.
One sample controls the degree into every listed opposite cell and
the edge count on every disjoint rectangle. For blocks of a coarse
pair the rates will be constant, so the weighted sum is a scaled
host count. -/
theorem exists_normalization_sample
    (η : ℝ) (hη : 0 < η) (hηTwo : η ≤ 2)
    (cellsMax : ℕ := Fintype.card I) (hCellsMax : Fintype.card I ≤ cellsMax := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], reserveTestOrder (max (cellsMax:ℝ) 1) η ≤ Fintype.card V →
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
  let C : ℝ := max (cellsMax : ℝ) 1
  have hN := ordered_test_budget C η (zero_le_one.trans (le_max_right _ _)) hη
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
    exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hCellsMax : (Fintype.card I:ℝ) ≤ cellsMax).trans
      (le_max_left _ _)) (Nat.cast_nonneg _)
  have hK : (Fintype.card K : ℝ) ≤ C*(4:ℝ)^n := by
    simp only [K,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_right (cellsMax : ℝ) 1)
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

/-- Sample each unordered edge at the rate for its coarse pair. One
sample gives relative degree and density discrepancies on all the
listed test cells. -/
theorem exists_coarse_rate_sample {I K : Type*} [Fintype I]
    (τ ε δ : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hδ : 0 < δ)
    (cellsMax : ℕ := Fintype.card I) (hCellsMax : Fintype.card I ≤ cellsMax := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], coarseSamplingOrder cellsMax τ ε δ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (A : I → Finset V)
        (owner : V → K) (parent : I → K) (rate : K → K → ℝ),
      (∀ i x, x ∈ A i → owner x = parent i) →
      (∀ i, τ*Fintype.card V ≤ ((A i).card : ℝ)) →
      (∀ a b, rate a b = rate b a) → (∀ a b, 0 ≤ rate a b) → (∀ a b, rate a b ≤ 1) →
      ∃ S : SimpleGraph V, S ≤ G ∧
        (∀ x i, x ∉ A i →
          |(((A i).filter (S.Adj x)).card : ℝ) -
            rate (owner x) (parent i)*((A i).filter (G.Adj x)).card| ≤ δ*(A i).card) ∧
        (∀ i j, Disjoint (A i) (A j) → ∀ X ⊆ A i, ∀ Y ⊆ A j,
          ε*((A i).card:ℝ) ≤ X.card → ε*((A j).card:ℝ) ≤ Y.card →
          |density (retainedDigraph S) X Y -
            rate (parent i) (parent j)*density (retainedDigraph G) X Y| ≤ δ) := by
  let η := min 1 (min (δ*τ) (δ*(τ*ε)^2))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη₂ : η ≤ 2 := (min_le_left _ _).trans (by norm_num)
  intro V _ hn G A owner parent rate hParent hCells hSym hRate₀ hRate₁
  have hN := exists_normalization_sample (I := I) η hη hη₂ cellsMax hCellsMax (V := V)
  let p : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y => rate (owner x) (owner y),fun x y => hSym (owner x) (owner y)⟩
  have hp (x y : V) : p s(x,y) = rate (owner x) (owner y) := rfl
  obtain ⟨S,hSG,hDegree,hCut⟩ := hN hn G A p
    (fun e => Sym2.inductionOn e (fun _ _ => hRate₀ _ _))
    (fun e => Sym2.inductionOn e (fun _ _ => hRate₁ _ _))
  let n : ℝ := Fintype.card V
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨S,hSG,?_,?_⟩
  · intro x i hx
    have hCenter : (∑ y ∈ (A i).filter (G.Adj x), p s(x,y)) =
        rate (owner x) (parent i)*((A i).filter (G.Adj x)).card := by
      calc
        _ = ∑ _y ∈ (A i).filter (G.Adj x), rate (owner x) (parent i) := by
          apply sum_congr rfl
          intro y hy
          rw [hp,hParent i y (mem_filter.mp hy).1]
        _ = _ := by simp [mul_comm]
    have h := hDegree x i hx
    rw [hCenter] at h
    calc
      _ ≤ η*n := h.le
      _ ≤ (δ*τ)*n := mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) hn₀
      _ = δ*(τ*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCells i) hδ.le
  · intro i j hij X hX Y hY hx hy
    let r := rate (parent i) (parent j)
    have hCenter : (∑ q ∈ (X ×ˢ Y).filter (fun q => G.Adj q.1 q.2), p s(q.1,q.2)) =
        r*incidences (retainedDigraph G) X Y := by
      calc
        _ = ∑ _q ∈ (X ×ˢ Y).filter (fun q => G.Adj q.1 q.2), r := by
          apply sum_congr rfl
          intro q hq
          have hm := mem_product.mp (mem_filter.mp hq).1
          rw [hp,hParent i q.1 (hX hm.1),hParent j q.2 (hY hm.2)]
        _ = _ := by
          have hc := card_filter_product_adj (retainedDigraph G) X Y
          change ((X ×ˢ Y).filter (fun q => G.Adj q.1 q.2)).card =
            incidences (retainedDigraph G) X Y at hc
          simp only [sum_const,nsmul_eq_mul,hc,mul_comm]
    have h := hCut X Y (hij.mono hX hY)
    rw [hCenter] at h
    apply scaled_density_of_incidence_discrepancy _ _ _ _ hδ.le
    have hSize (i : I) (T : Finset V) (hT : ε*((A i).card:ℝ) ≤ T.card) :
        (τ*ε)*n ≤ (T.card : ℝ) := by
      rw [mul_comm τ ε,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hCells i) hε.le).trans hT
    have hArea := mul_le_mul (hSize i X hx) (hSize j Y hy)
      (show 0 ≤ (τ*ε)*n by positivity) (Nat.cast_nonneg _)
    calc
      _ ≤ η*n^2 := h.le
      _ ≤ (δ*(τ*ε)^2)*n^2 := mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg n)
      _ = δ*(((τ*ε)*n)*((τ*ε)*n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hArea hδ.le

end OverfullWork.ChenShan
