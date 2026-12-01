module

public import OverfullWork.ChenShanSpecialReserveSampling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Use both orientations of every retained edge for the reference counts. -/
def retainedDigraph (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

omit [Fintype V] in
theorem card_filter_product_adj (D : Digraph V) (X Y : Finset V) :
    ((X ×ˢ Y).filter (fun q => D.Adj q.1 q.2)).card = incidences D X Y := by
  simp only [card_eq_sum_ones, sum_filter, sum_product, incidences, inNeighbours]
  rw [sum_comm]

omit [Fintype V] in
private theorem card_filter_singleton_product_adj (D : Digraph V) (A : Finset V) (v : V) :
    (({v} ×ˢ A).filter (fun q => D.Adj q.1 q.2)).card = (A.filter (D.Adj v)).card := by
  simp only [card_eq_sum_ones, sum_filter, sum_product, sum_singleton]

omit [Fintype V] in
private theorem card_filter_product_singleton_adj (D : Digraph V) (A : Finset V) (v : V) :
    ((A ×ˢ {v}).filter (fun q => D.Adj q.1 q.2)).card = (A.filter (fun x => D.Adj x v)).card := by
  simp only [card_eq_sum_ones, sum_filter, sum_product, sum_singleton]

private theorem outProfile_eq_filter (D : Digraph V) (A : Finset V) (v : V) :
    profileCount A (outProfile D v) = (A.filter (D.Adj v)).card := by
  unfold profileCount outProfile
  congr 2
  ext x
  simp

private theorem inProfile_eq_filter (D : Digraph V) (A : Finset V) (v : V) :
    profileCount A (inProfile D v) = (A.filter (fun x => D.Adj x v)).card := by
  unfold profileCount inProfile
  congr 2
  ext x
  simp

omit [Fintype V] in
private theorem sampled_adj_retained [LinearOrder V] (G : SimpleGraph V)
    (w : Sym2 V → Fin 5 × Bool) (i : Fin 5) {x y : V}
    (h : (sampledSpecialReserves G w i).Adj x y) : G.Adj x y :=
  ((sampledSpecialReserves_adj G w i x y).mp h).1

/-- One sample controls both degree directions into each listed cell and
all rectangular counts between disjoint sets. The list may contain
the coarse clusters, both refinements, and their common refinement. -/
theorem exists_sampledSpecialReserves_profile_cut_discrepancies {I : Type*} [Fintype I]
    (η : ℝ) (hη : 0 < η) (hηTwo : η ≤ 2)
    (cellsMax : ℕ := Fintype.card I) (hCellsMax : Fintype.card I ≤ cellsMax := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V] [LinearOrder V], reserveTestOrder (max (10*(cellsMax:ℝ)) 5) η ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (A : I → Finset V),
      ∃ w : Sym2 V → Fin 5 × Bool,
        (∀ i j v, |profileCount (A j) (outProfile (sampledSpecialReserves G w i) v) -
          specialReserveRate i * profileCount (A j) (outProfile (retainedDigraph G) v)| <
          η * Fintype.card V) ∧
        (∀ i j v, |profileCount (A j) (inProfile (sampledSpecialReserves G w i) v) -
          specialReserveRate i * profileCount (A j) (inProfile (retainedDigraph G) v)| <
          η * Fintype.card V) ∧
        (∀ i X Y, Disjoint X Y →
          |(incidences (sampledSpecialReserves G w i) X Y : ℝ) -
            specialReserveRate i * incidences (retainedDigraph G) X Y| <
          η * (Fintype.card V : ℝ)^2) := by
  let C : ℝ := max (10 * (cellsMax:ℝ)) 5
  have hN := exists_sampledSpecialReserves_of_bounded_tests C η
    ((by norm_num : (0:ℝ) ≤ 5).trans (le_max_right _ _)) hη hηTwo
  intro V _ _ hn G A
  let J := Fin 5 × I × V × Bool
  let K := Fin 5 × Finset V × Finset V
  let rectangle (X Y : Finset V) :=
    (X ×ˢ Y).filter (fun q => G.Adj q.1 q.2)
  let P : J ⊕ K → Finset (V × V) := Sum.elim
    (fun ⟨_,j,v,b⟩ => if b then rectangle {v} (A j) else rectangle (A j) {v})
    (fun ⟨_,X,Y⟩ => if Disjoint X Y then rectangle X Y else ∅)
  let label : J ⊕ K → Fin 5 := Sum.elim Prod.fst Prod.fst
  have sub (X Y : Finset V) : rectangle X Y ⊆ X ×ˢ Y := filter_subset _ _
  have hEdge (j : J ⊕ K) (q : V × V) (hq : q ∈ P j) : G.Adj q.1 q.2 := by
    cases j with
    | inl j =>
      obtain ⟨i,j,v,b⟩ := j
      cases b <;> exact (mem_filter.mp hq).2
    | inr k =>
      obtain ⟨i,X,Y⟩ := k
      change q ∈ (if Disjoint X Y then rectangle X Y else ∅) at hq
      split_ifs at hq
      · exact (mem_filter.mp hq).2
      · exact (notMem_empty q hq).elim
  have hInj (j : J ⊕ K) :
      Set.InjOn (fun q : V × V => s(q.1,q.2)) (↑(P j) : Set (V × V)) := by
    cases j with
    | inl j =>
      obtain ⟨i,j,v,b⟩ := j
      rintro ⟨x,y⟩ hx ⟨u,z⟩ hy h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · cases b
        · have hy' : y = v := mem_singleton.mp (mem_product.mp (sub _ _ hx)).2
          have hx' : x = v := mem_singleton.mp (mem_product.mp (sub _ _ hy)).2
          simp [hx',hy']
        · have hx' : x = v := mem_singleton.mp (mem_product.mp (sub _ _ hx)).1
          have hy' : y = v := mem_singleton.mp (mem_product.mp (sub _ _ hy)).1
          simp [hx',hy']
    | inr k =>
      obtain ⟨i,X,Y⟩ := k
      change Set.InjOn _ (↑(if Disjoint X Y then rectangle X Y else ∅) : Set (V × V))
      split_ifs with h
      · exact (unorderedPair_injOn_product X Y h).mono (sub X Y)
      · simp
  have hDegree (j : J) : (P (.inl j)).card ≤ Fintype.card V := by
    obtain ⟨i,j,v,b⟩ := j
    cases b
    · exact (card_le_card (sub _ _)).trans (by simpa [card_product] using card_le_univ (A j))
    · exact (card_le_card (sub _ _)).trans (by simpa [card_product] using card_le_univ (A j))
  have hCut (k : K) : (P (.inr k)).card ≤ (Fintype.card V)^2 := by
    obtain ⟨i,X,Y⟩ := k
    change (if Disjoint X Y then rectangle X Y else ∅).card ≤ _
    split_ifs
    · exact (card_le_card (sub _ _)).trans
        (by rw [card_product,pow_two]; exact Nat.mul_le_mul (card_le_univ X) (card_le_univ Y))
    · simp
  have hJ : (Fintype.card J : ℝ) ≤ C * Fintype.card V := by
    simp only [J,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ = (10 * Fintype.card I : ℝ) * Fintype.card V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (by exact_mod_cast hCellsMax : (Fintype.card I:ℝ) ≤ cellsMax)
        (by norm_num : (0:ℝ) ≤ 10)).trans (le_max_left _ _)) (Nat.cast_nonneg _)
  have hK : (Fintype.card K : ℝ) ≤ C * (4:ℝ)^(Fintype.card V) := by
    simp only [K,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_pow]
    calc
      _ = (5:ℝ) * 4^(Fintype.card V) := by rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨w,hw⟩ := hN _ hn G P label hEdge hInj hDegree hCut hJ hK
  have hFilter (i : Fin 5) (X Y : Finset V) :
      (rectangle X Y).filter (fun q => (sampledSpecialReserves G w i).Adj q.1 q.2) =
      (X ×ˢ Y).filter (fun q => (sampledSpecialReserves G w i).Adj q.1 q.2) := by
    ext q
    simp only [rectangle,mem_filter,and_assoc]
    exact and_congr_right fun _ => ⟨And.right,fun h => ⟨sampled_adj_retained G w i h,h⟩⟩
  refine ⟨w,?_,?_,?_⟩
  · intro i j v
    have h := hw (.inl (i,j,v,true))
    change |(((rectangle {v} (A j)).filter _).card : ℝ) -
      specialReserveRate i * (rectangle {v} (A j)).card| < _ at h
    have hc : (rectangle {v} (A j)).card = ((A j).filter (G.Adj v)).card :=
      card_filter_singleton_product_adj (retainedDigraph G) (A j) v
    rw [hFilter,card_filter_singleton_product_adj,hc] at h
    rw [outProfile_eq_filter,outProfile_eq_filter]
    exact h
  · intro i j v
    have h := hw (.inl (i,j,v,false))
    change |(((rectangle (A j) {v}).filter _).card : ℝ) -
      specialReserveRate i * (rectangle (A j) {v}).card| < _ at h
    have hc : (rectangle (A j) {v}).card = ((A j).filter (fun x => G.Adj x v)).card :=
      card_filter_product_singleton_adj (retainedDigraph G) (A j) v
    rw [hFilter,card_filter_product_singleton_adj,hc] at h
    rw [inProfile_eq_filter,inProfile_eq_filter]
    exact h
  · intro i X Y hXY
    have h := hw (.inr (i,X,Y))
    change |(((if Disjoint X Y then rectangle X Y else ∅).filter _).card : ℝ) -
      specialReserveRate i * (if Disjoint X Y then rectangle X Y else ∅).card| < _ at h
    rw [ite_eq_left hXY,hFilter,card_filter_product_adj] at h
    have hc : (rectangle X Y).card = incidences (retainedDigraph G) X Y :=
      card_filter_product_adj (retainedDigraph G) X Y
    simpa only [hc,label,Sum.elim_inr] using h

end OverfullWork.ChenShan
