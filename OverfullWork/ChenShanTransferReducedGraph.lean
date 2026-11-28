module

public import OverfullWork.BipartiteRobustMargin
public import OverfullWork.LooplessEndpointContraction
public import OverfullWork.ChenShanTransferCongestion
public import OverfullWork.ChenShanTransferRequests
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Index an opposite cluster by the index of its predecessor on the
base cycle. In the resulting transfer digraph the matched edges become
loops and are discarded. -/
def chenShanTransferGraph (a b : I ↪ V) : Digraph I :=
  DirectedEndpointContraction.looplessContracted ⟨G.Adj⟩ a b

omit [Fintype V] [DecidableEq V] in
private theorem transfer_row_out (a b : I ↪ V) (i : I) :
    (univ.filter (fun j => (chenShanTransferGraph G a b).Adj i j)) =
      ((univ : Finset I).filter (fun j => G.Adj (a i) (b j))).erase i := by
  ext j
  simp only [mem_filter,mem_univ,true_and,mem_erase]
  change (i ≠ j ∧ G.Adj (a i) (b j)) ↔ _
  exact and_congr ne_comm Iff.rfl

omit [Fintype I] [Fintype V] [DecidableEq V] in
private theorem transfer_row_in (a b : I ↪ V) (S : Finset I) (j : I) :
    (S.filter (fun i => (chenShanTransferGraph G a b).Adj i j)) =
      (S.filter (fun i => G.Adj (a i) (b j))).erase j := by
  ext i
  simp only [mem_erase,mem_filter]
  change (i ∈ S ∧ (i ≠ j ∧ G.Adj (a i) (b j))) ↔ _
  tauto

omit [Fintype I] in
private theorem crossing_profile_map (a : I ↪ V) (S : Finset I) (v : V) :
    PrunedCore.neighboursIn G (S.map a) v = (S.filter (fun i => G.Adj v (a i))).card := by
  rw [RobustExpansion.neighboursIn_eq_filter_card]
  have he : (S.map a).filter (G.Adj v) = (S.filter (fun i => G.Adj v (a i))).map a := by
    ext x
    simp only [mem_map,mem_filter]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hadj⟩
      exact ⟨i,⟨hi,hadj⟩,rfl⟩
    · rintro ⟨i,⟨hi,hadj⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hadj⟩
  rw [he,card_map]

private theorem erase_loses_at_most_one {X : Type*} (A : Finset X) (x : X) :
    A.card ≤ (A.erase x).card+1 := by
  by_cases hx : x ∈ A
  · rw [card_erase_of_mem hx]
    have hp := card_pos.mpr ⟨x,hx⟩
    omega
  · simp [erase_eq_of_notMem hx]

/-- Relabeling the two sides preserves each row; deleting its diagonal
entry costs at most one. -/
theorem chenShanTransferGraph_semidegrees (a b : I ↪ V) (i : I) :
    PrunedCore.neighboursIn G (univ.map b) (a i) ≤ outDegree (chenShanTransferGraph G a b) i + 1 ∧
    PrunedCore.neighboursIn G (univ.map a) (b i) ≤ inDegree (chenShanTransferGraph G a b) i + 1 := by
  constructor
  · rw [crossing_profile_map, outDegree,transfer_row_out]
    exact erase_loses_at_most_one _ _
  · rw [crossing_profile_map, inDegree,inNeighbours,transfer_row_in]
    have he : (univ.filter (fun j => G.Adj (b i) (a j))) =
        (univ.filter (fun j => G.Adj (a j) (b i))) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      exact G.adj_comm _ _
    rw [he]
    exact erase_loses_at_most_one _ _

/-- Directional bipartite expansion transfers to the indexed digraph
with one unit of slack in the robust parameter. Apply with the two
side embeddings exchanged to get the other transfer digraph. -/
theorem chenShanTransferGraph_robust (a b : I ↪ V) (r t s : ℕ)
    (hGrow : BipartiteRobustMargin.ExpandsTo G (univ.map a) (univ.map b) r t)
    (hSlack : s+1 ≤ r) : IsRobustAt (chenShanTransferGraph G a b) s t := by
  intro S hLo hHi
  let D := chenShanTransferGraph G a b
  have hLift : S.map a ⊆ univ.map a := map_subset_map.mpr (subset_univ _)
  have h := hGrow (S.map a) hLift (by simpa only [card_map] using hLo)
    (by simpa only [card_map,card_univ] using hHi)
  rw [card_map] at h
  have hSub : BipartiteRobustMargin.neighbours G (univ.map b) r (S.map a) ⊆
      (neighbourhood D s S).map b := by
    intro v hv
    obtain ⟨hvB,hvN⟩ := mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_map.mp hvB
    rw [crossing_profile_map] at hvN
    have hEq : (S.filter (fun i => G.Adj (b j) (a i))) =
        (S.filter (fun i => G.Adj (a i) (b j))) := by
      ext i
      simp only [mem_filter]
      exact and_congr_right fun _ => G.adj_comm _ _
    rw [hEq] at hvN
    have hLoss : (S.filter (fun i => G.Adj (a i) (b j))).card ≤ inNeighbours D S j+1 := by
      rw [inNeighbours,transfer_row_in]
      exact erase_loses_at_most_one _ _
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
  have hCard := card_le_card hSub
  rw [card_map] at hCard
  change S.card+s ≤ (neighbourhood D s S).card
  omega


/-- Run the congestion argument on the transfer graph itself. A unit
of crossing degree pays for loop deletion. The congestion budget
uses the integer quotient of total path length by the forbidden-set
allowance, plus one. -/
theorem exists_chenShan_reduced_transfer_schedule (a b : I ↪ V)
    (r r' t z q startCap endCap : ℕ)
    (hGrow : BipartiteRobustMargin.ExpandsTo G (univ.map a) (univ.map b) (r+1) t)
    (hr' : 0 < r') (hBudget : z+r' ≤ r)
    (hA : ∀ i, t+z+1 ≤ PrunedCore.neighboursIn G (univ.map b) (a i))
    (hB : ∀ i, t+1 ≤ PrunedCore.neighboursIn G (univ.map a) (b i))
    (src dst : Fin q → I) (localMove : Fin q → Bool)
    (hSrc : ∀ i, ((univ : Finset (Fin q)).filter (fun j => src j = i)).card ≤ startCap)
    (hDst : ∀ i, ((univ : Finset (Fin q)).filter (fun j => dst j = i ∧ localMove j = true)).card ≤ endCap) :
    let L := Fintype.card I/r'+3
    let c := q*L/(z+1)+1
    ∃ tails : Fin q → List I,
      (∀ j, DirectedListRoutes.Route (chenShanTransferGraph G a b) (src j) (dst j) (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ L) ∧
      ∀ i, transferDepartureCount src dst tails localMove i ≤ c+startCap+endCap := by
  intro L c
  have hRobust := chenShanTransferGraph_robust G a b (r+1) t r hGrow le_rfl
  have hOut (i : I) : t+z ≤ outDegree (chenShanTransferGraph G a b) i := by
    have hh := (hA i).trans (chenShanTransferGraph_semidegrees G a b i).1
    omega
  have hIn (i : I) : t ≤ inDegree (chenShanTransferGraph G a b) i := by
    have hh := (hB i).trans (chenShanTransferGraph_semidegrees G a b i).2
    omega
  have hCharge : q*L < c*(z+1) := by
    dsimp only [c]
    calc
      _ < (z+1)*(q*L/(z+1)+1) := Nat.lt_mul_div_succ (q*L) (Nat.succ_pos z)
      _ = _ := Nat.mul_comm _ _
  exact exists_transfer_schedule_with_bounded_departures (chenShanTransferGraph G a b)
    r r' t z c q startCap endCap hRobust hr' hBudget hOut hIn hCharge src dst localMove hSrc hDst

/-- At most three times the number of indices times the common deficit
is routed. If the allowable forbidden set is a fixed fraction of the
indices, the intermediate congestion depends linearly on the deficit,
with a coefficient independent of the number of indices. -/
theorem transfer_congestion_le_deficit (h q u L z K : ℕ)
    (hRequests : q ≤ 3*h*u) (hScale : h ≤ K*(z+1)) :
    q*L/(z+1)+1 ≤ 3*K*L*u+1 := by
  apply Nat.add_le_add_right
  have h₁ := Nat.mul_le_mul_right L hRequests
  have h₂ := Nat.mul_le_mul_left (3*u*L) hScale
  have hProd : q*L ≤ (3*K*L*u)*(z+1) := by
    calc
      _ ≤ 3*h*u*L := h₁
      _ = (3*u*L)*h := by ring
      _ ≤ (3*u*L)*(K*(z+1)) := h₂
      _ = _ := by ring
  exact (Nat.div_le_iff_le_mul (Nat.succ_pos z)).mpr (hProd.trans (Nat.le_add_right _ _))


/-- Generate the three-cell surplus and deficit requests and route them
on the loopless transfer graph for one label class. -/
theorem exists_chenShan_three_cell_reduced_schedule (a b : I ↪ V)
    (r r' t z u K startCap : ℕ)
    (hGrow : BipartiteRobustMargin.ExpandsTo G (univ.map a) (univ.map b) (r+1) t)
    (hr' : 0 < r') (hBudget : z+r' ≤ r)
    (hA : ∀ i, t+z+1 ≤ PrunedCore.neighboursIn G (univ.map b) (a i))
    (hB : ∀ i, t+1 ≤ PrunedCore.neighboursIn G (univ.map a) (b i))
    (hScale : Fintype.card I ≤ K*(z+1))
    (added : I → ℕ) (hTotal : (∑ i, added i) = 3*Fintype.card I*u)
    (hStart : ∀ i, added i-u ≤ startCap) :
    let q := ∑ i, (added i-u)
    let L := Fintype.card I/r'+3
    ∃ (src : Fin q → I) (dst : Fin q → I × Fin 3) (tails : Fin q → List I),
      (∀ i, (univ.filter (fun j => src j = i)).card = added i-u) ∧
      (∀ i k, (univ.filter (fun j => dst j = (i,k))).card = if k = 0 then u-added i else u) ∧
      (∀ j, DirectedListRoutes.Route (chenShanTransferGraph G a b) (src j) (dst j).1 (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ L) ∧
      ∀ i, transferDepartureCount src (fun j => (dst j).1) tails
        (fun j => decide ((dst j).2 ≠ 0)) i ≤ 3*K*L*u+1+startCap+2*u := by
  intro q L
  obtain ⟨src,dst,hSrc,hDst,hQ⟩ := exists_three_cell_transfer_requests added u hTotal
  have hSibling (i : I) :
      ((univ : Finset (Fin q)).filter (fun j =>
        (dst j).1 = i ∧ decide ((dst j).2 ≠ 0) = true)).card ≤ 2*u := by
    have hFilter : ((univ : Finset (Fin q)).filter
        (fun j => (dst j).1 = i ∧ decide ((dst j).2 ≠ 0) = true)) =
      univ.filter (fun j => (dst j).1 = i ∧ (dst j).2 ≠ 0) := by
      ext j
      simp
    rw [hFilter]
    exact (three_cell_terminal_departures dst i u (fun k hk => by
      simpa only [ite_eq_right hk] using hDst i k)).le
  obtain ⟨tails,hPaths,hCap⟩ := exists_chenShan_reduced_transfer_schedule G a b
    r r' t z q startCap (2*u) hGrow hr' hBudget hA hB src (fun j => (dst j).1)
    (fun j => decide ((dst j).2 ≠ 0)) (fun i => (hSrc i).trans_le (hStart i)) hSibling
  have hCong := transfer_congestion_le_deficit (Fintype.card I) q u L z K hQ hScale
  refine ⟨src,dst,tails,hSrc,hDst,hPaths,fun i => (hCap i).trans ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right hCong _) _

end OverfullWork.ChenShan
