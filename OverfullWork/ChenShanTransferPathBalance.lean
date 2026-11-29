module

public import OverfullWork.ChenShanApplyTransfers
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Physical moves along successive pairs of cells. A path of length
zero makes no move. -/
noncomputable def cellTransferArcs {K : Type*} (x : K) : List K → Finset (K × K)
  | [] => ∅
  | y :: l => insert (x,y) (cellTransferArcs y l)

theorem cellTransferArcs_source_mem {K : Type*} {x : K} {l : List K} {p : K × K}
    (hp : p ∈ cellTransferArcs x l) : p.1 ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [cellTransferArcs] at hp
  | cons y l ih =>
    rw [cellTransferArcs,mem_insert] at hp
    rcases hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hp)

theorem cellTransferArcs_distinct_endpoints {K : Type*} {x : K} {l : List K} {p : K × K}
    (hSimple : (x :: l).Nodup) (hp : p ∈ cellTransferArcs x l) : p.1 ≠ p.2 := by
  induction l generalizing x with
  | nil => simp [cellTransferArcs] at hp
  | cons y l ih =>
    obtain ⟨hNo,hTail⟩ := List.nodup_cons.mp hSimple
    rw [cellTransferArcs,mem_insert] at hp
    rcases hp with rfl | hp
    · intro h
      change x = y at h
      exact hNo (by rw [h]; exact List.mem_cons_self)
    · exact ih hTail hp

theorem cellTransferArcs_source_ne_last {K : Type*} {x y : K} {l : List K} {p : K × K}
    (hLast : (x :: l).getLast? = some y) (hSimple : (x :: l).Nodup)
    (hp : p ∈ cellTransferArcs x l) : p.1 ≠ y := by
  induction l generalizing x with
  | nil => simp [cellTransferArcs] at hp
  | cons z l ih =>
    have hLast' : (z :: l).getLast? = some y := by simpa using hLast
    obtain ⟨hNo,hN⟩ := List.nodup_cons.mp hSimple
    rw [cellTransferArcs,mem_insert] at hp
    rcases hp with rfl | hp
    · intro he
      change x = y at he
      apply hNo
      rw [he]
      obtain ⟨l',hl'⟩ := List.getLast?_eq_some_iff.mp hLast'
      rw [hl']
      simp
    · exact ih hLast' hN hp

theorem cellTransferArcs_source_injective {K : Type*} {x : K} {l : List K}
    (hSimple : (x :: l).Nodup) :
    Set.InjOn (Prod.fst : K × K → K) (↑(cellTransferArcs x l) : Set (K × K)) := by
  induction l generalizing x with
  | nil => simp [cellTransferArcs]
  | cons z l ih =>
    obtain ⟨hNo,hN⟩ := List.nodup_cons.mp hSimple
    intro p hp q hq he
    change p ∈ cellTransferArcs x (z :: l) at hp
    change q ∈ cellTransferArcs x (z :: l) at hq
    rw [cellTransferArcs,mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · change x = q.1 at he
      exact (hNo (he.symm ▸ cellTransferArcs_source_mem hq)).elim
    · change p.1 = x at he
      exact (hNo (he ▸ cellTransferArcs_source_mem hp)).elim
    · exact ih hN hp hq he

/-- A simple path gives one net departure at its source and one net
arrival at its destination. Intermediate moves cancel exactly. -/
theorem cellTransferArcs_balance {K : Type*} (x y k : K) (l : List K)
    (hLast : (x :: l).getLast? = some y) (hSimple : (x :: l).Nodup) :
    ((cellTransferArcs x l).filter (fun p => p.1 = k)).card + (if y = k then 1 else 0) =
    ((cellTransferArcs x l).filter (fun p => p.2 = k)).card + (if x = k then 1 else 0) := by
  induction l generalizing x with
  | nil =>
    have hxy : x = y := by simpa using hLast
    simp [cellTransferArcs,hxy]
  | cons v l ih =>
    have hLast' : (v :: l).getLast? = some y := by simpa using hLast
    obtain ⟨hNot,hN⟩ := List.nodup_cons.mp hSimple
    have hFresh : (x,v) ∉ cellTransferArcs v l := fun hv =>
      hNot (cellTransferArcs_source_mem hv)
    have hh := ih v hLast' hN
    have hNF : (x,v) ∉ (cellTransferArcs v l).filter (fun p => p.1 = k) :=
      fun h => hFresh (mem_filter.mp h).1
    have hNS : (x,v) ∉ (cellTransferArcs v l).filter (fun p => p.2 = k) :=
      fun h => hFresh (mem_filter.mp h).1
    have hCF : ((insert (x,v) (cellTransferArcs v l)).filter (fun p => p.1 = k)).card =
        ((cellTransferArcs v l).filter (fun p => p.1 = k)).card + (if x = k then 1 else 0) := by
      rw [filter_insert]
      by_cases hx : x = k
      · have hx' : (x,v).1 = k := hx
        rw [ite_eq_left hx',ite_eq_left hx,card_insert_of_notMem hNF]
      · have hx' : (x,v).1 ≠ k := hx
        rw [ite_eq_right hx',ite_eq_right hx,add_zero]
    have hCS : ((insert (x,v) (cellTransferArcs v l)).filter (fun p => p.2 = k)).card =
        ((cellTransferArcs v l).filter (fun p => p.2 = k)).card + (if v = k then 1 else 0) := by
      rw [filter_insert]
      by_cases hv : v = k
      · have hv' : (x,v).2 = k := hv
        rw [ite_eq_left hv',ite_eq_left hv,card_insert_of_notMem hNS]
      · have hv' : (x,v).2 ≠ k := hv
        rw [ite_eq_right hv',ite_eq_right hv,add_zero]
    rw [cellTransferArcs,hCF,hCS]
    omega

private theorem filtered_sigma_count {J X : Type*} [Fintype J]
    (A : J → Finset X) (P : J → X → Prop) :
    ((univ : Finset (Σ j, (A j : Type _))).filter (fun e => P e.1 e.2.val)).card =
      ∑ j, ((A j).filter (P j)).card := by
  have hUniv : (univ : Finset (Σ j, (A j : Type _))) =
      univ.sigma (fun j => (univ : Finset (A j))) := by ext e; simp
  rw [hUniv,filter_sigma,card_sigma]
  apply sum_congr rfl
  intro j _
  let f : (A j : Type _) ↪ X := Function.Embedding.subtype _
  have hMap : ((univ : Finset (A j)).filter (fun x => P j x.val)).map f =
      (A j).filter (P j) := by
    ext x
    simp only [mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← hMap,card_map]

/-- Execute all routes at once. The size change in each cell is
determined exactly by the number of requests beginning and ending
there, because intermediate departures cancel. -/
theorem exists_apply_transfer_paths_with_accounting {K J V : Type*} [Fintype K] [Fintype J]
    (B : K → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (src dst : J → K) (tails : J → List K)
    (hLast : ∀ j, (src j :: tails j).getLast? = some (dst j))
    (hSimple : ∀ j, (src j :: tails j).Nodup)
    (v : (Σ j, (cellTransferArcs (src j) (tails j) : Type _)) → V)
    (hInj : Function.Injective v) (hSource : ∀ e, v e ∈ B e.2.val.1) :
    ∃ C : K → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ e, v e ∈ C e.2.val.2) ∧
      (∀ k, (C k).card + (univ.filter (fun j => src j = k)).card =
        (B k).card + (univ.filter (fun j => dst j = k)).card) ∧
      CellTransferAccounting B C
        (fun (e : Σ j, (cellTransferArcs (src j) (tails j) : Type _)) => e.2.val.1)
        (fun (e : Σ j, (cellTransferArcs (src j) (tails j) : Type _)) => e.2.val.2) := by
  let A j := cellTransferArcs (src j) (tails j)
  let source : (Σ j, (A j : Type _)) → K := fun p => p.2.val.1
  let target : (Σ j, (A j : Type _)) → K := fun p => p.2.val.2
  obtain ⟨C,hCD,hCover,hMove,hCard⟩ := exists_apply_cell_transfers_with_accounting B hDis source target v hInj hSource
  refine ⟨C,hCD,hCover,hMove,?_,hCard⟩
  intro k
  have hIn := filtered_sigma_count A (fun _ p => p.2 = k)
  have hOut := filtered_sigma_count A (fun _ p => p.1 = k)
  have hNet := sum_congr (rfl : (univ : Finset J) = univ)
    (fun j _ => cellTransferArcs_balance (src j) (dst j) k (tails j) (hLast j) (hSimple j))
  rw [sum_add_distrib,sum_add_distrib,← hIn,← hOut,← sum_filter,← sum_filter] at hNet
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hNet
  have hc := hCard.balance k
  dsimp only [source,target,cellTransferCount] at hc
  omega


/-- Execute the routes and read the net changes at their endpoints. -/
theorem exists_apply_transfer_paths {K J V : Type*} [Fintype K] [Fintype J]
    (B : K → Finset V) (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (src dst : J → K) (tails : J → List K)
    (hLast : ∀ j, (src j :: tails j).getLast? = some (dst j))
    (hSimple : ∀ j, (src j :: tails j).Nodup)
    (v : (Σ j, (cellTransferArcs (src j) (tails j) : Type _)) → V)
    (hInj : Function.Injective v) (hSource : ∀ e, v e ∈ B e.2.val.1) :
    ∃ C : K → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ e, v e ∈ C e.2.val.2) ∧
      ∀ k, (C k).card + (univ.filter (fun j => src j = k)).card =
        (B k).card + (univ.filter (fun j => dst j = k)).card := by
  obtain ⟨C,hDisC,hCover,hMove,hBalance,_⟩ :=
    exists_apply_transfer_paths_with_accounting B hDis src dst tails hLast hSimple v hInj hSource
  exact ⟨C,hDisC,hCover,hMove,hBalance⟩

end OverfullWork.ChenShan
