module

public import OverfullWork.ChenShanTransferRequests
public import OverfullWork.ChenShanTransferPathBalance
public import OverfullWork.ChenShanWeightedTransferSchedule
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

/-- Once the surplus-to-deficit paths have been supplied with distinct
original vertices, executing all their moves gives the exact target
size in all three subclusters. -/
theorem exists_equalized_three_cells_of_transfer_paths_with_accounting {I V : Type*} [Fintype I]
    {q : ℕ} (B : I × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (added : I → ℕ) (m u : ℕ)
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (src : Fin q → I) (dst : Fin q → I × Fin 3)
    (hSrc : ∀ i, (univ.filter (fun j => src j = i)).card = added i-u)
    (hDst : ∀ i k, (univ.filter (fun j => dst j = (i,k))).card =
      if k = 0 then u-added i else u)
    (tails : Fin q → List (I × Fin 3))
    (hLast : ∀ j, ((src j,0) :: tails j).getLast? = some (dst j))
    (hSimple : ∀ j, ((src j,0) :: tails j).Nodup)
    (v : (Σ j, (cellTransferArcs (src j,0) (tails j) : Type _)) → V)
    (hInj : Function.Injective v) (hSource : ∀ e, v e ∈ B e.2.val.1) :
    ∃ C : I × Fin 3 → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ e, v e ∈ C e.2.val.2) ∧
      (∀ p, (C p).card = m+u) ∧
      CellTransferAccounting B C
        (fun (e : Σ j, (cellTransferArcs (src j,0) (tails j) : Type _)) => e.2.val.1)
        (fun (e : Σ j, (cellTransferArcs (src j,0) (tails j) : Type _)) => e.2.val.2) := by
  obtain ⟨C,hCD,hCover,hMove,hCard,hAccounting⟩ := exists_apply_transfer_paths_with_accounting B hDis
    (fun j => (src j,0)) dst tails hLast hSimple v hInj hSource
  refine ⟨C,hCD,hCover,hMove,?_,hAccounting⟩
  rintro ⟨i,k⟩
  have hh : (C (i,k)).card + (univ.filter (fun j => (src j,(0:Fin 3)) = (i,k))).card =
      (B (i,k)).card + (univ.filter (fun j => dst j = (i,k))).card := by
    convert hCard (i,k) using 1 <;> congr 1 <;> congr 1 <;> ext j <;> simp only [mem_filter]
  rw [hInitial,hDst] at hh
  by_cases hk : k = 0
  · subst k
    simp only [Prod.mk.injEq,and_true,ite_true] at hh
    rw [hSrc] at hh
    omega
  · have hEmpty : (univ.filter (fun j => (src j,(0:Fin 3)) = (i,k))) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j _ h
      exact hk (congrArg Prod.snd h).symm
    rw [hEmpty,card_empty,ite_eq_right hk,ite_eq_right hk] at hh
    omega


/-- Apply the prescribed paths to obtain exactly the target size. -/
theorem exists_equalized_three_cells_of_transfer_paths {I V : Type*} [Fintype I]
    {q : ℕ} (B : I × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (added : I → ℕ) (m u : ℕ)
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (src : Fin q → I) (dst : Fin q → I × Fin 3)
    (hSrc : ∀ i, (univ.filter (fun j => src j = i)).card = added i-u)
    (hDst : ∀ i k, (univ.filter (fun j => dst j = (i,k))).card =
      if k = 0 then u-added i else u)
    (tails : Fin q → List (I × Fin 3))
    (hLast : ∀ j, ((src j,0) :: tails j).getLast? = some (dst j))
    (hSimple : ∀ j, ((src j,0) :: tails j).Nodup)
    (v : (Σ j, (cellTransferArcs (src j,0) (tails j) : Type _)) → V)
    (hInj : Function.Injective v) (hSource : ∀ e, v e ∈ B e.2.val.1) :
    ∃ C : I × Fin 3 → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ e, v e ∈ C e.2.val.2) ∧
      ∀ p, (C p).card = m+u := by
  obtain ⟨C,hDisC,hCover,hMove,hSize,_⟩ :=
    exists_equalized_three_cells_of_transfer_paths_with_accounting B hDis added m u
      hInitial src dst hSrc hDst tails hLast hSimple v hInj hSource
  exact ⟨C,hDisC,hCover,hMove,hSize⟩

def threeCellTail {I : Type*} (dst : I × Fin 3) (l : List I) : List (I × Fin 3) :=
  l.map (fun i => (i,0)) ++ if dst.2 = 0 then [] else [dst]

theorem threeCellTail_wellformed {I : Type*} {src : I} {dst : I × Fin 3} {l : List I}
    (hLast : (src :: l).getLast? = some dst.1) (hSimple : (src :: l).Nodup) :
    ((src,0) :: threeCellTail dst l).getLast? = some dst ∧
      ((src,0) :: threeCellTail dst l).Nodup := by
  let z (i : I) : I × Fin 3 := (i,0)
  have hNodes : ((src,0) :: threeCellTail dst l) =
      (src :: l).map z ++ (if dst.2 = 0 then [] else [dst]) := rfl
  have hZ : Function.Injective z := fun _ _ h => congrArg Prod.fst h
  rw [hNodes]
  by_cases hk : dst.2 = 0
  · simp only [hk,ite_true,List.append_nil,List.getLast?_map,hLast,Option.map_some]
    exact ⟨congrArg some (Prod.ext rfl hk.symm),hSimple.map hZ⟩
  · rw [ite_eq_right hk,List.getLast?_append_cons,List.getLast?_singleton]
    refine ⟨rfl,List.nodup_append'.mpr ⟨hSimple.map hZ,by simp,?_⟩⟩
    intro p hp hpd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    have he : z i = dst := List.mem_singleton.mp hpd
    exact hk (congrArg Prod.snd he).symm

/-- Every physical arc has its corresponding departure, and these
indices are distinct because the lifted paths are simple. -/
theorem three_cell_arc_departure_embedding {I : Type*} (D : Digraph I) {q : ℕ}
    (src : Fin q → I) (dst : Fin q → I × Fin 3) (tails : Fin q → List I)
    (hPath : ∀ j, Route D (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup)
    (L : I → Finset (Fin q))
    (hL : ∀ j i, j ∈ L i ↔ transferDeparts src (fun j => (dst j).1) tails
      (fun j => decide ((dst j).2 ≠ 0)) j i) :
    let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
    ∃ index : (Σ j, (E j : Type _)) → (Σ i, (L i : Type)),
      Function.Injective index ∧ ∀ e,
        (index e).1 = e.2.val.1.1 ∧ (index e).2.val = e.1 ∧ e.2.val.1.2 = 0 := by
  let T j := threeCellTail (dst j) (tails j)
  have hW (j : Fin q) : ((src j,0) :: T j).getLast? = some (dst j) ∧
      ((src j,0) :: T j).Nodup :=
    threeCellTail_wellformed (hPath j).1.2 (hPath j).2
  have hNode (j : Fin q) (p : (I × Fin 3) × (I × Fin 3))
      (hp : p ∈ cellTransferArcs (src j,0) (T j)) :
      p.1.2 = 0 ∧ p.1.1 ∈ src j :: tails j := by
    have ha := cellTransferArcs_source_mem hp
    have hNe := cellTransferArcs_source_ne_last (hW j).1 (hW j).2 hp
    change p.1 ∈ (src j :: tails j).map (fun i => (i,(0:Fin 3))) ++
      (if (dst j).2 = 0 then [] else [dst j]) at ha
    rcases List.mem_append.mp ha with hm | hm
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
      rw [← he]
      exact ⟨rfl,hi⟩
    · split_ifs at hm
      · simp at hm
      · exact (hNe (List.mem_singleton.mp hm)).elim
  have hDep (j : Fin q) (p : (I × Fin 3) × (I × Fin 3))
      (hp : p ∈ cellTransferArcs (src j,0) (T j)) : j ∈ L p.1.1 := by
    apply (hL j p.1.1).2
    obtain ⟨hZero,hMem⟩ := hNode j p hp
    have hNe := cellTransferArcs_source_ne_last (hW j).1 (hW j).2 hp
    by_cases he : p.1.1 = (dst j).1
    · have hk : (dst j).2 ≠ 0 := fun h => hNe (Prod.ext he (hZero.trans h.symm))
      exact Or.inr ⟨he,by simp [hk]⟩
    · exact Or.inl (mem_erase.mpr ⟨he,List.mem_toFinset.mpr hMem⟩)
  let E j := cellTransferArcs (src j,0) (T j)
  let index : (Σ j, (E j : Type _)) → (Σ i, (L i : Type)) := fun e =>
    ⟨e.2.val.1.1,⟨e.1,hDep e.1 e.2.val e.2.property⟩⟩
  have hIndex : Function.Injective index := by
    rintro ⟨j,p⟩ ⟨k,r⟩ h
    have hI : p.val.1.1 = r.val.1.1 := congrArg Sigma.fst h
    have hJ : j = k := congrArg (fun x : Σ i, (L i : Type) => x.2.val) h
    subst k
    have hS : p.val.1 = r.val.1 :=
      Prod.ext hI ((hNode j p.val p.property).1.trans (hNode j r.val r.property).1.symm)
    have he := cellTransferArcs_source_injective (hW j).2 p.property r.property hS
    have hPR : p = r := Subtype.ext he
    subst r
    rfl
  exact ⟨index,hIndex,fun e => ⟨rfl,rfl,(hNode e.1 e.2.val e.2.property).1⟩⟩

/-- Realize the weighted schedule on the actual three-subcluster paths.
Each move has the source from which the schedule selected its vertex.
The optional terminal move uses an original vertex from subcluster zero. -/
theorem exists_equalized_three_cells_of_weighted_schedule {I V : Type*} [Fintype I]
    (D : Digraph I) {q : ℕ}
    (B : I × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (added : I → ℕ) (m u : ℕ)
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (src : Fin q → I) (dst : Fin q → I × Fin 3)
    (hSrc : ∀ i, (univ.filter (fun j => src j = i)).card = added i-u)
    (hDst : ∀ i k, (univ.filter (fun j => dst j = (i,k))).card =
      if k = 0 then u-added i else u)
    (tails : Fin q → List I)
    (hPath : ∀ j, Route D (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup)
    (L : I → Finset (Fin q))
    (hL : ∀ j i, j ∈ L i ↔ transferDeparts src (fun j => (dst j).1) tails
      (fun j => decide ((dst j).2 ≠ 0)) j i)
    (f : (Σ i, (L i : Type)) → V) (hf : Function.Injective f)
    (hFSource : ∀ i j, f ⟨i,j⟩ ∈ B (i,0)) :
    ∃ C : I × Fin 3 → Finset V,
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      ∀ p, (C p).card = m+u := by
  let T j := threeCellTail (dst j) (tails j)
  obtain ⟨index,hIndex,hCoords⟩ :=
    three_cell_arc_departure_embedding D src dst tails hPath L hL
  have hW (j : Fin q) := threeCellTail_wellformed (hPath j).1.2 (hPath j).2
  let E j := cellTransferArcs (src j,0) (T j)
  let v := f ∘ index
  have hV (e : Σ j, (E j : Type _)) : v e ∈ B e.2.val.1 := by
    obtain ⟨hi,_,hZero⟩ := hCoords e
    have he : ((index e).1,0) = e.2.val.1 := Prod.ext hi hZero.symm
    rw [← he]
    exact hFSource (index e).1 (index e).2
  obtain ⟨C,hCD,hCover,_,hSize⟩ := exists_equalized_three_cells_of_transfer_paths
    B hDis added m u hInitial src dst hSrc hDst T (fun j => (hW j).1) (fun j => (hW j).2)
    v (hf.comp hIndex) hV
  exact ⟨C,hCD,hCover,hSize⟩

end OverfullWork.ChenShan
