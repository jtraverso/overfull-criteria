module

public import OverfullWork.ChenShanFanZhangCircuitOrder

@[expose] public section

namespace OverfullWork.ChenShan

open Finset ShannonColouring
open scoped Classical

/-- The successive oriented endpoint pairs of a walk from a given vertex. -/
def wordEdges {Q : Type*} (a : Q) : List Q → List (Q × Q)
  | [] => []
  | b :: tail => (a,b) :: wordEdges b tail

theorem wordEdges_length {Q : Type*} (a : Q) (W : List Q) :
    (wordEdges a W).length = W.length := by
  induction W generalizing a with
  | nil => rfl
  | cons b W ih => simp [wordEdges,ih]

theorem CopyRoute.forall₂_wordEdges {Q E : Type*} {ends : E → Q × Q}
    {a b : Q} {W : List (E × Q)} (h : CopyRoute ends a W b) :
    List.Forall₂ (fun e p => ends e = p ∨ ends e = p.swap)
      (W.map Prod.fst) (wordEdges a (W.map Prod.snd)) := by
  induction h with
  | nil => exact .nil
  | cons hEnd _ ih => exact .cons hEnd ih

theorem CopyRoute.incident_at_arrival {Q E : Type*} {ends : E → Q × Q}
    {a b : Q} {W : List (E × Q)} (h : CopyRoute ends a W b) (v : Q)
    (hv : v ∈ W.map Prod.snd) : ∃ e ∈ W.map Prod.fst, Incident ends e v := by
  induction h with
  | nil => simp at hv
  | @cons a b z e W he ht ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨e,List.mem_cons_self,?_⟩
      rcases he with he | he <;> simp [Incident,he]
    · obtain ⟨f,hf,hv⟩ := ih hv
      exact ⟨f,List.mem_cons_of_mem _ hf,hv⟩

theorem CopyRoute.incident_at_start {Q E : Type*} {ends : E → Q × Q}
    {a b : Q} {W : List (E × Q)} (h : CopyRoute ends a W b) (hNon : W ≠ []) :
    ∃ e ∈ W.map Prod.fst, Incident ends e a := by
  cases h with
  | nil => contradiction
  | @cons a b z e W he ht =>
    refine ⟨e,List.mem_cons_self,?_⟩
    rcases he with he | he <;> simp [Incident,he]

/-- The vertices of a nonempty route are exactly the vertices incident
with one of its copies. -/
theorem CopyRoute.active_vertices {Q E : Type*} [Fintype Q] [DecidableEq Q] {ends : E → Q × Q}
    {a b : Q} {W : List (E × Q)} (h : CopyRoute ends a W b) (hNon : W ≠ []) :
    circuitVertices ends (W.map Prod.fst).toFinset = (a :: W.map Prod.snd).toFinset := by
  ext v
  constructor
  · intro hv
    obtain ⟨e,he⟩ := (mem_filter.mp hv).2
    have hEnds := h.endpoints_mem e (List.mem_toFinset.mp (mem_filter.mp he).1)
    exact List.mem_toFinset.mpr ((mem_filter.mp he).2.elim (fun h => h ▸ hEnds.1) (fun h => h ▸ hEnds.2))
  · intro hv
    have hFound : ∃ e ∈ W.map Prod.fst, Incident ends e v := by
      rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl | hv
      · exact h.incident_at_start hNon
      · exact h.incident_at_arrival v hv
    obtain ⟨e,he,hv⟩ := hFound
    exact mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨List.mem_toFinset.mpr he,hv⟩⟩

def wordsOfLength : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | n+1 => (List.finRange 4).flatMap (fun a => (wordsOfLength n).map (a :: ·))

private theorem mem_words (W : List (Fin 4)) : W ∈ wordsOfLength W.length := by
  induction W with
  | nil => simp [wordsOfLength]
  | cons a W ih =>
    apply List.mem_flatMap.mpr
    exact ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨W,ih,rfl⟩⟩

/-- The possible interior words of circuits rooted at a given vertex. -/
def rootedCircuitWords (v : Fin 4) : List (List (Fin 4)) :=
  (([1,2,3] : List ℕ).flatMap wordsOfLength).filter (fun W => decide ((v :: W).Nodup))

theorem mem_rootedCircuitWords (v : Fin 4) (W : List (Fin 4)) (hN : (v :: W).Nodup)
    (hMin : 1 ≤ W.length) (hMax : W.length ≤ 3) :
    W ∈ rootedCircuitWords v := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨W.length,?_,mem_words W⟩,decide_eq_true hN⟩
  have he : W.length = 1 ∨ W.length = 2 ∨ W.length = 3 := by omega
  rcases he with h | h | h <;> simp [h]

/-- Exhaustive word representation of a circuit through a prescribed vertex.
Copies are retained in order, including when the word represents a digon. -/
theorem exists_rooted_word_of_circuit {E : Type*}
    (ends : E → Fin 4 × Fin 4) (C : Finset E) (v : Fin 4)
    (hCirc : IsQuotientCircuit ends C) (hV : (quotientIncidences ends C v).Nonempty)
    (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2) :
    ∃ W ∈ rootedCircuitWords v, ∃ L : List E, L.Nodup ∧ L.toFinset = C ∧
      List.Forall₂ (fun e p => ends e = p ∨ ends e = p.swap) L (wordEdges v (W ++ [v])) ∧
      circuitVertices ends C = (v :: W).toFinset := by
  obtain ⟨e,he⟩ := hV
  obtain ⟨R⟩ := exists_rooted_circuit_order ends C hCirc hLoop v e he
  let W := R.first :: R.middle.map Prod.snd
  let steps := (e,R.first) :: (R.middle ++ [(R.last,v)])
  have hVerts : steps.map Prod.snd = W ++ [v] := by simp [steps,W]
  have hL : (steps.map Prod.fst).length = C.card := by
    have hc := List.toFinset_card_of_nodup R.nodup_copies
    rw [R.covers] at hc
    exact hc.symm
  have hSize := quotient_circuit_card_le_order ends C hLoop hCirc
  simp only [List.length_map,Fintype.card_fin] at hL hSize
  have hLengths : steps.length = W.length + 1 := by
    have hc := congrArg List.length hVerts
    simpa using hc
  have hN : (v :: W).Nodup := by
    have hN' : (W ++ [v]).Nodup := by simpa only [W,List.cons_append] using R.nodup_arrivals
    exact List.nodup_append_comm.mp hN'
  refine ⟨W,mem_rootedCircuitWords v W hN (by simp [W]) (by omega),
    steps.map Prod.fst,R.nodup_copies,R.covers,?_,?_⟩
  · have hPairs := R.route.forall₂_wordEdges
    change List.Forall₂ _ (steps.map Prod.fst) (wordEdges v (steps.map Prod.snd)) at hPairs
    rwa [hVerts] at hPairs
  · have hc := R.route.active_vertices (by simp)
    change circuitVertices ends (steps.map Prod.fst).toFinset = (v :: steps.map Prod.snd).toFinset at hc
    have hC : (steps.map Prod.fst).toFinset = C := R.covers
    rw [hC,hVerts] at hc
    simpa using hc

end OverfullWork.ChenShan
