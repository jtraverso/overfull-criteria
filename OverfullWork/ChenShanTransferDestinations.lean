module

public import OverfullWork.ChenShanTransferChangeBounds
public import OverfullWork.ChenShanTransferReducedGraph
public import OverfullWork.ChenShanTransferEligibility
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

private theorem list_mem_of_last {K : Type*} {l : List K} {y : K}
    (h : l.getLast? = some y) : y ∈ l := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

private theorem arc_exists_of_nonterminal {K : Type*} {x y i : K} {l : List K}
    (hl : (x :: l).getLast? = some y) (hi : i ∈ x :: l) (hn : i ≠ y) :
    ∃ z, (i,z) ∈ cellTransferArcs x l := by
  induction l generalizing x with
  | nil =>
    have hxy : x = y := by simpa using hl
    have hix : i = x := by simpa using hi
    exact (hn (hix.trans hxy)).elim
  | cons z l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨z, by rw [cellTransferArcs]; exact mem_insert_self _ _⟩
    · obtain ⟨w,hw⟩ := ih (by simpa using hl) hi
      exact ⟨w,by rw [cellTransferArcs]; exact mem_insert_of_mem hw⟩

private theorem arcs_of_chained_cells {K : Type*} {R : K → K → Prop}
    {x : K} {l : List K} (hc : (x :: l).IsChain R)
    {p : K × K} (hp : p ∈ cellTransferArcs x l) : R p.1 p.2 := by
  induction l generalizing x with
  | nil => simp [cellTransferArcs] at hp
  | cons y l ih =>
    obtain ⟨hxy,hTail⟩ := List.isChain_cons_cons.mp hc
    rw [cellTransferArcs,mem_insert] at hp
    rcases hp with rfl | hp
    · exact hxy
    · exact ih hTail hp

/-- Distinguish a reduced-graph transfer from the final transfer
to a sibling subcluster of the destination index. -/
def admissibleThreeCellStep {I : Type*} (D : Digraph I) (x y : I × Fin 3) : Prop :=
  x.2 = 0 ∧ ((y.2 = 0 ∧ D.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ y.2 ≠ 0))

theorem lifted_transfer_arc_admissible {I : Type*} {D : Digraph I}
    {x : I} {y : I × Fin 3} {l : List I} (h : Route D x y.1 l)
    {p : (I × Fin 3) × (I × Fin 3)} (hp : p ∈ cellTransferArcs (x,0) (threeCellTail y l)) :
    admissibleThreeCellStep D p.1 p.2 := by
  let zeroCell (i : I) : I × Fin 3 := (i,0)
  have hOrd : ((x :: l).map zeroCell).IsChain (admissibleThreeCellStep D) :=
    List.isChain_map_of_isChain zeroCell (fun _ _ hab => ⟨rfl,Or.inl ⟨rfl,hab⟩⟩) h.1
  have hc : ((x,0) :: threeCellTail y l).IsChain (admissibleThreeCellStep D) := by
    change ((x :: l).map zeroCell ++ (if y.2 = 0 then [] else [y])).IsChain _
    by_cases hy : y.2 = 0
    · simpa only [hy,ite_true,List.append_nil] using hOrd
    · rw [ite_eq_right hy]
      apply hOrd.append (.singleton _)
      intro a ha b hb
      simp only [List.getLast?_map,h.2,Option.map_some,Option.mem_some_iff] at ha
      simp only [List.head?_cons,Option.mem_some_iff] at hb
      subst a
      subst b
      exact ⟨rfl,Or.inr ⟨rfl,hy⟩⟩
  exact arcs_of_chained_cells hc hp

/-- Each departure in the reduced schedule has a unique physical
destination on its lifted path. -/
theorem exists_unique_transfer_destination {I : Type*} {D : Digraph I} {q : ℕ}
    (src : Fin q → I) (dst : Fin q → I × Fin 3) (tails : Fin q → List I)
    (j : Fin q) (i : I)
    (h : Route D (src j) (dst j).1 (tails j)) (hn : (src j :: tails j).Nodup)
    (hd : transferDeparts src (fun j => (dst j).1) tails (fun j => decide ((dst j).2 ≠ 0)) j i) :
    ∃! z, ((i,0),z) ∈ cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j)) := by
  have hw := threeCellTail_wellformed h.2 hn
  have hi : i ∈ src j :: tails j := by
    rcases hd with hd | ⟨he,_⟩
    · exact List.mem_toFinset.mp (mem_erase.mp hd).2
    · exact he ▸ list_mem_of_last h.2
  have hmem : (i,0) ∈ (src j,0) :: threeCellTail (dst j) (tails j) := by
    change (i,(0:Fin 3)) ∈ (src j :: tails j).map (fun k => (k,(0:Fin 3))) ++ _
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have hne : (i,0) ≠ dst j := by
    intro he
    rcases hd with hd | ⟨_,hs⟩
    · exact (mem_erase.mp hd).1 (congrArg Prod.fst he)
    · exact (of_decide_eq_true hs) (congrArg Prod.snd he).symm
  obtain ⟨z,hz⟩ := arc_exists_of_nonterminal hw.1 hmem hne
  refine ⟨z,hz,fun w hw' => ?_⟩
  exact congrArg Prod.snd (cellTransferArcs_source_injective hw.2 hw' hz rfl)


/-- Select the mover using the tests of its actual destination, then
apply the moves. Each selected vertex is eligible for its own arc,
and the returned partition places it in that arc's target cell. -/
theorem exists_equalization_with_destination_eligibility_and_changes {I V : Type*} [Fintype I]
    (D : Digraph I) {q : ℕ}
    (B : I × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (A : I → Finset V) (hA : ∀ i, A i ⊆ B (i,0))
    (added : I → ℕ) (m u c : ℕ) (hm : 0 < m) (hc : 4*c ≤ m)
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (src : Fin q → I) (dst : Fin q → I × Fin 3)
    (hSrc : ∀ i, (univ.filter (fun j => src j = i)).card = added i-u)
    (hDst : ∀ i k, (univ.filter (fun j => dst j = (i,k))).card =
      if k = 0 then u-added i else u)
    (tails : Fin q → List I)
    (hPath : ∀ j, Route D (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup)
    (hCap : ∀ i, transferDepartureCount src (fun j => (dst j).1) tails
      (fun j => decide ((dst j).2 ≠ 0)) i ≤ c)
    (eligible : I → I × Fin 3 → Finset V)
    (hEligible : ∀ i y, admissibleThreeCellStep D (i,0) y →
      eligible i y ⊆ A i ∧ m ≤ 2*(eligible i y).card)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
    ∃ (C : I × Fin 3 → Finset V) (f : (Σ j, (E j : Type _)) → V),
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ p, (C p).card = m+u) ∧ Function.Injective f ∧
      (∀ e, f e ∈ eligible e.2.val.1.1 e.2.val.2 ∧ f e ∈ C e.2.val.2) ∧
      (∑ e, ω (f e)) ≤ (4*(c:ℝ)/m)*(∑ v ∈ univ.biUnion A, ω v) ∧
      ThreeCellAdjustmentBounds B C c u ∧
      (∀ p x, x ∈ C p \ B p ↔ ∃ e, e.2.val.2 = p ∧ f e = x) := by
  intro E
  let L (i : I) := (univ : Finset (Fin q)).filter (fun j => transferDeparts src
    (fun j => (dst j).1) tails (fun j => decide ((dst j).2 ≠ 0)) j i)
  have hL (j : Fin q) (i : I) : j ∈ L i ↔ transferDeparts src
      (fun j => (dst j).1) tails (fun j => decide ((dst j).2 ≠ 0)) j i := by simp [L]
  have hExists (i : I) (j : L i) : ∃! y, ((i,0),y) ∈ E j.val :=
    exists_unique_transfer_destination src dst tails j.val i
      (hPath j.val).1 (hPath j.val).2 ((hL _ _).mp j.property)
  let dest (i : I) (j : L i) := Classical.choose (hExists i j)
  have hDest (i : I) (j : L i) : ((i,0),dest i j) ∈ E j.val :=
    (Classical.choose_spec (hExists i j)).1
  have hGood (i : I) (j : L i) : eligible i (dest i j) ⊆ A i ∧
      m ≤ 2*(eligible i (dest i j)).card :=
    hEligible i _ (lifted_transfer_arc_admissible (hPath j.val).1 (hDest i j))
  have hADis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    exact (hDis (show (i,(0:Fin 3)) ≠ (j,0) from fun h => hij (congrArg Prod.fst h))).mono
      (hA i) (hA j)
  obtain ⟨g,hInj,hG,hWeight⟩ := exists_light_transfers_indexed_by_finsets A hADis
    m c hm hc L hCap (fun i j => eligible i (dest i j)) hGood ω hω
  obtain ⟨index,hIndex,hCoords⟩ :=
    three_cell_arc_departure_embedding D src dst tails hPath L hL
  let f : (Σ j, (E j : Type _)) → V := g ∘ index
  have hSel (e : Σ j, (E j : Type _)) :
      f e ∈ eligible e.2.val.1.1 e.2.val.2 := by
    obtain ⟨hi,hj,hz⟩ := hCoords e
    have he : (((index e).1,0),e.2.val.2) ∈ E (index e).2.val := by
      have hp : (((index e).1,0),e.2.val.2) = e.2.val :=
        Prod.ext (Prod.ext hi hz.symm) rfl
      rw [hj,hp]
      exact e.2.property
    have hUnique := (Classical.choose_spec (hExists (index e).1 (index e).2)).2 _ he
    have h := hG (index e).1 (index e).2
    change f e ∈ eligible (index e).1 (dest (index e).1 (index e).2) at h
    change e.2.val.2 = dest (index e).1 (index e).2 at hUnique
    simpa only [← hUnique,hi] using h
  have hSource (e : Σ j, (E j : Type _)) : f e ∈ B e.2.val.1 := by
    have hz := (hCoords e).2.2
    have ha := lifted_transfer_arc_admissible (hPath e.1).1 e.2.property
    have he : (e.2.val.1.1,0) = e.2.val.1 := Prod.ext rfl hz.symm
    exact he ▸ hA _ ((hEligible _ _ (he.symm ▸ ha)).1 (hSel e))
  let T j := threeCellTail (dst j) (tails j)
  have hW (j : Fin q) := threeCellTail_wellformed (hPath j).1.2 (hPath j).2
  obtain ⟨C,hCD,hCover,hMoved,hSize,hAccounting⟩ := exists_equalized_three_cells_of_transfer_paths_with_accounting
    B hDis added m u hInitial src dst hSrc hDst T (fun j => (hW j).1) (fun j => (hW j).2)
    f (hInj.comp hIndex) hSource
  have hOut := physical_transfer_departures_le E L c hCap index hIndex hCoords
  have hChanges := three_cell_adjustment_bounds_of_accounting B C _ _ hAccounting
    m u c added hInitial hSize hOut
  have hArrivals (p : I × Fin 3) (x : V) :
      x ∈ C p \ B p ↔ ∃ e : (Σ j, (E j : Type _)), e.2.val.2 = p ∧ f e = x :=
    cell_transfer_arrivals_iff B C hDis _ _ f (hInj.comp hIndex) hSource hMoved
      (fun e => cellTransferArcs_distinct_endpoints (hW e.1).2 e.2.property) hAccounting p x
  refine ⟨C,f,hCD,hCover,hSize,hInj.comp hIndex,fun e => ⟨hSel e,hMoved e⟩,?_,hChanges,hArrivals⟩
  let emb := (⟨index,hIndex⟩ : (Σ j, (E j : Type _)) ↪ (Σ i, (L i : Type)))
  calc
    _ = ∑ e ∈ (univ : Finset (Σ j, (E j : Type _))).map emb, ω (g e) := by
      rw [sum_map]
      rfl
    _ ≤ ∑ e : (Σ i, (L i : Type)), ω (g e) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hω (g e))
    _ ≤ _ := by rw [Fintype.sum_sigma]; exact hWeight


/-- Equalize cells using their destination tests. -/
theorem exists_equalization_with_destination_eligibility {I V : Type*} [Fintype I]
    (D : Digraph I) {q : ℕ}
    (B : I × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (A : I → Finset V) (hA : ∀ i, A i ⊆ B (i,0))
    (added : I → ℕ) (m u c : ℕ) (hm : 0 < m) (hc : 4*c ≤ m)
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (src : Fin q → I) (dst : Fin q → I × Fin 3)
    (hSrc : ∀ i, (univ.filter (fun j => src j = i)).card = added i-u)
    (hDst : ∀ i k, (univ.filter (fun j => dst j = (i,k))).card =
      if k = 0 then u-added i else u)
    (tails : Fin q → List I)
    (hPath : ∀ j, Route D (src j) (dst j).1 (tails j) ∧ (src j :: tails j).Nodup)
    (hCap : ∀ i, transferDepartureCount src (fun j => (dst j).1) tails
      (fun j => decide ((dst j).2 ≠ 0)) i ≤ c)
    (eligible : I → I × Fin 3 → Finset V)
    (hEligible : ∀ i y, admissibleThreeCellStep D (i,0) y →
      eligible i y ⊆ A i ∧ m ≤ 2*(eligible i y).card)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
    ∃ (C : I × Fin 3 → Finset V) (f : (Σ j, (E j : Type _)) → V),
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
      (∀ p, (C p).card = m+u) ∧ Function.Injective f ∧
      (∀ e, f e ∈ eligible e.2.val.1.1 e.2.val.2 ∧ f e ∈ C e.2.val.2) ∧
      (∑ e, ω (f e)) ≤ (4*(c:ℝ)/m)*(∑ v ∈ univ.biUnion A, ω v) := by
  obtain ⟨C,f,hDisC,hCover,hSize,hInj,hMoves,hWeight,_,_⟩ :=
    exists_equalization_with_destination_eligibility_and_changes D B hDis A hA added m u c
      hm hc hInitial src dst hSrc hDst tails hPath hCap eligible hEligible ω hω
  exact ⟨C,f,hDisC,hCover,hSize,hInj,hMoves,hWeight⟩

/-- The regularity and lower-degree tests for one physical destination. -/
structure TransferDestinationTests {V J : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) where
  indices : Finset J
  parent : J → Finset V
  target : J → Finset V
  threshold : J → ℕ
  density : J → ℝ
  error : ℝ
  error_pos : 0 < error
  budget : (indices.card:ℝ)*error ≤ 1/2
  parent_nonempty : ∀ j ∈ indices, (parent j).Nonempty
  target_subset : ∀ j ∈ indices, target j ⊆ parent j
  target_size : ∀ j ∈ indices, ((parent j).card:ℝ)*error ≤ (target j).card
  regular : ∀ j ∈ indices, G.IsUniform error (parent j) A
  density_lower : ∀ j ∈ indices, density j ≤ (G.edgeDensity (parent j) A:ℝ)
  degree_margin : ∀ j ∈ indices, (threshold j:ℝ) ≤ (density j-error)*(target j).card

variable {V J : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def TransferDestinationTests.eligible {A : Finset V}
    (T : TransferDestinationTests (J := J) G A) : Finset V :=
  A.filter fun v => ∀ j ∈ T.indices, T.threshold j ≤ PrunedCore.neighboursIn G (T.target j) v

theorem TransferDestinationTests.eligible_spec {A : Finset V}
    (T : TransferDestinationTests (J := J) G A) (hA : A.Nonempty) :
    T.eligible ⊆ A ∧ A.card ≤ 2*T.eligible.card := by
  obtain ⟨B,hB,hSize,hTest⟩ := transfer_eligible_vertices_of_regular_tests G A hA T.indices
    T.parent T.target T.threshold T.density T.error T.error_pos T.budget T.parent_nonempty
    T.target_subset T.target_size T.regular T.density_lower T.degree_margin
  have hSub : B ⊆ T.eligible := fun v hv => mem_filter.mpr ⟨hB hv,hTest v hv⟩
  exact ⟨filter_subset _ _,hSize.trans (Nat.mul_le_mul_left 2 (card_le_card hSub))⟩

/-- Equalize a label class on its actual loopless transfer graph. Every
realized arc is verified against all its destination tests. The same
partition has the exact sizes and the weight bound from (5.7). -/
theorem exists_equalization_on_reduced_graph_with_changes {I : Type*} [Fintype I]
    (a b : I ↪ V) (r r' t z u K startCap m : ℕ)
    (hGrow : BipartiteRobustMargin.ExpandsTo G (univ.map a) (univ.map b) (r+1) t)
    (hr' : 0 < r') (hBudget : z+r' ≤ r)
    (hA : ∀ i, t+z+1 ≤ PrunedCore.neighboursIn G (univ.map b) (a i))
    (hB : ∀ i, t+1 ≤ PrunedCore.neighboursIn G (univ.map a) (b i))
    (hScale : Fintype.card I ≤ K*(z+1))
    (added : I → ℕ) (hTotal : (∑ i, added i) = 3*Fintype.card I*u)
    (hStart : ∀ i, added i-u ≤ startCap)
    (B : I × Fin 3 → Finset V) (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (A : I → Finset V) (hOriginal : ∀ i, A i ⊆ B (i,0)) (hSize : ∀ i, m ≤ (A i).card)
    (tests : ∀ i, I × Fin 3 → TransferDestinationTests (J := J) G (A i))
    (hm : 0 < m) (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    let q := ∑ i, (added i-u)
    let c := 3*K*(Fintype.card I/r'+3)*u+1+startCap+2*u
    4*c ≤ m →
    ∃ (src : Fin q → I) (dst : Fin q → I × Fin 3) (tails : Fin q → List I),
      (∀ j, Route (chenShanTransferGraph G a b) (src j) (dst j).1 (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ Fintype.card I/r'+3) ∧
      let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
      ∃ (C : I × Fin 3 → Finset V) (f : (Σ j, (E j : Type _)) → V),
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
        (∀ p, (C p).card = m+u) ∧ Function.Injective f ∧
        (∀ e, f e ∈ C e.2.val.2 ∧
          let T := tests e.2.val.1.1 e.2.val.2
          ∀ j ∈ T.indices, T.threshold j ≤ PrunedCore.neighboursIn G (T.target j) (f e)) ∧
        (∑ e, ω (f e)) ≤ (4*(c:ℝ)/m)*(∑ v ∈ univ.biUnion A, ω v) ∧
      ThreeCellAdjustmentBounds B C c u ∧
      (∀ p x, x ∈ C p \ B p ↔ ∃ e, e.2.val.2 = p ∧ f e = x) := by
  intro q c hc
  obtain ⟨src,dst,tails,hSrc,hDst,hPaths,hCap⟩ :=
    exists_chenShan_three_cell_reduced_schedule G a b r r' t z u K startCap hGrow hr'
      hBudget hA hB hScale added hTotal hStart
  obtain ⟨C,f,hCD,hCover,hSizeC,hInj,hMove,hWeight,hChanges,hArrivals⟩ :=
    exists_equalization_with_destination_eligibility_and_changes (chenShanTransferGraph G a b)
      B hDis A hOriginal added m u c hm hc hInitial src dst hSrc hDst tails
      (fun j => ⟨(hPaths j).1,(hPaths j).2.1⟩) hCap
      (fun i p => (tests i p).eligible) (fun i p _ => by
        obtain ⟨hSub,hCount⟩ := (tests i p).eligible_spec (card_pos.mp (hm.trans_le (hSize i)))
        exact ⟨hSub,(hSize i).trans hCount⟩) ω hω
  exact ⟨src,dst,tails,hPaths,C,f,hCD,hCover,hSizeC,hInj,
    fun e => ⟨(hMove e).2,(mem_filter.mp (hMove e).1).2⟩,hWeight,hChanges,hArrivals⟩

/-- Equalize a label class on its loopless transfer graph. -/
theorem exists_equalization_on_reduced_graph {I : Type*} [Fintype I]
    (a b : I ↪ V) (r r' t z u K startCap m : ℕ)
    (hGrow : BipartiteRobustMargin.ExpandsTo G (univ.map a) (univ.map b) (r+1) t)
    (hr' : 0 < r') (hBudget : z+r' ≤ r)
    (hA : ∀ i, t+z+1 ≤ PrunedCore.neighboursIn G (univ.map b) (a i))
    (hB : ∀ i, t+1 ≤ PrunedCore.neighboursIn G (univ.map a) (b i))
    (hScale : Fintype.card I ≤ K*(z+1))
    (added : I → ℕ) (hTotal : (∑ i, added i) = 3*Fintype.card I*u)
    (hStart : ∀ i, added i-u ≤ startCap)
    (B : I × Fin 3 → Finset V) (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (hInitial : ∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0))
    (A : I → Finset V) (hOriginal : ∀ i, A i ⊆ B (i,0)) (hSize : ∀ i, m ≤ (A i).card)
    (tests : ∀ i, I × Fin 3 → TransferDestinationTests (J := J) G (A i))
    (hm : 0 < m) (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    let q := ∑ i, (added i-u)
    let c := 3*K*(Fintype.card I/r'+3)*u+1+startCap+2*u
    4*c ≤ m →
    ∃ (src : Fin q → I) (dst : Fin q → I × Fin 3) (tails : Fin q → List I),
      (∀ j, Route (chenShanTransferGraph G a b) (src j) (dst j).1 (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ Fintype.card I/r'+3) ∧
      let E j := cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j))
      ∃ (C : I × Fin 3 → Finset V) (f : (Σ j, (E j : Type _)) → V),
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧ univ.biUnion C = univ.biUnion B ∧
        (∀ p, (C p).card = m+u) ∧ Function.Injective f ∧
        (∀ e, f e ∈ C e.2.val.2 ∧
          let T := tests e.2.val.1.1 e.2.val.2
          ∀ j ∈ T.indices, T.threshold j ≤ PrunedCore.neighboursIn G (T.target j) (f e)) ∧
        (∑ e, ω (f e)) ≤ (4*(c:ℝ)/m)*(∑ v ∈ univ.biUnion A, ω v) := by
  intro q c hc
  obtain ⟨src,dst,tails,hPaths,C,f,hDisC,hCover,hSizeC,hInj,hMove,hWeight,_,_⟩ :=
    exists_equalization_on_reduced_graph_with_changes a b r r' t z u K startCap m
      hGrow hr' hBudget hA hB hScale added hTotal hStart B hDis hInitial A hOriginal hSize
      tests hm ω hω hc
  exact ⟨src,dst,tails,hPaths,C,f,hDisC,hCover,hSizeC,hInj,hMove,hWeight⟩

end OverfullWork.ChenShan
