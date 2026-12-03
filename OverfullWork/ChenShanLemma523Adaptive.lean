module

public import OverfullWork.ChenShanLemma523
public import OverfullWork.ChenShanClusterAdaptiveCompletion
public import OverfullWork.ChenShanClusterExteriorBudget

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring KLOS PrunedCore
open scoped Classical

variable {V I : Type*} [Fintype V]

/-- The new state contains extensions of all saved histories, and
the unused host of every extension is still available in the residual. -/
def ClusterAdaptiveAdvance (U : I → Finset V) (H R : ∀ i, SimpleGraph ↥(U i))
    (ε ν τ : ℝ) (q s : ℕ) (P : ∀ i, OrdinaryReservePrefixSystem (H i) (R i) ε ν τ q)
    (J : ∀ i, OrdinaryMatchingHistory (H i) s) (g L : MultiGraph V) : Prop :=
  ∃ K : ∀ i, OrdinaryMatchingHistory (H i) (s + 1),
    (∀ i, (P i).Valid (s + 1) (K i)) ∧
    (∀ i (a : Fin s), (K i).round a.castSucc = (J i).round a ∧
      (K i).omitted a.castSucc = (J i).omitted a) ∧
    (∀ i, H i \ (K i).used ≤ L.supportGraph.induce (U i : Set V)) ∧
    ∀ i (v : ↥(U i)), v ∈ (K i).omitted (Fin.last s) →
      ∃ w ∉ U i, L.mult s(v.val,w) < g.mult s(v.val,w)

omit [Fintype V] in
/-- A vertex omitted from the internal matching is covered by an
exterior copy that is deleted in this round. -/
private theorem cluster_covered_spends_exterior
    (g : MultiGraph V) (S : Finset V) (F L : Finset (Copies g)) (hFL : F ⊆ L)
    (hExterior : ∀ c ∈ F, ¬ ((ends g c).1 ∈ S ∧ (ends g c).2 ∈ S))
    (v : ↥S) (hv : v ∈ concreteBoundaryCoreCovered g S F) :
    ∃ w ∉ S, (g.subtractCopies (boundaryGraphOfCopies g L)).mult s(v.val,w) < g.mult s(v.val,w) := by
  obtain ⟨c,hc,hInc⟩ := (mem_filter.mp hv).2
  have hSpend (w : V) (he : s(v.val,w) = c.1) :
      (g.subtractCopies (boundaryGraphOfCopies g L)).mult s(v.val,w) < g.mult s(v.val,w) := by
    rw [he]
    have hPos : 0 < (L.filter (fun e => e.1 = c.1)).card :=
      card_pos.mpr ⟨c,mem_filter.mpr ⟨hFL hc,rfl⟩⟩
    have hMul : 0 < g.mult c.1 := Nat.zero_lt_of_lt c.2.isLt
    change g.mult c.1 - (L.filter (fun e => e.1 = c.1)).card < g.mult c.1
    omega
  rcases hInc with h | h
  · let w := (ends g c).2
    refine ⟨w,fun hw => hExterior c hc ⟨h.symm ▸ v.property,hw⟩,hSpend w ?_⟩
    calc
      s(v.val,w) = s((ends g c).1,(ends g c).2) := congrArg (fun x => s(x,w)) h.symm
      _ = c.1 := endpoints_eq c.1
  · let w := (ends g c).1
    refine ⟨w,fun hw => hExterior c hc ⟨hw,h.symm ▸ v.property⟩,hSpend w ?_⟩
    calc
      s(v.val,w) = s(w,v.val) := Sym2.eq_swap
      _ = s((ends g c).1,(ends g c).2) := congrArg (fun x => s(w,x)) h.symm
      _ = c.1 := endpoints_eq c.1

set_option maxHeartbeats 1000000 in
/-- An exterior-copy budget and room for one more omission at
every vertex suffice for adaptive completion in the replacement
step of Lemma 5.23. -/
theorem cluster_adaptive_core_completion [Fintype I]
    (g : MultiGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (H R : ∀ i, SimpleGraph ↥(U i)) (ε ν τ : ℝ) (q s budget : ℕ) (hs : s < q)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (R i) ε ν τ q)
    (J : ∀ i, OrdinaryMatchingHistory (H i) s) (hValid : ∀ i, (P i).Valid s (J i))
    (hResidual : ∀ i, H i \ (J i).used ≤ g.supportGraph.induce (U i : Set V))
    (hBudget : ∀ i, (2 * budget : ℝ) ≤ ε * Fintype.card ↥(U i))
    (hRoom : ∀ i (v : ↥(U i)),
      (((univ.filter fun a => v ∈ (J i).omitted a).card : ℕ) : ℝ) + 1 ≤ ε * Fintype.card ↥(U i)) :
    ClusterCoreCompletion g U budget (ClusterAdaptiveAdvance U H R ε ν τ q s P J g) := by
  intro F hCard hExterior hF hExt hEven
  have hSize (i : I) :
      ((concreteBoundaryCoreCovered g (U i) F).card : ℝ) ≤ ε * Fintype.card ↥(U i) := by
    have hSub : (U i).filter (fun v => ∃ e ∈ F, Incident (ends g) e v) ⊆ boundaryColorVertices g F := by
      intro v hv
      obtain ⟨e,he,hi⟩ := (mem_filter.mp hv).2
      exact (mem_boundaryColorVertices g F v).mpr ⟨e,mem_filter.mpr ⟨he,hi⟩⟩
    have hNat := (card_le_card hSub).trans ((boundaryColorVertices_card_le g F).trans (Nat.mul_le_mul_left 2 hCard))
    rw [concrete_boundary_core_covered_card]
    exact (by exact_mod_cast hNat : _ ≤ (2 * budget : ℝ)).trans (hBudget i)
  have hLoad (i : I) (v : ↥(U i)) :
      (((univ.filter fun a => v ∈ (J i).omitted a).card : ℕ) : ℝ) +
        (if v ∈ concreteBoundaryCoreCovered g (U i) F then 1 else 0) ≤ ε * Fintype.card ↥(U i) := by
    have hle : (if v ∈ concreteBoundaryCoreCovered g (U i) F then (1 : ℝ) else 0) ≤ 1 := by
      split <;> norm_num
    exact (add_le_add_right hle _).trans (hRoom i v)
  obtain ⟨K,hK,hPrefix,hLast,hAvail,hPerfect,hRemain⟩ := exists_cluster_adaptive_completion
    g U hDis H R ε ν τ q s hs P J hValid hResidual F hExterior hF hExt hEven hSize hLoad
  let L (i : I) := ordinaryCoreCopies g (U i) ((K i).round (Fin.last s)) (hAvail i)
  refine ⟨F ∪ univ.biUnion L,subset_union_left,hPerfect,?_,⟨K,hK,hPrefix,hRemain,?_⟩⟩
  · intro e he hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left hn)
    exact ⟨i,ordinary_core_copy_endpoints _ _ _ _ e hi⟩
  · intro i v hv
    rw [hLast i] at hv
    exact cluster_covered_spends_exterior g (U i) F (F ∪ univ.biUnion L)
      subset_union_left (fun c hc => hExterior c hc i) v hv

/-- Robust expansion passes from a saved reserve to the ambient
core whenever the reserve is contained in that core. -/
theorem cluster_expandsInside_of_subgraph {W : Type*} [Fintype W] [DecidableEq W]
    (A B : SimpleGraph W) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (ν τ : ℝ) (hAB : A ≤ B) (hExp : ExpandsInside A ν τ univ) :
    ExpandsInside B ν τ univ := by
  intro S hS hLo hHi
  have hN : robustNeighbourhoodIn A ν univ S ⊆ robustNeighbourhoodIn B ν univ S := by
    intro v hv
    have hCount : neighboursIn A S v ≤ neighboursIn B S v := by
      simp only [RobustExpansion.neighboursIn_eq_filter_card]
      exact card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hAB (mem_filter.mp hx).2⟩)
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans (by exact_mod_cast hCount)⟩
  exact (hExp S hS hLo hHi).trans (by exact_mod_cast card_le_card hN)

set_option maxHeartbeats 1500000 in
/-- Adaptive form of Lemma 5.23. The compressed exterior
matching determines the next omission sets. The resulting
perfect matching preserves the odd-cut bounds and advances
the stored completion histories. -/
theorem lemma523_with_adaptive_prefixes {V I J : Type*}
    [Fintype V] [Fintype I] [Nonempty I] [Fintype J]
    (G R : SimpleGraph V) (group : V → Option J) (U : I → Finset V) (index : I → J)
    (h k₀ a t t₀ : ℕ) (ν τ ε : ℝ) (hν : 0 < ν) (hτ : τ ≤ 1 / 2)
    (H A : ∀ i, SimpleGraph ↥(U i)) (q s : ℕ) (hs : s < q)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν τ q)
    (history : ∀ i, OrdinaryMatchingHistory (H i) s)
    (hValid : ∀ i, (P i).Valid s (history i))
    (hResidual : ∀ i, H i \ (history i).used ≤ (ofSimpleGraph G).supportGraph.induce (U i : Set V)) :
    let q₀ := 4096 * (t₀ + 6)
    let b₀ := 2 * (t + t₀ + q₀ + 30)
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
    44 * 2^(t₀ + 4) < h → h ≤ k₀ → k₀ ≤ 1024 * h →
    10 * a ≤ h - 1 → 10 * b₀ ≤ h →
    (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
    (univ.filter fun v => group v = none).card ≤ t₀ →
    (G.edgeFinset.filter fun e =>
      group (endpoints e).1 ≠ none ∧ group (endpoints e).2 ≠ none ∧
        group (endpoints e).1 ≠ group (endpoints e).2).card ≤ 6 * k₀ →
    R ≤ G → (∀ v, R.degree v ≤ 1) →
    (∀ x y, R.Adj x y → group x = group y) →
    (∀ x y, R.Adj x y → (x ∉ univ.biUnion U ↔ y ∈ univ.biUnion U)) →
    (Pairwise fun i j => Disjoint (U i) (U j)) →
    (∀ i v, v ∈ U i → group v = some (index i)) →
    ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
    (∀ v, group v ≠ none →
      20 * (∑ w ∈ univ.filter (fun w => group w ≠ group v), (ofSimpleGraph G).mult s(v,w)) ≤ h) →
    (∀ X : Finset V, Odd X.card → (ofSimpleGraph G).cutSize X ≤ h + b₀ →
      ∀ i j, index i = index j → (coreMajorityIn (U i) X ↔ coreMajorityIn (U j) X)) →
    (∀ i, 2 * t + 4 + 2 * q₀ < (U i).card ∧
      (∀ v, h - a ≤ (G.induce (U i : Set V)).degree v) ∧
      τ * (U i).card ≤ ((h - 1 : ℕ) : ℝ) / 10 ∧
      (h : ℝ) + b₀ < (ν / 2 * (U i).card)^2) →
    (∀ i, (2 * (q₀ + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤ ε * Fintype.card ↥(U i)) →
    (∀ i (v : ↥(U i)),
      (((univ.filter fun j => v ∈ (history i).omitted j).card : ℕ) : ℝ) + 1 ≤ ε * Fintype.card ↥(U i)) →
    ∃ N : SimpleGraph V, N ≤ G ∧ (∀ v, ∃! w, N.Adj v w) ∧
      (R.edgeFinset \ N.edgeFinset).card ≤ 2 * q₀ + 4 * 135720 ∧
      let L := (ofSimpleGraph G).subtractCopies (ofSimpleGraph N)
      ClusterAdaptiveAdvance U H A ε ν τ q s P history (ofSimpleGraph G) L ∧
        L.IsRegularOfDegree (h - 1) ∧ L.NoOddOverfull (h - 1) := by
  intro q₀ b₀ hI hJ hLarge hDegree hReserve ha hb hReg hNo hMarks hInter hRG hR
    hRGroup hAcross hDis hGroup hExc hBoundary hAgree hCore hBudget hRoom
  have hExp (i : I) : ExpandsInside (G.induce (U i : Set V)) ν τ univ := by
    have hSub : A i \ (history i).used ≤ H i \ (history i).used :=
      fun _ _ he => ⟨(P i).reserve_le he.1,he.2⟩
    have hHost : (ofSimpleGraph G).supportGraph.induce (U i : Set V) ≤ G.induce (U i : Set V) := by
      intro x y hxy
      change 0 < (if s(x.val,y.val) ∈ G.edgeSet then 1 else 0) at hxy
      by_contra hn
      change ¬ G.Adj x.val y.val at hn
      simp [mem_edgeSet,hn] at hxy
    have hAvail : A i \ (history i).used ≤ G.induce (U i : Set V) :=
      (hSub.trans (hResidual i)).trans hHost
    have hReserveExp := (P i).reserve_expands s hs.le (history i) (hValid i)
    apply cluster_expandsInside_of_subgraph (A i \ (history i).used) (G.induce (U i : Set V)) ν τ hAvail
    convert hReserveExp using 1
  have hFinish := cluster_adaptive_core_completion (ofSimpleGraph G) U hDis H A ε ν τ q s
    (q₀ + t + (Fintype.card I - 1)) hs P history hValid hResidual hBudget hRoom
  exact lemma523_with_core_completion G R group U index h k₀ a t t₀ ν τ hν hτ
    (ClusterAdaptiveAdvance U H A ε ν τ q s P history (ofSimpleGraph G))
    hI hJ hLarge hDegree hReserve ha hb hReg hNo hMarks hInter hRG hR hRGroup hAcross
    hDis hGroup hExc hBoundary hAgree (fun i => ⟨(hCore i).1,(hCore i).2.1,hExp i,(hCore i).2.2⟩) hFinish

/-- During a phase with fixed cores, an added omission spends an
exterior neighbour of the current graph. The sum of past omissions
and remaining exterior neighbours stays within the original budget. -/
theorem cluster_adaptive_advance_preserves_omission_budget
    (G N : SimpleGraph V) (hNG : N ≤ G) (U : I → Finset V)
    (H A : ∀ i, SimpleGraph ↥(U i)) (ε ν τ : ℝ) (q s : ℕ)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) ε ν τ q)
    (history : ∀ i, OrdinaryMatchingHistory (H i) s) (cap : I → ℕ)
    (hOld : ∀ i (v : ↥(U i)),
      (univ.filter (fun j => v ∈ (history i).omitted j)).card +
        (G.neighborFinset v.val \ U i).card ≤ cap i)
    (hAdvance : ClusterAdaptiveAdvance U H A ε ν τ q s P history (ofSimpleGraph G)
      ((ofSimpleGraph G).subtractCopies (ofSimpleGraph N))) :
    ∃ K : ∀ i, OrdinaryMatchingHistory (H i) (s + 1),
      (∀ i, (P i).Valid (s + 1) (K i)) ∧
      (∀ i (a : Fin s), (K i).round a.castSucc = (history i).round a ∧
        (K i).omitted a.castSucc = (history i).omitted a) ∧
      (∀ i, H i \ (K i).used ≤
        ((ofSimpleGraph G).subtractCopies (ofSimpleGraph N)).supportGraph.induce (U i : Set V)) ∧
      ∀ i (v : ↥(U i)),
        (univ.filter (fun j => v ∈ (K i).omitted j)).card +
          ((G \ N).neighborFinset v.val \ U i).card ≤ cap i := by
  obtain ⟨K,hValid,hPrefix,hRemain,hOmit⟩ := hAdvance
  refine ⟨K,hValid,hPrefix,hRemain,fun i v => ?_⟩
  have hCount :
      (univ.filter (fun j => v ∈ (K i).omitted j)).card =
        (univ.filter (fun j => v ∈ (history i).omitted j)).card +
          (if v ∈ (K i).omitted (Fin.last s) then 1 else 0) := by
    simp only [card_filter,Fin.sum_univ_castSucc,(hPrefix i _).2]
  have hSep : Disjoint (G \ N) N := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y hxy
    exact hxy.2
  have hPay : (N.neighborFinset v.val \ U i).card + ((G \ N).neighborFinset v.val \ U i).card ≤
      (G.neighborFinset v.val \ U i).card := by
    have h := cluster_exterior_degree_deletion_charge G (G \ N) N (U i) (U i)
      (fun _ _ h => h.1) hNG hSep v.val
    have hZero : (⊥ : Finset V).card = 0 := rfl
    rw [sdiff_self,hZero,add_zero] at h
    convert h using 4
    all_goals congr!
  have hStep : (if v ∈ (K i).omitted (Fin.last s) then 1 else 0) ≤
      (N.neighborFinset v.val \ U i).card := by
    by_cases hv : v ∈ (K i).omitted (Fin.last s)
    · obtain ⟨w,hw,hLoss⟩ := hOmit i v hv
      have hEdge : N.Adj v.val w := by
        by_contra hn
        have hZero : (ofSimpleGraph N).mult s(v.val,w) = 0 := by simp [ofSimpleGraph,mem_edgeSet,hn]
        change (ofSimpleGraph G).mult s(v.val,w) - (ofSimpleGraph N).mult s(v.val,w) <
          (ofSimpleGraph G).mult s(v.val,w) at hLoss
        simp [hZero] at hLoss
      rw [ite_eq_left hv]
      exact card_pos.mpr ⟨w,mem_sdiff.mpr ⟨(mem_neighborFinset N _ _).mpr hEdge,hw⟩⟩
    · rw [ite_eq_right hv]
      exact Nat.zero_le _
  rw [hCount,add_assoc]
  exact (Nat.add_le_add_left ((Nat.add_le_add_right hStep _).trans hPay) _).trans (hOld i v)

end OverfullWork.ChenShan
