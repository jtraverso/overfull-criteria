module

public import OverfullWork.ChenShanClusterMatchingCompression

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

variable {V Q : Type*} [Fintype V] [Fintype Q]

omit [Fintype V] in
/-- Extending a prefix adds exactly its last matching to the used
graph. All previously selected matchings remain fixed. -/
theorem ordinary_prefix_used_of_extension {G : SimpleGraph V} {s : ℕ}
    (J : OrdinaryMatchingHistory G s) (K : OrdinaryMatchingHistory G (s + 1))
    (hPrefix : ∀ i : Fin s, K.round i.castSucc = J.round i) :
    K.used = J.used ⊔ K.round (Fin.last s) := by
  ext x y
  simp only [OrdinaryMatchingHistory.used,iSup_adj,sup_adj]
  constructor
  · rintro ⟨i,hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · exact Or.inl ⟨j,hPrefix j ▸ hi⟩
    · exact Or.inr hi
  · rintro (⟨i,hi⟩ | he)
    · exact ⟨i.castSucc,(hPrefix i).symm ▸ hi⟩
    · exact ⟨Fin.last s,he⟩

omit [Fintype V] in
/-- The last matching of a prefix extension lies in the unused
part of the host at the preceding prefix. -/
theorem ordinary_last_le_unused_of_extension {G : SimpleGraph V} {s : ℕ}
    (J : OrdinaryMatchingHistory G s) (K : OrdinaryMatchingHistory G (s + 1))
    (hPrefix : ∀ i : Fin s, K.round i.castSucc = J.round i) :
    K.round (Fin.last s) ≤ G \ J.used := by
  intro x y hxy
  refine ⟨K.host _ hxy,?_⟩
  rw [OrdinaryMatchingHistory.used,iSup_adj]
  rintro ⟨i,hi⟩
  have hne : i.castSucc ≠ Fin.last s := by
    intro he
    exact i.isLt.ne (congrArg Fin.val he)
  exact (SimpleGraph.disjoint_left.mp (K.edges_disjoint hne)) x y
    ((hPrefix i).symm ▸ hi) hxy

omit [Fintype V] in
/-- After deleting the combined matching, the unused core hosts
still lie in the ambient residual. Only the last local round can
remove an edge from that core, because the prescribed copies are exterior. -/
theorem cluster_adaptive_residual_contains_unused
    (G : MultiGraph V) (U : Q → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (H : ∀ i, SimpleGraph ↥(U i)) (s : ℕ)
    (J : ∀ i, OrdinaryMatchingHistory (H i) s)
    (K : ∀ i, OrdinaryMatchingHistory (H i) (s + 1))
    (hPrefix : ∀ i (a : Fin s), (K i).round a.castSucc = (J i).round a)
    (hResidual : ∀ i, H i \ (J i).used ≤ G.supportGraph.induce (U i : Set V))
    (hAvail : ∀ i, (K i).round (Fin.last s) ≤ G.supportGraph.induce (U i : Set V))
    (F : Finset (Copies G))
    (hExterior : ∀ c ∈ F, ∀ i, ¬ ((ends G c).1 ∈ U i ∧ (ends G c).2 ∈ U i)) :
    let L (i : Q) := ordinaryCoreCopies G (U i) ((K i).round (Fin.last s)) (hAvail i)
    let N := boundaryGraphOfCopies G (F ∪ univ.biUnion L)
    ∀ i, H i \ (K i).used ≤ (G.subtractCopies N).supportGraph.induce (U i : Set V) := by
  intro L N i x y hxy
  have hOld : (H i \ (J i).used).Adj x y := by
    refine ⟨hxy.1,fun he => hxy.2 ?_⟩
    rw [ordinary_prefix_used_of_extension (J i) (K i) (hPrefix i)]
    exact Or.inl he
  have hLast : ¬ ((K i).round (Fin.last s)).Adj x y := fun he => hxy.2 (by
    rw [ordinary_prefix_used_of_extension (J i) (K i) (hPrefix i)]
    exact Or.inr he)
  have hG : 0 < G.mult s(x.val,y.val) := hResidual i hOld
  have hNone : (F ∪ univ.biUnion L).filter (fun c => c.1 = s(x.val,y.val)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro c hc he
    rcases mem_union.mp hc with hF | hC
    · have hEnds (v : V) (hv : v ∈ c.1) : v ∈ U i := by
        rw [he,Sym2.mem_iff] at hv
        exact hv.elim (fun h => h.symm ▸ x.property) (fun h => h.symm ▸ y.property)
      have h₁ : (ends G c).1 ∈ c.1 := (incident_iff G c _).mp (Or.inl rfl)
      have h₂ : (ends G c).2 ∈ c.1 := (incident_iff G c _).mp (Or.inr rfl)
      exact hExterior c hF i ⟨hEnds _ h₁,hEnds _ h₂⟩
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hC
      obtain ⟨e,heE,hMap,_⟩ := (ordinary_core_copy_mem G (U j) ((K j).round (Fin.last s)) (hAvail j) c).mp hj
      have hxj : x.val ∈ U j := by
        have hx : x.val ∈ c.1 := by rw [he]; exact Sym2.mem_iff.mpr (Or.inl rfl)
        rw [← hMap] at hx
        obtain ⟨w,_,hw⟩ := Sym2.mem_map.mp hx
        exact hw ▸ w.property
      have hij : i = j := by
        by_contra hn
        exact Finset.disjoint_left.mp (hDis hn) x.property hxj
      subst j
      have heq : e = s(x,y) := Sym2.map.injective Subtype.val_injective (hMap.trans he)
      exact hLast ((mem_edgeSet (G := (K i).round (Fin.last s))).mp (heq ▸ mem_edgeFinset.mp heE))
  change 0 < G.mult s(x.val,y.val) - N.mult s(x.val,y.val)
  change 0 < G.mult s(x.val,y.val) - ((F ∪ univ.biUnion L).filter
    (fun c => c.1 = s(x.val,y.val))).card
  simpa only [hNone,card_empty,Nat.sub_zero] using hG

set_option maxHeartbeats 1100000 in
/-- Extend all core prefixes in the same round, using the omission
sets determined by the prescribed exterior matching. The lifted
last rounds combine with its actual copies to a perfect matching,
and each core retains its prefix invariant and its unused host after deletion. -/
theorem exists_cluster_adaptive_completion
    (G : MultiGraph V) (U : Q → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (H R : ∀ i, SimpleGraph ↥(U i)) (ε ν τ : ℝ) (q s : ℕ) (hs : s < q)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (R i) ε ν τ q)
    (J : ∀ i, OrdinaryMatchingHistory (H i) s) (hValid : ∀ i, (P i).Valid s (J i))
    (hResidual : ∀ i, H i \ (J i).used ≤ G.supportGraph.induce (U i : Set V))
    (F : Finset (Copies G))
    (hExterior : ∀ c ∈ F, ∀ i, ¬ ((ends G c).1 ∈ U i ∧ (ends G c).2 ∈ U i))
    (hF : ∀ v, (quotientIncidences (ends G) F v).card ≤ 1)
    (hExt : ∀ v, (∀ i, v ∉ U i) → (quotientIncidences (ends G) F v).card = 1)
    (hEven : ∀ i, Even ((U i) \ boundaryColorVertices G F).card)
    (hSize : ∀ i, ((concreteBoundaryCoreCovered G (U i) F).card : ℝ) ≤ ε * Fintype.card ↥(U i))
    (hLoad : ∀ i (v : ↥(U i)),
      (((univ.filter fun a => v ∈ (J i).omitted a).card : ℕ) : ℝ) +
        (if v ∈ concreteBoundaryCoreCovered G (U i) F then 1 else 0) ≤ ε * Fintype.card ↥(U i)) :
    ∃ K : ∀ i, OrdinaryMatchingHistory (H i) (s + 1),
      (∀ i, (P i).Valid (s + 1) (K i)) ∧
      (∀ i (a : Fin s), (K i).round a.castSucc = (J i).round a ∧
        (K i).omitted a.castSucc = (J i).omitted a) ∧
      (∀ i, (K i).omitted (Fin.last s) = concreteBoundaryCoreCovered G (U i) F) ∧
      ∃ hAvail : ∀ i, (K i).round (Fin.last s) ≤ G.supportGraph.induce (U i : Set V),
        let L := fun i => ordinaryCoreCopies G (U i) ((K i).round (Fin.last s)) (hAvail i)
        let N := boundaryGraphOfCopies G (F ∪ univ.biUnion L)
        (∀ v, (quotientIncidences (ends G) (F ∪ univ.biUnion L) v).card = 1) ∧
        ∀ i, H i \ (K i).used ≤ (G.subtractCopies N).supportGraph.induce (U i : Set V) := by
  let covered (i : Q) := concreteBoundaryCoreCovered G (U i) F
  have hCov (i : Q) (v : ↥(U i)) : v ∈ covered i ↔
      (quotientIncidences (ends G) F v.val).Nonempty := by
    simp [covered,concreteBoundaryCoreCovered,Finset.Nonempty,quotientIncidences]
  have hParity (i : Q) : Even (Fintype.card ↥((covered i : Set ↥(U i))ᶜ)) := by
    let eqv : ↥((covered i : Set ↥(U i))ᶜ) ≃ ↥((U i) \ boundaryColorVertices G F) :=
      { toFun := fun v => ⟨v.val.val,mem_sdiff.mpr ⟨v.val.property,fun hw =>
          v.property ((hCov i v.val).mpr (mem_boundaryColorVertices G F _ |>.mp hw))⟩⟩
        invFun := fun v => ⟨⟨v.val,(mem_sdiff.mp v.property).1⟩,fun hw =>
          (mem_sdiff.mp v.property).2 ((mem_boundaryColorVertices G F _).mpr ((hCov i _).mp hw))⟩
        left_inv := by intro v; rfl
        right_inv := by intro v; rfl }
    rw [Fintype.card_congr eqv,Fintype.card_coe]
    exact hEven i
  have hStep (i : Q) : ∃ K : OrdinaryMatchingHistory (H i) (s + 1),
      (P i).Valid (s + 1) K ∧
      (∀ a : Fin s, K.round a.castSucc = (J i).round a ∧ K.omitted a.castSucc = (J i).omitted a) ∧
      K.omitted (Fin.last s) = covered i := by
    refine (P i).extend s hs (J i) (hValid i) (covered i) (hSize i) ?_ ?_
    · convert hParity i using 2
    · intro v
      convert hLoad i v using 3
      all_goals congr!
  choose K hK hPrefix hLast using hStep
  have hAvail (i : Q) : (K i).round (Fin.last s) ≤ G.supportGraph.induce (U i : Set V) :=
    (ordinary_last_le_unused_of_extension (J i) (K i) (fun a => (hPrefix i a).1)).trans (hResidual i)
  let L (i : Q) := ordinaryCoreCopies G (U i) ((K i).round (Fin.last s)) (hAvail i)
  refine ⟨K,hK,hPrefix,hLast,hAvail,cluster_matching_union_degree G U hDis F L hF hExt ?_ ?_,
    cluster_adaptive_residual_contains_unused G U hDis H s J K
      (fun i a => (hPrefix i a).1) hResidual hAvail F hExterior⟩
  · intro i e he
    exact ordinary_core_copy_endpoints _ _ _ _ e he
  · intro i v hv
    let w : ↥(U i) := ⟨v,hv⟩
    have hDeg := ordinary_core_copy_incidence_card G (U i) ((K i).round (Fin.last s)) (hAvail i) w
    change (quotientIncidences (ends G) (L i) v).card = _ at hDeg
    rw [(K i).degree (Fin.last s) w,hLast i] at hDeg
    rw [hDeg]
    by_cases ho : (quotientIncidences (ends G) F v).Nonempty
    · have hw := (hCov i w).mpr ho
      rw [ite_eq_left ho,ite_eq_left hw]
    · have hw : w ∉ covered i := fun h => ho ((hCov i w).mp h)
      rw [ite_eq_right ho,ite_eq_right hw]

end OverfullWork.ChenShan
