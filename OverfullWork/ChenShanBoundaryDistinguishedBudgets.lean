module

public import OverfullWork.ChenShanBoundaryDistinguishedQuotient
public import OverfullWork.ChenShanBoundaryResidualGraph

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

theorem QuotientParts.mem_real_iff {Q : Type*} (P : QuotientParts V Q)
    (G : MultiGraph V) (e : Copies G) :
    e ∈ P.real G ↔ P.part (ends G e).1 ≠ P.part (ends G e).2 := by
  simp [QuotientParts.real]

/-- A copy from the assigned bundle of an unpaired vertex stays
inside the distinguished part containing that vertex. -/
theorem distinguished_bundle_copy_not_crossing (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (z : ↥((A ∪ B)ᶜ : Finset V))
    (hUnpaired : ¬ ∃ q ∈ p.internalPairs, z ∈ q.val)
    (e : Copies G) (he : e ∈ boundaryResourceCopies G A B (.inr (z,p.assignedSecond z))) :
    e ∉ (distinguishedBoundaryQuotient A B p).real G := by
  let P := distinguishedBoundaryQuotient A B p
  let w := boundaryCoreEndpoint G A B e
  obtain ⟨hw,hEnds⟩ := boundary_bundle_copy_shape G A B z (p.assignedSecond z) e he
  have hZ : P.part w = P.part z.val := by
    have h := distinguished_boundary_part_unpaired A B p z hUnpaired
    change distinguishedBoundaryPart A B p w = distinguishedBoundaryPart A B p z.val
    cases hd : p.assignedSecond z
    · have hwA : w ∈ A := by simpa only [hd,Bool.false_eq_true,ite_false] using hw
      rw [h]
      simpa only [hd,Bool.false_eq_true,ite_false] using distinguished_boundary_part_first A B p hwA
    · have hwB : w ∈ B := by simpa only [hd,ite_true] using hw
      have hB : B.Nonempty := ⟨w,hwB⟩
      rw [h]
      simpa only [hd,ite_true,dite_eq_left hB] using distinguished_boundary_part_second A B hAB p hwB
  intro hr
  have hDiff := (P.mem_real_iff G e).mp hr
  rcases hEnds with hs | hs
  · exact hDiff ((congrArg (P.part ∘ Prod.fst) hs).trans
      (hZ.symm.trans (congrArg (P.part ∘ Prod.snd) hs).symm))
  · exact hDiff ((congrArg (P.part ∘ Prod.fst) hs).trans
      (hZ.trans (congrArg (P.part ∘ Prod.snd) hs).symm))

set_option maxHeartbeats 550000 in
/-- Each exceptional vertex has a distinguished requested resource.
Every copy of that resource is incident with the vertex and stays
inside its assigned part. -/
theorem distinguished_exception_inside_resource (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (z : ↥((A ∪ B)ᶜ : Finset V)) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    ∃ j, boundaryResourceUsed j p = true ∧
      ∀ e ∈ boundaryResourceCopies G A B j,
        Incident (ends G) e z.val ∧ P.part (ends G e).1 = P.part z.val ∧
          P.part (ends G e).2 = P.part z.val := by
  intro p P
  by_cases hPair : ∃ q ∈ p.internalPairs, z ∈ q.val
  · obtain ⟨q,hq,hz⟩ := hPair
    refine ⟨.inl (some q),(boundary_resource_uses_pair p q).mpr hq,?_⟩
    intro e he
    have heq : e.1 = Sym2.map Subtype.val q.val := mem_singleton.mp (mem_filter.mp he).2
    have hIn : ∀ v, Incident (ends G) e v → P.part v = .inr ⟨q,hq⟩ := by
      intro v hv
      have hm := (incident_iff G e v).mp hv
      rw [heq] at hm
      exact (distinguished_boundary_part_pair_iff A B M hPerfect ⟨q,hq⟩ v).mpr hm
    have hZ : P.part z.val = .inr ⟨q,hq⟩ :=
      distinguished_boundary_part_pair A B M hPerfect z ⟨q,hq⟩ hz
    refine ⟨(incident_iff G e z.val).mpr ?_,(hIn _ (Or.inl rfl)).trans hZ.symm,
      (hIn _ (Or.inr rfl)).trans hZ.symm⟩
    rw [heq]
    exact Sym2.mem_map.mpr ⟨z,hz,rfl⟩
  · let d := p.assignedSecond z
    refine ⟨.inr (z,d),(boundary_resource_uses_bundle p z d).mpr ⟨hPair,rfl⟩,?_⟩
    intro e he
    obtain ⟨hw,hEnds⟩ := boundary_bundle_copy_shape G A B z d e he
    let w := boundaryCoreEndpoint G A B e
    have hZ : P.part w = P.part z.val := by
      have h := distinguished_boundary_part_unpaired A B p z hPair
      cases hd : d with
      | false =>
        have hwA : w ∈ A := by simpa only [hd,Bool.false_eq_true,ite_false] using hw
        have hBit : p.assignedSecond z = false := hd
        have hzPart : P.part z.val = boundaryFirstPart B p := by
          change distinguishedBoundaryPart A B p z.val = _
          simpa only [hBit,Bool.false_eq_true,ite_false] using h
        exact (distinguished_boundary_part_first A B p hwA).trans hzPart.symm
      | true =>
        have hwB : w ∈ B := by simpa only [hd,ite_true] using hw
        have hBit : p.assignedSecond z = true := hd
        have hB : B.Nonempty := ⟨w,hwB⟩
        have hzPart : P.part z.val = boundarySecondPart B p hB := by
          change distinguishedBoundaryPart A B p z.val = _
          simpa [hBit,hB] using h
        exact (distinguished_boundary_part_second A B hAB p hwB).trans hzPart.symm
    rcases hEnds with he | he
    · exact ⟨Or.inl (congrArg Prod.fst he),
        (congrArg (P.part ∘ Prod.fst) he),(congrArg (P.part ∘ Prod.snd) he).trans hZ⟩
    · exact ⟨Or.inr (congrArg Prod.snd he),
        (congrArg (P.part ∘ Prod.fst) he).trans hZ,(congrArg (P.part ∘ Prod.snd) he)⟩

private theorem inside_pool_limits_exterior (G : MultiGraph V)
    (S : Finset V) (v : V) (F : Finset (Copies G))
    (hInside : ∀ e ∈ F, Incident (ends G) e v ∧ (ends G e).1 ∈ S ∧ (ends G e).2 ∈ S) :
    F.card + crossingIncidence G S v ≤ G.degree v := by
  let X := quotientIncidences (ends G) (crossingCopies (ends G) univ S) v
  let all := quotientIncidences (ends G) univ v
  have hF : F ⊆ all := fun e he => mem_filter.mpr ⟨mem_univ _,(hInside e he).1⟩
  have hX : X ⊆ all := fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  have hDis : Disjoint F X := by
    apply Finset.disjoint_left.mpr
    intro e heF heX
    have hx := (mem_filter.mp (mem_filter.mp heX).1).2
    obtain ⟨_,h1,h2⟩ := hInside e heF
    exact hx.elim (fun h => h.2 h2) (fun h => h.2 h1)
  have hAll : all.card = G.degree v := by
    have hG : boundaryGraphOfCopies G univ = G :=
      MultiGraph.ext_mult (fun e => edge_fibre_card G e)
    have h := boundary_graph_of_copies_degree G univ v
    rw [hG] at h
    exact h.symm
  have hCross : X.card = crossingIncidence G S v := original_cut_incidence_copy_card G S v
  rw [← hCross,← card_union_of_disjoint hDis,← hAll]
  exact card_le_card (union_subset hF hX)

/-- The first deletion's reserved copies pay for every exceptional
vertex's new interior degree, leaving at most `h-r₀` exterior copies. -/
theorem distinguished_exception_exterior_le_degree_sub_reserve (G : MultiGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (h r₀ : ℕ) (hReg : G.IsRegularOfDegree h)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (hReserve : ∀ j, boundaryResourceUsed j (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) = true →
      r₀ ≤ (boundaryResourceCopies G A B j).card)
    (z : ↥((A ∪ B)ᶜ : Finset V)) :
    let P := distinguishedBoundaryQuotient A B (boundaryPatternOfMatching M A B (A ∪ B)ᶜ)
    crossingIncidence G (P.shore {P.part z.val}) z.val ≤ h - r₀ := by
  intro P
  let S := P.shore {P.part z.val}
  obtain ⟨j,hj,hJ⟩ := distinguished_exception_inside_resource G A B hAB M hPerfect z
  have h := inside_pool_limits_exterior G S z.val (boundaryResourceCopies G A B j)
    (fun e he => by
      obtain ⟨hi,h₁,h₂⟩ := hJ e he
      change P.part (ends G e).1 = P.part z.val at h₁
      change P.part (ends G e).2 = P.part z.val at h₂
      exact ⟨hi,by simp [S,QuotientParts.shore,h₁],by simp [S,QuotientParts.shore,h₂]⟩)
  have hr := hReserve j hj
  rw [hReg] at h
  change crossingIncidence G S z.val ≤ _
  omega

/-- Enlarging the core by assigned exceptional vertices can only
decrease an original core vertex's exterior degree. -/
theorem distinguished_core_exterior_le (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (d : Bool)
    (v : V) (hv : v ∈ (if d then B else A)) :
    let P := distinguishedBoundaryQuotient A B p
    crossingIncidence G (P.shore {P.part v}) v ≤ crossingIncidence G (if d then B else A) v := by
  intro P
  let S := if d then B else A
  have hS : S ⊆ P.shore {P.part v} := by
    intro w hw
    have hEq : P.part w = P.part v := by
      cases d
      · exact (distinguished_boundary_part_first A B p hw).trans
          (distinguished_boundary_part_first A B p hv).symm
      · exact (distinguished_boundary_part_second A B hAB p hw).trans
          (distinguished_boundary_part_second A B hAB p hv).symm
    simp [QuotientParts.shore,hEq]
  have hV : v ∈ P.shore {P.part v} := hS hv
  unfold crossingIncidence
  rw [ite_eq_left hV,ite_eq_left hv]
  exact sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hS) (fun _ _ _ => Nat.zero_le _)

theorem QuotientParts.real_incidence_card {Q : Type*} (P : QuotientParts V Q)
    (G : MultiGraph V) (v : V) :
    (quotientIncidences (ends G) (P.real G) v).card = crossingIncidence G (P.shore {P.part v}) v := by
  rw [← original_cut_incidence_copy_card]
  apply congrArg (fun F : Finset (Copies G) => F.card)
  ext e
  simp only [quotientIncidences,QuotientParts.real,crossingCopies,mem_filter,mem_univ,true_and]
  unfold CopyCrosses
  simp only [QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton,Incident]
  grind

/-- Restricting the family of quotient matchings preserves the exterior
degree bound on the number of matchings that can use a vertex. -/
theorem quotient_matching_vertex_load_le {Q C : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V) (F : C → Finset (Copies G))
    (hSub : ∀ c, F c ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! c, e ∈ F c)
    (colors : Finset C) (v : V) :
    (colors.filter (fun c => (quotientIncidences (ends G) (F c) v).Nonempty)).card ≤
      crossingIncidence G (P.shore {P.part v}) v := by
  have hDis : ∀ c c', c ≠ c' → Disjoint (F c) (F c') := by
    intro c c' h
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact h (((hCover e).mp (hSub c he)).unique he he')
  exact (boundary_matching_vertex_load colors F (P.real G) (ends G) v
    (fun c _ => hSub c) (fun c _ c' _ h => hDis c c' h)).trans_eq (P.real_incidence_card G v)

/-- The number of quotient matchings touching the exceptional set is
at most the sum of its exterior degrees. -/
theorem quotient_matchings_touching_card_le {Q C : Type*} [Fintype C]
    (P : QuotientParts V Q) (G : MultiGraph V) (F : C → Finset (Copies G))
    (hSub : ∀ c, F c ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! c, e ∈ F c)
    (Z : Finset V) :
    (univ.filter (fun c => ∃ v ∈ Z, ∃ e ∈ F c, Incident (ends G) e v)).card ≤
      ∑ v ∈ Z, crossingIncidence G (P.shore {P.part v}) v := by
  let hits (v : V) : Finset C :=
    univ.filter (fun c => (quotientIncidences (ends G) (F c) v).Nonempty)
  have hTouchSub : (univ.filter (fun c => ∃ v ∈ Z, ∃ e ∈ F c, Incident (ends G) e v)) ⊆
      Z.biUnion hits := by
    intro c hc
    obtain ⟨v,hv,e,he,hi⟩ := (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,⟨e,mem_filter.mpr ⟨he,hi⟩⟩⟩⟩
  have hHit (v : V) : (hits v).card ≤ crossingIncidence G (P.shore {P.part v}) v :=
    quotient_matching_vertex_load_le P G F hSub hCover univ v
  exact (card_le_card hTouchSub).trans (card_biUnion_le.trans (sum_le_sum (fun v _ => hHit v)))

end OverfullWork.ChenShan
