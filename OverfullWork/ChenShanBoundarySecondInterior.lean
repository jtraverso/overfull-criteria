module

public import OverfullWork.ChenShanBoundarySecondBundles
public import OverfullWork.ChenShanBoundarySecondPairs

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

set_option maxHeartbeats 750000 in
/-- Add the assigned vertex-to-core copies to the colors that already
contain the distinguished pair copies. The reservation was computed
before adding those pair copies, which occupy no ordinary endpoint. -/
theorem exists_distinguished_boundary_interior_extension {C : Type*}
    (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (selected : Finset C) (F K : C → Finset (Copies G)) (t a r₀ : ℕ)
    (hZ : ((A ∪ B)ᶜ : Finset V).card ≤ t)
    (hSmall : ∀ c, (boundaryColorVertices G (F c)).card ≤ 16)
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a)
    (hReserve : ∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card)
    (hBudget : selected.card + (t + 16) * a ≤ r₀)
    (hCross : ∀ c ∈ selected, F c ⊆ (distinguishedBoundaryQuotient A B p).real G)
    (hKeep : ∀ c ∈ selected, F c ⊆ K c)
    (hPairCopies : ∀ c ∈ selected, ∀ e ∈ K c, e ∉ F c → ∀ v,
      Incident (ends G) e v → ∃ z : ↥((A ∪ B)ᶜ : Finset V), z.val = v ∧
        ∃ q ∈ p.internalPairs, z ∈ q.val)
    (hPaired : ∀ c ∈ selected, ∀ z : ↥((A ∪ B)ᶜ : Finset V),
      (∃ q ∈ p.internalPairs, z ∈ q.val) → z.val ∈ boundaryColorVertices G (K c))
    (hKMatch : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (K c) v).card ≤ 1)
    (hKDis : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (K c) (K d)) :
    let Z := (A ∪ B)ᶜ
    let unpaired := (univ : Finset ↥Z).filter (fun z => ¬ ∃ q ∈ p.internalPairs, z ∈ q.val)
    let copies (z : ↥Z) := boundaryResourceCopies G A B (.inr (z,p.assignedSecond z))
    ∃ H : C → Finset (Copies G),
      (∀ c ∈ selected, K c ⊆ H c ∧ H c ⊆ K c ∪ unpaired.biUnion copies) ∧
      (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
      (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
      (∀ c ∈ selected, ∀ v ∈ Z, (quotientIncidences (ends G) (H c) v).card = 1) := by
  intro Z unpaired copies
  let base (c : C) := if c ∈ selected then K c else ∅
  let req (z : ↥Z) := selected.filter (fun c => z.val ∉ boundaryColorVertices G (F c))
  obtain ⟨place,hFresh,hSeparate,_⟩ :=
    exists_distinguished_boundary_bundle_assignments G A B p selected F t a r₀
      hZ hSmall hOutside hReserve hBudget
  have hBaseSubset (c : C) (hc : c ∈ selected) : base c = K c := ite_eq_left hc
  have hMatch (c : C) (v : V) : (quotientIncidences (ends G) (base c) v).card ≤ 1 := by
    by_cases hc : c ∈ selected
    · rw [hBaseSubset c hc]; exact hKMatch c hc v
    · simp [base,hc,quotientIncidences]
  have hDis (c d : C) (h : c ≠ d) : Disjoint (base c) (base d) := by
    by_cases hc : c ∈ selected <;> by_cases hd : d ∈ selected
    · simpa only [base,ite_eq_left hc,ite_eq_left hd] using hKDis c hc d hd h
    · simp [base,hd]
    · simp [base,hc]
    · simp [base,hc]
  have hUnpaired (z : ↥Z) (hz : z ∈ unpaired) : ¬ ∃ q ∈ p.internalPairs, z ∈ q.val :=
    (mem_filter.mp hz).2
  have hBundle (z : ↥Z) (e : Copies G) (he : e ∈ copies z) :
      boundaryCoreEndpoint G A B e ∈ A ∪ B ∧
        ∀ v, Incident (ends G) e v ↔ z.val = v ∨ boundaryCoreEndpoint G A B e = v := by
    obtain ⟨hw,heq⟩ := boundary_bundle_copy_shape G A B z (p.assignedSecond z) e he
    refine ⟨?_,?_⟩
    · split at hw
      · exact mem_union_right _ hw
      · exact mem_union_left _ hw
    · intro v
      rcases heq with heq | heq <;> simp [Incident,heq,or_comm]
  have hNoPairHit (c : C) (hc : c ∈ selected) (e : Copies G) (he : e ∈ K c) (hF : e ∉ F c)
      (z : ↥Z) (hz : z ∈ unpaired) (f : Copies G) (hf : f ∈ copies z)
      (v : V) (hi : Incident (ends G) e v) : ¬ Incident (ends G) f v := by
    obtain ⟨w,hw,hIn⟩ := hPairCopies c hc e he hF v hi
    intro hfV
    rcases ((hBundle z f hf).2 v).mp hfV with h | h
    · have hwz : w = z := Subtype.ext (hw.trans h.symm)
      exact hUnpaired z hz (hwz ▸ hIn)
    · exact (mem_compl.mp w.property) ((hw.trans h.symm).symm ▸ (hBundle z f hf).1)
  have hBaseCopies (c : C) (z : ↥Z) (hz : z ∈ unpaired) : Disjoint (base c) (copies z) := by
    by_cases hc : c ∈ selected
    · rw [hBaseSubset c hc]
      apply Finset.disjoint_left.mpr
      intro e he hp
      by_cases hf : e ∈ F c
      · exact distinguished_bundle_copy_not_crossing G A B hAB p z (hUnpaired z hz) e hp
          (hCross c hc hf)
      · exact hNoPairHit c hc e he hf z hz e hp _ (Or.inl rfl) (Or.inl rfl)
    · simp [base,hc]
  have hCopiesDis (z : ↥Z) (_ : z ∈ unpaired) (w : ↥Z) (_ : w ∈ unpaired)
      (h : z ≠ w) : Disjoint (copies z) (copies w) :=
    boundary_resource_copies_disjoint G A B hAB (fun he => h
      (congrArg Prod.fst (Sum.inr_injective he)))
  have hOldNew (z : ↥unpaired) (c : ↥(req z.val)) (e : Copies G) (he : e ∈ base c.val)
      (v : V) (hi : Incident (ends G) e v) : ¬ Incident (ends G) (place z c).val v := by
    obtain ⟨hc,hn⟩ := mem_filter.mp c.property
    rw [hBaseSubset c.val hc] at he
    by_cases hf : e ∈ F c.val
    · intro h
      have hv := (mem_boundaryColorVertices G (F c.val) v).mpr ⟨e,mem_filter.mpr ⟨hf,hi⟩⟩
      rcases ((hBundle z.val (place z c).val (place z c).property).2 v).mp h with h | h
      · exact hn (h ▸ hv)
      · exact hFresh z c (h ▸ hv)
    · exact hNoPairHit c.val hc e he hf z.val z.property (place z c).val (place z c).property v hi
  have hNewNew (z w : ↥unpaired) (c : C) (hz : c ∈ req z.val) (hw : c ∈ req w.val)
      (hne : z ≠ w) (v : V) (hi : Incident (ends G) (place z ⟨c,hz⟩).val v) :
      ¬ Incident (ends G) (place w ⟨c,hw⟩).val v := by
    intro hj
    obtain ⟨hx,hIx⟩ := hBundle z.val _ (place z ⟨c,hz⟩).property
    obtain ⟨hy,hIy⟩ := hBundle w.val _ (place w ⟨c,hw⟩).property
    rcases (hIx v).mp hi with ha | ha <;> rcases (hIy v).mp hj with hb | hb
    · exact hne (Subtype.ext (Subtype.ext (ha.trans hb.symm)))
    · exact (mem_compl.mp z.val.property) ((ha.trans hb.symm).symm ▸ hy)
    · exact (mem_compl.mp w.val.property) ((hb.trans ha.symm).symm ▸ hx)
    · exact hSeparate z w ⟨c,hz⟩ ⟨c,hw⟩ hne rfl (ha.trans hb.symm)
  obtain ⟨H,hSub,hHMatch,hHDis,hCount⟩ := assemble_boundary_placements unpaired req copies
    (ends G) base place hMatch hDis hBaseCopies hCopiesDis hOldNew hNewNew
  refine ⟨H,?_,fun c _ v => hHMatch c v,fun c _ d _ h => hHDis c d h,?_⟩
  · intro c hc
    have hs := hSub c
    rw [hBaseSubset c hc] at hs
    refine ⟨hs.1,?_⟩
    intro e he
    rcases mem_union.mp (hs.2 he) with he | he
    · exact mem_union_left _ he
    · obtain ⟨z,hz,he⟩ := mem_biUnion.mp he
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,he⟩)
  · intro c hc v hv
    let z : ↥Z := ⟨v,hv⟩
    have hBaseH : K c ⊆ H c := by simpa only [hBaseSubset c hc] using (hSub c).1
    have hCovered : (quotientIncidences (ends G) (H c) v).Nonempty := by
      by_cases hp : ∃ q ∈ p.internalPairs, z ∈ q.val
      · obtain ⟨e,he⟩ := (mem_boundaryColorVertices G (K c) v).mp (hPaired c hc z hp)
        exact ⟨e,mem_filter.mpr ⟨hBaseH (mem_filter.mp he).1,(mem_filter.mp he).2⟩⟩
      · by_cases hf : v ∈ boundaryColorVertices G (F c)
        · obtain ⟨e,he⟩ := (mem_boundaryColorVertices G (F c) v).mp hf
          exact ⟨e,mem_filter.mpr ⟨hBaseH (hKeep c hc (mem_filter.mp he).1),(mem_filter.mp he).2⟩⟩
        · have hz : z ∈ unpaired := mem_filter.mpr ⟨mem_univ _,hp⟩
          have hReq : c ∈ req z := mem_filter.mpr ⟨hc,hf⟩
          have hOne := hCount c z hz
          rw [ite_eq_left hReq] at hOne
          obtain ⟨e,he⟩ := card_pos.mp (hOne.symm ▸ Nat.zero_lt_one)
          obtain ⟨heH,heC⟩ := mem_inter.mp he
          exact ⟨e,mem_filter.mpr ⟨heH,((hBundle z e heC).2 v).mpr (Or.inl rfl)⟩⟩
    have := card_pos.mpr hCovered
    have := hHMatch c v
    omega

omit [Fintype V] in
/-- Adding matching copies each incident with an exceptional vertex
introduces at most two endpoints per exceptional vertex. -/
theorem boundary_color_vertices_after_exceptional_additions (G : MultiGraph V)
    (Z : Finset V) (F H : Finset (Copies G))
    (hMatch : ∀ v, (quotientIncidences (ends G) H v).card ≤ 1)
    (hAdded : ∀ e ∈ H, e ∉ F → (ends G e).1 ∈ Z ∨ (ends G e).2 ∈ Z) :
    (boundaryColorVertices G H).card ≤ (boundaryColorVertices G F).card + 2 * Z.card := by
  let fresh := H \ F
  let anchor (e : Copies G) := if (ends G e).1 ∈ Z then (ends G e).1 else (ends G e).2
  have hAnchor (e : Copies G) (he : e ∈ fresh) :
      anchor e ∈ Z ∧ Incident (ends G) e (anchor e) := by
    have he' := mem_sdiff.mp he
    have hs := hAdded e he'.1 he'.2
    by_cases hf : (ends G e).1 ∈ Z
    · simp [anchor,Incident,hf]
    · simp [anchor,Incident,hf,hs.resolve_left hf]
  have hCard : fresh.card ≤ Z.card := by
    apply card_le_card_of_injOn anchor (fun e he => (hAnchor e he).1)
    intro e he e' he' h
    exact card_le_one.mp (hMatch (anchor e')) e
      (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h ▸ (hAnchor e he).2⟩)
      e' (mem_filter.mpr ⟨(mem_sdiff.mp he').1,(hAnchor e' he').2⟩)
  have hSub : boundaryColorVertices G H ⊆ boundaryColorVertices G F ∪ boundaryColorVertices G fresh := by
    intro v hv
    obtain ⟨e,he⟩ := (mem_boundaryColorVertices G H v).mp hv
    obtain ⟨heH,hInc⟩ := mem_filter.mp he
    by_cases hf : e ∈ F
    · exact mem_union_left _ ((mem_boundaryColorVertices G F v).mpr ⟨e,mem_filter.mpr ⟨hf,hInc⟩⟩)
    · exact mem_union_right _ ((mem_boundaryColorVertices G fresh v).mpr
        ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨heH,hf⟩,hInc⟩⟩)
  exact (card_le_card hSub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((boundaryColorVertices_card_le G fresh).trans (Nat.mul_le_mul_left _ hCard)) _))

set_option maxHeartbeats 800000 in
/-- Fill both types of exceptional vertices in all selected colors.
The completed colors contain exactly their original crossing copies. -/
theorem exists_distinguished_boundary_exceptional_completion {C D : Type*}
    (G : MultiGraph V) (h : ℕ) (hReg : G.IsRegularOfDegree h)
    (A B : Finset V) (hAB : Disjoint A B) (M : SimpleGraph V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (selected : Finset C) (unused : Finset D)
    (F : C → Finset (Copies G)) (U : D → Finset (Copies G))
    (t a r₀ : ℕ) (hZ : ((A ∪ B)ᶜ : Finset V).card ≤ t)
    (hSmall : ∀ c, (boundaryColorVertices G (F c)).card ≤ 16)
    (hOutside : ∀ d : Bool, ∀ v ∈ (if d then B else A),
      crossingIncidence G (if d then B else A) v ≤ a)
    (hBudget : selected.card + (t + 16) * a ≤ r₀)
    (hColors : selected.card ≤ h) :
    let Z := (A ∪ B)ᶜ
    let p := boundaryPatternOfMatching M A B Z
    let P := distinguishedBoundaryQuotient A B p
    (∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card) →
    (∀ c ∈ selected, F c ⊆ P.real G) →
    (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
    (∀ c ∈ selected, ∀ q : ↥p.internalPairs,
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F c) (.inr q)).card % 2 = 0) →
    (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d)) →
    (∀ c ∈ unused, ∀ v ∈ Z, v ∉ boundaryColorVertices G (U c)) →
    selected.biUnion F ∪ unused.biUnion U = P.real G →
    ∃ H : C → Finset (Copies G),
      (∀ c ∈ selected, H c ∩ P.real G = F c) ∧
      (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
      (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d)) ∧
      (∀ c ∈ selected, ∀ e ∈ H c, ∀ d : Bool,
        ¬ ((ends G e).1 ∈ (if d then B else A) ∧ (ends G e).2 ∈ (if d then B else A))) ∧
      (∀ c ∈ selected, (boundaryColorVertices G (H c)).card ≤ 16 + 2 * t) ∧
      (∀ c ∈ selected, ∀ v ∈ Z, (quotientIncidences (ends G) (H c) v).card = 1) := by
  intro Z p P hReserve hSub hMatch hEven hDis hAvoid hCover
  let pairs : Finset (BoundaryPartLabel B p) :=
    univ.filter (fun q => ∃ j : ↥p.internalPairs, q = Sum.inr j)
  have hIn (q : BoundaryPartLabel B p) (hq : q ∈ pairs) : ∃ j : ↥p.internalPairs, q = .inr j :=
    (mem_filter.mp hq).2
  have hPairedPart (v : V) (hv : P.part v ∈ pairs) :
      ∃ z : ↥Z, z.val = v ∧ ∃ q ∈ p.internalPairs, z ∈ q.val := by
    obtain ⟨q,hq⟩ := hIn _ hv
    have hm := (distinguished_boundary_part_pair_iff A B M hPerfect q v).mp hq
    obtain ⟨z,hz,hzv⟩ := Sym2.mem_map.mp hm
    exact ⟨z,hzv,q.val,q.property,hz⟩
  have hSZ (q : BoundaryPartLabel B p) (hq : q ∈ pairs) : P.shore {q} ⊆ Z := by
    intro v hv
    have hqv : P.part v = q := by simpa [QuotientParts.shore] using hv
    obtain ⟨z,rfl,_⟩ := hPairedPart v (hqv.symm ▸ hq)
    exact z.property
  obtain ⟨K,hFK,hAdded,hKPair,hKMatch,hKDis⟩ :=
    exists_boundary_pair_extension P G h hReg pairs Z
      (fun q h => by obtain ⟨j,rfl⟩ := hIn q h; exact distinguished_boundary_pair_shore_card A B M hPerfect j)
      hSZ selected unused U F hColors hSub hMatch
      (fun c hc q hq => by obtain ⟨j,rfl⟩ := hIn q hq; exact hEven c hc j) hDis hAvoid hCover
  have hKC (c : C) (hc : c ∈ selected) (e : Copies G) (he : e ∈ K c) (hn : e ∉ F c) (v : V)
      (hv : Incident (ends G) e v) : ∃ z : ↥Z, z.val = v ∧ ∃ q ∈ p.internalPairs, z ∈ q.val := by
    obtain ⟨q,hq,h1,h2⟩ := hAdded c hc e he hn
    exact hPairedPart v (hv.elim (fun h => h ▸ (h1.symm ▸ hq)) (fun h => h ▸ (h2.symm ▸ hq)))
  have hKP (c : C) (hc : c ∈ selected) (z : ↥Z) (hz : ∃ q ∈ p.internalPairs, z ∈ q.val) :
      z.val ∈ boundaryColorVertices G (K c) := by
    obtain ⟨q,hq,hz⟩ := hz
    have he : P.part z.val = .inr ⟨q,hq⟩ := distinguished_boundary_part_pair A B M hPerfect z ⟨q,hq⟩ hz
    exact hKPair c hc z.val (mem_filter.mpr ⟨mem_univ _,⟨⟨q,hq⟩,he⟩⟩)
  obtain ⟨H,hKH,hHMatch,hHDis,hComplete⟩ :=
    exists_distinguished_boundary_interior_extension G A B hAB p selected F K t a r₀
      hZ hSmall hOutside hReserve hBudget hSub hFK hKC hKP hKMatch hKDis
  refine ⟨H,?_,hHMatch,hHDis,?_,?_,hComplete⟩
  · intro c hc
    apply subset_antisymm
    · intro e he
      obtain ⟨heH,heR⟩ := mem_inter.mp he
      rcases mem_union.mp ((hKH c hc).2 heH) with heK | heB
      · by_contra hn
        obtain ⟨q,_,h1,h2⟩ := hAdded c hc e heK hn
        exact (P.mem_real_iff G e).mp heR (h1.trans h2.symm)
      · obtain ⟨z,hz,he⟩ := mem_biUnion.mp heB
        exact (distinguished_bundle_copy_not_crossing G A B hAB p z (mem_filter.mp hz).2 e he heR).elim
    · intro e he
      exact mem_inter.mpr ⟨(hKH c hc).1 (hFK c hc he),hSub c hc he⟩
  · intro c hc e he d hBoth
    have hCoreInUnion (v : V) (hv : v ∈ (if d then B else A)) : v ∈ A ∪ B := by
      cases d
      · exact mem_union_left _ hv
      · exact mem_union_right _ hv
    rcases mem_union.mp ((hKH c hc).2 he) with heK | heB
    · by_cases hf : e ∈ F c
      · apply (P.mem_real_iff G e).mp (hSub c hc hf)
        cases d
        · exact (distinguished_boundary_part_first A B p hBoth.1).trans
            (distinguished_boundary_part_first A B p hBoth.2).symm
        · exact (distinguished_boundary_part_second A B hAB p hBoth.1).trans
            (distinguished_boundary_part_second A B hAB p hBoth.2).symm
      · obtain ⟨z,hz,_⟩ := hKC c hc e heK hf (ends G e).1 (Or.inl rfl)
        exact (mem_compl.mp z.property) (hz.symm ▸ hCoreInUnion _ hBoth.1)
    · obtain ⟨z,_,he⟩ := mem_biUnion.mp heB
      have hz := mem_compl.mp z.property
      obtain ⟨_,hEnds | hEnds⟩ := boundary_bundle_copy_shape G A B z (p.assignedSecond z) e he
      · have heq : (ends G e).1 = z.val := congrArg Prod.fst hEnds
        exact hz (heq ▸ hCoreInUnion _ hBoth.1)
      · have heq : (ends G e).2 = z.val := congrArg Prod.snd hEnds
        exact hz (heq ▸ hCoreInUnion _ hBoth.2)
  · intro c hc
    have hSize := boundary_color_vertices_after_exceptional_additions G Z (F c) (H c) (hHMatch c hc)
      (fun e he hn => by
        rcases mem_union.mp ((hKH c hc).2 he) with heK | heB
        · obtain ⟨z,hz,_⟩ := hKC c hc e heK hn (ends G e).1 (Or.inl rfl)
          exact Or.inl (hz ▸ z.property)
        · obtain ⟨z,_,he⟩ := mem_biUnion.mp heB
          obtain ⟨_,hEnds | hEnds⟩ := boundary_bundle_copy_shape G A B z (p.assignedSecond z) e he
          · have heq : (ends G e).1 = z.val := congrArg Prod.fst hEnds
            exact Or.inl (heq.symm ▸ z.property)
          · have heq : (ends G e).2 = z.val := congrArg Prod.snd hEnds
            exact Or.inr (heq.symm ▸ z.property))
    have := hSmall c
    have hZ' : Z.card ≤ t := hZ
    omega

end OverfullWork.ChenShan
