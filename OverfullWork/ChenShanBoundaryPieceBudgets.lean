module

public import OverfullWork.ChenShanBoundaryResidualColourability

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Inside the contracted piece the retained vertices have exactly
the original residual multiplicities. Only the outside bundle is
represented by the new vertex. -/
theorem boundary_contracted_mult_some (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (x y : ↥S) :
    (boundaryContractedPiece G F S).mult s(some x,some y) =
      (boundaryGraphOfCopies G F).mult s(x.val,y.val) := by
  have hLabel (e : Copies G) :
      s((boundaryContractEnds G S e).1,(boundaryContractEnds G S e).2) = s(some x,some y) ↔
        e.1 = s(x.val,y.val) := by
    rw [← endpoints_eq e.1,Sym2.eq_iff,Sym2.eq_iff]
    simp only [boundaryContractEnds,boundaryContractVertex_some,ends]
  unfold boundaryContractedPiece boundaryLabelledGraph boundaryGraphOfCopies
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp e.property).1,(hLabel e.val).mp (mem_filter.mp he).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heF,heLabel⟩ := mem_filter.mp he
    have hh := Sym2.eq_iff.mp ((endpoints_eq e.1).trans heLabel)
    have heS : e ∈ boundaryShoreCopies G F S := by
      refine mem_filter.mpr ⟨heF,?_⟩
      rcases hh with h | h
      · have heq : (ends G e).1 = x.val := h.1
        exact Or.inl (heq.symm ▸ x.property)
      · have heq : (ends G e).1 = y.val := h.1
        exact Or.inl (heq.symm ▸ y.property)
    exact ⟨⟨e,heS⟩,mem_filter.mpr ⟨mem_univ _,(hLabel e).mpr heLabel⟩,rfl⟩

omit [Fintype V] in
/-- An isolated piece has precisely the multiplicities of the
residual restricted to its vertex set. -/
theorem boundary_isolated_mult (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (x y : ↥S) :
    (boundaryIsolatedPiece G F S).mult s(x,y) =
      (boundaryGraphOfCopies G F).mult s(x.val,y.val) := by
  have hLabel (e : ↥(boundaryInternalCopies G F S)) :
      s((boundaryInternalEnds G F S e).1,(boundaryInternalEnds G F S e).2) = s(x,y) ↔
        e.val.1 = s(x.val,y.val) := by
    rw [← endpoints_eq e.val.1,Sym2.eq_iff,Sym2.eq_iff]
    simp only [boundaryInternalEnds,Subtype.ext_iff,ends]
  unfold boundaryIsolatedPiece boundaryLabelledGraph boundaryGraphOfCopies
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp e.property).1,(hLabel e).mp (mem_filter.mp he).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heF,heLabel⟩ := mem_filter.mp he
    have hh := Sym2.eq_iff.mp ((endpoints_eq e.1).trans heLabel)
    have heS : e ∈ boundaryInternalCopies G F S := by
      refine mem_filter.mpr ⟨heF,?_⟩
      rcases hh with h | h
      · have h1 : (ends G e).1 = x.val := h.1
        have h2 : (ends G e).2 = y.val := h.2
        exact ⟨h1.symm ▸ x.property,h2.symm ▸ y.property⟩
      · have h1 : (ends G e).1 = y.val := h.1
        have h2 : (ends G e).2 = x.val := h.2
        exact ⟨h1.symm ▸ y.property,h2.symm ▸ x.property⟩
    let z : ↥(boundaryInternalCopies G F S) := ⟨e,heS⟩
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,(hLabel z).mpr heLabel⟩,rfl⟩

omit [Fintype V] in
/-- The multiplicity at the contraction vertex is the incidence
count of the retained crossing copies at the original endpoint. -/
theorem boundary_contracted_mult_hub (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (v : ↥S) :
    (boundaryContractedPiece G F S).mult s(some v,none) =
      (quotientIncidences (ends G) (crossingCopies (ends G) F S) v.val).card := by
  have hLabel (e : Copies G) :
      s((boundaryContractEnds G S e).1,(boundaryContractEnds G S e).2) = s(some v,none) ↔
        CopyCrosses S (ends G e) ∧ Incident (ends G) e v.val := by
    rw [Sym2.eq_iff]
    simp only [boundaryContractEnds,boundaryContractVertex_some,boundaryContractVertex_none,
      CopyCrosses,Incident]
    have h1 : (ends G e).1 = v.val → (ends G e).1 ∈ S := fun h => h.symm ▸ v.property
    have h2 : (ends G e).2 = v.val → (ends G e).2 ∈ S := fun h => h.symm ▸ v.property
    tauto
  unfold boundaryContractedPiece boundaryLabelledGraph
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hc,hi⟩ := (hLabel e.val).mp (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp e.property).1,hc⟩,hi⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨hc,hi⟩ := mem_filter.mp he
    obtain ⟨heF,hc⟩ := mem_filter.mp hc
    have heS : e ∈ boundaryShoreCopies G F S :=
      mem_filter.mpr ⟨heF,hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    exact ⟨⟨e,heS⟩,mem_filter.mpr ⟨mem_univ _,(hLabel e).mpr ⟨hc,hi⟩⟩,rfl⟩

/-- The contraction bundles have no more copies than the original
exterior incidence budget at a vertex that remains on the shore. -/
theorem boundary_contracted_mult_hub_le (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (v : ↥S) :
    (boundaryContractedPiece G F S).mult s(some v,none) ≤ crossingIncidence G S v.val := by
  rw [boundary_contracted_mult_hub,← original_cut_incidence_copy_card]
  apply card_le_card
  intro e he
  obtain ⟨hc,hi⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩,hi⟩

/-- Each requested bundle is exactly the multiplicity from its
exceptional vertex into the assigned old core. -/
theorem boundary_bundle_card_eq_degreeInto (G : MultiGraph V) (A B : Finset V)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (d : Bool) :
    (boundaryResourceCopies G A B (.inr (z,d))).card =
      G.degreeInto (if d then B else A) z.val := by
  rw [boundary_resource_copy_count]
  change ∑ e ∈ (if d then B else A).image (fun w => s(z.val,w)), G.mult e = _
  unfold MultiGraph.degreeInto
  apply sum_image
  intro x _ y _ he
  rcases Sym2.eq_iff.mp he with h | h
  · exact h.2
  · exact h.2.trans h.1

/-- Retaining any subset of the copies cannot increase the degree
of an unpaired vertex outside its assigned old core. The reserve
bound gives the estimate used in (5.19). -/
theorem boundary_unpaired_outside_core_bound (G : MultiGraph V) (F : Finset (Copies G))
    (A B : Finset V) (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (h r₀ : ℕ) (hReg : G.IsRegularOfDegree h)
    (hReserve : ∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card)
    (z : ↥((A ∪ B)ᶜ : Finset V)) (hz : ¬ ∃ j ∈ p.internalPairs, z ∈ j.val) :
    (boundaryGraphOfCopies G F).degreeInto (if p.assignedSecond z then B else A)ᶜ z.val ≤ h - r₀ := by
  let S := if p.assignedSecond z then B else A
  have hR := hReserve (.inr (z,p.assignedSecond z))
    ((boundary_resource_uses_bundle p z (p.assignedSecond z)).mpr ⟨hz,rfl⟩)
  rw [boundary_bundle_card_eq_degreeInto] at hR
  have hTotal := G.degreeInto_add_compl S z.val
  rw [hReg z.val] at hTotal
  change r₀ ≤ G.degreeInto S z.val at hR
  have hOutside : G.degreeInto Sᶜ z.val ≤ h - r₀ := by omega
  exact (sum_le_sum (fun w _ => boundary_graph_of_copies_mult_le G F s(z.val,w))).trans hOutside

/-- An ordinary vertex has small multiplicity to each vertex
outside its original core. The bound survives all deletions. -/
theorem boundary_residual_core_bundle_le (G : MultiGraph V) (F : Finset (Copies G))
    (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∉ S) :
    (boundaryGraphOfCopies G F).mult s(x,y) ≤ crossingIncidence G S x := by
  apply (boundary_graph_of_copies_mult_le G F _).trans
  rw [crossingIncidence,ite_eq_left hx]
  exact single_le_sum (f := fun v => G.mult s(x,v)) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hy)

/-- Moving a single ordinary vertex out of the retained core
enlarges the outside degree by at most the bundle to that vertex.
For the moved vertex itself the added potential bundle is a loop
and contributes zero. -/
theorem boundary_degreeInto_after_erasing_core_vertex (M : MultiGraph V) (S : Finset V)
    (x v : V) :
    M.degreeInto (S.erase x)ᶜ v ≤ M.degreeInto Sᶜ v + M.mult s(v,x) := by
  have hS : (S.erase x)ᶜ = insert x Sᶜ := by
    ext y
    simp
  rw [hS,MultiGraph.degreeInto,MultiGraph.degreeInto]
  by_cases hx : x ∈ Sᶜ
  · rw [insert_eq_of_mem hx]
    omega
  · rw [sum_insert hx,add_comm]

omit [Fintype V] in
/-- Keep an even core, or obtain one by moving a single vertex.
The retained set loses at most one vertex. -/
theorem boundary_exists_even_trim (S : Finset V) :
    ∃ S' : Finset V, Even S'.card ∧ S' ⊆ S ∧ S.card ≤ S'.card + 1 ∧
      (S' = S ∨ ∃ x ∈ S, S' = S.erase x) := by
  by_cases h : Even S.card
  · exact ⟨S,h,Subset.rfl,Nat.le_add_right _ _,Or.inl rfl⟩
  · have hpos : 0 < S.card := by
      have hOdd := Nat.not_even_iff_odd.mp h
      exact hOdd.pos
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    refine ⟨S.erase x,?_,erase_subset _ _,?_,Or.inr ⟨x,hx,rfl⟩⟩
    · rw [card_erase_of_mem hx,Nat.even_iff]
      rw [Nat.even_iff] at h
      omega
    · rw [card_erase_of_mem hx]
      omega

/-- At each retained ordinary vertex, the exterior degree grows by
at most one when its original core is simple. -/
theorem boundary_trimmed_ordinary_outside_bound (G : MultiGraph V) (F : Finset (Copies G))
    (S S' : Finset V) (a : ℕ) (hTrim : S' = S ∨ ∃ x ∈ S, S' = S.erase x)
    (hCross : ∀ x ∈ S, crossingIncidence G S x ≤ a)
    (hSimple : ∀ x ∈ S, ∀ y ∈ S, G.mult s(x,y) ≤ 1)
    {v : V} (hv : v ∈ S') :
    (boundaryGraphOfCopies G F).degreeInto S'ᶜ v ≤ a + 1 := by
  let R := boundaryGraphOfCopies G F
  have hOld (hvS : v ∈ S) : R.degreeInto Sᶜ v ≤ a := by
    have hBound := hCross v hvS
    rw [crossingIncidence,ite_eq_left hvS] at hBound
    exact (sum_le_sum (fun w _ => boundary_graph_of_copies_mult_le G F s(v,w))).trans hBound
  rcases hTrim with rfl | ⟨x,hx,rfl⟩
  · exact (hOld hv).trans (Nat.le_add_right _ _)
  · have hvS := (mem_erase.mp hv).2
    exact (boundary_degreeInto_after_erasing_core_vertex R S x v).trans
      (Nat.add_le_add (hOld hvS)
        ((boundary_graph_of_copies_mult_le G F _).trans (hSimple v hvS x hx)))

/-- At a retained ordinary vertex the ordinary degree is at least
the regular degree minus the residual exterior budget. -/
theorem boundary_trimmed_ordinary_inside_bound (G : MultiGraph V) (F : Finset (Copies G))
    (S S' : Finset V) (k a : ℕ) (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hTrim : S' = S ∨ ∃ x ∈ S, S' = S.erase x)
    (hCross : ∀ x ∈ S, crossingIncidence G S x ≤ a)
    (hSimple : ∀ x ∈ S, ∀ y ∈ S, G.mult s(x,y) ≤ 1)
    {v : V} (hv : v ∈ S') :
    k - (a + 1) ≤ (boundaryGraphOfCopies G F).degreeInto S' v := by
  have hExt := boundary_trimmed_ordinary_outside_bound G F S S' a hTrim hCross hSimple hv
  have hSum := (boundaryGraphOfCopies G F).degreeInto_add_compl S' v
  rw [hReg v] at hSum
  omega

/-- An embedding that keeps all degrees and all internal
multiplicities also preserves the complementary degrees. -/
theorem boundary_degreeInto_compl_transport {W : Type*} [Fintype W] [DecidableEq W]
    (M : MultiGraph V) (N : MultiGraph W) (T : Finset V) (emb : ↥T ↪ W)
    (hDegree : ∀ v : ↥T, N.degree (emb v) = M.degree v.val)
    (hMult : ∀ x y : ↥T, N.mult s(emb x,emb y) = M.mult s(x.val,y.val))
    (S : Finset ↥T) (v : ↥T) :
    N.degreeInto (S.map emb)ᶜ (emb v) = M.degreeInto (S.map (Function.Embedding.subtype _))ᶜ v.val := by
  have hS : N.degreeInto (S.map emb) (emb v) = M.degreeInto (S.map (Function.Embedding.subtype _)) v.val := by
    unfold MultiGraph.degreeInto
    rw [sum_map,sum_map]
    exact sum_congr rfl (fun w _ => hMult v w)
  have hN := N.degreeInto_add_compl (S.map emb) (emb v)
  have hM := M.degreeInto_add_compl (S.map (Function.Embedding.subtype _)) v.val
  rw [hS,hDegree] at hN
  omega

/-- Each exceptional vertex in an enlarged core is unpaired and
its assignment bit names that core. -/
theorem distinguished_boundary_core_shore_assignment (A B : Finset V)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (d : Bool) (z : ↥((A ∪ B)ᶜ : Finset V)) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    (d = true → B.Nonempty) →
    z.val ∈ P.shore {if d then P.join.2 else P.join.1} →
    (¬ ∃ j ∈ p.internalPairs, z ∈ j.val) ∧ p.assignedSecond z = d := by
  intro p P hd hz
  have hLabel : P.part z.val = (if d then P.join.2 else P.join.1) := by
    simpa [QuotientParts.shore] using hz
  have hUnpaired : ¬ ∃ j ∈ p.internalPairs, z ∈ j.val := by
    rintro ⟨j,hj,hzj⟩
    change distinguishedBoundaryPart A B p z.val = _ at hLabel
    rw [distinguished_boundary_part_pair A B M hPerfect z ⟨j,hj⟩ hzj] at hLabel
    cases d <;> by_cases hB : B.Nonempty <;>
      simp [P,distinguishedBoundaryQuotient,hB,boundaryFirstPart,boundarySecondPart] at hLabel
  refine ⟨hUnpaired,?_⟩
  change distinguishedBoundaryPart A B p z.val = _ at hLabel
  rw [distinguished_boundary_part_unpaired A B p z hUnpaired] at hLabel
  by_cases hB : B.Nonempty
  · have hne := boundary_first_ne_second B p hB
    cases d <;> cases hd' : p.assignedSecond z <;>
      simp_all [P,distinguishedBoundaryQuotient,Ne.symm hne]
  · have hd' : d = false := by
      cases d
      · rfl
      · exact (hB (hd rfl)).elim
    rw [hd',← Bool.not_eq_true,boundaryPattern_assignedSecond]
    rintro ⟨y,hy,_⟩
    exact hB ⟨y,hy⟩

/-- With no deletion of an ordinary vertex, the exterior degree at
each exceptional member of the enlarged core is at most (h-r₀).
After deleting one ordinary vertex from the core this grows by at
most its original crossing incidence. The same bound also covers
the moved vertex itself. -/
theorem distinguished_boundary_trimmed_exterior_bound (G : MultiGraph V)
    (F : Finset (Copies G)) (A B : Finset V) (hAB : Disjoint A B)
    (M : SimpleGraph V) (hPerfect : ∀ v, ∃! w, M.Adj v w)
    (h r₀ a : ℕ) (hReg : G.IsRegularOfDegree h) (d : Bool) :
    let p := boundaryPatternOfMatching M A B (A ∪ B)ᶜ
    let P := distinguishedBoundaryQuotient A B p
    let S := if d then B else A
    let T := P.shore {if d then P.join.2 else P.join.1}
    S.Nonempty →
    (∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card) →
    (∀ x ∈ S, crossingIncidence G S x ≤ a) →
    ∀ S' : Finset V, (S' = S ∨ ∃ x ∈ S, S' = S.erase x) →
      ∀ v ∈ T, v ∉ S' → (boundaryGraphOfCopies G F).degreeInto S'ᶜ v ≤ (h - r₀) + a := by
  intro p P S T hS hReserve hCross S' hTrim v hvT hvS'
  let R := boundaryGraphOfCopies G F
  have hB : d = true → B.Nonempty := by
    intro hd
    simpa [S,hd] using hS
  have hAdded (hv : v ∉ S) : R.degreeInto Sᶜ v ≤ h - r₀ := by
    have hz := (distinguished_boundary_core_shore A B hAB p d hS).2 (mem_sdiff.mpr ⟨hvT,hv⟩)
    let z : ↥((A ∪ B)ᶜ : Finset V) := ⟨v,hz⟩
    have ⟨hUnpaired,hBit⟩ := distinguished_boundary_core_shore_assignment A B M hPerfect d z hB hvT
    have hBound := boundary_unpaired_outside_core_bound G F A B p h r₀ hReg hReserve z hUnpaired
    change R.degreeInto (if p.assignedSecond z then B else A)ᶜ v ≤ h - r₀ at hBound
    rw [hBit] at hBound
    exact hBound
  change R.degreeInto S'ᶜ v ≤ (h - r₀) + a
  rcases hTrim with rfl | ⟨x,hx,rfl⟩
  · exact (hAdded hvS').trans (Nat.le_add_right _ _)
  · have hErase := boundary_degreeInto_after_erasing_core_vertex R S x v
    by_cases hv : v ∈ S
    · have heq : v = x := by simpa [hv] using hvS'
      subst v
      have hBefore : R.degreeInto Sᶜ x ≤ a := by
        have hBound := hCross x hx
        rw [crossingIncidence,ite_eq_left hx] at hBound
        exact (sum_le_sum (fun w _ => boundary_graph_of_copies_mult_le G F s(x,w))).trans hBound
      have hLoop : R.mult s(x,x) = 0 := R.loopless _ rfl
      omega
    · have hBundle : R.mult s(v,x) ≤ a := by
        rw [Sym2.eq_swap]
        exact (boundary_residual_core_bundle_le G F S x v hx hv).trans (hCross x hx)
      have hBefore := hAdded hv
      omega

/-- Complementary degrees transfer to the contraction, including
the copies represented by its new vertex. -/
theorem boundary_contracted_degreeInto_compl (G : MultiGraph V) (F : Finset (Copies G))
    (T : Finset V) (S : Finset ↥T) (v : ↥T) :
    (boundaryContractedPiece G F T).degreeInto
        (S.map ⟨Option.some,Option.some_injective _⟩)ᶜ (some v) =
      (boundaryGraphOfCopies G F).degreeInto (S.map (Function.Embedding.subtype _))ᶜ v.val :=
  boundary_degreeInto_compl_transport _ _ T ⟨Option.some,Option.some_injective _⟩
    (boundary_contracted_degree_some G F T) (boundary_contracted_mult_some G F T) S v

/-- Complementary degrees transfer to a closed isolated piece. -/
theorem boundary_isolated_degreeInto_compl (G : MultiGraph V) (F : Finset (Copies G))
    (T : Finset V) (hClosed : ∀ e ∈ F, (ends G e).1 ∈ T ↔ (ends G e).2 ∈ T)
    (S : Finset ↥T) (v : ↥T) :
    (boundaryIsolatedPiece G F T).degreeInto Sᶜ v =
      (boundaryGraphOfCopies G F).degreeInto (S.map (Function.Embedding.subtype _))ᶜ v.val := by
  simpa using boundary_degreeInto_compl_transport _ _ T (Function.Embedding.refl _)
    (boundary_isolated_degree G F T hClosed) (boundary_isolated_mult G F T) S v

end OverfullWork.ChenShan
