module

public import OverfullWork.ChenShanBoundaryAssemblySecond
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

set_option maxHeartbeats 600000 in
/-- At a part of size two, the selected crossing colors cover both
vertices or neither. The colors missing the pair can be injected into
its internal copies, using the exact residual degree count. -/
theorem exists_boundary_pair_copy_assignment {Q C : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V) (h : ℕ) (hReg : G.IsRegularOfDegree h)
    (x y : V) (hxy : x ≠ y) (q : Q) (hPart : ∀ v, P.part v = q ↔ v = x ∨ v = y)
    (selected : Finset C) (F : C → Finset (Copies G)) (hColors : selected.card ≤ h)
    (hSub : ∀ c ∈ selected, F c ⊆ P.real G)
    (hMatch : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (F c) v).card ≤ 1)
    (hEven : ∀ c ∈ selected,
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q).card % 2 = 0)
    (hDis : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d))
    (hCover : ∀ e ∈ P.real G, Incident (ends G) e x → ∃ c ∈ selected, e ∈ F c) :
    let visits := selected.filter (fun c => x ∈ boundaryColorVertices G (F c))
    let exterior := quotientIncidences (ends G) (P.real G) x
    let interior := quotientIncidences (ends G) univ x \ exterior
    (∀ c ∈ selected, x ∈ boundaryColorVertices G (F c) ↔ y ∈ boundaryColorVertices G (F c)) ∧
    visits.card = exterior.card ∧ interior.card = h - exterior.card ∧
    ∃ assign : ↥(selected \ visits) ↪ ↥interior,
      (∀ c, ends G (assign c).val = (x,y) ∨ ends G (assign c).val = (y,x)) ∧
      (interior \ univ.map (assign.trans (Function.Embedding.subtype _))).card =
        h - selected.card := by
  intro visits exterior interior
  let localCopies (c : C) (v : V) := quotientIncidences (ends G) (F c) v
  have hReal (e : Copies G) (he : e ∈ P.real G) :
      P.part (ends G e).1 ≠ P.part (ends G e).2 := (mem_filter.mp he).2
  have hX : P.part x = q := (hPart x).mpr (Or.inl rfl)
  have hY : P.part y = q := (hPart y).mpr (Or.inr rfl)
  have hVisit (c : C) (hc : c ∈ selected) :
      x ∈ boundaryColorVertices G (F c) ↔ y ∈ boundaryColorVertices G (F c) := by
    have hEq : quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q =
        localCopies c x ∪ localCopies c y := by
      ext e
      have hInc : Incident (fun e => (P.part (ends G e).1,P.part (ends G e).2)) e q ↔
          Incident (ends G) e x ∨ Incident (ends G) e y := by
        simp only [Incident, hPart]
        tauto
      simp only [mem_union]
      constructor
      · intro he
        obtain ⟨heF,heQ⟩ := mem_filter.mp he
        exact ((hInc.mp heQ).imp (fun hx => mem_filter.mpr ⟨heF,hx⟩)
          (fun hy => mem_filter.mpr ⟨heF,hy⟩))
      · intro he
        rcases he with he | he
        · exact mem_filter.mpr ⟨(mem_filter.mp he).1,hInc.mpr (Or.inl (mem_filter.mp he).2)⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp he).1,hInc.mpr (Or.inr (mem_filter.mp he).2)⟩
    have hD : Disjoint (localCopies c x) (localCopies c y) := by
      apply Finset.disjoint_left.mpr
      intro e hex hey
      have hn := hReal e (hSub c hc (mem_filter.mp hex).1)
      have hx := (mem_filter.mp hex).2
      have hy := (mem_filter.mp hey).2
      unfold Incident at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hxy (hx.symm.trans hy)
      · exact hn (by rw [hx,hy,hX,hY])
      · exact hn (by rw [hx,hy,hX,hY])
      · exact hxy (hx.symm.trans hy)
    have hE := hEven c hc
    rw [hEq,card_union_of_disjoint hD] at hE
    have hx : (localCopies c x).card ≤ 1 := hMatch c hc x
    have hy : (localCopies c y).card ≤ 1 := hMatch c hc y
    rw [mem_boundaryColorVertices,mem_boundaryColorVertices,← card_pos,← card_pos]
    change 0 < (localCopies c x).card ↔ 0 < (localCopies c y).card
    omega
  have hUnion : visits.biUnion (fun c => localCopies c x) = exterior := by
    ext e
    constructor
    · intro he
      obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
      obtain ⟨heF,heX⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hSub c (mem_filter.mp hc).1 heF,heX⟩
    · intro he
      obtain ⟨heR,heX⟩ := mem_filter.mp he
      obtain ⟨c,hc,heF⟩ := hCover e heR heX
      have heL : e ∈ localCopies c x := mem_filter.mpr ⟨heF,heX⟩
      exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,
        (mem_boundaryColorVertices G (F c) x).mpr ⟨e,heL⟩⟩,heL⟩
  have hVisits : visits.card = exterior.card := by
    have hPairwise : (visits : Set C).PairwiseDisjoint (fun c => localCopies c x) := by
      intro c hc d hd hcd
      exact (hDis c (mem_filter.mp hc).1 d (mem_filter.mp hd).1 hcd).mono
        (filter_subset _ _) (filter_subset _ _)
    rw [← hUnion,card_biUnion hPairwise]
    have hOne : ∀ c ∈ visits, (localCopies c x).card = 1 := by
      intro c hc
      have hp := card_pos.mpr ((mem_boundaryColorVertices G (F c) x).mp (mem_filter.mp hc).2)
      have hm : (localCopies c x).card ≤ 1 := hMatch c (mem_filter.mp hc).1 x
      change 0 < (localCopies c x).card at hp
      omega
    rw [sum_congr rfl hOne]
    simp
  have hDegree : (quotientIncidences (ends G) univ x).card = h := by
    have heq : boundaryGraphOfCopies G univ = G :=
      MultiGraph.ext_mult (fun e => edge_fibre_card G e)
    rw [← boundary_graph_of_copies_degree G univ x,heq,hReg]
  have hInterior : interior.card = h - exterior.card := by
    change (quotientIncidences (ends G) univ x \ exterior).card = _
    rw [card_sdiff_of_subset, hDegree]
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  refine ⟨hVisit,hVisits,hInterior,?_⟩
  have hRoom : (selected \ visits).card ≤ interior.card := by
    rw [card_sdiff_of_subset (filter_subset _ _),hInterior,hVisits]
    omega
  obtain ⟨assign⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(selected \ visits) ≤ Fintype.card ↥interior by simpa only [Fintype.card_coe] using hRoom)
  have hAssignedSub : univ.map (assign.trans (Function.Embedding.subtype _)) ⊆ interior := by
    intro e he
    obtain ⟨c,_,rfl⟩ := mem_map.mp he
    exact (assign c).property
  refine ⟨assign,?_,?_⟩
  · intro c
    let e := (assign c).val
    have he := mem_sdiff.mp (assign c).property
    have hx := (mem_filter.mp he.1).2
    have hS : P.part (ends G e).1 = P.part (ends G e).2 := by
      by_contra hne
      exact he.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hne⟩,hx⟩)
    have hLoop := MultiGraph.GeneralCopies.loopless G e
    change ends G e = (x,y) ∨ ends G e = (y,x)
    unfold Incident at hx
    rcases hx with hx | hx
    · have hy := (hPart (ends G e).2).mp (hS.symm.trans ((congrArg P.part hx).trans hX))
      exact Or.inl (Prod.ext hx (hy.resolve_left (fun hh => hLoop (hx.trans hh.symm))))
    · have hy := (hPart (ends G e).1).mp (hS.trans ((congrArg P.part hx).trans hX))
      exact Or.inr (Prod.ext (hy.resolve_left (fun hh => hLoop (hh.trans hx.symm))) hx)
  · rw [card_sdiff_of_subset hAssignedSub,card_map,card_univ,Fintype.card_coe,hInterior,
      card_sdiff_of_subset (filter_subset _ _),hVisits]
    have hVE : exterior.card ≤ selected.card := hVisits ▸ card_le_card (filter_subset _ _)
    omega

/-- Apply the pair count to any two-vertex part of the crossing
partition whose vertices are exceptional. All its external copies
must already be in the selected colors. -/
theorem exists_boundary_pair_copy_assignment_of_partition {Q C D : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V) (h : ℕ) (hReg : G.IsRegularOfDegree h)
    (q : Q) (hPair : (P.shore {q}).card = 2) (Z : Finset V) (hZ : P.shore {q} ⊆ Z)
    (selected : Finset C) (unused : Finset D) (F : D → Finset (Copies G)) (H : C → Finset (Copies G))
    (hColors : selected.card ≤ h)
    (hSub : ∀ c ∈ selected, H c ⊆ P.real G)
    (hMatch : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1)
    (hEven : ∀ c ∈ selected,
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (H c) q).card % 2 = 0)
    (hDis : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d))
    (hAvoid : ∀ c ∈ unused, ∀ v ∈ Z, v ∉ boundaryColorVertices G (F c))
    (hCover : selected.biUnion H ∪ unused.biUnion F = P.real G) :
    ∃ x y, x ≠ y ∧ P.shore {q} = {x,y} ∧
      let visits := selected.filter (fun c => x ∈ boundaryColorVertices G (H c))
      let exterior := quotientIncidences (ends G) (P.real G) x
      let interior := quotientIncidences (ends G) univ x \ exterior
      (∀ c ∈ selected, x ∈ boundaryColorVertices G (H c) ↔ y ∈ boundaryColorVertices G (H c)) ∧
      visits.card = exterior.card ∧ interior.card = h - exterior.card ∧
      ∃ assign : ↥(selected \ visits) ↪ ↥interior,
        (∀ c, ends G (assign c).val = (x,y) ∨ ends G (assign c).val = (y,x)) ∧
        (interior \ univ.map (assign.trans (Function.Embedding.subtype _))).card =
          h - selected.card := by
  obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hPair
  have hPart (v : V) : P.part v = q ↔ v = x ∨ v = y := by
    have hh : v ∈ P.shore {q} ↔ P.part v = q := by simp [QuotientParts.shore]
    rw [← hh,hEq,mem_insert,mem_singleton]
  refine ⟨x,y,hxy,hEq,exists_boundary_pair_copy_assignment P G h hReg x y hxy q hPart
    selected H hColors hSub hMatch hEven hDis ?_⟩
  intro e he hx
  rw [← hCover] at he
  rcases mem_union.mp he with he | he
  · exact mem_biUnion.mp he
  · obtain ⟨c,hc,he⟩ := mem_biUnion.mp he
    have hxZ : x ∈ Z := hZ (by simp [hEq])
    exact (hAvoid c hc x hxZ ((mem_boundaryColorVertices G (F c) x).mpr
      ⟨e,mem_filter.mpr ⟨he,hx⟩⟩)).elim

set_option maxHeartbeats 800000 in
/-- Add the copies for all two-vertex exceptional parts at once.
Every added copy stays within one such part, and every selected
color now covers every vertex of those parts. -/
theorem exists_boundary_pair_extension {Q C D : Type*}
    (P : QuotientParts V Q) (G : MultiGraph V) (h : ℕ) (hReg : G.IsRegularOfDegree h)
    (pairs : Finset Q) (Z : Finset V)
    (hPair : ∀ q ∈ pairs, (P.shore {q}).card = 2)
    (hZ : ∀ q ∈ pairs, P.shore {q} ⊆ Z)
    (selected : Finset C) (unused : Finset D) (F : D → Finset (Copies G)) (H : C → Finset (Copies G))
    (hColors : selected.card ≤ h) (hSub : ∀ c ∈ selected, H c ⊆ P.real G)
    (hMatch : ∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1)
    (hEven : ∀ c ∈ selected, ∀ q ∈ pairs,
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (H c) q).card % 2 = 0)
    (hDis : ∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (H c) (H d))
    (hAvoid : ∀ c ∈ unused, ∀ v ∈ Z, v ∉ boundaryColorVertices G (F c))
    (hCover : selected.biUnion H ∪ unused.biUnion F = P.real G) :
    ∃ K : C → Finset (Copies G),
      (∀ c ∈ selected, H c ⊆ K c) ∧
      (∀ c ∈ selected, ∀ e ∈ K c, e ∉ H c →
        ∃ q ∈ pairs, P.part (ends G e).1 = q ∧ P.part (ends G e).2 = q) ∧
      (∀ c ∈ selected, ∀ v, P.part v ∈ pairs → v ∈ boundaryColorVertices G (K c)) ∧
      (∀ c ∈ selected, ∀ v, (quotientIncidences (ends G) (K c) v).card ≤ 1) ∧
      (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (K c) (K d)) := by
  have hWitness (q : ↥pairs) :=
    exists_boundary_pair_copy_assignment_of_partition P G h hReg q.val (hPair q.val q.property) Z
      (hZ q.val q.property) selected unused F H hColors hSub hMatch
      (fun c hc => hEven c hc q.val q.property) hDis hAvoid hCover
  choose x y hXY hShore hVisit hVisits hInterior place hShape hRemain using hWitness
  let slots : Finset ↥pairs := univ
  let visits (q : ↥pairs) := selected.filter (fun c => x q ∈ boundaryColorVertices G (H c))
  let colors (q : ↥pairs) := selected \ visits q
  let copies (q : ↥pairs) := quotientIncidences (ends G) univ (x q) \
    quotientIncidences (ends G) (P.real G) (x q)
  let base (c : C) := if c ∈ selected then H c else ∅
  have hBase (c : C) (hc : c ∈ selected) : base c = H c := ite_eq_left hc
  have hBaseMatch (c : C) (v : V) : (quotientIncidences (ends G) (base c) v).card ≤ 1 := by
    by_cases hc : c ∈ selected
    · rw [hBase c hc]; exact hMatch c hc v
    · simp [base,hc,quotientIncidences]
  have hBaseDis (c d : C) (h : c ≠ d) : Disjoint (base c) (base d) := by
    by_cases hc : c ∈ selected <;> by_cases hd : d ∈ selected
    · simpa only [base,ite_eq_left hc,ite_eq_left hd] using hDis c hc d hd h
    · simp [base,hd]
    · simp [base,hc]
    · simp [base,hc]
  have hFiber (q : ↥pairs) (v : V) : P.part v = q.val ↔ v = x q ∨ v = y q := by
    have he : v ∈ P.shore {q.val} ↔ P.part v = q.val := by simp [QuotientParts.shore]
    rw [← he,hShore,mem_insert,mem_singleton]
  have hInside (q : ↥pairs) (e : Copies G) (he : e ∈ copies q) :
      P.part (ends G e).1 = q.val ∧ P.part (ends G e).2 = q.val := by
    obtain ⟨he1,he2⟩ := mem_sdiff.mp he
    have hx := (mem_filter.mp he1).2
    have hSame : P.part (ends G e).1 = P.part (ends G e).2 := by
      by_contra hne
      exact he2 (mem_filter.mpr ⟨(P.mem_real_iff G e).mpr hne,hx⟩)
    have hxq := (hFiber q (x q)).mpr (Or.inl rfl)
    rcases hx with hx | hx
    · have h1 := (congrArg P.part hx).trans hxq
      exact ⟨h1,hSame.symm.trans h1⟩
    · have h2 := (congrArg P.part hx).trans hxq
      exact ⟨hSame.trans h2,h2⟩
  have hBaseCopies (c : C) (q : ↥pairs) (_ : q ∈ slots) : Disjoint (base c) (copies q) := by
    by_cases hc : c ∈ selected
    · rw [hBase c hc]
      apply Finset.disjoint_left.mpr
      intro e he he'
      obtain ⟨h1,h2⟩ := hInside q e he'
      exact (P.mem_real_iff G e).mp (hSub c hc he) (h1.trans h2.symm)
    · simp [base,hc]
  have hPoolDis (q : ↥pairs) (_ : q ∈ slots) (q' : ↥pairs) (_ : q' ∈ slots)
      (hne : q ≠ q') : Disjoint (copies q) (copies q') := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hne (Subtype.ext ((hInside q e he).1.symm.trans (hInside q' e he').1))
  let placement (q : ↥slots) : ↥(colors q.val) ↪ ↥(copies q.val) := place q.val
  have hPlacedPart (q : ↥slots) (c : ↥(colors q.val)) (v : V)
      (hv : Incident (ends G) (placement q c).val v) : P.part v = q.val.val := by
    obtain ⟨h1,h2⟩ := hInside q.val _ (placement q c).property
    exact hv.elim (fun e => e ▸ h1) (fun e => e ▸ h2)
  have hOldNew (q : ↥slots) (c : ↥(colors q.val)) (e : Copies G) (he : e ∈ base c.val)
      (v : V) (hi : Incident (ends G) e v) : ¬ Incident (ends G) (placement q c).val v := by
    obtain ⟨hc,hn⟩ := mem_sdiff.mp c.property
    rw [hBase c.val hc] at he
    intro hj
    have hv := (mem_boundaryColorVertices G (H c.val) v).mpr ⟨e,mem_filter.mpr ⟨he,hi⟩⟩
    apply hn
    refine mem_filter.mpr ⟨hc,?_⟩
    rcases (hFiber q.val v).mp (hPlacedPart q c v hj) with hx | hy
    · exact hx ▸ hv
    · exact (hVisit q.val c.val hc).mpr (hy ▸ hv)
  have hNewNew (q q' : ↥slots) (c : C) (hc : c ∈ colors q.val) (hc' : c ∈ colors q'.val)
      (hne : q ≠ q') (v : V) (hi : Incident (ends G) (placement q ⟨c,hc⟩).val v) :
      ¬ Incident (ends G) (placement q' ⟨c,hc'⟩).val v := by
    intro hj
    exact hne (Subtype.ext (Subtype.ext ((hPlacedPart q ⟨c,hc⟩ v hi).symm.trans
      (hPlacedPart q' ⟨c,hc'⟩ v hj))))
  obtain ⟨K,hK,hKMatch,hKDis,hCount⟩ := assemble_boundary_placements slots colors copies
    (ends G) base placement hBaseMatch hBaseDis hBaseCopies hPoolDis hOldNew hNewNew
  refine ⟨K,?_,?_,?_,fun c _ v => hKMatch c v,fun c _ d _ h => hKDis c d h⟩
  · intro c hc
    simpa only [hBase c hc] using (hK c).1
  · intro c hc e he hn
    rcases mem_union.mp ((hK c).2 he) with he | he
    · exact (hn (by simpa only [hBase c hc] using he)).elim
    · obtain ⟨q,_,he⟩ := mem_biUnion.mp he
      exact ⟨q.val,q.property,hInside q e he⟩
  · intro c hc v hv
    let q : ↥pairs := ⟨P.part v,hv⟩
    by_cases hh : x q ∈ boundaryColorVertices G (H c)
    · have hvH : v ∈ boundaryColorVertices G (H c) := by
        rcases (hFiber q v).mp rfl with hx | hy
        · exact hx.symm ▸ hh
        · exact hy.symm ▸ (hVisit q c hc).mp hh
      obtain ⟨e,he⟩ := (mem_boundaryColorVertices G (H c) v).mp hvH
      have hSubK : H c ⊆ K c := by simpa only [hBase c hc] using (hK c).1
      exact (mem_boundaryColorVertices G (K c) v).mpr
        ⟨e,mem_filter.mpr ⟨hSubK (mem_filter.mp he).1,(mem_filter.mp he).2⟩⟩
    · have hReq : c ∈ colors q := mem_sdiff.mpr ⟨hc,fun hv => hh (mem_filter.mp hv).2⟩
      have hOne := hCount c q (mem_univ _)
      rw [ite_eq_left hReq] at hOne
      obtain ⟨e,he⟩ := card_pos.mp (hOne.symm ▸ Nat.zero_lt_one)
      obtain ⟨heK,heC⟩ := mem_inter.mp he
      obtain ⟨h1,h2⟩ := hInside q e heC
      have hl := (hFiber q (ends G e).1).mp h1
      have hr := (hFiber q (ends G e).2).mp h2
      have hne := MultiGraph.GeneralCopies.loopless G e
      refine (mem_boundaryColorVertices G (K c) v).mpr ⟨e,mem_filter.mpr ⟨heK,?_⟩⟩
      have hv' := (hFiber q v).mp rfl
      unfold Incident
      grind

end OverfullWork.ChenShan
