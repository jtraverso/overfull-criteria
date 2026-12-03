module

public import OverfullWork.ChenShanProposition530Even

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l
variable {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]

/-- The selected colors contain all surplus circuits. The unselected
colors each retain one odd-to-odd path and no added circuit. -/
def HasLemma530TwoOddBoundaryPalette (P : QuotientParts V Q) (G : MultiGraph V) (h a r : ℕ) : Prop :=
  let endsQ := fun e => (P.part (ends G e).1,P.part (ends G e).2)
  let odd (q : Q) := q = P.join.1 ∨ q = P.join.2
  ∃ (H : Fin r → Finset (Copies G)) (L : Fin (h-r) → Finset (Copies G)),
    (∀ c, H c ⊆ P.real G ∧ (∀ v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
      (∀ q, (quotientIncidences endsQ (H c) q).card % 2 = if odd q then 1 else 0) ∧
      (boundaryColorVertices G (H c)).card ≤ 8 + 16 * (Fintype.card V * a / r + 1)) ∧
    (∀ c, L c ⊆ P.real G ∧ (∀ v, (quotientIncidences (ends G) (L c) v).card ≤ 1) ∧
      ∀ q, (quotientIncidences endsQ (L c) q).card ≤ 2 ∧
        (quotientIncidences endsQ (L c) q).card % 2 = if odd q then 1 else 0) ∧
    (Pairwise fun c d => Disjoint (H c) (H d)) ∧
    (Pairwise fun c d => Disjoint (L c) (L d)) ∧
    (∀ c d, Disjoint (H c) (L d)) ∧
    (∀ v, (univ.filter (fun c => v ∈ boundaryColorVertices G (H c))).card ≤ a) ∧
    univ.biUnion H ∪ univ.biUnion L = P.real G

omit [Fintype Q] in
private theorem lemma530_ends_in_shore (P : QuotientParts V Q) (G : MultiGraph V)
    (q : Q) (x : Copies G) (hx : x ∈ P.real G) :
    ¬ ((ends G x).1 ∈ P.shore {q} ∧ (ends G x).2 ∈ P.shore {q}) := by
  intro hh
  have h₁ : P.part (ends G x).1 = q := by simpa [QuotientParts.shore] using hh.1
  have h₂ : P.part (ends G x).2 = q := by simpa [QuotientParts.shore] using hh.2
  exact (P.mem_real_iff G x).mp hx (h₁.trans h₂.symm)

private theorem lemma530_card_of_vertex_load {D : Type*} (items : Finset D)
    (vertices : D → Finset V) (a : ℕ)
    (hSeen : ∀ i ∈ items, (vertices i).Nonempty)
    (hLoad : ∀ v, (items.filter (fun i => v ∈ vertices i)).card ≤ a) :
    items.card ≤ Fintype.card V * a := by
  calc
    items.card = ∑ i ∈ items, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ items, (vertices i).card := sum_le_sum (fun i hi => card_pos.mpr (hSeen i hi))
    _ = ∑ v, (items.filter (fun i => v ∈ vertices i)).card := by
      have hV (i : D) : (vertices i).card = ∑ v : V, if v ∈ vertices i then 1 else 0 := by
        rw [← card_filter]
        simp
      simp_rw [hV,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _v : V, a := sum_le_sum (fun v _ => hLoad v)
    _ = _ := by simp

set_option maxHeartbeats 850000 in
/-- Case 2 of Proposition 5.30 through the boundary packing. Count the
paths, distribute all zero-virtual circuits over the selected paths,
and keep the remaining indexed path matchings for contraction. -/
theorem exists_lemma530_two_odd_boundary_palette
    (P : QuotientParts V Q) (G : MultiGraph V) (h a r : ℕ)
    (hReg : G.IsRegularOfDegree h) (hOdd : ∀ X : Finset V, Odd X.card → h ≤ G.cutSize X)
    (hParity : P.HasPartParity) (hVirtual : P.oddCase = true) (hJoin : P.join.1 ≠ P.join.2)
    (hOrder : Fintype.card Q ≤ 4) (hRoom : 16*a < r) (hr : r ≤ h)
    (hExterior : ∀ q v, v ∈ P.shore {q} → crossingIncidence G (P.shore {q}) v ≤ a) :
    HasLemma530TwoOddBoundaryPalette P G h a r := by
  obtain ⟨n,A,t,hMatch,hSize,hReal,hInc,hCover,hCount,hParts⟩ :=
    P.exists_crossing_matchings_with_support_of_order_le_four G hReg hOdd hParity
      (fun _ => hJoin) hOrder
  let paths := (univ : Finset (Fin n)).filter (fun i => t i = 1)
  let items := (univ : Finset (Fin n)).filter (fun i => t i = 0 ∧ (A i).Nonempty)
  have hPathCount : paths.card = h := by simpa only [paths,hVirtual,ite_true] using hCount
  obtain ⟨selected,hSelected,hSelectedCard⟩ := exists_subset_card_eq (hPathCount ▸ hr)
  let other := paths \ selected
  have hOther : other.card = h-r := by rw [card_sdiff_of_subset hSelected,hPathCount,hSelectedCard]
  have hTs (i : Fin n) (hi : i ∈ selected) : t i = 1 := (mem_filter.mp (hSelected hi)).2
  have hTo (i : Fin n) (hi : i ∈ other) : t i = 1 := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hTi (i : Fin n) (hi : i ∈ items) : t i = 0 := (mem_filter.mp hi).2.1
  have hDisIS : Disjoint items selected := Finset.disjoint_left.mpr (fun i hi hs => by
    have h₁ := hTi i hi
    have h₂ := hTs i hs
    omega)
  have hDisA : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hn
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hn ((hCover x).mp (hReal i hx) |>.unique hx hy)
  let vertices := fun i => boundaryColorVertices G (A i)
  have hLoad (v : V) :
      (items.filter (fun i => v ∈ vertices i)).card +
        (selected.filter (fun i => v ∈ vertices i)).card ≤ a := by
    let q := P.part v
    have hv : v ∈ P.shore {q} := by simp [QuotientParts.shore,q]
    have hB := (boundary_matching_exterior_load G (P.shore {q}) (items ∪ selected) A v hv
      (fun i _ x hx => lemma530_ends_in_shore P G q x (hReal i hx))
      (fun i _ j _ hn => hDisA hn)).trans (hExterior q v hv)
    rw [filter_union,card_union_of_disjoint (hDisIS.mono (filter_subset _ _) (filter_subset _ _))] at hB
    exact hB
  have hItems : items.card ≤ Fintype.card V * a := by
    apply lemma530_card_of_vertex_load items vertices a
    · intro i hi
      obtain ⟨x,hx⟩ := (mem_filter.mp hi).2.2
      exact ⟨(ends G x).1,(mem_boundaryColorVertices G (A i) _).mpr
        ⟨x,mem_filter.mpr ⟨hx,Or.inl rfl⟩⟩⟩
    · intro v
      have h := hLoad v
      omega
  let cap := 2*(items.card/r+1)
  obtain ⟨f,hF,hSep,hCap⟩ := exists_surplus_palette_assignment_of_vertex_budget
    items selected vertices vertices 8 a cap
    (fun i _ => (boundaryColorVertices_card_le G (A i)).trans (by have := (hSize i).1; omega))
    hLoad (by simpa only [cap,hSelectedCard] using
      surplus_palette_room_of_vertex_budget 8 a items.card r (by omega))
  let installed (i : Fin n) := A i ∪
    (@Finset.filter _ (fun j => f j = i) (fun _ => Classical.propDecidable _) items).biUnion A
  have hInstalled := boundary_install_surplus_colors_of_size P G items selected selected A A f 4 cap
    Subset.rfl (fun i _ => hMatch i) (fun i _ => hMatch i) (fun i _ => (hSize i).1)
    (fun i _ => hReal i) (fun i hi q => by simp [hParts i q,hTi i hi])
    (fun i _ j _ hn => hDisA hn) (fun i _ j _ hn => hDisA hn)
    (fun i hi j hj => hDisA (fun he => Finset.disjoint_left.mp hDisIS hi (he.symm ▸ hj)))
    hF hSep hCap
  have hInstallSub (i : Fin n) : installed i ⊆ P.real G := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hReal i hx
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      exact hReal j hj
  have hAll : selected.biUnion installed ∪ other.biUnion A = P.real G := by
    have hUnion := hInstalled.2.2.2.2
    change selected.biUnion installed = _ at hUnion
    rw [hUnion]
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
          exact hReal i hi
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
          exact hReal i hi
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact hReal i hi
    · intro hx
      obtain ⟨i,hi,_⟩ := (hCover x).mp hx
      have ht := (hSize i).2
      by_cases hs : i ∈ selected
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hs,hi⟩))
      · by_cases hp : i ∈ paths
        · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hp,hs⟩,hi⟩)
        · have ht0 : t i = 0 := by
            have ht' : t i ≠ 1 := fun he => hp (mem_filter.mpr ⟨mem_univ _,he⟩)
            omega
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨i,mem_filter.mpr ⟨mem_univ _,ht0,⟨x,hi⟩⟩,hi⟩))
  let eS := (selected.equivFinOfCardEq hSelectedCard).symm
  let eO := (other.equivFinOfCardEq hOther).symm
  let H (c : Fin r) := installed (eS c).val
  let L (c : Fin (h-r)) := A (eO c).val
  have hDisH : Pairwise fun c d => Disjoint (H c) (H d) := by
    intro c d hn
    exact hInstalled.2.1 _ (eS c).property _ (eS d).property
      (fun he => hn (eS.injective (Subtype.ext he)))
  refine ⟨H,L,?_,?_,hDisH,?_,?_,?_,?_⟩
  · intro c
    let i := (eS c).val
    have hi : i ∈ selected := (eS c).property
    refine ⟨hInstallSub i,hInstalled.1 i hi,?_,?_⟩
    · intro q
      have hp := hInstalled.2.2.2.1 i hi q
      change (quotientIncidences _ (installed i ∩ P.real G) q).card % 2 =
        (quotientIncidences _ (A i ∩ P.real G) q).card % 2 at hp
      rw [inter_eq_left.mpr (hInstallSub i),inter_eq_left.mpr (hReal i)] at hp
      exact hp.trans (by simpa only [hTs i hi] using hParts i q)
    · have hFoot := hInstalled.2.2.1 i
      change (boundaryColorVertices G (H c)).card ≤ _ at hFoot
      have hiSize := (boundaryColorVertices_card_le G (A i)).trans
        (show 2*(A i).card ≤ 8 by have := (hSize i).1; omega)
      have hDiv := Nat.div_le_div_right hItems (c := r)
      dsimp only [cap] at hFoot
      omega
  · intro c
    let i := (eO c).val
    refine ⟨hReal i,hMatch i,fun q => ⟨hInc i q,?_⟩⟩
    simpa only [hTo i (eO c).property] using hParts i q
  · intro c d hn
    exact hDisA (fun he => hn (eO.injective (Subtype.ext he)))
  · intro c d
    apply Finset.disjoint_left.mpr
    intro x hx hy
    let i := (eS c).val
    let j := (eO d).val
    have hi : i ∈ selected := (eS c).property
    have hj : j ∉ selected := (mem_sdiff.mp (eO d).property).2
    rcases mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp (hDisA (fun he : i = j => hj (he ▸ hi))) hx hy
    · have he : ∃ p ∈ items, f p = i ∧ x ∈ A p := by
        simpa only [mem_biUnion,mem_filter, and_assoc] using hx
      obtain ⟨p,hp,_,hpx⟩ := he
      have htp := hTi p hp
      have htj := hTo j (eO d).property
      exact Finset.disjoint_left.mp (hDisA (fun he : p = j => by rw [he] at htp; omega)) hpx hy
  · intro v
    let q := P.part v
    have hv : v ∈ P.shore {q} := by simp [QuotientParts.shore,q]
    exact (boundary_matching_exterior_load G (P.shore {q}) univ H v hv
      (fun c _ x hx => lemma530_ends_in_shore P G q x (hInstallSub (eS c).val hx))
      (fun c _ d _ hn => hDisH hn)).trans (hExterior q v hv)
  · have hReindex (T : Finset (Fin n)) (m : ℕ) (f : Fin m ≃ ↥T)
        (B : Fin n → Finset (Copies G)) :
        univ.biUnion (fun c => B (f c).val) = T.biUnion B := by
      ext x
      constructor
      · intro hx
        obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨(f c).val,(f c).property,hc⟩
      · intro hx
        obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨f.symm ⟨i,hi⟩,mem_univ _,by simpa only [Equiv.apply_symm_apply] using hxi⟩
    change (univ.biUnion fun c => installed (eS c).val) ∪
      (univ.biUnion fun c => A (eO c).val) = _
    rw [hReindex selected r eS installed,hReindex other (h-r) eO A,hAll]


noncomputable local instance (priority := high) lemma530TwoOddCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 650000 in
/-- After completing the selected paths, the residual uses exactly the
unselected odd-to-odd paths at its boundary. -/
theorem exists_lemma530_two_odd_completed_palette (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (h a r : ℕ),
      let S (q : Q) := P.shore {q}
      let K (q : Q) := G.supportGraph.induce (S q : Set V)
      G.IsRegularOfDegree h → (∀ X : Finset V, Odd X.card → h ≤ G.cutSize X) →
      P.HasPartParity → P.oddCase = true → P.join.1 ≠ P.join.2 →
      Fintype.card Q ≤ 4 → 16*a < r → r ≤ h →
      (∀ q v, v ∈ S q → crossingIncidence G (S q) v ≤ a) →
      (∀ q, N ≤ (S q).card) → (∀ q, α * (S q).card ≤ (h : ℝ)) →
      (∀ q, (r : ℝ) ≤ h - γ * (S q).card) →
      (∀ q v, |((K q).degree v : ℝ) - h| ≤ ε * (S q).card) →
      (∀ q, ExpandsInside (K q) ν τ univ) →
      (∀ q, ((8 + 16 * (Fintype.card V * a / r + 1) : ℕ) : ℝ) ≤ ε * (S q).card) →
      (∀ q, (a : ℝ) ≤ ε * (S q).card) →
      ∃ (H : Fin r → Finset (Copies G)) (L : Fin (h-r) → Finset (Copies G)),
        let left := univ \ univ.biUnion H
        let R := boundaryGraphOfCopies G left
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (Pairwise fun c d => Disjoint (H c) (H d)) ∧
        R.IsRegularOfDegree (h-r) ∧
        (∀ x, x ∈ left ∧ x ∈ P.real G ↔ x ∈ univ.biUnion L) ∧
        (∀ q, ExpandsInside (R.supportGraph.induce (S q : Set V)) ν' σ₀ univ) ∧
        (Pairwise fun c d => Disjoint (L c) (L d)) ∧
        (∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1) ∧
        (∀ c q, let deg := (quotientIncidences
          (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card
          deg ≤ 2 ∧ deg % 2 = if q = P.join.1 ∨ q = P.join.2 then 1 else 0) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_lemma530_completed_boundary_palette.{u,l} α γ ν τ σ₀
    hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V Q _ _ P G h a r S K hReg hOdd hParity hVirtual hJoin hOrder hRoom hr hExterior
    hSize hDensity hReserve hDegree hExpand hBound hBudget
  obtain ⟨F,L,hF,hL,hFDis,hLDis,hCrossDis,hLoad,hUnion⟩ :=
    exists_lemma530_two_odd_boundary_palette P G h a r hReg hOdd hParity hVirtual hJoin
      hOrder hRoom hr hExterior
  have hParts (c : Fin r) (q : Q) :
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q).card % 2 =
        (S q).card % 2 := by
    rw [(hF c).2.2.1 q]
    have hp : Odd (S q).card ↔ P.join.1 = q ∨ P.join.2 = q := by
      simpa [hVirtual] using hParity q
    by_cases hq : q = P.join.1 ∨ q = P.join.2
    · rw [ite_eq_left hq]
      exact (Nat.odd_iff.mp (hp.mpr (hq.imp Eq.symm Eq.symm))).symm
    · rw [ite_eq_right hq]
      have hn : ¬ Odd (S q).card := fun h => hq ((hp.mp h).imp Eq.symm Eq.symm)
      exact (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hn)).symm
  obtain ⟨H,hPerfect,hDis,hRegR,hRemain,hExp⟩ := hPack P G h a r _ F hReg
    (fun c => (hF c).1) (fun c => (hF c).2.1) hFDis hParts hLoad (fun c => (hF c).2.2.2)
    hSize hDensity hReserve hDegree hExpand hBound hBudget
  refine ⟨H,L,hPerfect,hDis,hRegR,?_,hExp,hLDis,fun c => (hL c).2.1,fun c => (hL c).2.2⟩
  intro x
  have hCover : x ∈ P.real G ↔ (∃ c, x ∈ F c) ∨ (∃ c, x ∈ L c) := by
    rw [← hUnion]
    simp only [mem_union,mem_biUnion,mem_univ,true_and]
  rw [hRemain]
  constructor
  · intro hx
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hx
    have hL := (hCover.mp hR).resolve_left (fun ⟨c,hc⟩ => hn (mem_biUnion.mpr ⟨c,mem_univ _,hc⟩))
    obtain ⟨c,hc⟩ := hL
    exact mem_biUnion.mpr ⟨c,mem_univ _,hc⟩
  · intro hx
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
    refine mem_sdiff.mpr ⟨hCover.mpr (Or.inr ⟨d,hd⟩),?_⟩
    intro hf
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hf
    exact Finset.disjoint_left.mp (hCrossDis c d) hc hd


omit [Fintype Q] in
private theorem lemma530_odd_pair_sum [DecidableEq Q] (X : Finset Q) (x y : Q) (hxy : x ≠ y) :
    (∑ q ∈ X, if q = x ∨ q = y then (1 : ℕ) else 0) % 2 =
      if CopyCrosses X (x,y) then 1 else 0 := by
  have hEq : X.filter (fun q => q = x ∨ q = y) = X ∩ {x,y} := by
    ext q
    simp
  rw [← card_filter,hEq]
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · have hI : X ∩ {x,y} = {x,y} := by
      apply inter_eq_right.mpr
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hx
      · exact (mem_singleton.mp hq).symm ▸ hy
    simp [hI,card_pair hxy,CopyCrosses,hx,hy]
  · have hI : X ∩ {x,y} = {x} := by
      ext q
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hq,rfl | rfl⟩
        · rfl
        · exact (hy hq).elim
      · rintro rfl
        exact ⟨hx,Or.inl rfl⟩
    simp [hI,CopyCrosses,hx,hy]
  · have hI : X ∩ {x,y} = {y} := by
      ext q
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hq,rfl | rfl⟩
        · exact (hx hq).elim
        · rfl
      · rintro rfl
        exact ⟨hy,Or.inr rfl⟩
    simp [hI,CopyCrosses,hx,hy]
  · have hI : X ∩ {x,y} = ∅ := by
      ext q
      simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
      rintro ⟨hq,rfl | rfl⟩
      · exact hx hq
      · exact hy hq
    simp [hI,CopyCrosses,hx,hy]

omit [Fintype Q] in
/-- Each remaining path crosses a shore separating its two odd
endpoints an odd number of times, and crosses all other shores evenly. -/
theorem lemma530_two_odd_path_shore_parity {E : Type*}
    (ends : E → Q × Q) (F : Finset E) (x y : Q) (hxy : x ≠ y)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hParity : ∀ q, (quotientIncidences ends F q).card % 2 =
      if q = x ∨ q = y then 1 else 0) (X : Finset Q) :
    (crossingCopies ends F X).card % 2 = if CopyCrosses X (x,y) then 1 else 0 := by
  have h := congrArg (fun z : ℕ => z % 2) (shore_incidence_count_eq ends F X hLoop)
  change (∑ q ∈ X, (quotientIncidences ends F q).card) % 2 = _ at h
  rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at h
  rw [← h,Finset.sum_nat_mod]
  simp_rw [hParity]
  exact lemma530_odd_pair_sum X x y hxy

omit [Fintype Q] in
/-- The joining palette certifies both kinds of cuts used in the
central graph. Each path contributes across a shore separating the
odd parts. Across any other shore a vertex hit costs at least two
crossing copies of that path. -/
theorem lemma530_two_odd_boundary_cut_certificate
    (P : QuotientParts V Q) (G : MultiGraph V) (k : ℕ) (L : Fin k → Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (hReal : ∀ c, L c ⊆ P.real G)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hMatch : ∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1)
    (hParity : ∀ c q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card % 2 =
        if q = P.join.1 ∨ q = P.join.2 then 1 else 0) :
    let endsQ := fun e => (P.part (ends G e).1,P.part (ends G e).2)
    ∀ X,
      (CopyCrosses X P.join → k ≤ (crossingCopies endsQ (univ.biUnion L) X).card) ∧
      (¬ CopyCrosses X P.join → ∀ v, 2 * (quotientIncidences (ends G)
        (crossingCopies endsQ (univ.biUnion L) X) v).card ≤
          (crossingCopies endsQ (univ.biUnion L) X).card) := by
  intro endsQ X
  let cross := fun c => crossingCopies endsQ (L c) X
  let F := crossingCopies endsQ (univ.biUnion L) X
  have hCut : F = univ.biUnion cross := by
    unfold F crossingCopies cross
    exact filter_biUnion _ _ _
  have hDisCross : Pairwise fun c d => Disjoint (cross c) (cross d) :=
    fun c d h => (hDis h).mono (filter_subset _ _) (filter_subset _ _)
  have hCard : F.card = ∑ c, (cross c).card := by
    rw [hCut,card_biUnion]
    exact fun c _ d _ h => hDisCross h
  have hP (c : Fin k) : (cross c).card % 2 = if CopyCrosses X P.join then 1 else 0 :=
    lemma530_two_odd_path_shore_parity endsQ (L c) P.join.1 P.join.2 hJoin
      (fun e he => (P.mem_real_iff G e).mp (hReal c he)) (hParity c) X
  constructor
  · intro h
    have hEach (c : Fin k) : 1 ≤ (cross c).card := by
      have hp := hP c
      rw [ite_eq_left h] at hp
      omega
    rw [hCard]
    simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun c _ => hEach c)
  · intro h v
    let inc := fun c => quotientIncidences (ends G) (cross c) v
    have hInc : (quotientIncidences (ends G) F v).card = ∑ c, (inc c).card := by
      rw [hCut]
      unfold quotientIncidences
      rw [filter_biUnion]
      exact card_biUnion (fun _ _ _ _ h => (hDisCross h).mono (filter_subset _ _) (filter_subset _ _))
    rw [hInc,hCard,mul_sum]
    apply sum_le_sum
    intro c _
    have hSmall : (inc c).card ≤ 1 := (card_le_card
      (filter_subset_filter _ (filter_subset _ _))).trans (hMatch c v)
    have hIncLe : (inc c).card ≤ (cross c).card := card_le_card (filter_subset _ _)
    have hp := hP c
    rw [ite_eq_right h] at hp
    omega


/-- The uncontracted vertices of the central graph for two odd parts. -/
noncomputable def lemma530CentralOrdinary (P : QuotientParts V Q) : Finset V :=
  univ.filter (fun v => P.part v ≠ P.join.1 ∧ P.part v ≠ P.join.2)

abbrev Lemma530CentralVertex (P : QuotientParts V Q) :=
  ↥(lemma530CentralOrdinary P) ⊕ Bool

/-- An ordinary vertex survives as itself. The odd parts contract to
the two Boolean vertices. -/
noncomputable def lemma530CentralPoint (P : QuotientParts V Q) (v : V) :
    Lemma530CentralVertex P :=
  if hv : v ∈ lemma530CentralOrdinary P then .inl ⟨v,hv⟩
  else .inr (decide (P.part v = P.join.2))

/-- The part of an uncontracted vertex or a hub in the central graph. -/
def lemma530CentralPart (P : QuotientParts V Q) : Lemma530CentralVertex P → Q
  | .inl v => P.part v.val
  | .inr b => if b then P.join.2 else P.join.1

omit [Fintype Q] in
theorem lemma530_central_point_ordinary (P : QuotientParts V Q)
    (x : V) (v : ↥(lemma530CentralOrdinary P)) :
    lemma530CentralPoint P x = .inl v ↔ x = v.val := by
  by_cases hx : x ∈ lemma530CentralOrdinary P
  · simp [lemma530CentralPoint,hx,Subtype.ext_iff]
  · refine ⟨?_,?_⟩
    · simp [lemma530CentralPoint,hx]
    · intro h
      exact (hx (h.symm ▸ v.property)).elim

omit [Fintype Q] in
theorem lemma530_central_point_hub (P : QuotientParts V Q)
    (hJoin : P.join.1 ≠ P.join.2) (v : V) (b : Bool) :
    lemma530CentralPoint P v = .inr b ↔ P.part v = lemma530CentralPart P (.inr b) := by
  by_cases h₂ : P.part v = P.join.2
  · have hn : v ∉ lemma530CentralOrdinary P := by simp [lemma530CentralOrdinary,h₂]
    cases b <;> simp [lemma530CentralPoint,lemma530CentralPart,hn,h₂,hJoin.symm]
  · by_cases h₁ : P.part v = P.join.1
    · have hn : v ∉ lemma530CentralOrdinary P := by simp [lemma530CentralOrdinary,h₁]
      cases b <;> simp [lemma530CentralPoint,lemma530CentralPart,hn,h₁,hJoin]
    · have hv : v ∈ lemma530CentralOrdinary P := by simp [lemma530CentralOrdinary,h₁,h₂]
      cases b <;> simp [lemma530CentralPoint,lemma530CentralPart,hv,h₁,h₂]

omit [Fintype Q] in
theorem lemma530_central_part_point (P : QuotientParts V Q) (hJoin : P.join.1 ≠ P.join.2) (v : V) :
    lemma530CentralPart P (lemma530CentralPoint P v) = P.part v := by
  cases he : lemma530CentralPoint P v with
  | inl w =>
    have hw := (lemma530_central_point_ordinary P v w).mp he
    exact (congrArg P.part hw).symm
  | inr b => exact ((lemma530_central_point_hub P hJoin v b).mp he).symm

/-- The noncollapsed copies of the central graph, with their original
labels retained. -/
noncomputable def lemma530CentralCopies (P : QuotientParts V Q) (G : MultiGraph V)
    (F : Finset (Copies G)) : Finset (Copies G) :=
  F.filter (fun e => lemma530CentralPoint P (ends G e).1 ≠ lemma530CentralPoint P (ends G e).2)

noncomputable def lemma530CentralEnds (P : QuotientParts V Q) (G : MultiGraph V)
    (F : Finset (Copies G)) (e : ↥(lemma530CentralCopies P G F)) :
    Lemma530CentralVertex P × Lemma530CentralVertex P :=
  (lemma530CentralPoint P (ends G e.val).1,lemma530CentralPoint P (ends G e.val).2)

noncomputable def lemma530CentralGraph (P : QuotientParts V Q) (G : MultiGraph V)
    (F : Finset (Copies G)) : MultiGraph (Lemma530CentralVertex P) :=
  boundaryLabelledGraph (lemma530CentralEnds P G F) (fun e => (mem_filter.mp e.property).2)

omit [Fintype Q] in
private theorem lemma530_central_ordinary_incident (P : QuotientParts V Q) (G : MultiGraph V)
    (F : Finset (Copies G)) (e : ↥(lemma530CentralCopies P G F))
    (v : ↥(lemma530CentralOrdinary P)) :
    Incident (lemma530CentralEnds P G F) e (.inl v) ↔ Incident (ends G) e.val v.val := by
  simp only [Incident,lemma530CentralEnds,lemma530_central_point_ordinary]

omit [Fintype Q] in
private theorem lemma530_central_hub_incident (P : QuotientParts V Q) (G : MultiGraph V)
    (F : Finset (Copies G)) (hJoin : P.join.1 ≠ P.join.2)
    (e : ↥(lemma530CentralCopies P G F)) (b : Bool) :
    Incident (lemma530CentralEnds P G F) e (.inr b) ↔
      e.val ∈ P.real G ∧
      Incident (fun e => (P.part (ends G e).1,P.part (ends G e).2)) e.val
        (lemma530CentralPart P (.inr b)) := by
  simp only [Incident,lemma530CentralEnds,lemma530_central_point_hub P hJoin]
  constructor
  · intro h
    refine ⟨(P.mem_real_iff G e.val).mpr ?_,h⟩
    intro hBoth
    have h₁ : P.part (ends G e.val).1 = lemma530CentralPart P (.inr b) :=
      h.elim id (fun hh => hBoth.trans hh)
    have h₂ := hBoth.symm.trans h₁
    exact (mem_filter.mp e.property).2
      (((lemma530_central_point_hub P hJoin _ b).mpr h₁).trans
        ((lemma530_central_point_hub P hJoin _ b).mpr h₂).symm)
  · exact And.right

omit [Fintype Q] in
/-- Regularity of the contracted central graph. Each uncontracted
vertex keeps its residual incidences and each hub receives one edge
from every unselected path. -/
theorem lemma530_two_odd_central_regular
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G)) (k : ℕ)
    (L : Fin k → Finset (Copies G)) (hJoin : P.join.1 ≠ P.join.2)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hCover : ∀ x, x ∈ F ∧ x ∈ P.real G ↔ x ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hInc : ∀ c q, let deg := (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card
      deg ≤ 2 ∧ deg % 2 = if q = P.join.1 ∨ q = P.join.2 then 1 else 0) :
    (lemma530CentralGraph P G F).IsRegularOfDegree k := by
  let E := ↥(lemma530CentralCopies P G F)
  let endsQ := fun e => (P.part (ends G e).1,P.part (ends G e).2)
  intro w
  refine (show (lemma530CentralGraph P G F).degree w =
      (quotientIncidences (lemma530CentralEnds P G F) (univ : Finset E) w).card from
    boundary_labelled_graph_degree (lemma530CentralEnds P G F) _ w).trans ?_
  cases w with
  | inl v =>
    have hc : (quotientIncidences (lemma530CentralEnds P G F) (univ : Finset E) (.inl v)).card =
        (quotientIncidences (ends G) F v.val).card := by
      apply card_bij (fun e _ => e.val)
      · intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp e.property).1,
          (lemma530_central_ordinary_incident P G F e v).mp (mem_filter.mp he).2⟩
      · intro _ _ _ _ hh
        exact Subtype.ext hh
      · intro e he
        obtain ⟨heF,heV⟩ := mem_filter.mp he
        have hNonloop : lemma530CentralPoint P (ends G e).1 ≠ lemma530CentralPoint P (ends G e).2 := by
          intro heEq
          have hOne (x : V) (hx : x = v.val) : lemma530CentralPoint P x = .inl v :=
            (lemma530_central_point_ordinary P x v).mpr hx
          have hFirst := lemma530_central_point_ordinary P (ends G e).1 v
          have hSecond := lemma530_central_point_ordinary P (ends G e).2 v
          have hb : (ends G e).1 = v.val ∧ (ends G e).2 = v.val := heV.elim
            (fun h => ⟨h,hSecond.mp (heEq.symm.trans (hOne _ h))⟩)
            (fun h => ⟨hFirst.mp (heEq.trans (hOne _ h)),h⟩)
          exact MultiGraph.GeneralCopies.loopless G e (hb.1.trans hb.2.symm)
        let e' : E := ⟨e,mem_filter.mpr ⟨heF,hNonloop⟩⟩
        exact ⟨e',mem_filter.mpr ⟨mem_univ _,
          (lemma530_central_ordinary_incident P G F e' v).mpr heV⟩,rfl⟩
    rw [hc,← boundary_graph_of_copies_degree,hReg]
  | inr b =>
    let q := lemma530CentralPart P (.inr b)
    let U := univ.biUnion L
    have hc : (quotientIncidences (lemma530CentralEnds P G F) (univ : Finset E) (.inr b)).card =
        (quotientIncidences endsQ U q).card := by
      apply card_bij (fun e _ => e.val)
      · intro e he
        obtain ⟨heR,hq⟩ := (lemma530_central_hub_incident P G F hJoin e b).mp (mem_filter.mp he).2
        exact mem_filter.mpr ⟨(hCover e.val).mp ⟨(mem_filter.mp e.property).1,heR⟩,hq⟩
      · intro _ _ _ _ hh
        exact Subtype.ext hh
      · intro e he
        obtain ⟨heL,heQ⟩ := mem_filter.mp he
        obtain ⟨heF,heR⟩ := (hCover e).mpr heL
        have hNonloop : lemma530CentralPoint P (ends G e).1 ≠ lemma530CentralPoint P (ends G e).2 := by
          intro h
          have hh := congrArg (lemma530CentralPart P) h
          rw [lemma530_central_part_point P hJoin,lemma530_central_part_point P hJoin] at hh
          exact (P.mem_real_iff G e).mp heR hh
        let e' : E := ⟨e,mem_filter.mpr ⟨heF,hNonloop⟩⟩
        exact ⟨e',mem_filter.mpr ⟨mem_univ _,
          (lemma530_central_hub_incident P G F hJoin e' b).mpr ⟨heR,heQ⟩⟩,rfl⟩
    have hOne (c : Fin k) : (quotientIncidences endsQ (L c) q).card = 1 := by
      have hq : q = P.join.1 ∨ q = P.join.2 := by
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      obtain ⟨hn,hp⟩ := hInc c q
      change (quotientIncidences endsQ (L c) q).card ≤ 2 at hn
      change (quotientIncidences endsQ (L c) q).card % 2 = _ at hp
      rw [ite_eq_left hq] at hp
      omega
    have hTotal : (quotientIncidences endsQ U q).card = ∑ c, (quotientIncidences endsQ (L c) q).card := by
      unfold quotientIncidences U
      rw [filter_biUnion]
      exact card_biUnion (fun _ _ _ _ hn => (hDis hn).mono (filter_subset _ _) (filter_subset _ _))
    rw [hc,hTotal]
    simp [hOne]

private theorem lemma530_labelled_crosses {E W : Type*} [Fintype E] [DecidableEq W]
    (ep : E → W × W) (hl : ∀ e, (ep e).1 ≠ (ep e).2) (S : Finset W) (e : E) :
    CopyCrosses S (ep e) ↔
      CopyCrosses S (ends (boundaryLabelledGraph ep hl) (boundaryLabelledCopyEquiv ep hl e)) := by
  let M := boundaryLabelledGraph ep hl
  let f := boundaryLabelledCopyEquiv ep hl
  have h : s((ep e).1,(ep e).2) = s((ends M (f e)).1,(ends M (f e)).2) :=
    (boundaryLabelledCopyEquiv_edge ep hl e).symm.trans (endpoints_eq (f e).1).symm
  rcases Sym2.mk_eq_mk_iff.mp h with h | h
  · exact iff_of_eq (congrArg (CopyCrosses S) h)
  · change CopyCrosses S (ep e) ↔ CopyCrosses S (ends M (f e))
    rw [h]
    exact or_comm

/-- Count a cut by its original labels, preserving parallel copies. -/
private theorem lemma530_labelled_cut_card {E W : Type*} [Fintype E] [Fintype W] [DecidableEq W]
    (ep : E → W × W) (hl : ∀ e, (ep e).1 ≠ (ep e).2) (S : Finset W) :
    (boundaryLabelledGraph ep hl).cutSize S = (crossingCopies ep univ S).card := by
  let M := boundaryLabelledGraph ep hl
  let f := boundaryLabelledCopyEquiv ep hl
  have hc (e : E) := lemma530_labelled_crosses ep hl S e
  refine (original_cut_copy_card M S).symm.trans ?_
  symm
  apply card_bij (fun e _ => f e)
  · exact fun e he => mem_filter.mpr ⟨mem_univ _,(hc e).mp (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ hh => f.injective hh
  · intro e he
    obtain ⟨a,rfl⟩ := f.surjective e
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,(hc a).mpr (mem_filter.mp he).2⟩,rfl⟩

/-- The shore in the central graph given by a union of entire parts. -/
noncomputable def lemma530CentralShore (P : QuotientParts V Q) (S : Finset Q) :
    Finset (Lemma530CentralVertex P) :=
  univ.filter (fun w => lemma530CentralPart P w ∈ S)

omit [Fintype Q] in
private theorem lemma530_central_crosses
    (P : QuotientParts V Q) (G : MultiGraph V) (hJoin : P.join.1 ≠ P.join.2)
    (S : Finset Q) (e : Copies G) :
    CopyCrosses (lemma530CentralShore P S)
      (lemma530CentralPoint P (ends G e).1,lemma530CentralPoint P (ends G e).2) ↔
      CopyCrosses S (P.part (ends G e).1,P.part (ends G e).2) := by
  simp [lemma530CentralShore,CopyCrosses,lemma530_central_part_point P hJoin]

omit [Fintype Q] in
/-- All copies crossing a union of central parts retain their original
joining labels. In particular their count is unaffected by contraction. -/
theorem lemma530_two_odd_central_whole_cut
    (P : QuotientParts V Q) (G : MultiGraph V) (F U : Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ U)
    (S : Finset Q) :
    (lemma530CentralGraph P G F).cutSize (lemma530CentralShore P S) =
      (crossingCopies (fun e => (P.part (ends G e).1,P.part (ends G e).2)) U S).card := by
  let T := lemma530CentralShore P S
  have hc (e : Copies G) := lemma530_central_crosses P G hJoin S e
  refine (lemma530_labelled_cut_card (lemma530CentralEnds P G F) _ T).trans ?_
  apply card_bij (fun e _ => e.val)
  · intro e he
    have hC := (hc e.val).mp (mem_filter.mp he).2
    have hR : e.val ∈ P.real G := (P.mem_real_iff G _).mpr (by
      intro h
      simp [CopyCrosses,h] at hC)
    exact mem_filter.mpr ⟨(hCover e.val).mp ⟨(mem_filter.mp e.property).1,hR⟩,hC⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨heU,heC⟩ := mem_filter.mp he
    obtain ⟨heF,heR⟩ := (hCover e).mpr heU
    have hn : lemma530CentralPoint P (ends G e).1 ≠ lemma530CentralPoint P (ends G e).2 := by
      intro h
      exact (P.mem_real_iff G e).mp heR (by
        simpa only [lemma530_central_part_point P hJoin] using congrArg (lemma530CentralPart P) h)
    let e' : ↥(lemma530CentralCopies P G F) := ⟨e,mem_filter.mpr ⟨heF,hn⟩⟩
    exact ⟨e',mem_filter.mpr ⟨mem_univ _,(hc e).mpr heC⟩,rfl⟩

omit [Fintype Q] in
/-- Every whole-part shore separating the two hubs satisfies the cut
bound needed for a factorization of the central graph. -/
theorem lemma530_two_odd_central_separating_cut
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G)) (hJoin : P.join.1 ≠ P.join.2)
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hMatch : ∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1)
    (hParity : ∀ c q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card % 2 =
        if q = P.join.1 ∨ q = P.join.2 then 1 else 0)
    (S : Finset Q) (hSep : CopyCrosses S P.join) :
    k ≤ (lemma530CentralGraph P G F).cutSize (lemma530CentralShore P S) := by
  have hReal (c : Fin k) : L c ⊆ P.real G := by
    intro e he
    exact ((hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
  rw [lemma530_two_odd_central_whole_cut P G F _ hJoin hCover]
  exact (lemma530_two_odd_boundary_cut_certificate P G k L hJoin hReal hDis hMatch hParity S).1 hSep

omit [Fintype Q] in
/-- At an uncontracted vertex, the crossing incidence of a whole-part
shore counts the original joining copies at that vertex. -/
theorem lemma530_two_odd_central_cut_incidence
    (P : QuotientParts V Q) (G : MultiGraph V) (F U : Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ U)
    (S : Finset Q) (v : ↥(lemma530CentralOrdinary P)) :
    crossingIncidence (lemma530CentralGraph P G F) (lemma530CentralShore P S) (.inl v) =
      (quotientIncidences (ends G)
        (crossingCopies (fun e => (P.part (ends G e).1,P.part (ends G e).2)) U S) v.val).card := by
  let T := lemma530CentralShore P S
  let M := lemma530CentralGraph P G F
  let E := ↥(lemma530CentralCopies P G F)
  let ep := lemma530CentralEnds P G F
  have hl (e : E) : (ep e).1 ≠ (ep e).2 := (mem_filter.mp e.property).2
  let f : E ≃ Copies M := boundaryLabelledCopyEquiv ep hl
  have hC (e : E) : CopyCrosses T (ends M (f e)) ↔
      CopyCrosses S (P.part (ends G e.val).1,P.part (ends G e.val).2) :=
    (lemma530_labelled_crosses ep hl T e).symm.trans (lemma530_central_crosses P G hJoin S e.val)
  have hI (e : E) : Incident (ends M) (f e) (.inl v) ↔ Incident (ends G) e.val v.val := by
    refine (show _ ↔ Incident ep e (.inl v) from ?_).trans
      (lemma530_central_ordinary_incident P G F e v)
    rw [incident_iff]
    change (.inl v : Lemma530CentralVertex P) ∈ (boundaryLabelledCopyEquiv ep hl e).1 ↔ _
    simp [Incident,Sym2.mem_iff,eq_comm (a := (.inl v : Lemma530CentralVertex P))]
  let labels := quotientIncidences (ends G)
    (crossingCopies (fun e => (P.part (ends G e).1,P.part (ends G e).2)) U S) v.val
  have hKeep (e : Copies G) (he : e ∈ labels) : e ∈ lemma530CentralCopies P G F := by
    obtain ⟨heCut,_⟩ := mem_filter.mp he
    obtain ⟨heU,_⟩ := mem_filter.mp heCut
    obtain ⟨heF,heR⟩ := (hCover e).mpr heU
    exact mem_filter.mpr ⟨heF,fun h => (P.mem_real_iff G e).mp heR (by
      simpa only [lemma530_central_part_point P hJoin] using congrArg (lemma530CentralPart P) h)⟩
  change crossingIncidence M T (.inl v) = labels.card
  rw [← original_cut_incidence_copy_card]
  symm
  apply card_bij (fun e he => f ⟨e,hKeep e he⟩)
  · intro e he
    obtain ⟨heCut,heI⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hC _).mpr (mem_filter.mp heCut).2⟩,
      (hI _).mpr heI⟩
  · intro _ _ _ _ hh
    exact congrArg Subtype.val (f.injective hh)
  · intro e he
    obtain ⟨a,rfl⟩ := f.surjective e
    obtain ⟨heCut,heI⟩ := mem_filter.mp he
    have hc := (hC a).mp (mem_filter.mp heCut).2
    have hr : a.val ∈ P.real G := (P.mem_real_iff G _).mpr (by
      intro h
      simp [CopyCrosses,h] at hc)
    refine ⟨a.val,mem_filter.mpr ⟨mem_filter.mpr
      ⟨(hCover a.val).mp ⟨(mem_filter.mp a.property).1,hr⟩,hc⟩,(hI a).mp heI⟩,?_⟩
    exact congrArg f (Subtype.ext rfl)

omit [Fintype Q] in
/-- Toggling an ordinary vertex of a whole-part shore that does not
separate the hubs gives a cut of size at least the regular degree. -/
theorem lemma530_two_odd_central_toggled_cut
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G)) (hJoin : P.join.1 ≠ P.join.2)
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hMatch : ∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1)
    (hParity : ∀ c q, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card % 2 =
        if q = P.join.1 ∨ q = P.join.2 then 1 else 0)
    (hReg : (lemma530CentralGraph P G F).IsRegularOfDegree k)
    (S : Finset Q) (hSep : ¬ CopyCrosses S P.join)
    (v : ↥(lemma530CentralOrdinary P)) :
    let T := lemma530CentralShore P S
    let w : Lemma530CentralVertex P := .inl v
    k ≤ (lemma530CentralGraph P G F).cutSize (if w ∈ T then T.erase w else insert w T) := by
  intro T w
  have hReal (c : Fin k) : L c ⊆ P.real G := by
    intro e he
    exact ((hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
  let M := lemma530CentralGraph P G F
  have hb : 2 * crossingIncidence M T w ≤ M.cutSize T := by
    change 2 * crossingIncidence M (lemma530CentralShore P S) (.inl v) ≤
      M.cutSize (lemma530CentralShore P S)
    rw [lemma530_two_odd_central_cut_incidence P G F _ hJoin hCover,
      lemma530_two_odd_central_whole_cut P G F _ hJoin hCover]
    exact (lemma530_two_odd_boundary_cut_certificate P G k L hJoin hReal hDis hMatch hParity S).2
      hSep v.val
  by_cases hw : w ∈ T
  · rw [ite_eq_left hw]
    change k ≤ M.cutSize (T.erase w)
    have h := cut_erase_add_twice_crossing M hReg T w hw
    omega
  · rw [ite_eq_right hw]
    change k ≤ M.cutSize (insert w T)
    have h := cut_insert_add_twice_crossing M hReg T w hw
    omega

omit [Fintype Q] in
/-- Whole-part shores have odd order exactly when they separate the
hubs, provided the two surviving parts have even order. -/
theorem lemma530_two_odd_central_shore_parity (P : QuotientParts V Q)
    (hJoin : P.join.1 ≠ P.join.2)
    (hEven : ∀ q, q ≠ P.join.1 → q ≠ P.join.2 →
      Even ((univ : Finset V).filter (fun v => P.part v = q)).card)
    (S : Finset Q) :
    (lemma530CentralShore P S).card % 2 = if CopyCrosses S P.join then 1 else 0 := by
  let g := lemma530CentralPart P
  have hFiber (q : Q) : ((univ : Finset (Lemma530CentralVertex P)).filter (fun w => g w = q)).card % 2 =
      if q = P.join.1 ∨ q = P.join.2 then 1 else 0 := by
    have hOrd (v : ↥(lemma530CentralOrdinary P)) : P.part v.val ≠ P.join.1 ∧
        P.part v.val ≠ P.join.2 := (mem_filter.mp v.property).2
    by_cases h₁ : q = P.join.1
    · subst q
      have he : ((univ : Finset (Lemma530CentralVertex P)).filter (fun w => g w = P.join.1)) =
          {(.inr false : Lemma530CentralVertex P)} := by
        ext w
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        cases w with
        | inl v => simp [g,lemma530CentralPart,(hOrd v).1]
        | inr b => cases b <;> simp [g,lemma530CentralPart,hJoin.symm]
      simp [he]
    by_cases h₂ : q = P.join.2
    · subst q
      have he : ((univ : Finset (Lemma530CentralVertex P)).filter (fun w => g w = P.join.2)) =
          {(.inr true : Lemma530CentralVertex P)} := by
        ext w
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        cases w with
        | inl v => simp [g,lemma530CentralPart,(hOrd v).2]
        | inr b => cases b <;> simp [g,lemma530CentralPart,hJoin]
      simp [he]
    have he : ((univ : Finset V).filter (fun v => P.part v = q)).card =
        ((univ : Finset (Lemma530CentralVertex P)).filter (fun w => g w = q)).card := by
      apply card_bij (fun v hv => .inl ⟨v,mem_filter.mpr ⟨mem_univ _,by
        have h := (mem_filter.mp hv).2
        exact ⟨h ▸ h₁,h ▸ h₂⟩⟩⟩)
      · exact fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      · intro _ _ _ _ h
        exact congrArg Subtype.val (Sum.inl.inj h)
      · intro w hw
        cases w with
        | inl v =>
          exact ⟨v.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,by congr⟩
        | inr b =>
          have H := (mem_filter.mp hw).2
          cases b
          · exact (h₁ H.symm).elim
          · exact (h₂ H.symm).elim
    simpa only [← he,Nat.even_iff,h₁,h₂,or_self,ite_false] using hEven q h₁ h₂
  have hSum := sum_card_fiberwise_eq_card_filter
    (univ : Finset (Lemma530CentralVertex P)) S g
  change (∑ q ∈ S, ((univ : Finset (Lemma530CentralVertex P)).filter (fun w => g w = q)).card) =
    (lemma530CentralShore P S).card at hSum
  rw [← hSum,Finset.sum_nat_mod]
  simp_rw [hFiber]
  exact lemma530_odd_pair_sum S P.join.1 P.join.2 hJoin

end OverfullWork.ChenShan
