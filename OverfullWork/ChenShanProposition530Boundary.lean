module

public import OverfullWork.ChenShanFanZhangFourVertex
public import OverfullWork.ChenShanBoundarySurplus

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V Q : Type*} [Fintype V] [Fintype Q]

/-- The boundary packing in Case 1 of Proposition 5.30. All joining
edges are partitioned among r colors with even incidence at every part.
The vertex bound has the scale required for Lemma 3.22. -/
theorem exists_lemma530_even_boundary_palette
    (P : QuotientParts V Q) (G : MultiGraph V) (h a r : ℕ)
    (hReg : G.IsRegularOfDegree h) (hOdd : ∀ X : Finset V, Odd X.card → h ≤ G.cutSize X)
    (hEven : ∀ q, Even (P.shore {q}).card) (hNoVirtual : P.oddCase = false)
    (hOrder : Fintype.card Q ≤ 4) (hRoom : 16*a < r)
    (hExterior : ∀ q v, v ∈ P.shore {q} → crossingIncidence G (P.shore {q}) v ≤ a) :
    ∃ H : Fin r → Finset (Copies G),
      (∀ c, H c ⊆ P.real G) ∧
      (∀ c v, (quotientIncidences (ends G) (H c) v).card ≤ 1) ∧
      (Pairwise fun c d => Disjoint (H c) (H d)) ∧
      (∀ c q, Even (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (H c) q).card) ∧
      (∀ v, (univ.filter (fun c => v ∈ boundaryColorVertices G (H c))).card ≤ a) ∧
      (∀ c, (boundaryColorVertices G (H c)).card ≤ 16 * (Fintype.card V * a / r + 1)) ∧
      univ.biUnion H = P.real G := by
  have hParity : P.HasPartParity := by
    intro q
    rw [hNoVirtual,Bool.false_eq_true,false_and,iff_false]
    rw [Nat.odd_iff]
    have := Nat.even_iff.mp (hEven q)
    omega
  have hJoin : P.oddCase = true → P.join.1 ≠ P.join.2 := by simp [hNoVirtual]
  obtain ⟨n,A,t,hMatch,hSize,hReal,_,hCover,hCount,hParts⟩ :=
    P.exists_crossing_matchings_with_support_of_order_le_four G hReg hOdd hParity hJoin hOrder
  let items := univ.filter (fun i : Fin n => (A i).Nonempty)
  have hU : items.biUnion A = P.real G := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact hReal i hi
    · intro hx
      obtain ⟨i,hi,_⟩ := (hCover x).mp hx
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,⟨x,hi⟩⟩,hi⟩
  have hDis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hn
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hn ((hCover x).mp (hReal i hx) |>.unique hx hy)
  have ht (i : Fin n) : t i = 0 := by
    rw [hNoVirtual] at hCount
    have h₁ : ((univ : Finset (Fin n)).filter (fun i => t i = 1)).card = 0 := hCount
    by_contra hn
    have hi : t i = 1 := by have := (hSize i).2; omega
    exact (Nat.ne_of_gt (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)) h₁
  have hAcross (L : Finset (Copies G)) (hL : L ⊆ P.real G) (q : Q) (x : Copies G)
      (hx : x ∈ L) :
      ¬ ((ends G x).1 ∈ P.shore {q} ∧ (ends G x).2 ∈ P.shore {q}) := by
    intro hh
    have h₁ : P.part (ends G x).1 = q := by simpa [QuotientParts.shore] using hh.1
    have h₂ : P.part (ends G x).2 = q := by simpa [QuotientParts.shore] using hh.2
    exact (mem_filter.mp (hL hx)).2 (h₁.trans h₂.symm)
  let vertices := fun i => boundaryColorVertices G (A i)
  have hLoad (v : V) : (items.filter (fun i => v ∈ vertices i)).card ≤ a := by
    let q := P.part v
    have hv : v ∈ P.shore {q} := by simp [QuotientParts.shore,q]
    refine (boundary_matching_exterior_load G (P.shore {q}) items A v hv ?_ ?_).trans
      (hExterior q v hv)
    · exact fun i _ x hx => hAcross (A i) (hReal i) q x hx
    · exact fun i _ j _ hn => hDis hn
  have hItems : items.card ≤ Fintype.card V * a := by
    have hSeen (i : Fin n) (hi : i ∈ items) : 1 ≤ (vertices i).card := by
      obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
      exact card_pos.mpr ⟨(ends G x).1,(mem_boundaryColorVertices G (A i) _).mpr
        ⟨x,mem_filter.mpr ⟨hx,Or.inl rfl⟩⟩⟩
    calc
      items.card = ∑ i ∈ items, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ items, (vertices i).card := sum_le_sum hSeen
      _ = ∑ v, (items.filter (fun i => v ∈ vertices i)).card := by
        have hV (i : Fin n) : (vertices i).card = ∑ v : V, if v ∈ vertices i then 1 else 0 := by
          rw [← card_filter]
          simp
        simp_rw [hV,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _v : V, a := sum_le_sum (fun v _ => hLoad v)
      _ = _ := by simp
  let cap := 2 * (items.card / r + 1)
  obtain ⟨f,hF,hSep,hCap⟩ :=
    exists_surplus_palette_assignment_of_vertex_budget items (univ : Finset (Fin r)) vertices
      (fun _ => ∅) 8 a cap
      (fun i _ => (boundaryColorVertices_card_le G (A i)).trans (by have := (hSize i).1; omega))
      (fun v => by simpa using hLoad v)
      (by simpa [cap] using surplus_palette_room_of_vertex_budget 8 a items.card r (by omega))
  let H (c : Fin r) := (∅ : Finset (Copies G)) ∪
    (@Finset.filter _ (fun i => f i = c) (fun _ => Classical.propDecidable _) items).biUnion A
  have hInstalled :=
    boundary_install_surplus_colors_of_size P G items (univ : Finset (Fin r)) univ A
      (fun _ => ∅) f 4 cap Subset.rfl (fun i _ => hMatch i) (by simp [quotientIncidences])
      (fun i _ => (hSize i).1) (fun i _ => hReal i) (fun i _ q => by simp [hParts i q,ht i])
      (fun i _ j _ hn => hDis hn) (by simp) (by simp)
      (fun i hi => ⟨(hF i hi).1,by simp [boundaryColorVertices]⟩) hSep hCap
  have hSub (c : Fin r) : H c ⊆ P.real G := by
    intro x hx
    simp only [H,empty_union] at hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hReal i hi
  have hMatch' : ∀ c v, (quotientIncidences (ends G) (H c) v).card ≤ 1 := by
    exact fun c v => hInstalled.1 c (mem_univ c) v
  have hDis' : Pairwise fun c d => Disjoint (H c) (H d) := by
    exact fun _ _ hn => hInstalled.2.1 _ (mem_univ _) _ (mem_univ _) hn
  refine ⟨H,hSub,hMatch',hDis',?_,?_,?_,?_⟩
  · intro c q
    have hp := hInstalled.2.2.2.1 c (mem_univ c) q
    change (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
      (H c ∩ P.real G) q).card % 2 = _ at hp
    rw [inter_eq_left.mpr (hSub c)] at hp
    rw [Nat.even_iff]
    simpa [quotientIncidences] using hp
  · intro v
    let q := P.part v
    have hv : v ∈ P.shore {q} := by simp [QuotientParts.shore,q]
    refine (boundary_matching_exterior_load G (P.shore {q}) univ H v hv ?_ ?_).trans
      (hExterior q v hv)
    · exact fun c _ x hx => hAcross (H c) (hSub c) q x hx
    · exact fun c _ d _ hn => hDis' hn
  · intro c
    have hb : (boundaryColorVertices G (H c)).card ≤ 8 * cap := by
      have hb := hInstalled.2.2.1 c
      change (boundaryColorVertices G (H c)).card ≤ _ at hb
      simpa [boundaryColorVertices] using hb
    have hDiv := Nat.div_le_div_right hItems (c := r)
    exact hb.trans (by dsimp [cap]; omega)
  · have hu := hInstalled.2.2.2.2
    change univ.biUnion H = _ at hu
    have hEmpty : (univ : Finset (Fin r)).biUnion (fun _ => (∅ : Finset (Copies G))) = ∅ := by
      ext x
      simp only [mem_biUnion,notMem_empty,exists_false,and_false]
    rwa [hEmpty,empty_union,hU] at hu

end OverfullWork.ChenShan
