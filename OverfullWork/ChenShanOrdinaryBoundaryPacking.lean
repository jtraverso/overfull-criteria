module

public import OverfullWork.ChenShanOrdinaryBoundaryAssembly
public import OverfullWork.ChenShanBoundaryCorePacking

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u w

variable {V : Type u} [Fintype V]

omit [Fintype V] in
private theorem simple_boundary_copy_edge (G : SimpleGraph V) (e : Copies (ofSimpleGraph G)) :
    e.1 ∈ G.edgeSet := by
  by_contra h
  have hlt := e.2.isLt
  change e.2.val < (ofSimpleGraph G).mult e.1 at hlt
  simp [ofSimpleGraph,h] at hlt

/-- A simple edge specifies a unique copy in the ambient multigraph. -/
noncomputable def ordinaryBoundaryCopies (G : SimpleGraph V) (A : Finset (Sym2 V)) :
    Finset (Copies (ofSimpleGraph G)) := univ.filter (fun e => e.1 ∈ A)

theorem mem_ordinary_boundary_copies (G : SimpleGraph V) (A : Finset (Sym2 V))
    (e : Copies (ofSimpleGraph G)) : e ∈ ordinaryBoundaryCopies G A ↔ e.1 ∈ A := by
  simp [ordinaryBoundaryCopies]

theorem ordinary_boundary_copy_filter_card (G : SimpleGraph V) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (P : Sym2 V → Prop) :
    ((ordinaryBoundaryCopies G A).filter (fun e => P e.1)).card = (A.filter P).card := by
  apply card_bij (fun e _ => e.1)
  · intro e he
    obtain ⟨he,hp⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_ordinary_boundary_copies G A e).mp he,hp⟩
  · intro e _ f _ h
    have hZero (c : Copies (ofSimpleGraph G)) : c.2.val = 0 := by
      have hc := c.2.isLt
      change c.2.val < (ofSimpleGraph G).mult c.1 at hc
      simpa [ofSimpleGraph,simple_boundary_copy_edge G c,Nat.lt_one_iff] using hc
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (ofSimpleGraph G).mult h)).mpr
      ((hZero e).trans (hZero f).symm))
  · intro e he
    obtain ⟨he,hp⟩ := mem_filter.mp he
    let copy : Copies (ofSimpleGraph G) := ⟨e,⟨0,by simp [ofSimpleGraph,mem_edgeFinset.mp (hA he)]⟩⟩
    exact ⟨copy,mem_filter.mpr ⟨(mem_ordinary_boundary_copies G A copy).mpr he,hp⟩,rfl⟩

theorem ordinary_boundary_copy_incidence_card (G : SimpleGraph V) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (v : V) :
    (quotientIncidences (ends (ofSimpleGraph G)) (ordinaryBoundaryCopies G A) v).card =
      (quotientIncidences endpoints A v).card :=
  ordinary_boundary_copy_filter_card G A hA (fun e => Incident endpoints e v)

theorem ordinary_boundary_copy_crossing_card (G : SimpleGraph V) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (S : Finset V) :
    (crossingCopies (ends (ofSimpleGraph G)) (ordinaryBoundaryCopies G A) S).card =
      (crossingCopies endpoints A S).card :=
  ordinary_boundary_copy_filter_card G A hA (fun e => CopyCrosses S (endpoints e))

private theorem ordinary_boundary_core_covered_iff (G : SimpleGraph V) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (S : Finset V) (v : ↥S) :
    v ∈ concreteBoundaryCoreCovered (ofSimpleGraph G) S (ordinaryBoundaryCopies G A) ↔
      v.val ∈ ordinaryBoundaryCovered A S := by
  have hEq := ordinary_boundary_copy_incidence_card G A hA v.val
  have hL : v ∈ concreteBoundaryCoreCovered (ofSimpleGraph G) S (ordinaryBoundaryCopies G A) ↔
      (quotientIncidences (ends (ofSimpleGraph G)) (ordinaryBoundaryCopies G A) v.val).Nonempty := by
    simp only [concreteBoundaryCoreCovered,mem_filter,mem_univ,true_and,Finset.Nonempty,quotientIncidences]
  have hR : v.val ∈ ordinaryBoundaryCovered A S ↔
      (quotientIncidences endpoints A v.val).Nonempty := by
    simp only [ordinaryBoundaryCovered,mem_filter,v.property,true_and,Finset.Nonempty,quotientIncidences]
  rw [hL,hR,← card_pos,← card_pos,hEq]

set_option maxHeartbeats 600000 in
/-- Apply Lemma 3.22 to the selected colors in each core, retaining one
robust subgraph in every core after all the internal matchings. -/
theorem exists_ordinary_boundary_core_packings (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {I : Type*} {C : Type w} [Fintype C]
        (G : SimpleGraph V) (U : I → Finset V) (Δ : ℝ) (A : C → Finset (Sym2 V))
        (t a : ℕ),
      let g := ofSimpleGraph G
      let P (i : I) := g.supportGraph.induce (U i : Set V)
      let F (c : C) := ordinaryBoundaryCopies G (A c)
      (∀ c, A c ⊆ G.edgeFinset) →
      (∀ i, N ≤ (U i).card) →
      (∀ i, α * ((U i).card : ℝ) ≤ Δ) →
      (∀ i, (Fintype.card C : ℝ) ≤ Δ - γ * (U i).card) →
      (∀ i (v : ↥(U i)), |((P i).degree v : ℝ) - Δ| ≤ ε * (U i).card) →
      (∀ i, ExpandsInside (P i) ν τ univ) →
      (∀ c i, Even (U i \ ordinaryBoundaryCovered (A c) (U i)).card ∧
        (ordinaryBoundaryCovered (A c) (U i)).card ≤ t + 3) →
      (∀ i v, v ∈ U i →
        (univ.filter (fun c => v ∈ ordinaryBoundaryCovered (A c) (U i))).card ≤ a) →
      (∀ i, (t + 3 : ℝ) ≤ ε * (U i).card) →
      (∀ i, (a : ℝ) ≤ ε * (U i).card) →
      ∃ (J : I → C → Finset (Copies g)) (R : ∀ i, SimpleGraph ↥(U i))
        (hR : ∀ i, R i ≤ P i),
        (∀ i, ExpandsInside (R i) ν' σ₀ univ) ∧
        (∀ i c e, e ∈ J i c → (ends g e).1 ∈ U i ∧ (ends g e).2 ∈ U i) ∧
        (∀ i c (v : ↥(U i)), (quotientIncidences (ends g) (J i c) v.val).card =
          if ∃ e ∈ F c, Incident (ends g) e v.val then 0 else 1) ∧
        (∀ i, Pairwise fun c c' => Disjoint (J i c) (J i c')) ∧
        ∀ i c, Disjoint (J i c) (ordinaryCoreCopies g (U i) (R i) (hR i)) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ :=
    exists_boundary_core_packing_of_covered.{u,w} α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ I C _ G U Δ A t a g P F hA hN hDensity hColors hDegree hExp hCovered hLoad hSize hBudget
  have hCard (c : C) (i : I) :
      (concreteBoundaryCoreCovered g (U i) (F c)).card = (ordinaryBoundaryCovered (A c) (U i)).card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv
      exact (ordinary_boundary_core_covered_iff G (A c) (hA c) (U i) v).mp hv
    · intro v _ w _ he
      exact Subtype.ext he
    · intro v hv
      let x : ↥(U i) := ⟨v,(mem_filter.mp hv).1⟩
      exact ⟨x,(ordinary_boundary_core_covered_iff G (A c) (hA c) (U i) x).mpr hv,rfl⟩
  have hInside (i : I) := hPack g (U i) Δ F (hN i) (hDensity i) (hColors i) (hDegree i) (hExp i)
  have hSize' (i : I) (c : C) :
      ((concreteBoundaryCoreCovered g (U i) (F c)).card : ℝ) ≤ ε * (U i).card := by
    rw [hCard]
    exact (by exact_mod_cast (hCovered c i).2 : ((ordinaryBoundaryCovered (A c) (U i)).card : ℝ) ≤ t + 3)
      |>.trans (hSize i)
  have hEven (i : I) (c : C) :
      Even (Fintype.card ↥((concreteBoundaryCoreCovered g (U i) (F c) : Set ↥(U i))ᶜ)) := by
    have hSub : ordinaryBoundaryCovered (A c) (U i) ⊆ U i := filter_subset _ _
    have hp := card_sdiff_add_card_eq_card hSub
    have he := Nat.even_iff.mp (hCovered c i).1
    have hParity : (concreteBoundaryCoreCovered g (U i) (F c)).card % 2 =
        Fintype.card ↥(U i) % 2 := by
      rw [hCard,Fintype.card_coe]
      omega
    exact boundary_even_card_transport (even_uncovered_of_covered_parity _ hParity)
  have hLoad' (i : I) (v : ↥(U i)) :
      ((univ.filter (fun c => v ∈ concreteBoundaryCoreCovered g (U i) (F c))).card : ℝ) ≤ ε * (U i).card := by
    have hEq : (univ.filter (fun c => v ∈ concreteBoundaryCoreCovered g (U i) (F c))) =
        univ.filter (fun c => v.val ∈ ordinaryBoundaryCovered (A c) (U i)) := by
      ext c
      simp only [mem_filter,mem_univ,true_and]
      exact ordinary_boundary_core_covered_iff G (A c) (hA c) (U i) v
    rw [hEq]
    exact (by exact_mod_cast hLoad i v.val v.property :
      ((univ.filter (fun c => v.val ∈ ordinaryBoundaryCovered (A c) (U i))).card : ℝ) ≤ a).trans (hBudget i)
  have hEach (i : I) := hInside i (hSize' i) (hEven i) (hLoad' i)
  choose J R hR hRobust hWithin hInc hDis hReserve using hEach
  exact ⟨J,R,hR,hRobust,hWithin,hInc,hDis,hReserve⟩

end OverfullWork.ChenShan
