module

public import OverfullWork.ChenShanSpecialFactorEdges

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
variable {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}

private def PaletteSpecialFactorWitness.realEdgePhase (P : PaletteSpecialFactorWitness I) :
    P.Augmentation ⊕ P.Filling → Fin s × Fin 2
  | .inl a => a.1.2
  | .inr p => (p.1.1,specialFactorPortPhase p.1.2)

private theorem PaletteSpecialFactorWitness.real_degree_eq_card (P : PaletteSpecialFactorWitness I)
    (v : V) :
    (fromEdgeSet P.realEdges).degree v = (univ.filter (fun a => v ∈ P.realEdge a)).card := by
  rw [← card_incidenceFinset_eq_degree]
  symm
  apply card_bij (fun a _ => P.realEdge a)
  · intro a ha
    rw [mem_incidenceFinset]
    refine ⟨?_,(mem_filter.mp ha).2⟩
    rw [edgeSet_fromEdgeSet, ← P.realEdge_range]
    exact ⟨⟨a,rfl⟩,P.realEdge_nondiagonal a⟩
  · exact fun _ _ _ _ he => P.realEdge_injective he
  · intro e he
    have he' := mem_incidenceFinset.mp he
    have hEdge := he'.1
    rw [edgeSet_fromEdgeSet, ← P.realEdge_range] at hEdge
    obtain ⟨a,ha⟩ := hEdge.1
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha.symm ▸ he'.2⟩,ha⟩

/-- The degree in the physical special-factor edges plus the degree
already assigned to the selected exterior palettes is twice the
number of rounds. Each physical edge is counted once. -/
theorem PaletteSpecialFactorWitness.real_degree_add_selected (P : PaletteSpecialFactorWitness I)
    (v : V) (hv : v ∈ core) (hSide : v ∈ A ∪ B) :
    (fromEdgeSet P.realEdges).degree v + ∑ c, (I.graph c).degree v = 2*s := by
  let incident := univ.filter (fun a => v ∈ P.realEdge a)
  let selected (p : Fin s × Fin 2) :=
    (univ : Finset (Fin h × Fin f)).filter (fun c => v ∈ I.blocked (c,p))
  let filled (p : Fin s × Fin 2) := (univ : Finset (SpecialFactorPort h f ℓ n)).filter (fun e =>
    specialFactorPortPhase e = p.2 ∧ P.portSource p.1 e ∉ P.realization.U e.1.1 p.1 e.1.2.val ∧
    (P.portSource p.1 e = v ∨ P.portTarget p.1 e = v))
  let augmented (p : Fin s × Fin 2) := univ.filter (fun a : P.Augmentation => a.1.2 = p ∧
    (P.realization.gL a = v ∨ P.realization.gR a = v))
  have fibers (p : Fin s × Fin 2) :
      (incident.filter (fun a => P.realEdgePhase a = p)).card =
        (augmented p).card + (filled p).card := by
    rw [← card_disjSum]
    apply card_bij (fun a _ => a.elim Sum.inl (fun x => Sum.inr x.1.2))
    · intro a ha
      have hTag := (mem_filter.mp ha).2
      have hInc := (mem_filter.mp (mem_filter.mp ha).1).2
      cases a with
      | inl a =>
        exact mem_disjSum.mpr (Or.inl ⟨a,mem_filter.mpr
          ⟨mem_univ _,hTag,(Sym2.mem_iff.mp hInc).imp Eq.symm Eq.symm⟩,rfl⟩)
      | inr a =>
        have hRound : a.1.1 = p.1 := congrArg Prod.fst hTag
        have hPhase : specialFactorPortPhase a.1.2 = p.2 := congrArg Prod.snd hTag
        have hNon := a.2
        have hAt := (Sym2.mem_iff.mp hInc).imp Eq.symm Eq.symm
        exact mem_disjSum.mpr (Or.inr ⟨a.1.2,mem_filter.mpr
          ⟨mem_univ _,hPhase,by simpa only [hRound] using hNon,
            by simpa only [hRound] using hAt⟩,rfl⟩)
    · intro a ha b hb he
      cases a with
      | inl a =>
        cases b <;> simp_all
      | inr a =>
        cases b with
        | inl b => cases he
        | inr b =>
          have he' : a.1.2 = b.1.2 := Sum.inr.inj he
          have ha' : a.1.1 = p.1 := congrArg Prod.fst (mem_filter.mp ha).2
          have hb' : b.1.1 = p.1 := congrArg Prod.fst (mem_filter.mp hb).2
          exact congrArg Sum.inr (Subtype.ext (Prod.ext (ha'.trans hb'.symm) he'))
    · intro b hb
      rcases mem_disjSum.mp hb with ⟨a,ha,rfl⟩ | ⟨e,he,rfl⟩
      · obtain ⟨htag,hinc⟩ := (mem_filter.mp ha).2
        refine ⟨.inl a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,htag⟩,rfl⟩
        exact Sym2.mem_iff.mpr (hinc.imp Eq.symm Eq.symm)
      · obtain ⟨htag,hnon,hinc⟩ := (mem_filter.mp he).2
        refine ⟨.inr ⟨(p.1,e),hnon⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,rfl⟩
        · exact Sym2.mem_iff.mpr (hinc.imp Eq.symm Eq.symm)
        · exact Prod.ext rfl htag
  have hDegrees (p : Fin s × Fin 2) :
      (selected p).card = ∑ c, ((I.colour c).colourGraph (finProdFinEquiv p)).degree v := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro c _
    have hMax := (I.colour c).colourGraph_degree_le_one (finProdFinEquiv p) v
    by_cases hOne : ((I.colour c).colourGraph (finProdFinEquiv p)).degree v = 1
    · simp [PaletteSpecialFactorInput.blocked,paletteCoveredCore,hSide,hOne]
    · have hz : ((I.colour c).colourGraph (finProdFinEquiv p)).degree v = 0 := by omega
      simp [PaletteSpecialFactorInput.blocked,paletteCoveredCore,hz]
  have hSelected : (∑ p, (selected p).card) = ∑ c, (I.graph c).degree v := by
    simp_rw [hDegrees]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).trans
      (sum_colour_degrees_at_vertex (I.colour c) v)
  rw [P.real_degree_eq_card, ← hSelected]
  change incident.card + _ = _
  rw [card_eq_sum_card_fiberwise (f := P.realEdgePhase) (t := univ) (fun _ _ => mem_univ _)]
  simp_rw [fibers]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _p : Fin s × Fin 2, 1 := by
      apply sum_congr rfl
      intro p _
      have hb := P.phase_degree_balance p.1 p.2 v hv
      change (filled p).card + (augmented p).card + (selected p).card = 1 at hb
      omega
    _ = 2*s := by simp [Nat.mul_comm]

end OverfullWork.ChenShan
