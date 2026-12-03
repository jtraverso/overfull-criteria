module

public import OverfullWork.ChenShanBoundaryCorePacking

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u w

noncomputable local instance boundaryPerfectCopyDecidableEq {V : Type*}
    (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 800000 in
/-- Complete all selected boundary colors at once in the one- or
two-core setting of Lemma 5.18. Each nonempty core retains a spanning
robust reserve whose chosen copies are unused by the completed colors. -/
theorem exists_concrete_boundary_perfect_packing (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] {C : Type w} [Fintype C] {I : Type*} (G : MultiGraph V) (A B : Finset V)
        (_hAB : Disjoint A B) (Δ : Bool → ℝ)
        (M : I → SimpleGraph V) (_hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
        (F : C → Finset (Copies G))
        (pat : C → BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)),
      (∀ c, ∃ i, boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ = pat c) →
      (∀ c e, e ∈ F c → ∃ j, e ∈ boundaryResourceCopies G A B j) →
      (∀ c j, (F c ∩ boundaryResourceCopies G A B j).card =
        if boundaryResourceUsed j (pat c) = true then 1 else 0) →
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) →
      (∀ c c', c ≠ c' → Disjoint (F c) (F c')) →
      (∀ d : Bool,
        let S := if d then B else A
        let P := G.supportGraph.induce (S : Set V)
        S.Nonempty →
        N ≤ S.card ∧ α * (S.card : ℝ) ≤ Δ d ∧ (Fintype.card C : ℝ) ≤ Δ d - γ * S.card ∧
        (∀ v : ↥S, |(P.degree v : ℝ) - Δ d| ≤ ε * S.card) ∧ ExpandsInside P ν τ univ ∧
        (((A ∪ B)ᶜ : Finset V).card : ℝ) + 1 ≤ ε * S.card ∧
        (∀ v : ↥S, (crossingIncidence G S v.val : ℝ) ≤ ε * S.card)) →
      ∃ H : C → Finset (Copies G),
        (∀ c, F c ⊆ H c) ∧
        (∀ c e, e ∈ H c → e ∉ F c →
          ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ A) ∨
          ((ends G e).1 ∈ B ∧ (ends G e).2 ∈ B)) ∧
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (∀ c c', c ≠ c' → Disjoint (H c) (H c')) ∧
        ∀ d : Bool, let S := if d then B else A
          S.Nonempty → ∃ (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V)),
            ExpandsInside R ν' σ₀ univ ∧
            ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_concrete_boundary_core_packing.{u,w}
    α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ C _ I G A B hAB Δ M hPerfect F pat hReal hSub hCount hMatch hDis hCore
  let S (d : Bool) := if d then B else A
  have hJ (d : Bool) :
      ∃ J : C → Finset (Copies G),
        (∀ c e, e ∈ J c → (ends G e).1 ∈ S d ∧ (ends G e).2 ∈ S d) ∧
        (∀ c (v : ↥(S d)), (quotientIncidences (ends G) (J c) v.val).card =
          if ∃ e ∈ F c, Incident (ends G) e v.val then 0 else 1) ∧
        (∀ c c', c ≠ c' → Disjoint (J c) (J c')) ∧
        ((S d).Nonempty → ∃ (R : SimpleGraph ↥(S d))
          (hR : R ≤ G.supportGraph.induce (S d : Set V)), ExpandsInside R ν' σ₀ univ ∧
          ∀ c, Disjoint (J c) (ordinaryCoreCopies G (S d) R hR)) := by
    by_cases hs : (S d).Nonempty
    · obtain ⟨hn,hd,hp,hdeg,hexp,hsize,hout⟩ := hCore d hs
      have hCovered := (concrete_boundary_core_completion_input G A B hAB d M hPerfect F pat
        hReal hSub hCount hMatch hDis).1
      obtain ⟨J,R,hR,hexp',hJEnd,hJDeg,hJDis,hRDis⟩ :=
        hPack G A B hAB d (Δ d) F hn hd hp hdeg hexp hCovered hsize hout hSub hDis
      exact ⟨J,hJEnd,hJDeg,hJDis,fun _ => ⟨R,hR,hexp',hRDis⟩⟩
    · exact ⟨fun _ => ∅,by simp,fun _ v => (hs ⟨v.val,v.property⟩).elim,by simp,fun h => (hs h).elim⟩
  choose J hEnds hDegree hJDis hRes using hJ
  let H (c : C) := F c ∪ J false c ∪ J true c
  obtain ⟨hHDegree,hHDis⟩ :=
    concrete_boundary_completed_colors G A B hAB pat F J hSub hCount
      hMatch hDis hEnds (fun d c v hv => hDegree d c ⟨v,hv⟩) hJDis
  refine ⟨H,fun c => subset_union_left.trans subset_union_left,?_,hHDegree,hHDis,?_⟩
  · intro c e he hn
    change e ∈ F c ∪ J false c ∪ J true c at he
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with hf | hj
      · exact (hn hf).elim
      · exact Or.inl (hEnds false c e hj)
    · exact Or.inr (hEnds true c e he)
  intro d T hd
  obtain ⟨R,hR,hExp,hRD⟩ := hRes d hd
  refine ⟨R,hR,hExp,?_⟩
  intro c
  apply Finset.disjoint_left.mpr
  intro e he hr
  have hrEnds := ordinary_core_copy_endpoints G (S d) R hR e hr
  change e ∈ F c ∪ J false c ∪ J true c at he
  rcases mem_union.mp he with he | he
  · rcases mem_union.mp he with hf | hf
    · obtain ⟨j,hj⟩ := hSub c e hf
      have hNo := boundary_resource_copy_avoids_core_interiors G A B hAB j e hj
      cases d
      · exact hNo.1 hrEnds
      · exact hNo.2 hrEnds
    · cases d
      · exact Finset.disjoint_left.mp (hRD c) hf hr
      · exact Finset.disjoint_left.mp hAB (hEnds false c e hf).1 hrEnds.1
  · cases d
    · exact Finset.disjoint_left.mp hAB hrEnds.1 (hEnds true c e he).1
    · exact Finset.disjoint_left.mp (hRD c) he hr

end OverfullWork.ChenShan
