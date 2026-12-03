module

public import OverfullWork.ChenShanClusterAdaptivePhaseRun

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V I J : Type*} [Fintype V] [Fintype I]

/-- Extend the final phase's assignment arbitrarily to marked
exceptional vertices. -/
noncomputable def clusterFinalAssignment [Nonempty I]
    (Z : Finset V) (label : V → Option J)
    (chosen : ↥(Z.filter (fun v => label v ≠ none)) → I) (v : ↥Z) : I :=
  if hv : label v.val ≠ none then chosen ⟨v.val,mem_filter.mpr ⟨v.property,hv⟩⟩
  else Classical.choice inferInstance

/-- Edges from exceptional vertices to cores other than their
assigned core. Each relevant edge has exactly one exceptional endpoint. -/
noncomputable def clusterUnassignedEdges (F : SimpleGraph V) (U : I → Finset V)
    (assign : ↥((univ.biUnion U)ᶜ : Finset V) → I) : Finset (Sym2 V) :=
  F.edgeFinset.filter (fun e => ∃ v : ↥((univ.biUnion U)ᶜ : Finset V),
    ∃ i, i ≠ assign v ∧ ∃ w ∈ U i, e = s(v.val,w))

set_option maxHeartbeats 800000 in
/-- After a completed final phase, each unassigned edge is either
a surviving edge of its palette, an intercluster edge, or incident
with a marked vertex. -/
theorem cluster_completed_phase_incidence_cover [Nonempty I]
    (G F : SimpleGraph V) (hFG : F ≤ G) (U : I → Finset V) (index : I → J) (label : V → Option J)
    (hGroup : ∀ i v, v ∈ U i → label v = some (index i))
    (k₀ h t₀ d c₁ : ℕ) (hDegree : ∀ v, F.degree v ≤ k₀)
    (hMark : (univ.filter (fun v => label v = none)).card ≤ t₀)
    (hInter : (clusterIntergraph F label).edgeFinset.card ≤ 6 * k₀)
    (hReserve : k₀ ≤ 256 * h) (hPalette : d ≤ k₀)
    (chosen : ↥(((univ.biUnion U)ᶜ : Finset V).filter (fun v => label v ≠ none)) → I)
    (M : ℕ → SimpleGraph V)
    (hCover : ∀ x y, (clusterPhaseGraph G U index ((univ.biUnion U)ᶜ.filter
      (fun v => label v ≠ none)) label chosen).Adj x y → ∃ i < d, (M i).Adj x y)
    (hLoss : ∀ i < d, ((M i ⊓ F).edgeFinset).card ≤ c₁) :
    (clusterUnassignedEdges F U (clusterFinalAssignment (univ.biUnion U)ᶜ label chosen)).card ≤
      (256 * (c₁ + 6 + t₀)) * h := by
  let Z : Finset V := (univ.biUnion U)ᶜ
  let E := Z.filter (fun v => label v ≠ none)
  let R := clusterPhaseGraph G U index E label chosen
  let B := (clusterIntergraph F label).edgeFinset
  let T := (univ.filter (fun v => label v = none)).biUnion (fun v => F.incidenceFinset v)
  have hCover' : clusterUnassignedEdges F U (clusterFinalAssignment Z label chosen) ⊆
      (R ⊓ F).edgeFinset ∪ B ∪ T := by
    intro e he
    obtain ⟨heF,v,i,hi,w,hw,rfl⟩ := mem_filter.mp he
    have hvw : F.Adj v.val w := (mem_edgeSet (G := F)).mp (mem_edgeFinset.mp heF)
    by_cases hv : label v.val = none
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v.val,mem_filter.mpr ⟨mem_univ _,hv⟩,
        mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heF,by simp⟩⟩)
    · apply mem_union_left
      by_cases hSame : label v.val = label w
      · let x : ↥E := ⟨v.val,mem_filter.mpr ⟨v.property,hv⟩⟩
        have hChosen : clusterFinalAssignment Z label chosen v = chosen x := by
          simp only [clusterFinalAssignment,dite_eq_left hv,x]
        exact mem_union_left _ (mem_edgeFinset.mpr
          ((mem_edgeSet (G := R ⊓ F)).mpr
            ⟨⟨hFG hvw,Or.inl ⟨x,rfl,i,hChosen ▸ hi,hw,hSame.trans (hGroup i w hw)⟩⟩,hvw⟩))
      · have hw' : label w ≠ none := by rw [hGroup i w hw]; simp
        exact mem_union_right _ (mem_edgeFinset.mpr
          ((mem_edgeSet (G := clusterIntergraph F label)).mpr ⟨hvw,hv,hw',hSame⟩))
  have hPhase : (R ⊓ F).edgeFinset.card ≤ d * c₁ := cluster_completed_phase_loss R F d c₁ M hCover hLoss
  have hMarked : T.card ≤ t₀ * k₀ := calc
    _ ≤ ∑ v ∈ univ.filter (fun v => label v = none), (F.incidenceFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ univ.filter (fun v => label v = none), k₀ :=
      sum_le_sum (fun v _ => (card_incidenceFinset_eq_degree F v).trans_le (hDegree v))
    _ = (univ.filter (fun v => label v = none)).card * k₀ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hMark
  calc
    _ ≤ ((R ⊓ F).edgeFinset ∪ B ∪ T).card := card_le_card hCover'
    _ ≤ ((R ⊓ F).edgeFinset.card + B.card) + T.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ k₀ * c₁ + 6 * k₀ + t₀ * k₀ := Nat.add_le_add
      (Nat.add_le_add (hPhase.trans (Nat.mul_le_mul_right _ hPalette)) hInter) hMarked
    _ = (c₁ + 6 + t₀) * k₀ := by ring
    _ ≤ (c₁ + 6 + t₀) * (256 * h) := Nat.mul_le_mul_left _ hReserve
    _ = _ := by ring

end OverfullWork.ChenShan
