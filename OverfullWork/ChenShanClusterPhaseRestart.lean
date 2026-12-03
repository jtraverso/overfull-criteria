module

public import OverfullWork.ChenShanClusterAdaptivePhaseRun
public import OverfullWork.KLOSExpansionStability
public import OverfullWork.ChenShanOrdinaryCoreReduction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

variable {V I : Type*} [Fintype V]

/-- Transport robust expansion between two induced cores whose
vertex sets differ by at most the allowed edit budget. -/
theorem cluster_edited_core_expansion (G : SimpleGraph V) (U W : Finset V)
    (ν τ e : ℝ) (hν : 0 ≤ ν) (hνOne : ν ≤ 1) (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hExp : ExpandsInside (G.induce (U : Set V)) ν τ univ)
    (hEdit : ((U \ W).card : ℝ) + ((W \ U).card : ℝ) ≤ e)
    (hWindow : 4 * e ≤ τ * (U.card : ℝ)) (hSurplus : 8 * e ≤ ν * (U.card : ℝ)) :
    ExpandsInside (G.induce (W : Set V)) (ν / 2) (2 * τ) univ := by
  let eU : ↥U ↪ V := Function.Embedding.subtype _
  let eW : ↥W ↪ V := Function.Embedding.subtype _
  have hMap (T : Finset V) :
      (univ : Finset ↥T).map (Function.Embedding.subtype (fun v => v ∈ T)) = T := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,_,rfl⟩ := mem_map.mp hv
      exact w.property
    · intro hv
      exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩
  have hOld := expandsInside_induced_image (G.induce (U : Set V)) G eU (fun _ _ => Iff.rfl) hExp
  rw [show univ.map eU = U from hMap U] at hOld
  have hNew := expandsInside_of_small_edit G U W ν τ e hν hνOne hτ hτHalf
    hOld hEdit hWindow hSurplus
  apply expandsInside_of_induced_map (G.induce (W : Set V)) G eW (fun _ _ => Iff.rfl)
  rwa [show univ.map eW = W from hMap W]

/-- A cut refinement may shrink the core by one vertex. Transport
the robust expansion of the old induced graph to the smaller core. -/
theorem cluster_trimmed_core_expansion (G : SimpleGraph V) (U W : Finset V)
    (hSub : W ⊆ U) (hDrop : (U \ W).card ≤ 1)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hνOne : ν ≤ 1) (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hExp : ExpandsInside (G.induce (U : Set V)) ν τ univ)
    (hWindow : 4 ≤ τ * (U.card : ℝ)) (hSurplus : 8 ≤ ν * (U.card : ℝ)) :
    ExpandsInside (G.induce (W : Set V)) (ν / 2) (2 * τ) univ := by
  apply cluster_edited_core_expansion G U W ν τ 1 hν hνOne hτ hτHalf hExp
  · rw [sdiff_eq_empty_iff_subset.mpr hSub,card_empty,Nat.cast_zero,add_zero]
    exact_mod_cast hDrop
  · simpa using hWindow
  · simpa using hSurplus

/-- In a refinement, a surviving vertex can acquire at most one
new exterior neighbour for each vertex trimmed out of its core. -/
theorem cluster_trimmed_core_exterior_degree (G : SimpleGraph V) (U W : Finset V) (v : V) :
    (G.neighborFinset v \ W).card ≤ (G.neighborFinset v \ U).card + (U \ W).card := by
  have hSub : G.neighborFinset v \ W ⊆ (G.neighborFinset v \ U) ∪ (U \ W) := by
    intro w hw
    obtain ⟨hn,hw⟩ := mem_sdiff.mp hw
    by_cases hwu : w ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hwu,hw⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,hwu⟩)
  exact (card_le_card hSub).trans (card_union_le _ _)

set_option maxHeartbeats 1200000 in
/-- Initialise fresh reserve systems on the current cores.
The empty histories satisfy the phase invariant with the current
exterior degree as their omission budget. -/
theorem exists_cluster_phase_restart (α γ ν τ σ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) (hσ : 0 < σ) :
    ∃ (ε ν' : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < ν' ∧ ν' ≤ σ ∧
      ∀ {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V) (U : I → Finset V)
        (h q a : ℕ),
      (∀ v, G.degree v = h) →
      (∀ i, n₀ ≤ Fintype.card ↥(U i)) →
      (∀ i, α * Fintype.card ↥(U i) ≤ (h : ℝ)) →
      (∀ i, (q : ℝ) ≤ (h : ℝ) - γ * Fintype.card ↥(U i)) →
      (∀ i, (a : ℝ) ≤ ε * Fintype.card ↥(U i)) →
      (∀ i (v : ↥(U i)), (G.neighborFinset v.val \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G.induce (U i : Set V)) ν τ univ) →
      ∃ R : ∀ i, SimpleGraph ↥(U i),
        ∃ P : ∀ i, OrdinaryReservePrefixSystem (G.induce (U i : Set V)) (R i) ε ν' σ q,
          ClusterAdaptivePhaseState U (fun i => G.induce (U i : Set V)) R ε ν' σ q 0 a P G := by
  obtain ⟨ε,ν',n₀,hε,hν',hν'σ,hSystem⟩ := exists_ordinary_prefix_system α γ ν τ σ hα hαOne hγ hν hντ hτ hσ
  refine ⟨ε,ν',n₀,hε,hν',hν'σ,?_⟩
  intro V I _ _ G U h q a hDegree hOrder hDense hQ hError hExterior hExp
  let H (i : I) := G.induce (U i : Set V)
  have hClose (i : I) (v : ↥(U i)) : |((H i).degree v : ℝ) - h| ≤ ε * Fintype.card ↥(U i) := by
    have hParts := cluster_core_degree_add_exterior G (U i) v
    rw [hDegree v.val] at hParts
    have hPartsR : ((H i).degree v : ℝ) + ((G.neighborFinset v.val \ U i).card : ℝ) = h := by
      exact_mod_cast hParts
    have hBound : ((G.neighborFinset v.val \ U i).card : ℝ) ≤ a := by exact_mod_cast hExterior i v
    have hNonneg : 0 ≤ ((G.neighborFinset v.val \ U i).card : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith only [hPartsR,hBound,hError i,hNonneg]
  have hLocal (i : I) : ∃ R : SimpleGraph ↥(U i), Nonempty (OrdinaryReservePrefixSystem (H i) R ε ν' σ q) := by
    apply hSystem (H i) h q (hOrder i) (hDense i) (hQ i) (hClose i)
    convert hExp i using 1
  choose R hR using hLocal
  let P (i : I) := Classical.choice (hR i)
  refine ⟨R,P,fun i => OrdinaryMatchingHistory.empty (H i),fun i => (P i).start,?_,?_⟩
  · intro i x y hxy
    change 0 < (if s(x.val,y.val) ∈ G.edgeSet then 1 else 0)
    have he := (mem_edgeSet (G := G)).mpr (show G.Adj x.val y.val from hxy.1)
    simp [he]
  · intro i v
    simpa using hExterior i v

end OverfullWork.ChenShan
