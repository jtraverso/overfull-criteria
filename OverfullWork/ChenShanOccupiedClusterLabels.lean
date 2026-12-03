module

public import OverfullWork.ChenShanClusterPhaseColouring

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I J : Type*} [Fintype I]

/-- Use only the labels attained by some core. This provides the
finite group index required by Lemma 5.23 after any refinement. -/
noncomputable def reindexOccupiedCluster (index : I → J) (j : Option J) :
    Option ↥(univ.image index) :=
  j.bind (fun a => if ha : a ∈ univ.image index then some ⟨a,ha⟩ else none)

theorem occupied_cluster_label_count (index : I → J) :
    Fintype.card ↥(univ.image index) ≤ Fintype.card I := by
  rw [Fintype.card_coe]
  exact card_image_le.trans_eq card_univ

theorem reindex_occupied_cluster_some (index : I → J) (i : I) :
    reindexOccupiedCluster index (some (index i)) =
      some ⟨index i,mem_image_of_mem index (mem_univ i)⟩ := by
  simp [reindexOccupiedCluster]

theorem reindex_occupied_cluster_map (index : I → J) (j : Option J)
    (hOcc : ∀ a, j = some a → a ∈ univ.image index) :
    (reindexOccupiedCluster index j).map Subtype.val = j := by
  cases j with
  | none => rfl
  | some a => simp only [reindexOccupiedCluster,Option.bind_some,dite_eq_left (hOcc a rfl),Option.map_some]

theorem reindex_occupied_cluster_eq_iff (index : I → J) (label : V → Option J)
    (hOcc : ∀ v, label v ≠ none → ∃ i, label v = some (index i)) (x y : V) :
    reindexOccupiedCluster index (label x) = reindexOccupiedCluster index (label y) ↔ label x = label y := by
  have hMap (v : V) : (reindexOccupiedCluster index (label v)).map Subtype.val = label v := by
    apply reindex_occupied_cluster_map
    intro a ha
    obtain ⟨i,hi⟩ := hOcc v (by simp [ha])
    have he : a = index i := Option.some.inj (ha.symm.trans hi)
    rw [he]
    exact mem_image_of_mem index (mem_univ i)
  exact ⟨fun h => by
    have hh := congrArg (Option.map Subtype.val) h
    rwa [hMap,hMap] at hh,
    congrArg (reindexOccupiedCluster index)⟩

theorem reindex_occupied_cluster_none_iff (index : I → J) (label : V → Option J)
    (hOcc : ∀ v, label v ≠ none → ∃ i, label v = some (index i)) (v : V) :
    reindexOccupiedCluster index (label v) = none ↔ label v = none := by
  by_cases hv : label v = none
  · simp [hv,reindexOccupiedCluster]
  · obtain ⟨i,hi⟩ := hOcc v hv
    simp [hi,reindex_occupied_cluster_some]

end OverfullWork.ChenShan
