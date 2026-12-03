module

public import OverfullWork.ChenShanFanZhangCatalogueScan
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

/-- Expand the copy counts of the six unordered pairs of four named vertices. -/
def layoutFromCounts (a b c d e f : ℕ) : Endpoints :=
  List.replicate a (0,1) ++ List.replicate b (0,2) ++ List.replicate c (0,3) ++
    List.replicate d (1,2) ++ List.replicate e (1,3) ++ List.replicate f (2,3)

/-- The endpoint table in multiplicity coordinates. -/
def layoutTable : List Endpoints :=
  ([
    ⟨4, 2, 0, 2, 0, 0⟩,
    ⟨4, 2, 0, 0, 2, 0⟩,
    ⟨2, 4, 0, 2, 0, 0⟩,
    ⟨2, 4, 0, 0, 0, 2⟩,
    ⟨3, 3, 0, 3, 0, 0⟩,
    ⟨3, 3, 0, 1, 2, 0⟩,
    ⟨3, 3, 0, 1, 0, 2⟩,
    ⟨3, 2, 1, 2, 1, 0⟩,
    ⟨3, 2, 1, 0, 3, 0⟩,
    ⟨2, 3, 1, 2, 0, 1⟩,
    ⟨2, 3, 1, 0, 0, 3⟩,
    ⟨3, 2, 1, 3, 0, 1⟩,
    ⟨3, 2, 1, 1, 2, 1⟩,
    ⟨3, 2, 1, 1, 0, 3⟩,
    ⟨3, 3, 0, 2, 1, 1⟩,
    ⟨3, 3, 0, 0, 3, 1⟩,
    ⟨3, 3, 0, 0, 1, 3⟩,
    ⟨2, 3, 1, 3, 1, 0⟩,
    ⟨2, 3, 1, 1, 3, 0⟩,
    ⟨2, 3, 1, 1, 1, 2⟩,
    ⟨4, 0, 2, 2, 0, 0⟩,
    ⟨4, 0, 2, 0, 2, 0⟩,
    ⟨2, 0, 4, 0, 2, 0⟩,
    ⟨2, 0, 4, 0, 0, 2⟩,
    ⟨3, 1, 2, 3, 0, 0⟩,
    ⟨3, 1, 2, 1, 2, 0⟩,
    ⟨3, 0, 3, 2, 1, 0⟩,
    ⟨3, 0, 3, 0, 3, 0⟩,
    ⟨3, 0, 3, 0, 1, 2⟩,
    ⟨2, 1, 3, 0, 2, 1⟩,
    ⟨2, 1, 3, 0, 0, 3⟩,
    ⟨3, 0, 3, 3, 0, 1⟩,
    ⟨3, 0, 3, 1, 2, 1⟩,
    ⟨3, 0, 3, 1, 0, 3⟩,
    ⟨3, 1, 2, 2, 1, 1⟩,
    ⟨3, 1, 2, 0, 3, 1⟩,
    ⟨3, 1, 2, 0, 1, 3⟩,
    ⟨2, 1, 3, 3, 1, 0⟩,
    ⟨2, 1, 3, 1, 3, 0⟩,
    ⟨2, 1, 3, 1, 1, 2⟩,
    ⟨0, 4, 2, 2, 0, 0⟩,
    ⟨0, 4, 2, 0, 0, 2⟩,
    ⟨0, 2, 4, 0, 2, 0⟩,
    ⟨0, 2, 4, 0, 0, 2⟩,
    ⟨1, 3, 2, 3, 0, 0⟩,
    ⟨1, 3, 2, 1, 0, 2⟩,
    ⟨1, 2, 3, 0, 3, 0⟩,
    ⟨1, 2, 3, 0, 1, 2⟩,
    ⟨0, 3, 3, 2, 0, 1⟩,
    ⟨0, 3, 3, 0, 2, 1⟩,
    ⟨0, 3, 3, 0, 0, 3⟩,
    ⟨1, 2, 3, 3, 0, 1⟩,
    ⟨1, 2, 3, 1, 2, 1⟩,
    ⟨1, 2, 3, 1, 0, 3⟩,
    ⟨1, 3, 2, 2, 1, 1⟩,
    ⟨1, 3, 2, 0, 3, 1⟩,
    ⟨1, 3, 2, 0, 1, 3⟩,
    ⟨0, 3, 3, 3, 1, 0⟩,
    ⟨0, 3, 3, 1, 3, 0⟩,
    ⟨0, 3, 3, 1, 1, 2⟩,
    ⟨1, 1, 4, 1, 2, 0⟩,
    ⟨1, 1, 4, 1, 0, 2⟩,
    ⟨2, 2, 2, 4, 0, 0⟩,
    ⟨2, 2, 2, 2, 2, 0⟩,
    ⟨2, 2, 2, 2, 0, 2⟩,
    ⟨2, 1, 3, 4, 0, 1⟩,
    ⟨2, 1, 3, 2, 2, 1⟩,
    ⟨2, 1, 3, 2, 0, 3⟩,
    ⟨2, 2, 2, 3, 1, 1⟩,
    ⟨2, 2, 2, 1, 3, 1⟩,
    ⟨2, 2, 2, 1, 1, 3⟩,
    ⟨1, 2, 3, 4, 1, 0⟩,
    ⟨1, 2, 3, 2, 3, 0⟩,
    ⟨1, 2, 3, 2, 1, 2⟩,
    ⟨1, 4, 1, 2, 1, 0⟩,
    ⟨1, 4, 1, 0, 1, 2⟩,
    ⟨2, 2, 2, 0, 4, 0⟩,
    ⟨2, 2, 2, 0, 2, 2⟩,
    ⟨2, 3, 1, 2, 2, 1⟩,
    ⟨2, 3, 1, 0, 4, 1⟩,
    ⟨2, 3, 1, 0, 2, 3⟩,
    ⟨1, 3, 2, 3, 2, 0⟩,
    ⟨1, 3, 2, 1, 4, 0⟩,
    ⟨1, 3, 2, 1, 2, 2⟩,
    ⟨4, 1, 1, 2, 0, 1⟩,
    ⟨4, 1, 1, 0, 2, 1⟩,
    ⟨2, 2, 2, 0, 0, 4⟩,
    ⟨3, 1, 2, 3, 0, 2⟩,
    ⟨3, 1, 2, 1, 2, 2⟩,
    ⟨3, 1, 2, 1, 0, 4⟩,
    ⟨3, 2, 1, 2, 1, 2⟩,
    ⟨3, 2, 1, 0, 3, 2⟩,
    ⟨3, 2, 1, 0, 1, 4⟩
    ] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).map
    (fun (a,b,c,d,e,f) => layoutFromCounts a b c d e f)

private def normalizedChunk (S G : List (Fin 4)) : List Endpoints :=
  (((threeClassLayoutsFrom 0 S G).filter boundedLayout).map normalizeEndpoints).eraseDups

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 15000000

private theorem chunk1_1 :
    (normalizedChunk [1] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk1_2 :
    (normalizedChunk [1] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk1_3 :
    (normalizedChunk [1] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk2_1 :
    (normalizedChunk [2] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk2_2 :
    (normalizedChunk [2] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk2_3 :
    (normalizedChunk [2] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk3_1 :
    (normalizedChunk [3] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk3_2 :
    (normalizedChunk [3] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk3_3 :
    (normalizedChunk [3] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk12_1 :
    (normalizedChunk [1, 2] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk12_2 :
    (normalizedChunk [1, 2] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk12_3 :
    (normalizedChunk [1, 2] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk13_1 :
    (normalizedChunk [1, 3] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk13_2 :
    (normalizedChunk [1, 3] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk13_3 :
    (normalizedChunk [1, 3] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk21_1 :
    (normalizedChunk [2, 1] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk21_2 :
    (normalizedChunk [2, 1] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk21_3 :
    (normalizedChunk [2, 1] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk23_1 :
    (normalizedChunk [2, 3] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk23_2 :
    (normalizedChunk [2, 3] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk23_3 :
    (normalizedChunk [2, 3] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk31_1 :
    (normalizedChunk [3, 1] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk31_2 :
    (normalizedChunk [3, 1] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk31_3 :
    (normalizedChunk [3, 1] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk32_1 :
    (normalizedChunk [3, 2] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk32_2 :
    (normalizedChunk [3, 2] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk32_3 :
    (normalizedChunk [3, 2] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk123_1 :
    (normalizedChunk [1, 2, 3] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk123_2 :
    (normalizedChunk [1, 2, 3] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk123_3 :
    (normalizedChunk [1, 2, 3] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk132_1 :
    (normalizedChunk [1, 3, 2] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk132_2 :
    (normalizedChunk [1, 3, 2] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk132_3 :
    (normalizedChunk [1, 3, 2] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk213_1 :
    (normalizedChunk [2, 1, 3] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk213_2 :
    (normalizedChunk [2, 1, 3] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk213_3 :
    (normalizedChunk [2, 1, 3] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk231_1 :
    (normalizedChunk [2, 3, 1] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk231_2 :
    (normalizedChunk [2, 3, 1] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk231_3 :
    (normalizedChunk [2, 3, 1] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk312_1 :
    (normalizedChunk [3, 1, 2] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk312_2 :
    (normalizedChunk [3, 1, 2] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk312_3 :
    (normalizedChunk [3, 1, 2] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk321_1 :
    (normalizedChunk [3, 2, 1] [1]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk321_2 :
    (normalizedChunk [3, 2, 1] [2]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem chunk321_3 :
    (normalizedChunk [3, 2, 1] [3]).all (fun P => decide (P ∈ layoutTable)) = true := by decide_cbv

private theorem rootedWords_zero : rootedCircuitWords 0 = [[1], [2], [3], [1, 2], [1, 3], [2, 1], [2, 3], [3, 1], [3, 2], [1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]] := by decide_cbv

private theorem digonWords_zero : digonWords 0 = [[1], [2], [3]] := by decide_cbv

private theorem checked_chunk (S G : List (Fin 4))
    (hS : S ∈ rootedCircuitWords 0) (hG : G ∈ digonWords 0) :
    (normalizedChunk S G).all (fun P => decide (P ∈ layoutTable)) = true := by
  rw [rootedWords_zero] at hS
  rw [digonWords_zero] at hG
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS hG
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl
  · exact chunk1_1
  · exact chunk1_2
  · exact chunk1_3
  · exact chunk2_1
  · exact chunk2_2
  · exact chunk2_3
  · exact chunk3_1
  · exact chunk3_2
  · exact chunk3_3
  · exact chunk12_1
  · exact chunk12_2
  · exact chunk12_3
  · exact chunk13_1
  · exact chunk13_2
  · exact chunk13_3
  · exact chunk21_1
  · exact chunk21_2
  · exact chunk21_3
  · exact chunk23_1
  · exact chunk23_2
  · exact chunk23_3
  · exact chunk31_1
  · exact chunk31_2
  · exact chunk31_3
  · exact chunk32_1
  · exact chunk32_2
  · exact chunk32_3
  · exact chunk123_1
  · exact chunk123_2
  · exact chunk123_3
  · exact chunk132_1
  · exact chunk132_2
  · exact chunk132_3
  · exact chunk213_1
  · exact chunk213_2
  · exact chunk213_3
  · exact chunk231_1
  · exact chunk231_2
  · exact chunk231_3
  · exact chunk312_1
  · exact chunk312_2
  · exact chunk312_3
  · exact chunk321_1
  · exact chunk321_2
  · exact chunk321_3

/-- Every normalized layout in the exhaustive enumeration is in the
explicit table. Each check fixes the first two circuits of the discharge. -/
theorem mem_layoutTable_of_mem_layoutsForScan {P : Endpoints} (hP : P ∈ layoutsForScan) :
    P ∈ layoutTable := by
  obtain ⟨R,hR,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hP)
  obtain ⟨hR,hBound⟩ := List.mem_filter.mp hR
  simp only [threeClassLayouts, List.bind_eq_flatMap, List.mem_flatMap] at hR
  obtain ⟨S,hS,G,hG,hR⟩ := hR
  have hChunk : normalizeEndpoints R ∈ normalizedChunk S G :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨R,List.mem_filter.mpr ⟨hR,hBound⟩,rfl⟩)
  exact of_decide_eq_true (List.all_eq_true.mp (checked_chunk S G hS hG) _ hChunk)

/-- An exhaustive catalogue check can be split by layout and by the
marked copies at vertex zero. -/
theorem mem_catalogueKeys_of_layoutTable_checks
    (h : ∀ P ∈ layoutTable, ∀ a ∈ scanOptions P (scanShapes P) 0,
      ∀ p ∈ candidatesWithRootMark P (scanShapes P) (scanOptions P (scanShapes P)) a,
        p ∈ catalogueKeys) :
    ∀ p ∈ scanCandidates, p ∈ catalogueKeys := by
  intro p hp
  obtain ⟨P,hP,hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  exact mem_catalogueKeys_of_root_checks P (h P (mem_layoutTable_of_mem_layoutsForScan hP)) p hp

end OverfullWork.ChenShan.ThreeClassCertificate
