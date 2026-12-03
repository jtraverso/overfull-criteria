module

public import OverfullWork.ChenShanFanZhangMaskCoverage
import all Init.Data.List.Sort.Basic
import all Mathlib.Data.Nat.BinaryRec

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

/-- An eleven-copy layout with two possible discharge vertices. -/
def elevenCopyLayout : Endpoints :=
  [(0,1),(0,1),(0,2),(0,2),(0,2),(0,3),(1,3),(1,3),(2,3),(2,3),(2,3)]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 15000000

private def circuits : List CircuitMask :=
  [
    ⟨1536, 12, 2⟩,
    ⟨1280, 12, 2⟩,
    ⟨768, 12, 2⟩,
    ⟨192, 10, 2⟩,
    ⟨24, 5, 2⟩,
    ⟨20, 5, 2⟩,
    ⟨12, 5, 2⟩,
    ⟨3, 3, 2⟩,
    ⟨1072, 13, 3⟩,
    ⟨560, 13, 3⟩,
    ⟨304, 13, 3⟩,
    ⟨1064, 13, 3⟩,
    ⟨552, 13, 3⟩,
    ⟨296, 13, 3⟩,
    ⟨1060, 13, 3⟩,
    ⟨548, 13, 3⟩,
    ⟨292, 13, 3⟩,
    ⟨162, 11, 3⟩,
    ⟨98, 11, 3⟩,
    ⟨161, 11, 3⟩,
    ⟨97, 11, 3⟩,
    ⟨1170, 15, 4⟩,
    ⟨658, 15, 4⟩,
    ⟨402, 15, 4⟩,
    ⟨1106, 15, 4⟩,
    ⟨594, 15, 4⟩,
    ⟨338, 15, 4⟩,
    ⟨1162, 15, 4⟩,
    ⟨650, 15, 4⟩,
    ⟨394, 15, 4⟩,
    ⟨1098, 15, 4⟩,
    ⟨586, 15, 4⟩,
    ⟨330, 15, 4⟩,
    ⟨1158, 15, 4⟩,
    ⟨646, 15, 4⟩,
    ⟨390, 15, 4⟩,
    ⟨1094, 15, 4⟩,
    ⟨582, 15, 4⟩,
    ⟨326, 15, 4⟩,
    ⟨1169, 15, 4⟩,
    ⟨657, 15, 4⟩,
    ⟨401, 15, 4⟩,
    ⟨1105, 15, 4⟩,
    ⟨593, 15, 4⟩,
    ⟨337, 15, 4⟩,
    ⟨1161, 15, 4⟩,
    ⟨649, 15, 4⟩,
    ⟨393, 15, 4⟩,
    ⟨1097, 15, 4⟩,
    ⟨585, 15, 4⟩,
    ⟨329, 15, 4⟩,
    ⟨1157, 15, 4⟩,
    ⟨645, 15, 4⟩,
    ⟨389, 15, 4⟩,
    ⟨1093, 15, 4⟩,
    ⟨581, 15, 4⟩,
    ⟨325, 15, 4⟩]

private theorem circuits_eq : scanCircuits elevenCopyLayout = circuits := by cbv

private def shapes : Fin 4 → List DischargeMask :=
  ![[
    ⟨162, 24, 1093, 768⟩,
    ⟨162, 24, 581, 1280⟩,
    ⟨162, 24, 325, 1536⟩,
    ⟨162, 20, 1097, 768⟩,
    ⟨162, 20, 585, 1280⟩,
    ⟨162, 20, 329, 1536⟩,
    ⟨162, 12, 1105, 768⟩,
    ⟨162, 12, 593, 1280⟩,
    ⟨162, 12, 337, 1536⟩,
    ⟨98, 24, 1157, 768⟩,
    ⟨98, 24, 645, 1280⟩,
    ⟨98, 24, 389, 1536⟩,
    ⟨98, 20, 1161, 768⟩,
    ⟨98, 20, 649, 1280⟩,
    ⟨98, 20, 393, 1536⟩,
    ⟨98, 12, 1169, 768⟩,
    ⟨98, 12, 657, 1280⟩,
    ⟨98, 12, 401, 1536⟩,
    ⟨161, 24, 1094, 768⟩,
    ⟨161, 24, 582, 1280⟩,
    ⟨161, 24, 326, 1536⟩,
    ⟨161, 20, 1098, 768⟩,
    ⟨161, 20, 586, 1280⟩,
    ⟨161, 20, 330, 1536⟩,
    ⟨161, 12, 1106, 768⟩,
    ⟨161, 12, 594, 1280⟩,
    ⟨161, 12, 338, 1536⟩,
    ⟨97, 24, 1158, 768⟩,
    ⟨97, 24, 646, 1280⟩,
    ⟨97, 24, 390, 1536⟩,
    ⟨97, 20, 1162, 768⟩,
    ⟨97, 20, 650, 1280⟩,
    ⟨97, 20, 394, 1536⟩,
    ⟨97, 12, 1170, 768⟩,
    ⟨97, 12, 658, 1280⟩,
    ⟨97, 12, 402, 1536⟩], [], [], [
    ⟨162, 1536, 337, 12⟩,
    ⟨162, 1536, 329, 20⟩,
    ⟨162, 1536, 325, 24⟩,
    ⟨162, 1280, 593, 12⟩,
    ⟨162, 1280, 585, 20⟩,
    ⟨162, 1280, 581, 24⟩,
    ⟨162, 768, 1105, 12⟩,
    ⟨162, 768, 1097, 20⟩,
    ⟨162, 768, 1093, 24⟩,
    ⟨98, 1536, 401, 12⟩,
    ⟨98, 1536, 393, 20⟩,
    ⟨98, 1536, 389, 24⟩,
    ⟨98, 1280, 657, 12⟩,
    ⟨98, 1280, 649, 20⟩,
    ⟨98, 1280, 645, 24⟩,
    ⟨98, 768, 1169, 12⟩,
    ⟨98, 768, 1161, 20⟩,
    ⟨98, 768, 1157, 24⟩,
    ⟨161, 1536, 338, 12⟩,
    ⟨161, 1536, 330, 20⟩,
    ⟨161, 1536, 326, 24⟩,
    ⟨161, 1280, 594, 12⟩,
    ⟨161, 1280, 586, 20⟩,
    ⟨161, 1280, 582, 24⟩,
    ⟨161, 768, 1106, 12⟩,
    ⟨161, 768, 1098, 20⟩,
    ⟨161, 768, 1094, 24⟩,
    ⟨97, 1536, 402, 12⟩,
    ⟨97, 1536, 394, 20⟩,
    ⟨97, 1536, 390, 24⟩,
    ⟨97, 1280, 658, 12⟩,
    ⟨97, 1280, 650, 20⟩,
    ⟨97, 1280, 646, 24⟩,
    ⟨97, 768, 1170, 12⟩,
    ⟨97, 768, 1162, 20⟩,
    ⟨97, 768, 1158, 24⟩]]

private theorem shapes_0 : scanShapes elevenCopyLayout 0 = shapes 0 := by
  change dischargeMasks (scanCircuits elevenCopyLayout)
    ((scanCircuits elevenCopyLayout).filter (fun C => C.length == 2)) 2047 0 = shapes 0
  rw [circuits_eq]
  cbv

private theorem shapes_1 : scanShapes elevenCopyLayout 1 = shapes 1 := by
  change dischargeMasks (scanCircuits elevenCopyLayout)
    ((scanCircuits elevenCopyLayout).filter (fun C => C.length == 2)) 2047 1 = shapes 1
  rw [circuits_eq]
  cbv

private theorem shapes_2 : scanShapes elevenCopyLayout 2 = shapes 2 := by
  change dischargeMasks (scanCircuits elevenCopyLayout)
    ((scanCircuits elevenCopyLayout).filter (fun C => C.length == 2)) 2047 2 = shapes 2
  rw [circuits_eq]
  cbv

private theorem shapes_3 : scanShapes elevenCopyLayout 3 = shapes 3 := by
  change dischargeMasks (scanCircuits elevenCopyLayout)
    ((scanCircuits elevenCopyLayout).filter (fun C => C.length == 2)) 2047 3 = shapes 3
  rw [circuits_eq]
  cbv

private theorem shapes_eq : scanShapes elevenCopyLayout = shapes := by
  funext v
  fin_cases v
  · exact shapes_0
  · exact shapes_1
  · exact shapes_2
  · exact shapes_3

private def options : Fin 4 → List ℕ := ![[50, 42, 38, 49, 41, 37, 35], [], [], [1184, 672, 416, 1120, 608, 352, 224]]

private theorem options_eq : scanOptions elevenCopyLayout shapes = options := by
  funext v
  fin_cases v <;> decide_cbv

private def witness : Fin catalogue.length := ⟨11,by decide_cbv⟩

private def permutation : Fin vertexPermutations.length := ⟨5,by decide_cbv⟩

private def keys : List Profile := [catalogueKeyAt witness permutation]

private theorem keys_sound : ∀ p ∈ keys, p ∈ catalogueKeys := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact catalogueKeyAt_mem witness permutation

private def checkRoot (a : ℕ) : Bool :=
  (candidatesWithRootMark elevenCopyLayout shapes options a).all
    (fun p => keys.any (fun q => decide (p = q)))

private theorem root_50 : checkRoot 50 = true := by decide_cbv

private theorem root_42 : checkRoot 42 = true := by decide_cbv

private theorem root_38 : checkRoot 38 = true := by decide_cbv

private theorem root_49 : checkRoot 49 = true := by decide_cbv

private theorem root_41 : checkRoot 41 = true := by decide_cbv

private theorem root_37 : checkRoot 37 = true := by decide_cbv

private theorem root_35 : checkRoot 35 = true := by decide_cbv

/-- Every surviving marking of this layout has the same catalogue
witness, up to the ordering of its copies. -/
theorem elevenCopyLayout_candidates_mem_catalogueKeys :
    ∀ p ∈ candidatesOn elevenCopyLayout, p ∈ catalogueKeys := by
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq, options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check keys _ keys_sound
  change checkRoot a = true
  change a ∈ [50,42,38,49,41,37,35] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_50
  · exact root_42
  · exact root_38
  · exact root_49
  · exact root_41
  · exact root_37
  · exact root_35

end OverfullWork.ChenShan.ThreeClassCertificate
