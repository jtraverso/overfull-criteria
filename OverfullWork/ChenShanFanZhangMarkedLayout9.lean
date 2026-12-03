module

public import OverfullWork.ChenShanFanZhangMaskCoverage
public import OverfullWork.ChenShanFanZhangLayoutTable
import OverfullWork.ChenShanFanZhangMarkedEvaluator
import all Init.Data.List.Sort.Basic
import all Mathlib.Data.Nat.BinaryRec

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

attribute [local cbv_eval] legalAway_eq_fast

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 15000000

namespace Layout9

private def P : Endpoints := layoutFromCounts 3 2 1 2 1 2

private def circuits : List CircuitMask :=
  [
    ⟨1536, 12, 2⟩, ⟨192, 6, 2⟩, ⟨24, 5, 2⟩, ⟨6, 3, 2⟩,
    ⟨5, 3, 2⟩, ⟨3, 3, 2⟩, ⟨1408, 14, 3⟩, ⟨896, 14, 3⟩,
    ⟨1344, 14, 3⟩, ⟨832, 14, 3⟩, ⟨1072, 13, 3⟩, ⟨560, 13, 3⟩,
    ⟨1064, 13, 3⟩, ⟨552, 13, 3⟩, ⟨292, 11, 3⟩, ⟨148, 7, 3⟩,
    ⟨84, 7, 3⟩, ⟨140, 7, 3⟩, ⟨76, 7, 3⟩, ⟨290, 11, 3⟩,
    ⟨146, 7, 3⟩, ⟨82, 7, 3⟩, ⟨138, 7, 3⟩, ⟨74, 7, 3⟩,
    ⟨289, 11, 3⟩, ⟨145, 7, 3⟩, ⟨81, 7, 3⟩, ⟨137, 7, 3⟩,
    ⟨73, 7, 3⟩, ⟨432, 15, 4⟩, ⟨368, 15, 4⟩, ⟨424, 15, 4⟩,
    ⟨360, 15, 4⟩, ⟨1188, 15, 4⟩, ⟨676, 15, 4⟩, ⟨1124, 15, 4⟩,
    ⟨612, 15, 4⟩, ⟨1300, 15, 4⟩, ⟨788, 15, 4⟩, ⟨1292, 15, 4⟩,
    ⟨780, 15, 4⟩, ⟨1186, 15, 4⟩, ⟨674, 15, 4⟩, ⟨1122, 15, 4⟩,
    ⟨610, 15, 4⟩, ⟨1298, 15, 4⟩, ⟨786, 15, 4⟩, ⟨1290, 15, 4⟩,
    ⟨778, 15, 4⟩, ⟨1185, 15, 4⟩, ⟨673, 15, 4⟩, ⟨1121, 15, 4⟩,
    ⟨609, 15, 4⟩, ⟨1297, 15, 4⟩, ⟨785, 15, 4⟩, ⟨1289, 15, 4⟩,
    ⟨777, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨1072, 6, 777, 192⟩, ⟨1072, 5, 778, 192⟩, ⟨1072, 3, 780, 192⟩, ⟨560, 6, 1289, 192⟩,
    ⟨560, 5, 1290, 192⟩, ⟨560, 3, 1292, 192⟩, ⟨1064, 6, 785, 192⟩, ⟨1064, 5, 786, 192⟩,
    ⟨1064, 3, 788, 192⟩, ⟨552, 6, 1297, 192⟩, ⟨552, 5, 1298, 192⟩, ⟨552, 3, 1300, 192⟩], [
    ⟨1408, 6, 609, 24⟩, ⟨1408, 5, 610, 24⟩, ⟨1408, 3, 612, 24⟩, ⟨896, 6, 1121, 24⟩,
    ⟨896, 5, 1122, 24⟩, ⟨896, 3, 1124, 24⟩, ⟨1344, 6, 673, 24⟩, ⟨1344, 5, 674, 24⟩,
    ⟨1344, 3, 676, 24⟩, ⟨832, 6, 1185, 24⟩, ⟨832, 5, 1186, 24⟩, ⟨832, 3, 1188, 24⟩], [
    ⟨1408, 24, 612, 3⟩, ⟨1408, 24, 610, 5⟩, ⟨1408, 24, 609, 6⟩, ⟨896, 24, 1124, 3⟩,
    ⟨896, 24, 1122, 5⟩, ⟨896, 24, 1121, 6⟩, ⟨1344, 24, 676, 3⟩, ⟨1344, 24, 674, 5⟩,
    ⟨1344, 24, 673, 6⟩, ⟨832, 24, 1188, 3⟩, ⟨832, 24, 1186, 5⟩, ⟨832, 24, 1185, 6⟩,
    ⟨1072, 192, 780, 3⟩, ⟨1072, 192, 778, 5⟩, ⟨1072, 192, 777, 6⟩, ⟨560, 192, 1292, 3⟩,
    ⟨560, 192, 1290, 5⟩, ⟨560, 192, 1289, 6⟩, ⟨1064, 192, 788, 3⟩, ⟨1064, 192, 786, 5⟩,
    ⟨1064, 192, 785, 6⟩, ⟨552, 192, 1300, 3⟩, ⟨552, 192, 1298, 5⟩, ⟨552, 192, 1297, 6⟩,
    ⟨148, 1536, 360, 3⟩, ⟨84, 1536, 424, 3⟩, ⟨140, 1536, 368, 3⟩, ⟨76, 1536, 432, 3⟩,
    ⟨146, 1536, 360, 5⟩, ⟨82, 1536, 424, 5⟩, ⟨138, 1536, 368, 5⟩, ⟨74, 1536, 432, 5⟩,
    ⟨145, 1536, 360, 6⟩, ⟨81, 1536, 424, 6⟩, ⟨137, 1536, 368, 6⟩, ⟨73, 1536, 432, 6⟩], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 2047 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 2047 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 2047 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 2047 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[56, 52, 44, 50, 42, 49, 41], [448, 388, 324, 386, 322, 385, 321], [1664, 1600, 1216, 704, 1552, 208, 1544, 200, 1048, 536, 152, 88], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  [(⟨14, by decide_cbv⟩, ⟨4, by decide_cbv⟩), (⟨19, by decide_cbv⟩, ⟨4, by decide_cbv⟩), (⟨21, by decide_cbv⟩, ⟨4, by decide_cbv⟩)]

private def localKeys : List Profile :=
  [
    [⟨0,1,false,false⟩, ⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,true⟩, ⟨0,2,true,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,true⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,true,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩, ⟨2,3,true,false⟩, ⟨2,3,true,false⟩]]

private theorem localKeys_eq :
    keys.map (fun (i,j) => catalogueKeyAt i j) = localKeys := by cbv

private theorem localKeys_sound : ∀ p ∈ localKeys, p ∈ catalogueKeys := by
  rw [← localKeys_eq]
  intro p hp
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hp
  exact catalogueKeyAt_mem i j

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => localKeys.any (fun q => decide (p = q)))

private theorem option_56 : check 56 = true := by decide_cbv

private theorem option_52 : check 52 = true := by decide_cbv

private theorem option_44 : check 44 = true := by decide_cbv

private theorem option_50 : check 50 = true := by decide_cbv

private theorem option_42 : check 42 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_41 : check 41 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 2 1 2 1 2), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq,options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check localKeys _ localKeys_sound
  change check a = true
  change a ∈ [56, 52, 44, 50, 42, 49, 41] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_56
  · exact option_52
  · exact option_44
  · exact option_50
  · exact option_42
  · exact option_49
  · exact option_41

end Layout9

end OverfullWork.ChenShan.ThreeClassCertificate
