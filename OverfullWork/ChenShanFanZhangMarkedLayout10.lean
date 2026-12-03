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

namespace Layout10

private def P : Endpoints := layoutFromCounts 3 2 1 1 2 1

private def circuits : List CircuitMask :=
  [
    ⟨384, 10, 2⟩, ⟨24, 5, 2⟩, ⟨6, 3, 2⟩, ⟨5, 3, 2⟩,
    ⟨3, 3, 2⟩, ⟨832, 14, 3⟩, ⟨704, 14, 3⟩, ⟨560, 13, 3⟩,
    ⟨552, 13, 3⟩, ⟨292, 11, 3⟩, ⟨164, 11, 3⟩, ⟨84, 7, 3⟩,
    ⟨76, 7, 3⟩, ⟨290, 11, 3⟩, ⟨162, 11, 3⟩, ⟨82, 7, 3⟩,
    ⟨74, 7, 3⟩, ⟨289, 11, 3⟩, ⟨161, 11, 3⟩, ⟨81, 7, 3⟩,
    ⟨73, 7, 3⟩, ⟨368, 15, 4⟩, ⟨240, 15, 4⟩, ⟨360, 15, 4⟩,
    ⟨232, 15, 4⟩, ⟨612, 15, 4⟩, ⟨788, 15, 4⟩, ⟨660, 15, 4⟩,
    ⟨780, 15, 4⟩, ⟨652, 15, 4⟩, ⟨610, 15, 4⟩, ⟨786, 15, 4⟩,
    ⟨658, 15, 4⟩, ⟨778, 15, 4⟩, ⟨650, 15, 4⟩, ⟨609, 15, 4⟩,
    ⟨785, 15, 4⟩, ⟨657, 15, 4⟩, ⟨777, 15, 4⟩, ⟨649, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨24, 6, 609, 384⟩, ⟨24, 5, 610, 384⟩, ⟨24, 3, 612, 384⟩, ⟨6, 24, 609, 384⟩,
    ⟨5, 24, 610, 384⟩, ⟨3, 24, 612, 384⟩, ⟨560, 6, 73, 384⟩, ⟨560, 5, 74, 384⟩,
    ⟨560, 3, 76, 384⟩, ⟨552, 6, 81, 384⟩, ⟨552, 5, 82, 384⟩, ⟨552, 3, 84, 384⟩], [
    ⟨384, 6, 609, 24⟩, ⟨384, 5, 610, 24⟩, ⟨384, 3, 612, 24⟩, ⟨6, 384, 609, 24⟩,
    ⟨5, 384, 610, 24⟩, ⟨3, 384, 612, 24⟩, ⟨832, 6, 161, 24⟩, ⟨832, 5, 162, 24⟩,
    ⟨832, 3, 164, 24⟩, ⟨704, 6, 289, 24⟩, ⟨704, 5, 290, 24⟩, ⟨704, 3, 292, 24⟩], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 1023 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 1023 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 1023 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 1023 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[56, 52, 44, 28, 50, 42, 26, 38, 49, 41, 25, 37, 35, 7], [448, 388, 324, 196, 386, 322, 194, 70, 385, 321, 193, 69, 67, 7], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  [(⟨18, by decide_cbv⟩, ⟨4, by decide_cbv⟩)]

private def localKeys : List Profile :=
  [
    [⟨0,1,false,false⟩, ⟨0,1,false,true⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,true,false⟩, ⟨1,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩]]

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

private theorem option_28 : check 28 = true := by decide_cbv

private theorem option_50 : check 50 = true := by decide_cbv

private theorem option_42 : check 42 = true := by decide_cbv

private theorem option_26 : check 26 = true := by decide_cbv

private theorem option_38 : check 38 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_41 : check 41 = true := by decide_cbv

private theorem option_25 : check 25 = true := by decide_cbv

private theorem option_37 : check 37 = true := by decide_cbv

private theorem option_35 : check 35 = true := by decide_cbv

private theorem option_7 : check 7 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 2 1 1 2 1), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq,options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check localKeys _ localKeys_sound
  change check a = true
  change a ∈ [56, 52, 44, 28, 50, 42, 26, 38, 49, 41, 25, 37, 35, 7] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_56
  · exact option_52
  · exact option_44
  · exact option_28
  · exact option_50
  · exact option_42
  · exact option_26
  · exact option_38
  · exact option_49
  · exact option_41
  · exact option_25
  · exact option_37
  · exact option_35
  · exact option_7

end Layout10

end OverfullWork.ChenShan.ThreeClassCertificate
