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

namespace Layout11

private def P : Endpoints := layoutFromCounts 3 2 1 1 0 3

private def circuits : List CircuitMask :=
  [
    ⟨768, 12, 2⟩, ⟨640, 12, 2⟩, ⟨384, 12, 2⟩, ⟨24, 5, 2⟩,
    ⟨6, 3, 2⟩, ⟨5, 3, 2⟩, ⟨3, 3, 2⟩, ⟨560, 13, 3⟩,
    ⟨304, 13, 3⟩, ⟨176, 13, 3⟩, ⟨552, 13, 3⟩, ⟨296, 13, 3⟩,
    ⟨168, 13, 3⟩, ⟨84, 7, 3⟩, ⟨76, 7, 3⟩, ⟨82, 7, 3⟩,
    ⟨74, 7, 3⟩, ⟨81, 7, 3⟩, ⟨73, 7, 3⟩, ⟨612, 15, 4⟩,
    ⟨356, 15, 4⟩, ⟨228, 15, 4⟩, ⟨610, 15, 4⟩, ⟨354, 15, 4⟩,
    ⟨226, 15, 4⟩, ⟨609, 15, 4⟩, ⟨353, 15, 4⟩, ⟨225, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨24, 6, 609, 384⟩, ⟨24, 6, 353, 640⟩, ⟨24, 6, 225, 768⟩, ⟨24, 5, 610, 384⟩,
    ⟨24, 5, 354, 640⟩, ⟨24, 5, 226, 768⟩, ⟨24, 3, 612, 384⟩, ⟨24, 3, 356, 640⟩,
    ⟨24, 3, 228, 768⟩, ⟨6, 24, 609, 384⟩, ⟨6, 24, 353, 640⟩, ⟨6, 24, 225, 768⟩,
    ⟨5, 24, 610, 384⟩, ⟨5, 24, 354, 640⟩, ⟨5, 24, 226, 768⟩, ⟨3, 24, 612, 384⟩,
    ⟨3, 24, 356, 640⟩, ⟨3, 24, 228, 768⟩, ⟨560, 6, 73, 384⟩, ⟨560, 5, 74, 384⟩,
    ⟨560, 3, 76, 384⟩, ⟨304, 6, 73, 640⟩, ⟨304, 5, 74, 640⟩, ⟨304, 3, 76, 640⟩,
    ⟨176, 6, 73, 768⟩, ⟨176, 5, 74, 768⟩, ⟨176, 3, 76, 768⟩, ⟨552, 6, 81, 384⟩,
    ⟨552, 5, 82, 384⟩, ⟨552, 3, 84, 384⟩, ⟨296, 6, 81, 640⟩, ⟨296, 5, 82, 640⟩,
    ⟨296, 3, 84, 640⟩, ⟨168, 6, 81, 768⟩, ⟨168, 5, 82, 768⟩, ⟨168, 3, 84, 768⟩], [], [
    ⟨768, 24, 228, 3⟩, ⟨768, 24, 226, 5⟩, ⟨768, 24, 225, 6⟩, ⟨640, 24, 356, 3⟩,
    ⟨640, 24, 354, 5⟩, ⟨640, 24, 353, 6⟩, ⟨384, 24, 612, 3⟩, ⟨384, 24, 610, 5⟩,
    ⟨384, 24, 609, 6⟩, ⟨24, 768, 228, 3⟩, ⟨24, 768, 226, 5⟩, ⟨24, 768, 225, 6⟩,
    ⟨24, 640, 356, 3⟩, ⟨24, 640, 354, 5⟩, ⟨24, 640, 353, 6⟩, ⟨24, 384, 612, 3⟩,
    ⟨24, 384, 610, 5⟩, ⟨24, 384, 609, 6⟩, ⟨84, 768, 168, 3⟩, ⟨84, 640, 296, 3⟩,
    ⟨84, 384, 552, 3⟩, ⟨76, 768, 176, 3⟩, ⟨76, 640, 304, 3⟩, ⟨76, 384, 560, 3⟩,
    ⟨82, 768, 168, 5⟩, ⟨82, 640, 296, 5⟩, ⟨82, 384, 552, 5⟩, ⟨74, 768, 176, 5⟩,
    ⟨74, 640, 304, 5⟩, ⟨74, 384, 560, 5⟩, ⟨81, 768, 168, 6⟩, ⟨81, 640, 296, 6⟩,
    ⟨81, 384, 552, 6⟩, ⟨73, 768, 176, 6⟩, ⟨73, 640, 304, 6⟩, ⟨73, 384, 560, 6⟩], []]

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

private def options : Fin 4 → List ℕ := ![[52, 44, 28, 50, 42, 26, 38, 49, 41, 25, 37, 35], [], [832, 704, 448, 592, 336, 208, 584, 328, 200, 536, 280, 152], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  [(⟨15, by decide_cbv⟩, ⟨4, by decide_cbv⟩), (⟨15, by decide_cbv⟩, ⟨12, by decide_cbv⟩), (⟨17, by decide_cbv⟩, ⟨4, by decide_cbv⟩), (⟨22, by decide_cbv⟩, ⟨4, by decide_cbv⟩), (⟨22, by decide_cbv⟩, ⟨12, by decide_cbv⟩)]

private def localKeys : List Profile :=
  [
    [⟨0,1,false,false⟩, ⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,true⟩, ⟨0,2,true,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩, ⟨2,3,true,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,false,true⟩, ⟨0,3,true,false⟩, ⟨1,2,false,true⟩, ⟨2,3,false,false⟩, ⟨2,3,false,false⟩, ⟨2,3,true,false⟩]]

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

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 2 1 1 0 3), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq,options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check localKeys _ localKeys_sound
  change check a = true
  change a ∈ [52, 44, 28, 50, 42, 26, 38, 49, 41, 25, 37, 35] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Layout11

end OverfullWork.ChenShan.ThreeClassCertificate
