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

namespace Layout16

private def P : Endpoints := layoutFromCounts 2 2 2 3 1 1

private def circuits : List CircuitMask :=
  [
    ⟨384, 6, 2⟩, ⟨320, 6, 2⟩, ⟨192, 6, 2⟩, ⟨48, 9, 2⟩,
    ⟨12, 5, 2⟩, ⟨3, 3, 2⟩, ⟨1792, 14, 3⟩, ⟨1664, 14, 3⟩,
    ⟨1600, 14, 3⟩, ⟨1064, 13, 3⟩, ⟨1048, 13, 3⟩, ⟨1060, 13, 3⟩,
    ⟨1044, 13, 3⟩, ⟨546, 11, 3⟩, ⟨530, 11, 3⟩, ⟨266, 7, 3⟩,
    ⟨138, 7, 3⟩, ⟨74, 7, 3⟩, ⟨262, 7, 3⟩, ⟨134, 7, 3⟩,
    ⟨70, 7, 3⟩, ⟨545, 11, 3⟩, ⟨529, 11, 3⟩, ⟨265, 7, 3⟩,
    ⟨137, 7, 3⟩, ⟨73, 7, 3⟩, ⟨261, 7, 3⟩, ⟨133, 7, 3⟩,
    ⟨69, 7, 3⟩, ⟨808, 15, 4⟩, ⟨680, 15, 4⟩, ⟨616, 15, 4⟩,
    ⟨792, 15, 4⟩, ⟨664, 15, 4⟩, ⟨600, 15, 4⟩, ⟨804, 15, 4⟩,
    ⟨676, 15, 4⟩, ⟨612, 15, 4⟩, ⟨788, 15, 4⟩, ⟨660, 15, 4⟩,
    ⟨596, 15, 4⟩, ⟨1314, 15, 4⟩, ⟨1186, 15, 4⟩, ⟨1122, 15, 4⟩,
    ⟨1298, 15, 4⟩, ⟨1170, 15, 4⟩, ⟨1106, 15, 4⟩, ⟨1546, 15, 4⟩,
    ⟨1542, 15, 4⟩, ⟨1313, 15, 4⟩, ⟨1185, 15, 4⟩, ⟨1121, 15, 4⟩,
    ⟨1297, 15, 4⟩, ⟨1169, 15, 4⟩, ⟨1105, 15, 4⟩, ⟨1545, 15, 4⟩,
    ⟨1541, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨1064, 3, 788, 192⟩, ⟨1064, 3, 660, 320⟩, ⟨1064, 3, 596, 384⟩, ⟨1048, 3, 804, 192⟩,
    ⟨1048, 3, 676, 320⟩, ⟨1048, 3, 612, 384⟩, ⟨1060, 3, 792, 192⟩, ⟨1060, 3, 664, 320⟩,
    ⟨1060, 3, 600, 384⟩, ⟨1044, 3, 808, 192⟩, ⟨1044, 3, 680, 320⟩, ⟨1044, 3, 616, 384⟩,
    ⟨546, 12, 1297, 192⟩, ⟨546, 12, 1169, 320⟩, ⟨546, 12, 1105, 384⟩, ⟨530, 12, 1313, 192⟩,
    ⟨530, 12, 1185, 320⟩, ⟨530, 12, 1121, 384⟩, ⟨266, 48, 1541, 192⟩, ⟨138, 48, 1541, 320⟩,
    ⟨74, 48, 1541, 384⟩, ⟨262, 48, 1545, 192⟩, ⟨134, 48, 1545, 320⟩, ⟨70, 48, 1545, 384⟩,
    ⟨545, 12, 1298, 192⟩, ⟨545, 12, 1170, 320⟩, ⟨545, 12, 1106, 384⟩, ⟨529, 12, 1314, 192⟩,
    ⟨529, 12, 1186, 320⟩, ⟨529, 12, 1122, 384⟩, ⟨265, 48, 1542, 192⟩, ⟨137, 48, 1542, 320⟩,
    ⟨73, 48, 1542, 384⟩, ⟨261, 48, 1546, 192⟩, ⟨133, 48, 1546, 320⟩, ⟨69, 48, 1546, 384⟩], [
    ⟨546, 384, 1105, 12⟩, ⟨546, 320, 1169, 12⟩, ⟨546, 192, 1297, 12⟩, ⟨530, 384, 1121, 12⟩,
    ⟨530, 320, 1185, 12⟩, ⟨530, 192, 1313, 12⟩, ⟨545, 384, 1106, 12⟩, ⟨545, 320, 1170, 12⟩,
    ⟨545, 192, 1298, 12⟩, ⟨529, 384, 1122, 12⟩, ⟨529, 320, 1186, 12⟩, ⟨529, 192, 1314, 12⟩], [
    ⟨1064, 384, 596, 3⟩, ⟨1064, 320, 660, 3⟩, ⟨1064, 192, 788, 3⟩, ⟨1048, 384, 612, 3⟩,
    ⟨1048, 320, 676, 3⟩, ⟨1048, 192, 804, 3⟩, ⟨1060, 384, 600, 3⟩, ⟨1060, 320, 664, 3⟩,
    ⟨1060, 192, 792, 3⟩, ⟨1044, 384, 616, 3⟩, ⟨1044, 320, 680, 3⟩, ⟨1044, 192, 808, 3⟩], []]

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

private def options : Fin 4 → List ℕ := ![[56, 52, 44, 28, 50, 14, 49, 13, 35, 19, 11, 7], [770, 642, 578, 769, 641, 577, 515], [1288, 1160, 1096, 1284, 1156, 1092, 1036], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  [(⟨14, by decide_cbv⟩, ⟨11, by decide_cbv⟩), (⟨14, by decide_cbv⟩, ⟨16, by decide_cbv⟩), (⟨21, by decide_cbv⟩, ⟨11, by decide_cbv⟩), (⟨21, by decide_cbv⟩, ⟨16, by decide_cbv⟩)]

private def localKeys : List Profile :=
  [
    [⟨0,1,true,false⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,true,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,true⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩, ⟨2,3,true,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,true⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,true,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,true,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,false,true⟩, ⟨0,3,true,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,true⟩, ⟨1,3,false,false⟩, ⟨2,3,true,false⟩]]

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

private theorem option_14 : check 14 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_13 : check 13 = true := by decide_cbv

private theorem option_35 : check 35 = true := by decide_cbv

private theorem option_19 : check 19 = true := by decide_cbv

private theorem option_11 : check 11 = true := by decide_cbv

private theorem option_7 : check 7 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 2 2 2 3 1 1), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq,options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check localKeys _ localKeys_sound
  change check a = true
  change a ∈ [56, 52, 44, 28, 50, 14, 49, 13, 35, 19, 11, 7] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_56
  · exact option_52
  · exact option_44
  · exact option_28
  · exact option_50
  · exact option_14
  · exact option_49
  · exact option_13
  · exact option_35
  · exact option_19
  · exact option_11
  · exact option_7

end Layout16

end OverfullWork.ChenShan.ThreeClassCertificate
