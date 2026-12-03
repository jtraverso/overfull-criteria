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

namespace Layout6

private def P : Endpoints := layoutFromCounts 3 3 0 0 3 1

private def circuits : List CircuitMask :=
  [
    ⟨384, 10, 2⟩, ⟨320, 10, 2⟩, ⟨192, 10, 2⟩, ⟨48, 5, 2⟩,
    ⟨40, 5, 2⟩, ⟨24, 5, 2⟩, ⟨6, 3, 2⟩, ⟨5, 3, 2⟩,
    ⟨3, 3, 2⟩, ⟨804, 15, 4⟩, ⟨676, 15, 4⟩, ⟨612, 15, 4⟩,
    ⟨788, 15, 4⟩, ⟨660, 15, 4⟩, ⟨596, 15, 4⟩, ⟨780, 15, 4⟩,
    ⟨652, 15, 4⟩, ⟨588, 15, 4⟩, ⟨802, 15, 4⟩, ⟨674, 15, 4⟩,
    ⟨610, 15, 4⟩, ⟨786, 15, 4⟩, ⟨658, 15, 4⟩, ⟨594, 15, 4⟩,
    ⟨778, 15, 4⟩, ⟨650, 15, 4⟩, ⟨586, 15, 4⟩, ⟨801, 15, 4⟩,
    ⟨673, 15, 4⟩, ⟨609, 15, 4⟩, ⟨785, 15, 4⟩, ⟨657, 15, 4⟩,
    ⟨593, 15, 4⟩, ⟨777, 15, 4⟩, ⟨649, 15, 4⟩, ⟨585, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨48, 6, 777, 192⟩, ⟨48, 6, 649, 320⟩, ⟨48, 6, 585, 384⟩, ⟨48, 5, 778, 192⟩,
    ⟨48, 5, 650, 320⟩, ⟨48, 5, 586, 384⟩, ⟨48, 3, 780, 192⟩, ⟨48, 3, 652, 320⟩,
    ⟨48, 3, 588, 384⟩, ⟨40, 6, 785, 192⟩, ⟨40, 6, 657, 320⟩, ⟨40, 6, 593, 384⟩,
    ⟨40, 5, 786, 192⟩, ⟨40, 5, 658, 320⟩, ⟨40, 5, 594, 384⟩, ⟨40, 3, 788, 192⟩,
    ⟨40, 3, 660, 320⟩, ⟨40, 3, 596, 384⟩, ⟨24, 6, 801, 192⟩, ⟨24, 6, 673, 320⟩,
    ⟨24, 6, 609, 384⟩, ⟨24, 5, 802, 192⟩, ⟨24, 5, 674, 320⟩, ⟨24, 5, 610, 384⟩,
    ⟨24, 3, 804, 192⟩, ⟨24, 3, 676, 320⟩, ⟨24, 3, 612, 384⟩, ⟨6, 48, 777, 192⟩,
    ⟨6, 48, 649, 320⟩, ⟨6, 48, 585, 384⟩, ⟨6, 40, 785, 192⟩, ⟨6, 40, 657, 320⟩,
    ⟨6, 40, 593, 384⟩, ⟨6, 24, 801, 192⟩, ⟨6, 24, 673, 320⟩, ⟨6, 24, 609, 384⟩,
    ⟨5, 48, 778, 192⟩, ⟨5, 48, 650, 320⟩, ⟨5, 48, 586, 384⟩, ⟨5, 40, 786, 192⟩,
    ⟨5, 40, 658, 320⟩, ⟨5, 40, 594, 384⟩, ⟨5, 24, 802, 192⟩, ⟨5, 24, 674, 320⟩,
    ⟨5, 24, 610, 384⟩, ⟨3, 48, 780, 192⟩, ⟨3, 48, 652, 320⟩, ⟨3, 48, 588, 384⟩,
    ⟨3, 40, 788, 192⟩, ⟨3, 40, 660, 320⟩, ⟨3, 40, 596, 384⟩, ⟨3, 24, 804, 192⟩,
    ⟨3, 24, 676, 320⟩, ⟨3, 24, 612, 384⟩], [
    ⟨384, 6, 609, 24⟩, ⟨384, 6, 593, 40⟩, ⟨384, 6, 585, 48⟩, ⟨384, 5, 610, 24⟩,
    ⟨384, 5, 594, 40⟩, ⟨384, 5, 586, 48⟩, ⟨384, 3, 612, 24⟩, ⟨384, 3, 596, 40⟩,
    ⟨384, 3, 588, 48⟩, ⟨320, 6, 673, 24⟩, ⟨320, 6, 657, 40⟩, ⟨320, 6, 649, 48⟩,
    ⟨320, 5, 674, 24⟩, ⟨320, 5, 658, 40⟩, ⟨320, 5, 650, 48⟩, ⟨320, 3, 676, 24⟩,
    ⟨320, 3, 660, 40⟩, ⟨320, 3, 652, 48⟩, ⟨192, 6, 801, 24⟩, ⟨192, 6, 785, 40⟩,
    ⟨192, 6, 777, 48⟩, ⟨192, 5, 802, 24⟩, ⟨192, 5, 786, 40⟩, ⟨192, 5, 778, 48⟩,
    ⟨192, 3, 804, 24⟩, ⟨192, 3, 788, 40⟩, ⟨192, 3, 780, 48⟩, ⟨6, 384, 609, 24⟩,
    ⟨6, 384, 593, 40⟩, ⟨6, 384, 585, 48⟩, ⟨6, 320, 673, 24⟩, ⟨6, 320, 657, 40⟩,
    ⟨6, 320, 649, 48⟩, ⟨6, 192, 801, 24⟩, ⟨6, 192, 785, 40⟩, ⟨6, 192, 777, 48⟩,
    ⟨5, 384, 610, 24⟩, ⟨5, 384, 594, 40⟩, ⟨5, 384, 586, 48⟩, ⟨5, 320, 674, 24⟩,
    ⟨5, 320, 658, 40⟩, ⟨5, 320, 650, 48⟩, ⟨5, 192, 802, 24⟩, ⟨5, 192, 786, 40⟩,
    ⟨5, 192, 778, 48⟩, ⟨3, 384, 612, 24⟩, ⟨3, 384, 596, 40⟩, ⟨3, 384, 588, 48⟩,
    ⟨3, 320, 676, 24⟩, ⟨3, 320, 660, 40⟩, ⟨3, 320, 652, 48⟩, ⟨3, 192, 804, 24⟩,
    ⟨3, 192, 788, 40⟩, ⟨3, 192, 780, 48⟩], [], []]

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

private def options : Fin 4 → List ℕ := ![[52, 44, 28, 50, 42, 26, 38, 22, 14, 49, 41, 25, 37, 21, 13, 35, 19, 11], [388, 324, 196, 386, 322, 194, 262, 134, 70, 385, 321, 193, 261, 133, 69, 259, 131, 67], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  [(⟨2, by decide_cbv⟩, ⟨5, by decide_cbv⟩), (⟨7, by decide_cbv⟩, ⟨5, by decide_cbv⟩), (⟨7, by decide_cbv⟩, ⟨8, by decide_cbv⟩), (⟨10, by decide_cbv⟩, ⟨4, by decide_cbv⟩)]

private def localKeys : List Profile :=
  [
    [⟨0,1,false,true⟩, ⟨0,1,true,false⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,true,false⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,true⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩],
    [⟨0,1,false,false⟩, ⟨0,1,false,true⟩, ⟨0,1,true,false⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩, ⟨1,3,true,false⟩, ⟨2,3,false,false⟩]]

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

private theorem option_22 : check 22 = true := by decide_cbv

private theorem option_14 : check 14 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_41 : check 41 = true := by decide_cbv

private theorem option_25 : check 25 = true := by decide_cbv

private theorem option_37 : check 37 = true := by decide_cbv

private theorem option_21 : check 21 = true := by decide_cbv

private theorem option_13 : check 13 = true := by decide_cbv

private theorem option_35 : check 35 = true := by decide_cbv

private theorem option_19 : check 19 = true := by decide_cbv

private theorem option_11 : check 11 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 3 0 0 3 1), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq,options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check localKeys _ localKeys_sound
  change check a = true
  change a ∈ [52, 44, 28, 50, 42, 26, 38, 22, 14, 49, 41, 25, 37, 21, 13, 35, 19, 11] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_52
  · exact option_44
  · exact option_28
  · exact option_50
  · exact option_42
  · exact option_26
  · exact option_38
  · exact option_22
  · exact option_14
  · exact option_49
  · exact option_41
  · exact option_25
  · exact option_37
  · exact option_21
  · exact option_13
  · exact option_35
  · exact option_19
  · exact option_11

end Layout6

end OverfullWork.ChenShan.ThreeClassCertificate
