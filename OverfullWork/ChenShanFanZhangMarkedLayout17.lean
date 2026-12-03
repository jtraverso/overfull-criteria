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

namespace Layout17

private def P : Endpoints := layoutFromCounts 2 2 2 2 2 0

private def circuits : List CircuitMask :=
  [
    ⟨768, 10, 2⟩, ⟨192, 6, 2⟩, ⟨48, 9, 2⟩, ⟨12, 5, 2⟩,
    ⟨3, 3, 2⟩, ⟨546, 11, 3⟩, ⟨290, 11, 3⟩, ⟨530, 11, 3⟩,
    ⟨274, 11, 3⟩, ⟨138, 7, 3⟩, ⟨74, 7, 3⟩, ⟨134, 7, 3⟩,
    ⟨70, 7, 3⟩, ⟨545, 11, 3⟩, ⟨289, 11, 3⟩, ⟨529, 11, 3⟩,
    ⟨273, 11, 3⟩, ⟨137, 7, 3⟩, ⟨73, 7, 3⟩, ⟨133, 7, 3⟩,
    ⟨69, 7, 3⟩, ⟨680, 15, 4⟩, ⟨424, 15, 4⟩, ⟨616, 15, 4⟩,
    ⟨360, 15, 4⟩, ⟨664, 15, 4⟩, ⟨408, 15, 4⟩, ⟨600, 15, 4⟩,
    ⟨344, 15, 4⟩, ⟨676, 15, 4⟩, ⟨420, 15, 4⟩, ⟨612, 15, 4⟩,
    ⟨356, 15, 4⟩, ⟨660, 15, 4⟩, ⟨404, 15, 4⟩, ⟨596, 15, 4⟩,
    ⟨340, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨546, 12, 273, 192⟩, ⟨290, 12, 529, 192⟩, ⟨530, 12, 289, 192⟩, ⟨274, 12, 545, 192⟩,
    ⟨138, 48, 69, 768⟩, ⟨74, 48, 133, 768⟩, ⟨134, 48, 73, 768⟩, ⟨70, 48, 137, 768⟩,
    ⟨545, 12, 274, 192⟩, ⟨289, 12, 530, 192⟩, ⟨529, 12, 290, 192⟩, ⟨273, 12, 546, 192⟩,
    ⟨137, 48, 70, 768⟩, ⟨73, 48, 134, 768⟩, ⟨133, 48, 74, 768⟩, ⟨69, 48, 138, 768⟩], [
    ⟨546, 192, 273, 12⟩, ⟨290, 192, 529, 12⟩, ⟨530, 192, 289, 12⟩, ⟨274, 192, 545, 12⟩,
    ⟨138, 768, 69, 48⟩, ⟨74, 768, 133, 48⟩, ⟨134, 768, 73, 48⟩, ⟨70, 768, 137, 48⟩,
    ⟨545, 192, 274, 12⟩, ⟨289, 192, 530, 12⟩, ⟨529, 192, 290, 12⟩, ⟨273, 192, 546, 12⟩,
    ⟨137, 768, 70, 48⟩, ⟨73, 768, 134, 48⟩, ⟨133, 768, 74, 48⟩, ⟨69, 768, 138, 48⟩], [], []]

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

private def options : Fin 4 → List ℕ := ![[50, 14, 49, 13, 35, 19, 11, 7], [770, 194, 769, 193, 515, 259, 131, 67], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  [(⟨12, by decide_cbv⟩, ⟨0, by decide_cbv⟩), (⟨12, by decide_cbv⟩, ⟨1, by decide_cbv⟩)]

private def localKeys : List Profile :=
  [
    [⟨0,1,true,true⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,true,false⟩, ⟨0,3,false,false⟩, ⟨0,3,false,false⟩, ⟨1,2,false,false⟩, ⟨1,2,false,false⟩, ⟨1,3,false,false⟩, ⟨1,3,true,false⟩],
    [⟨0,1,true,true⟩, ⟨0,1,true,true⟩, ⟨0,2,false,false⟩, ⟨0,2,false,false⟩, ⟨0,3,false,false⟩, ⟨0,3,true,false⟩, ⟨1,2,false,false⟩, ⟨1,2,true,false⟩, ⟨1,3,false,false⟩, ⟨1,3,false,false⟩]]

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

private theorem option_50 : check 50 = true := by decide_cbv

private theorem option_14 : check 14 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_13 : check 13 = true := by decide_cbv

private theorem option_35 : check 35 = true := by decide_cbv

private theorem option_19 : check 19 = true := by decide_cbv

private theorem option_11 : check 11 = true := by decide_cbv

private theorem option_7 : check 7 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 2 2 2 2 2 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_root_checks
  rw [shapes_eq,options_eq]
  intro a ha
  apply mem_catalogueKeys_of_local_check localKeys _ localKeys_sound
  change check a = true
  change a ∈ [50, 14, 49, 13, 35, 19, 11, 7] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_50
  · exact option_14
  · exact option_49
  · exact option_13
  · exact option_35
  · exact option_19
  · exact option_11
  · exact option_7

end Layout17

end OverfullWork.ChenShan.ThreeClassCertificate
