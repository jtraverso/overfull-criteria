module

public import OverfullWork.ChenShanFanZhangMaskCoverage
public import OverfullWork.ChenShanFanZhangLayoutTable
import all Init.Data.List.Sort.Basic
import all Mathlib.Data.Nat.BinaryRec

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 15000000

namespace Layout0

private def P : Endpoints := layoutFromCounts 4 2 0 2 0 0

private def circuits : List CircuitMask :=
  [
    ⟨192, 6, 2⟩, ⟨48, 5, 2⟩, ⟨12, 3, 2⟩, ⟨10, 3, 2⟩,
    ⟨6, 3, 2⟩, ⟨9, 3, 2⟩, ⟨5, 3, 2⟩, ⟨3, 3, 2⟩,
    ⟨168, 7, 3⟩, ⟨104, 7, 3⟩, ⟨152, 7, 3⟩, ⟨88, 7, 3⟩,
    ⟨164, 7, 3⟩, ⟨100, 7, 3⟩, ⟨148, 7, 3⟩, ⟨84, 7, 3⟩,
    ⟨162, 7, 3⟩, ⟨98, 7, 3⟩, ⟨146, 7, 3⟩, ⟨82, 7, 3⟩,
    ⟨161, 7, 3⟩, ⟨97, 7, 3⟩, ⟨145, 7, 3⟩, ⟨81, 7, 3⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨48, 12, 3, 192⟩, ⟨48, 10, 5, 192⟩, ⟨48, 6, 9, 192⟩, ⟨48, 9, 6, 192⟩,
    ⟨48, 5, 10, 192⟩, ⟨48, 3, 12, 192⟩, ⟨12, 48, 3, 192⟩, ⟨10, 48, 5, 192⟩,
    ⟨6, 48, 9, 192⟩, ⟨9, 48, 6, 192⟩, ⟨5, 48, 10, 192⟩, ⟨3, 48, 12, 192⟩], [
    ⟨192, 12, 3, 48⟩, ⟨192, 10, 5, 48⟩, ⟨192, 6, 9, 48⟩, ⟨192, 9, 6, 48⟩,
    ⟨192, 5, 10, 48⟩, ⟨192, 3, 12, 48⟩, ⟨12, 192, 3, 48⟩, ⟨10, 192, 5, 48⟩,
    ⟨6, 192, 9, 48⟩, ⟨9, 192, 6, 48⟩, ⟨5, 192, 10, 48⟩, ⟨3, 192, 12, 48⟩], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[56, 52, 50, 14, 49, 13, 11, 7], [200, 196, 194, 14, 193, 13, 11, 7], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

private theorem option_56 : check 56 = true := by decide_cbv

private theorem option_52 : check 52 = true := by decide_cbv

private theorem option_50 : check 50 = true := by decide_cbv

private theorem option_14 : check 14 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_13 : check 13 = true := by decide_cbv

private theorem option_11 : check 11 = true := by decide_cbv

private theorem option_7 : check 7 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 4 2 0 2 0 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [56, 52, 50, 14, 49, 13, 11, 7] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_56
  · exact option_52
  · exact option_50
  · exact option_14
  · exact option_49
  · exact option_13
  · exact option_11
  · exact option_7

end Layout0

namespace Layout1

private def P : Endpoints := layoutFromCounts 4 2 0 0 2 0

private def circuits : List CircuitMask :=
  [
    ⟨192, 10, 2⟩, ⟨48, 5, 2⟩, ⟨12, 3, 2⟩, ⟨10, 3, 2⟩,
    ⟨6, 3, 2⟩, ⟨9, 3, 2⟩, ⟨5, 3, 2⟩, ⟨3, 3, 2⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨48, 12, 3, 192⟩, ⟨48, 10, 5, 192⟩, ⟨48, 6, 9, 192⟩, ⟨48, 9, 6, 192⟩,
    ⟨48, 5, 10, 192⟩, ⟨48, 3, 12, 192⟩, ⟨12, 48, 3, 192⟩, ⟨10, 48, 5, 192⟩,
    ⟨6, 48, 9, 192⟩, ⟨9, 48, 6, 192⟩, ⟨5, 48, 10, 192⟩, ⟨3, 48, 12, 192⟩], [
    ⟨192, 12, 3, 48⟩, ⟨192, 10, 5, 48⟩, ⟨192, 6, 9, 48⟩, ⟨192, 9, 6, 48⟩,
    ⟨192, 5, 10, 48⟩, ⟨192, 3, 12, 48⟩, ⟨12, 192, 3, 48⟩, ⟨10, 192, 5, 48⟩,
    ⟨6, 192, 9, 48⟩, ⟨9, 192, 6, 48⟩, ⟨5, 192, 10, 48⟩, ⟨3, 192, 12, 48⟩], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 255 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[], [], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 4 2 0 0 2 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [] at ha
  exact (List.not_mem_nil ha).elim

end Layout1

namespace Layout2

private def P : Endpoints := layoutFromCounts 4 1 1 2 0 1

private def circuits : List CircuitMask :=
  [
    ⟨192, 6, 2⟩, ⟨12, 3, 2⟩, ⟨10, 3, 2⟩, ⟨6, 3, 2⟩,
    ⟨9, 3, 2⟩, ⟨5, 3, 2⟩, ⟨3, 3, 2⟩, ⟨304, 13, 3⟩,
    ⟨152, 7, 3⟩, ⟨88, 7, 3⟩, ⟨148, 7, 3⟩, ⟨84, 7, 3⟩,
    ⟨146, 7, 3⟩, ⟨82, 7, 3⟩, ⟨145, 7, 3⟩, ⟨81, 7, 3⟩,
    ⟨424, 15, 4⟩, ⟨360, 15, 4⟩, ⟨420, 15, 4⟩, ⟨356, 15, 4⟩,
    ⟨418, 15, 4⟩, ⟨354, 15, 4⟩, ⟨417, 15, 4⟩, ⟨353, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨304, 12, 3, 192⟩, ⟨304, 10, 5, 192⟩, ⟨304, 6, 9, 192⟩, ⟨304, 9, 6, 192⟩,
    ⟨304, 5, 10, 192⟩, ⟨304, 3, 12, 192⟩], [], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[56, 52, 50, 49], [], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

private theorem option_56 : check 56 = true := by decide_cbv

private theorem option_52 : check 52 = true := by decide_cbv

private theorem option_50 : check 50 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 4 1 1 2 0 1), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [56, 52, 50, 49] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact option_56
  · exact option_52
  · exact option_50
  · exact option_49

end Layout2

namespace Layout5

private def P : Endpoints := layoutFromCounts 3 3 0 1 2 0

private def circuits : List CircuitMask :=
  [
    ⟨384, 10, 2⟩, ⟨48, 5, 2⟩, ⟨40, 5, 2⟩, ⟨24, 5, 2⟩,
    ⟨6, 3, 2⟩, ⟨5, 3, 2⟩, ⟨3, 3, 2⟩, ⟨100, 7, 3⟩,
    ⟨84, 7, 3⟩, ⟨76, 7, 3⟩, ⟨98, 7, 3⟩, ⟨82, 7, 3⟩,
    ⟨74, 7, 3⟩, ⟨97, 7, 3⟩, ⟨81, 7, 3⟩, ⟨73, 7, 3⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨48, 6, 73, 384⟩, ⟨48, 5, 74, 384⟩, ⟨48, 3, 76, 384⟩, ⟨40, 6, 81, 384⟩,
    ⟨40, 5, 82, 384⟩, ⟨40, 3, 84, 384⟩, ⟨24, 6, 97, 384⟩, ⟨24, 5, 98, 384⟩,
    ⟨24, 3, 100, 384⟩, ⟨6, 48, 73, 384⟩, ⟨6, 40, 81, 384⟩, ⟨6, 24, 97, 384⟩,
    ⟨5, 48, 74, 384⟩, ⟨5, 40, 82, 384⟩, ⟨5, 24, 98, 384⟩, ⟨3, 48, 76, 384⟩,
    ⟨3, 40, 84, 384⟩, ⟨3, 24, 100, 384⟩], [
    ⟨384, 6, 97, 24⟩, ⟨384, 6, 81, 40⟩, ⟨384, 6, 73, 48⟩, ⟨384, 5, 98, 24⟩,
    ⟨384, 5, 82, 40⟩, ⟨384, 5, 74, 48⟩, ⟨384, 3, 100, 24⟩, ⟨384, 3, 84, 40⟩,
    ⟨384, 3, 76, 48⟩, ⟨6, 384, 97, 24⟩, ⟨6, 384, 81, 40⟩, ⟨6, 384, 73, 48⟩,
    ⟨5, 384, 98, 24⟩, ⟨5, 384, 82, 40⟩, ⟨5, 384, 74, 48⟩, ⟨3, 384, 100, 24⟩,
    ⟨3, 384, 84, 40⟩, ⟨3, 384, 76, 48⟩, ⟨100, 384, 3, 24⟩, ⟨84, 384, 3, 40⟩,
    ⟨76, 384, 3, 48⟩, ⟨98, 384, 5, 24⟩, ⟨82, 384, 5, 40⟩, ⟨74, 384, 5, 48⟩,
    ⟨97, 384, 6, 24⟩, ⟨81, 384, 6, 40⟩, ⟨73, 384, 6, 48⟩], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[52, 44, 28, 50, 42, 26, 38, 22, 14, 49, 41, 25, 37, 21, 13, 35, 19, 11], [], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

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

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 3 0 1 2 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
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

end Layout5

namespace Layout8

private def P : Endpoints := layoutFromCounts 3 2 1 2 1 0

private def circuits : List CircuitMask :=
  [
    ⟨192, 6, 2⟩, ⟨24, 5, 2⟩, ⟨6, 3, 2⟩, ⟨5, 3, 2⟩,
    ⟨3, 3, 2⟩, ⟨292, 11, 3⟩, ⟨148, 7, 3⟩, ⟨84, 7, 3⟩,
    ⟨140, 7, 3⟩, ⟨76, 7, 3⟩, ⟨290, 11, 3⟩, ⟨146, 7, 3⟩,
    ⟨82, 7, 3⟩, ⟨138, 7, 3⟩, ⟨74, 7, 3⟩, ⟨289, 11, 3⟩,
    ⟨145, 7, 3⟩, ⟨81, 7, 3⟩, ⟨137, 7, 3⟩, ⟨73, 7, 3⟩,
    ⟨432, 15, 4⟩, ⟨368, 15, 4⟩, ⟨424, 15, 4⟩, ⟨360, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨24, 6, 289, 192⟩, ⟨24, 5, 290, 192⟩, ⟨24, 3, 292, 192⟩, ⟨6, 24, 289, 192⟩,
    ⟨5, 24, 290, 192⟩, ⟨3, 24, 292, 192⟩, ⟨292, 24, 3, 192⟩, ⟨290, 24, 5, 192⟩,
    ⟨289, 24, 6, 192⟩], [
    ⟨192, 6, 289, 24⟩, ⟨192, 5, 290, 24⟩, ⟨192, 3, 292, 24⟩, ⟨6, 192, 289, 24⟩,
    ⟨5, 192, 290, 24⟩, ⟨3, 192, 292, 24⟩, ⟨292, 192, 3, 24⟩, ⟨290, 192, 5, 24⟩,
    ⟨289, 192, 6, 24⟩], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[56, 28, 26, 38, 25, 37, 35, 7], [448, 196, 194, 262, 193, 261, 259, 7], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

private theorem option_56 : check 56 = true := by decide_cbv

private theorem option_28 : check 28 = true := by decide_cbv

private theorem option_26 : check 26 = true := by decide_cbv

private theorem option_38 : check 38 = true := by decide_cbv

private theorem option_25 : check 25 = true := by decide_cbv

private theorem option_37 : check 37 = true := by decide_cbv

private theorem option_35 : check 35 = true := by decide_cbv

private theorem option_7 : check 7 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 2 1 2 1 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [56, 28, 26, 38, 25, 37, 35, 7] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_56
  · exact option_28
  · exact option_26
  · exact option_38
  · exact option_25
  · exact option_37
  · exact option_35
  · exact option_7

end Layout8

namespace Layout12

private def P : Endpoints := layoutFromCounts 3 2 1 0 3 0

private def circuits : List CircuitMask :=
  [
    ⟨384, 10, 2⟩, ⟨320, 10, 2⟩, ⟨192, 10, 2⟩, ⟨24, 5, 2⟩,
    ⟨6, 3, 2⟩, ⟨5, 3, 2⟩, ⟨3, 3, 2⟩, ⟨292, 11, 3⟩,
    ⟨164, 11, 3⟩, ⟨100, 11, 3⟩, ⟨290, 11, 3⟩, ⟨162, 11, 3⟩,
    ⟨98, 11, 3⟩, ⟨289, 11, 3⟩, ⟨161, 11, 3⟩, ⟨97, 11, 3⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨24, 6, 289, 192⟩, ⟨24, 6, 161, 320⟩, ⟨24, 6, 97, 384⟩, ⟨24, 5, 290, 192⟩,
    ⟨24, 5, 162, 320⟩, ⟨24, 5, 98, 384⟩, ⟨24, 3, 292, 192⟩, ⟨24, 3, 164, 320⟩,
    ⟨24, 3, 100, 384⟩, ⟨6, 24, 289, 192⟩, ⟨6, 24, 161, 320⟩, ⟨6, 24, 97, 384⟩,
    ⟨5, 24, 290, 192⟩, ⟨5, 24, 162, 320⟩, ⟨5, 24, 98, 384⟩, ⟨3, 24, 292, 192⟩,
    ⟨3, 24, 164, 320⟩, ⟨3, 24, 100, 384⟩, ⟨292, 24, 3, 192⟩, ⟨164, 24, 3, 320⟩,
    ⟨100, 24, 3, 384⟩, ⟨290, 24, 5, 192⟩, ⟨162, 24, 5, 320⟩, ⟨98, 24, 5, 384⟩,
    ⟨289, 24, 6, 192⟩, ⟨161, 24, 6, 320⟩, ⟨97, 24, 6, 384⟩], [
    ⟨384, 6, 97, 24⟩, ⟨384, 5, 98, 24⟩, ⟨384, 3, 100, 24⟩, ⟨320, 6, 161, 24⟩,
    ⟨320, 5, 162, 24⟩, ⟨320, 3, 164, 24⟩, ⟨192, 6, 289, 24⟩, ⟨192, 5, 290, 24⟩,
    ⟨192, 3, 292, 24⟩, ⟨6, 384, 97, 24⟩, ⟨6, 320, 161, 24⟩, ⟨6, 192, 289, 24⟩,
    ⟨5, 384, 98, 24⟩, ⟨5, 320, 162, 24⟩, ⟨5, 192, 290, 24⟩, ⟨3, 384, 100, 24⟩,
    ⟨3, 320, 164, 24⟩, ⟨3, 192, 292, 24⟩], [], []]

private theorem shapes_eq : scanShapes P = discharges := by
  funext v
  fin_cases v
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 0 = discharges 0
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 1 = discharges 1
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 2 = discharges 2
    rw [circuits_eq]
    cbv
  · change dischargeMasks (scanCircuits P)
      ((scanCircuits P).filter (fun C => C.length == 2)) 511 3 = discharges 3
    rw [circuits_eq]
    cbv

private def options : Fin 4 → List ℕ := ![[], [388, 324, 196, 386, 322, 194, 262, 134, 70, 385, 321, 193, 261, 133, 69, 259, 131, 67], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 2 1 0 3 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [] at ha
  exact (List.not_mem_nil ha).elim

end Layout12

namespace Layout14

private def P : Endpoints := layoutFromCounts 3 2 1 0 1 4

private def circuits : List CircuitMask :=
  [
    ⟨1536, 12, 2⟩, ⟨1280, 12, 2⟩, ⟨768, 12, 2⟩, ⟨1152, 12, 2⟩,
    ⟨640, 12, 2⟩, ⟨384, 12, 2⟩, ⟨24, 5, 2⟩, ⟨6, 3, 2⟩,
    ⟨5, 3, 2⟩, ⟨3, 3, 2⟩, ⟨1072, 13, 3⟩, ⟨560, 13, 3⟩,
    ⟨304, 13, 3⟩, ⟨176, 13, 3⟩, ⟨1064, 13, 3⟩, ⟨552, 13, 3⟩,
    ⟨296, 13, 3⟩, ⟨168, 13, 3⟩, ⟨100, 11, 3⟩, ⟨98, 11, 3⟩,
    ⟨97, 11, 3⟩, ⟨1108, 15, 4⟩, ⟨596, 15, 4⟩, ⟨340, 15, 4⟩,
    ⟨212, 15, 4⟩, ⟨1100, 15, 4⟩, ⟨588, 15, 4⟩, ⟨332, 15, 4⟩,
    ⟨204, 15, 4⟩, ⟨1106, 15, 4⟩, ⟨594, 15, 4⟩, ⟨338, 15, 4⟩,
    ⟨210, 15, 4⟩, ⟨1098, 15, 4⟩, ⟨586, 15, 4⟩, ⟨330, 15, 4⟩,
    ⟨202, 15, 4⟩, ⟨1105, 15, 4⟩, ⟨593, 15, 4⟩, ⟨337, 15, 4⟩,
    ⟨209, 15, 4⟩, ⟨1097, 15, 4⟩, ⟨585, 15, 4⟩, ⟨329, 15, 4⟩,
    ⟨201, 15, 4⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨1072, 6, 585, 384⟩, ⟨1072, 6, 329, 640⟩, ⟨1072, 6, 201, 768⟩, ⟨1072, 5, 586, 384⟩,
    ⟨1072, 5, 330, 640⟩, ⟨1072, 5, 202, 768⟩, ⟨1072, 3, 588, 384⟩, ⟨1072, 3, 332, 640⟩,
    ⟨1072, 3, 204, 768⟩, ⟨560, 6, 1097, 384⟩, ⟨560, 6, 329, 1152⟩, ⟨560, 6, 201, 1280⟩,
    ⟨560, 5, 1098, 384⟩, ⟨560, 5, 330, 1152⟩, ⟨560, 5, 202, 1280⟩, ⟨560, 3, 1100, 384⟩,
    ⟨560, 3, 332, 1152⟩, ⟨560, 3, 204, 1280⟩, ⟨304, 6, 1097, 640⟩, ⟨304, 6, 585, 1152⟩,
    ⟨304, 6, 201, 1536⟩, ⟨304, 5, 1098, 640⟩, ⟨304, 5, 586, 1152⟩, ⟨304, 5, 202, 1536⟩,
    ⟨304, 3, 1100, 640⟩, ⟨304, 3, 588, 1152⟩, ⟨304, 3, 204, 1536⟩, ⟨176, 6, 1097, 768⟩,
    ⟨176, 6, 585, 1280⟩, ⟨176, 6, 329, 1536⟩, ⟨176, 5, 1098, 768⟩, ⟨176, 5, 586, 1280⟩,
    ⟨176, 5, 330, 1536⟩, ⟨176, 3, 1100, 768⟩, ⟨176, 3, 588, 1280⟩, ⟨176, 3, 332, 1536⟩,
    ⟨1064, 6, 593, 384⟩, ⟨1064, 6, 337, 640⟩, ⟨1064, 6, 209, 768⟩, ⟨1064, 5, 594, 384⟩,
    ⟨1064, 5, 338, 640⟩, ⟨1064, 5, 210, 768⟩, ⟨1064, 3, 596, 384⟩, ⟨1064, 3, 340, 640⟩,
    ⟨1064, 3, 212, 768⟩, ⟨552, 6, 1105, 384⟩, ⟨552, 6, 337, 1152⟩, ⟨552, 6, 209, 1280⟩,
    ⟨552, 5, 1106, 384⟩, ⟨552, 5, 338, 1152⟩, ⟨552, 5, 210, 1280⟩, ⟨552, 3, 1108, 384⟩,
    ⟨552, 3, 340, 1152⟩, ⟨552, 3, 212, 1280⟩, ⟨296, 6, 1105, 640⟩, ⟨296, 6, 593, 1152⟩,
    ⟨296, 6, 209, 1536⟩, ⟨296, 5, 1106, 640⟩, ⟨296, 5, 594, 1152⟩, ⟨296, 5, 210, 1536⟩,
    ⟨296, 3, 1108, 640⟩, ⟨296, 3, 596, 1152⟩, ⟨296, 3, 212, 1536⟩, ⟨168, 6, 1105, 768⟩,
    ⟨168, 6, 593, 1280⟩, ⟨168, 6, 337, 1536⟩, ⟨168, 5, 1106, 768⟩, ⟨168, 5, 594, 1280⟩,
    ⟨168, 5, 338, 1536⟩, ⟨168, 3, 1108, 768⟩, ⟨168, 3, 596, 1280⟩, ⟨168, 3, 340, 1536⟩], [], [], []]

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

private def options : Fin 4 → List ℕ := ![[52, 44, 50, 42, 49, 41], [], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

private theorem option_52 : check 52 = true := by decide_cbv

private theorem option_44 : check 44 = true := by decide_cbv

private theorem option_50 : check 50 = true := by decide_cbv

private theorem option_42 : check 42 = true := by decide_cbv

private theorem option_49 : check 49 = true := by decide_cbv

private theorem option_41 : check 41 = true := by decide_cbv

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 3 2 1 0 1 4), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [52, 44, 50, 42, 49, 41] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact option_52
  · exact option_44
  · exact option_50
  · exact option_42
  · exact option_49
  · exact option_41

end Layout14

namespace Layout15

private def P : Endpoints := layoutFromCounts 2 2 2 4 0 0

private def circuits : List CircuitMask :=
  [
    ⟨768, 6, 2⟩, ⟨640, 6, 2⟩, ⟨384, 6, 2⟩, ⟨576, 6, 2⟩,
    ⟨320, 6, 2⟩, ⟨192, 6, 2⟩, ⟨48, 9, 2⟩, ⟨12, 5, 2⟩,
    ⟨3, 3, 2⟩, ⟨522, 7, 3⟩, ⟨266, 7, 3⟩, ⟨138, 7, 3⟩,
    ⟨74, 7, 3⟩, ⟨518, 7, 3⟩, ⟨262, 7, 3⟩, ⟨134, 7, 3⟩,
    ⟨70, 7, 3⟩, ⟨521, 7, 3⟩, ⟨265, 7, 3⟩, ⟨137, 7, 3⟩,
    ⟨73, 7, 3⟩, ⟨517, 7, 3⟩, ⟨261, 7, 3⟩, ⟨133, 7, 3⟩,
    ⟨69, 7, 3⟩]

private theorem circuits_eq : scanCircuits P = circuits := by cbv

private def discharges : Fin 4 → List DischargeMask :=
  ![[
    ⟨522, 48, 261, 192⟩, ⟨522, 48, 133, 320⟩, ⟨522, 48, 69, 384⟩, ⟨266, 48, 517, 192⟩,
    ⟨266, 48, 133, 576⟩, ⟨266, 48, 69, 640⟩, ⟨138, 48, 517, 320⟩, ⟨138, 48, 261, 576⟩,
    ⟨138, 48, 69, 768⟩, ⟨74, 48, 517, 384⟩, ⟨74, 48, 261, 640⟩, ⟨74, 48, 133, 768⟩,
    ⟨518, 48, 265, 192⟩, ⟨518, 48, 137, 320⟩, ⟨518, 48, 73, 384⟩, ⟨262, 48, 521, 192⟩,
    ⟨262, 48, 137, 576⟩, ⟨262, 48, 73, 640⟩, ⟨134, 48, 521, 320⟩, ⟨134, 48, 265, 576⟩,
    ⟨134, 48, 73, 768⟩, ⟨70, 48, 521, 384⟩, ⟨70, 48, 265, 640⟩, ⟨70, 48, 137, 768⟩,
    ⟨521, 48, 262, 192⟩, ⟨521, 48, 134, 320⟩, ⟨521, 48, 70, 384⟩, ⟨265, 48, 518, 192⟩,
    ⟨265, 48, 134, 576⟩, ⟨265, 48, 70, 640⟩, ⟨137, 48, 518, 320⟩, ⟨137, 48, 262, 576⟩,
    ⟨137, 48, 70, 768⟩, ⟨73, 48, 518, 384⟩, ⟨73, 48, 262, 640⟩, ⟨73, 48, 134, 768⟩,
    ⟨517, 48, 266, 192⟩, ⟨517, 48, 138, 320⟩, ⟨517, 48, 74, 384⟩, ⟨261, 48, 522, 192⟩,
    ⟨261, 48, 138, 576⟩, ⟨261, 48, 74, 640⟩, ⟨133, 48, 522, 320⟩, ⟨133, 48, 266, 576⟩,
    ⟨133, 48, 74, 768⟩, ⟨69, 48, 522, 384⟩, ⟨69, 48, 266, 640⟩, ⟨69, 48, 138, 768⟩], [], [], []]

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

private def options : Fin 4 → List ℕ := ![[], [], [], []]

private theorem options_eq : scanOptions P discharges = options := by
  funext v
  fin_cases v <;> decide_cbv

private def keys : List (Fin catalogue.length × Fin vertexPermutations.length) :=
  []

private def check (a : ℕ) : Bool :=
  (candidatesWithRootMark P discharges options a).all
    (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j)))

theorem checked : ∀ p ∈ candidatesOn (layoutFromCounts 2 2 2 4 0 0), p ∈ catalogueKeys := by
  change ∀ p ∈ candidatesOn P, p ∈ catalogueKeys
  apply mem_catalogueKeys_of_staged_checks P discharges options keys shapes_eq options_eq
  intro a ha
  change check a = true
  change a ∈ [] at ha
  exact (List.not_mem_nil ha).elim

end Layout15

end OverfullWork.ChenShan.ThreeClassCertificate
