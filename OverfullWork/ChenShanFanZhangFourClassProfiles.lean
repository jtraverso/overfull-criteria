module

public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.FourClassProfiles

/-- The pairs in slot order. The pairs at vertex zero each have two slots,
with the marked slot first. -/
def endpoints : Fin 9 → Fin 4 × Fin 4 :=
  ![(0,1), (0,1), (0,2), (0,2), (0,3), (0,3), (1,2), (1,3), (2,3)]

def marked (i : Fin 9) : Bool := i == 0 || i == 2 || i == 4

abbrev Profile := Fin 9 → ℕ
abbrev Shape := List (Fin 9 × Fin 4)

def profile (a b c d e f g h i : ℕ) : Profile := ![a,b,c,d,e,f,g,h,i]

def slots : List (Fin 9) := List.finRange 9

def evenAtMostSix (d : ℕ) : Bool := decide (d ≤ 6) && d % 2 == 0

/-- Degree bounds and the seven cut inequalities at the nonempty shores
avoiding zero. Each inequality compares marked edges with all other edges. -/
def admissible (p : Profile) : Bool :=
  let a := p 0
  let b := p 1
  let c := p 2
  let d := p 3
  let e := p 4
  let f := p 5
  let g := p 6
  let h := p 7
  let i := p 8
  evenAtMostSix (a+b+g+h) && evenAtMostSix (c+d+g+i) && evenAtMostSix (e+f+h+i) &&
    decide (a ≤ b+g+h) && decide (c ≤ d+g+i) && decide (e ≤ f+h+i) &&
    decide (a+c ≤ b+d+h+i) && decide (a+e ≤ b+f+g+i) &&
    decide (c+e ≤ d+f+g+h) && decide (a+c+e ≤ b+d+f)

def usage (shape : Shape) (i : Fin 9) : ℕ := (shape.map Prod.fst).count i

def follows : Fin 4 → Shape → Fin 4 → Bool
  | a, [], z => a == z
  | a, (i,b) :: tail, z =>
      (((endpoints i).1 == a && (endpoints i).2 == b) ||
       ((endpoints i).2 == a && (endpoints i).1 == b)) && follows b tail z

/-- A legal cycle uses distinct arrival vertices. A cycle visiting zero
uses exactly one marked edge. -/
def legal (entry : Fin 4 × Shape) : Bool :=
  let (start, steps) := entry
  let arrivals := steps.map Prod.snd
  decide (2 ≤ steps.length) && decide arrivals.Nodup && follows start steps start &&
    ((steps.filter fun s => marked s.1).length == if arrivals.contains 0 then 1 else 0)

def circuits : List (Fin 4 × Shape) := [
  (0, [(0,1), (1,0)]),
  (0, [(2,2), (3,0)]),
  (0, [(4,3), (5,0)]),
  (1, [(6,2), (6,1)]),
  (1, [(7,3), (7,1)]),
  (2, [(8,3), (8,2)]),
  (0, [(1,1), (6,2), (2,0)]),
  (0, [(0,1), (6,2), (3,0)]),
  (0, [(1,1), (7,3), (4,0)]),
  (0, [(0,1), (7,3), (5,0)]),
  (0, [(3,2), (8,3), (4,0)]),
  (0, [(2,2), (8,3), (5,0)]),
  (1, [(6,2), (8,3), (7,1)]),
  (0, [(1,1), (6,2), (8,3), (4,0)]),
  (0, [(0,1), (6,2), (8,3), (5,0)]),
  (0, [(1,1), (7,3), (8,2), (2,0)]),
  (0, [(0,1), (7,3), (8,2), (3,0)]),
  (0, [(3,2), (6,1), (7,3), (4,0)]),
  (0, [(2,2), (6,1), (7,3), (5,0)])
]

theorem circuits_legal : circuits.all legal = true := by decide

def fits (p : Profile) (shape : Shape) : Bool :=
  slots.all (fun i => decide (usage shape i ≤ p i))

def remove (p : Profile) (shape : Shape) : Profile := fun i => p i - usage shape i

def decomposes : ℕ → Profile → Bool
  | 0, p => slots.all (fun i => p i == 0)
  | fuel + 1, p =>
      match slots.find? (fun i => p i != 0) with
      | none => true
      | some i => circuits.any fun (_, shape) =>
          decide (0 < usage shape i) && fits p shape && decomposes fuel (remove p shape)

def casesFor (r a c : ℕ) : List Profile := do
  let b ← List.range (r+1)
  let d ← List.range (r+1-b)
  let g ← List.range 6
  let h ← List.range (6 - g)
  let i ← List.range (6 - g - h)
  let p := profile a b c d (r-a-c) (r-b-d) g h i
  if admissible p then pure p else []


private theorem mem_slots (i : Fin 9) : i ∈ slots := by simp [slots]

/-- The search certificate returns legal cycles and accounts for every slot. -/
theorem decomposes_sound (fuel : ℕ) (p : Profile) (hp : decomposes fuel p = true) :
    ∃ L : List (Fin 4 × Shape), (∀ c ∈ L, legal c = true) ∧
      ∀ i, (L.map (fun c => usage c.2 i)).sum = p i := by
  induction fuel generalizing p with
  | zero =>
    refine ⟨[], by simp, fun i => ?_⟩
    exact (beq_iff_eq.mp (List.all_eq_true.mp hp i (mem_slots i))).symm
  | succ fuel ih =>
    simp only [decomposes] at hp
    cases hFind : slots.find? (fun i => p i != 0) with
    | none =>
      refine ⟨[], by simp, fun i => ?_⟩
      have hi := List.find?_eq_none.mp hFind i (mem_slots i)
      symm
      simpa using hi
    | some i =>
      rw [hFind] at hp
      obtain ⟨⟨a, W⟩, hc, hStep⟩ := List.any_eq_true.mp hp
      simp only [Bool.and_eq_true] at hStep
      obtain ⟨L, hLegal, hSum⟩ := ih (remove p W) hStep.2
      refine ⟨(a,W) :: L, ?_, fun j => ?_⟩
      · intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact List.all_eq_true.mp circuits_legal _ hc
        · exact hLegal c hc'
      · have hf : usage W j ≤ p j :=
          of_decide_eq_true (List.all_eq_true.mp hStep.1.2 j (mem_slots j))
        simp only [List.map_cons, List.sum_cons, hSum, remove]
        omega

private theorem mem_casesFor (r a b c d g h i : ℕ)
    (hb : b + d ≤ r) (hg : g + h + i ≤ 5)
    (hp : admissible (profile a b c d (r-a-c) (r-b-d) g h i) = true) :
    profile a b c d (r-a-c) (r-b-d) g h i ∈ casesFor r a c := by
  unfold casesFor
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_range]
  refine ⟨b, by omega, d, by omega, g, by omega, h, by omega, i, by omega, ?_⟩
  simp [hp]

def slice (r a c : ℕ) : Bool := (casesFor r a c).all (decomposes 6)

/- The slices are indexed by the class size and the marked counts to
vertices one and two. Each closed computation is checked by the kernel. -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem slice_3_0_0 : slice 3 0 0 = true := by decide
private theorem slice_3_0_1 : slice 3 0 1 = true := by decide
private theorem slice_3_0_2 : slice 3 0 2 = true := by decide
private theorem slice_3_0_3 : slice 3 0 3 = true := by decide
private theorem slice_3_1_0 : slice 3 1 0 = true := by decide
private theorem slice_3_1_1 : slice 3 1 1 = true := by decide
private theorem slice_3_1_2 : slice 3 1 2 = true := by decide
private theorem slice_3_2_0 : slice 3 2 0 = true := by decide
private theorem slice_3_2_1 : slice 3 2 1 = true := by decide
private theorem slice_3_3_0 : slice 3 3 0 = true := by decide
private theorem slice_4_0_0 : slice 4 0 0 = true := by decide
private theorem slice_4_0_1 : slice 4 0 1 = true := by decide
private theorem slice_4_0_2 : slice 4 0 2 = true := by decide
private theorem slice_4_0_3 : slice 4 0 3 = true := by decide
private theorem slice_4_0_4 : slice 4 0 4 = true := by decide
private theorem slice_4_1_0 : slice 4 1 0 = true := by decide
private theorem slice_4_1_1 : slice 4 1 1 = true := by decide
private theorem slice_4_1_2 : slice 4 1 2 = true := by decide
private theorem slice_4_1_3 : slice 4 1 3 = true := by decide
private theorem slice_4_2_0 : slice 4 2 0 = true := by decide
private theorem slice_4_2_1 : slice 4 2 1 = true := by decide
private theorem slice_4_2_2 : slice 4 2 2 = true := by decide
private theorem slice_4_3_0 : slice 4 3 0 = true := by decide
private theorem slice_4_3_1 : slice 4 3 1 = true := by decide
private theorem slice_4_4_0 : slice 4 4 0 = true := by decide
end

private theorem slice_complete (r : ℕ) (hr : r = 3 ∨ r = 4) (a c : ℕ)
    (h : a+c ≤ r) : slice r a c = true := by
  have ha : a ≤ 4 := by omega
  have hc : c ≤ 4 := by omega
  rcases hr with rfl | rfl <;> interval_cases a <;> interval_cases c
  all_goals first | (exfalso; omega) |
    simp only [slice_3_0_0, slice_3_0_1, slice_3_0_2, slice_3_0_3, slice_3_1_0,
      slice_3_1_1, slice_3_1_2, slice_3_2_0, slice_3_2_1, slice_3_3_0,
      slice_4_0_0, slice_4_0_1, slice_4_0_2, slice_4_0_3, slice_4_0_4,
      slice_4_1_0, slice_4_1_1, slice_4_1_2, slice_4_1_3, slice_4_2_0,
      slice_4_2_1, slice_4_2_2, slice_4_3_0, slice_4_3_1, slice_4_4_0]

/-- A single class of size three or four has a certified cycle
decomposition under the degree, cut and multiplicity bounds. -/
theorem exists_legal_partition (p : Profile) (r : ℕ) (hr : r = 3 ∨ r = 4)
    (hMarked : p 0 + p 2 + p 4 = r) (hUnmarked : p 1 + p 3 + p 5 = r)
    (hRest : p 6 + p 7 + p 8 ≤ 5) (hAdmissible : admissible p = true) :
    ∃ L : List (Fin 4 × Shape), (∀ c ∈ L, legal c = true) ∧
      ∀ i, (L.map (fun c => usage c.2 i)).sum = p i := by
  have hEq : p = profile (p 0) (p 1) (p 2) (p 3) (r-p 0-p 2) (r-p 1-p 3) (p 6) (p 7) (p 8) := by
    funext i
    fin_cases i <;> simp [profile, Matrix.cons_val] <;> omega
  have hp : p ∈ casesFor r (p 0) (p 2) := by
    have hm := mem_casesFor r (p 0) (p 1) (p 2) (p 3) (p 6) (p 7) (p 8)
      (by omega) hRest (congrArg admissible hEq ▸ hAdmissible)
    exact (congrArg (fun q => q ∈ casesFor r (p 0) (p 2)) hEq).mpr hm
  exact decomposes_sound 6 p (List.all_eq_true.mp (slice_complete r hr _ _ (by omega)) p hp)

end OverfullWork.ChenShan.FourClassProfiles
