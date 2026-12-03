module

public import OverfullWork.ChenShanFanZhangCatalogueMatch
public import OverfullWork.ChenShanFanZhangThreeClassLayouts
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

open Finset

abbrev Endpoints := List (Fin 4 × Fin 4)

def vertices : List (Fin 4) := List.finRange 4

def incidentBit (p : Fin 4 × Fin 4) (v : Fin 4) : Bool :=
  p.1 == v || p.2 == v

def orientPair (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if p.2 < p.1 then p.swap else p

def normalizeEndpoints (P : Endpoints) : Endpoints :=
  (P.map orientPair).mergeSort (fun p q => decide (4*p.1.val+p.2.val ≤ 4*q.1.val+q.2.val))

def layoutDegree (P : Endpoints) (v : Fin 4) : ℕ :=
  (P.filter (fun p => incidentBit p v)).length

def boundedLayout (P : Endpoints) : Bool :=
  (8 ≤ P.length && P.length ≤ 11) && layoutDegree P 0 == 6 &&
    vertices.all (fun v => (layoutDegree P v ≤ 6) && layoutDegree P v % 2 == 0) &&
    (2 ≤ (vertices.filter (fun v => layoutDegree P v == 6)).length)

/-- Collapse different traversals of an unmarked multigraph to the same
ordered list of unordered endpoint pairs. -/
def layoutsForScan : List Endpoints :=
  (((threeClassLayouts 0).filter boundedLayout).map normalizeEndpoints).eraseDups

private theorem listCount_by_indices {A : Type*} [DecidableEq A] (P : List A) (a : A) :
    ((univ : Finset (Fin P.length)).filter (fun e => P.get e = a)).card =
      P.countP (fun x => decide (x = a)) := by
  have hFin : (List.finRange P.length).toFinset = (univ : Finset (Fin P.length)) := by
    ext e
    simp
  have hMap : (List.finRange P.length).map P.get = P := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_get]
  have hEq : ((List.finRange P.length).map P.get).countP (fun x => decide (x = a)) =
      (List.finRange P.length).countP (fun e => decide (P.get e = a)) := by
    rw [List.countP_map]
    rfl
  rw [← hFin,(List.nodup_finRange _).card_eq_countP,← hEq,hMap]

private theorem coordinate_equiv_of_perm {A : Type*} [DecidableEq A] (P Q : List A)
    (h : List.Perm P Q) :
    ∃ φ : Fin P.length ≃ Fin Q.length, ∀ e, P.get e = Q.get (φ e) := by
  let fiber (a : A) : {e // P.get e = a} ≃ {e // Q.get e = a} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype,listCount_by_indices]
      exact h.countP_eq _)
  let φ := (Equiv.sigmaFiberEquiv P.get).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv Q.get))
  exact ⟨φ,fun e => ((fiber (P.get e)) ⟨e,rfl⟩).property.symm⟩

/-- Sorting the endpoint pairs permutes the indices and may reverse
individual edges. It preserves each actual edge copy. -/
theorem normalizeEndpoints_coordinates (P : Endpoints) :
    ∃ φ : Fin (normalizeEndpoints P).length ≃ Fin P.length,
      ∀ e, (normalizeEndpoints P).get e = P.get (φ e) ∨
        (normalizeEndpoints P).get e = (P.get (φ e)).swap := by
  obtain ⟨ψ,hψ⟩ := coordinate_equiv_of_perm (normalizeEndpoints P) (P.map orientPair)
    (List.mergeSort_perm _ _)
  let σ : Fin (P.map orientPair).length ≃ Fin P.length := finCongr (by simp)
  refine ⟨ψ.trans σ,fun e => ?_⟩
  have he : (normalizeEndpoints P).get e = orientPair (P.get (σ (ψ e))) := by
    rw [hψ]
    change (P.map orientPair)[(ψ e).val] = _
    simp [σ]
  change (normalizeEndpoints P).get e = P.get (σ (ψ e)) ∨
    (normalizeEndpoints P).get e = (P.get (σ (ψ e))).swap
  rw [he]
  unfold orientPair
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every bounded layout rooted at zero contributes its normalized
endpoint list to the scan. -/
theorem normalizeEndpoints_mem_layoutsForScan (P : Endpoints)
    (hP : P ∈ threeClassLayouts 0) (hBound : boundedLayout P = true) :
    normalizeEndpoints P ∈ layoutsForScan := by
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨P,List.mem_filter.mpr ⟨hP,hBound⟩,rfl⟩

theorem layoutDegree_eq_card (P : Endpoints) (v : Fin 4) :
    layoutDegree P v = (quotientIncidences P.get univ v).card := by
  classical
  have hFin : (List.finRange P.length).toFinset = (univ : Finset (Fin P.length)) := by
    ext e
    simp
  have hMap : (List.finRange P.length).map P.get = P := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_get]
  have hEq :
      (List.finRange P.length).countP (fun e => decide (ShannonColouring.Incident P.get e v)) =
        P.countP (fun p => incidentBit p v) := by
    have hBool (e : Fin P.length) :
        decide (ShannonColouring.Incident P.get e v) = incidentBit (P.get e) v := by
      have hInc : incidentBit (P.get e) v = true ↔ ShannonColouring.Incident P.get e v := by
        simp only [incidentBit,ShannonColouring.Incident,Bool.or_eq_true,beq_iff_eq]
      exact Bool.eq_iff_iff.mpr
        ((@decide_eq_true_iff (ShannonColouring.Incident P.get e v) (Classical.propDecidable _)).trans hInc.symm)
    simp only [hBool]
    have h := congrArg (fun U : Endpoints => U.countP (fun p => incidentBit p v)) hMap
    rw [List.countP_map] at h
    exact h
  unfold layoutDegree quotientIncidences
  rw [← hFin,(List.nodup_finRange _).card_eq_countP,← List.countP_eq_length_filter]
  exact hEq.symm

private theorem boundedLayout_of_degrees (P : Endpoints) (hSize : 8 ≤ P.length ∧ P.length ≤ 11)
    (hRoot : layoutDegree P 0 = 6)
    (hDeg : ∀ v, layoutDegree P v ≤ 6) (hEven : ∀ v, Even (layoutDegree P v))
    (hOther : ∃ w ≠ 0, layoutDegree P w = 6) : boundedLayout P = true := by
  obtain ⟨w,hw,hw'⟩ := hOther
  let T := vertices.filter (fun v => layoutDegree P v == 6)
  have h0 : (0 : Fin 4) ∈ T := List.mem_filter.mpr
    ⟨List.mem_finRange _,beq_iff_eq.mpr hRoot⟩
  have hwT : w ∈ T := List.mem_filter.mpr
    ⟨List.mem_finRange _,beq_iff_eq.mpr hw'⟩
  have hSub : ({0,w} : Finset (Fin 4)) ⊆ T.toFinset := by
    exact insert_subset (List.mem_toFinset.mpr h0) (singleton_subset_iff.mpr (List.mem_toFinset.mpr hwT))
  have hCount := (card_le_card hSub).trans (List.toFinset_card_le T)
  rw [card_pair hw.symm] at hCount
  unfold boundedLayout
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨hSize,hRoot⟩,List.all_eq_true.mpr (fun v _ => by
    simp [hDeg v,Nat.even_iff.mp (hEven v)])⟩,hCount⟩

/-- A discharge with the remaining degree bounds can be indexed by one
of the normalized scan layouts. -/
theorem exists_normalized_layout {E L : Type*} {ends : E → Fin 4 × Fin 4}
    {label : Fin 4 → E → L} {F M : Finset E}
    (shape : ThreeClassCircuitShape ends label F M 0)
    (hMarked : M ⊆ quotientIncidences ends F 0)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hSize : 8 ≤ F.card ∧ F.card ≤ 11)
    (hRoot : (quotientIncidences ends F 0).card = 6)
    (hDeg : ∀ v, (quotientIncidences ends F v).card ≤ 6)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hOther : ∃ w ≠ 0, (quotientIncidences ends F w).card = 6) :
    ∃ P ∈ layoutsForScan, ∃ φ : Fin P.length ≃ ↥F,
      ∀ e, ends (φ e).val = P.get e ∨ ends (φ e).val = (P.get e).swap := by
  obtain ⟨P,hP,φ,hEnds⟩ := shape.exists_layout_coordinates hMarked hLoop
  have hLen : P.length = F.card := by simpa using Fintype.card_congr φ
  have hTransfer := (layout_counts_preserved ends F P φ (fun _ => ∅) (fun _ => ∅) hEnds
    (by simp)).1
  have hAt (v : Fin 4) : layoutDegree P v = (quotientIncidences ends F v).card :=
    (layoutDegree_eq_card P v).trans (hTransfer v)
  have hBound : boundedLayout P = true := by
    apply boundedLayout_of_degrees
    · simpa only [hLen] using hSize
    · rwa [hAt]
    · simpa only [hAt] using hDeg
    · simpa only [hAt] using hEven
    · simpa only [hAt] using hOther
  obtain ⟨ψ,hψ⟩ := normalizeEndpoints_coordinates P
  refine ⟨normalizeEndpoints P,normalizeEndpoints_mem_layoutsForScan P hP hBound,ψ.trans φ,?_⟩
  intro e
  change ends (φ (ψ e)).val = (normalizeEndpoints P).get e ∨
    ends (φ (ψ e)).val = ((normalizeEndpoints P).get e).swap
  rcases hψ e with he | he
  · rw [he]
    exact hEnds (ψ e)
  · rw [he,Prod.swap_swap,or_comm]
    exact hEnds (ψ e)

/-- Count set bits without building the list of their indices. -/
def maskCard (m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 0 (fun b _ n => b.toNat + n) m

theorem maskCard_eq_bitIndices_length (m : ℕ) : maskCard m = m.bitIndices.length := by
  induction m using Nat.binaryRec with
  | zero => simp [maskCard]
  | bit b n ih =>
    unfold maskCard at *
    rw [Nat.binaryRec_eq _ _ (Or.inl rfl)]
    cases b
    · simpa [Nat.bitIndices_bit_false] using ih
    · rw [Nat.bitIndices_bit_true, List.length_cons, List.length_map, ih]
      simp [Nat.add_comm]

def maskOfIndices : List ℕ → ℕ
  | [] => 0
  | i :: W => (2^i) ||| maskOfIndices W

theorem testBit_maskOfIndices (W : List ℕ) (i : ℕ) :
    (maskOfIndices W).testBit i = decide (i ∈ W) := by
  induction W with
  | nil => simp [maskOfIndices]
  | cons j W ih =>
    simp [maskOfIndices,Nat.testBit_lor,Nat.testBit_two_pow,ih,eq_comm]

theorem maskCard_maskOfIndices (W : List ℕ) :
    maskCard (maskOfIndices W) = W.toFinset.card := by
  have hEq : (maskOfIndices W).bitIndices.toFinset = W.toFinset := by
    ext i
    simp [testBit_maskOfIndices]
  rw [maskCard_eq_bitIndices_length,← List.toFinset_card_of_nodup Nat.bitIndices_nodup,hEq]

theorem maskCard_and (a b : ℕ) :
    maskCard (a &&& b) = (a.bitIndices.toFinset ∩ b.bitIndices.toFinset).card := by
  have hEq : (a &&& b).bitIndices.toFinset = a.bitIndices.toFinset ∩ b.bitIndices.toFinset := by
    ext i
    simp [Nat.testBit_land, Bool.and_eq_true]
  rw [maskCard_eq_bitIndices_length,← List.toFinset_card_of_nodup Nat.bitIndices_nodup,hEq]

def edgeMask (P : Endpoints) (f : Fin 4 × Fin 4 → Bool) : ℕ :=
  maskOfIndices ((P.zipIdx.filter (fun x => f x.1)).map Prod.snd)

def geometricCuts (P : Endpoints) : List (ℕ × ℕ) :=
  (List.range 7).map fun i =>
    let shore := 2*(i+1)
    (shore,edgeMask P (fun (u,v) => shore.testBit u.val != shore.testBit v.val))

structure CircuitMask where
  copies : ℕ
  active : ℕ
  length : ℕ

def circuitMasks (P : Endpoints) (cuts : List (ℕ × ℕ)) (inc : Fin 4 → ℕ) : List CircuitMask := do
  let len ← [2,3,4]
  let copies ← (List.range P.length).sublistsLen len
  let m := maskOfIndices copies
  let degrees := vertices.map (fun v => maskCard (m &&& inc v))
  if degrees.all (fun d => d == 0 || d == 2) then
    let active := maskOfIndices ((vertices.filter (fun v => maskCard (m &&& inc v) == 2)).map Fin.val)
    if cuts.all (fun (S,C) => (active &&& S) == 0 || (active &&& S) == active || (m &&& C) != 0) then
      pure ⟨m,active,len⟩
    else []
  else []

def localMarkOptions (inc : ℕ) (cuts : List (ℕ × ℕ)) : List ℕ :=
  if maskCard inc == 6 then
    ((inc.bitIndices.sublistsLen 3).map maskOfIndices).filter (fun m =>
      cuts.all (fun (_,C) => 2*maskCard (m &&& C) ≤ maskCard C))
  else []

/-- Every three-element subset of a degree-six incidence set that
passes the cut bounds can be selected by the enumerator. -/
theorem localMarkOptions_complete (inc : ℕ) (cuts : List (ℕ × ℕ))
    (S : Finset ℕ) (hS : S ⊆ inc.bitIndices.toFinset) (hSize : S.card = 3)
    (hDegree : maskCard inc = 6)
    (hCuts : ∀ c ∈ cuts, 2 * (S ∩ c.2.bitIndices.toFinset).card ≤ maskCard c.2) :
    let W := inc.bitIndices.filter (fun e => decide (e ∈ S))
    maskOfIndices W ∈ localMarkOptions inc cuts := by
  let W := inc.bitIndices.filter (fun e => decide (e ∈ S))
  have hSet : W.toFinset = S := by
    ext i
    simp only [W,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (hS h),h⟩⟩
  have hN : W.Nodup := Nat.bitIndices_nodup.filter _
  have hLen : W.length = 3 := by
    rw [← List.toFinset_card_of_nodup hN,hSet,hSize]
  unfold localMarkOptions
  simp only [hDegree,beq_self_eq_true,ite_true]
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    exact ⟨W,List.mem_sublistsLen.mpr ⟨List.filter_sublist, hLen⟩,rfl⟩
  · apply List.all_eq_true.mpr
    intro c hc
    apply decide_eq_true
    rw [maskCard_and,show (maskOfIndices W).bitIndices.toFinset = S by
      ext i
      simp [testBit_maskOfIndices,← hSet]]
    exact hCuts c hc

structure DischargeMask where
  distinguished : ℕ
  start : ℕ
  bad : ℕ
  last : ℕ

def dischargeMasks (circuits digons : List CircuitMask) (full : ℕ) (root : Fin 4) :
    List DischargeMask := do
  let S ← circuits.filter (fun C => C.active.testBit root.val)
  let G ← digons.filter (fun C =>
    (S.copies &&& C.copies) == 0 && (S.active &&& C.active) == (1 <<< root.val))
  let rest := full ^^^ (S.copies ||| G.copies)
  let B ← circuits.filter (fun C => (C.copies &&& rest) == C.copies && C.active.testBit root.val)
  let last := rest ^^^ B.copies
  if digons.any (fun C => C.copies == last) then
    pure ⟨S.copies,G.copies,B.copies,last⟩
  else []

def rootMarksFit (m : ℕ) (s : DischargeMask) : Bool :=
  maskCard (s.distinguished &&& m) == 2 && (s.start &&& m) == 0 &&
    maskCard (s.bad &&& m) == 1 && (s.last &&& m) == 0

def legalAway (C : ℕ) (marks : Fin 4 → ℕ) (root : Fin 4) : Bool :=
  vertices.all (fun v => v == root || maskCard (C &&& marks v) ≤ 1)

def hasDischargeMask (shapes : List DischargeMask) (marks : Fin 4 → ℕ) (root : Fin 4) : Bool :=
  shapes.any (fun s =>
    rootMarksFit (marks root) s && legalAway s.distinguished marks root &&
    legalAway s.start marks root && legalAway s.bad marks root && legalAway s.last marks root)

def profileOfMasks (P : Endpoints) (marks : Fin 4 → ℕ) : Profile :=
  P.zipIdx.map fun ((u,v),i) => ⟨u,v,(marks u).testBit i,(marks v).testBit i⟩

/-- Enumerate the admissible profiles with a fixed marking at vertex zero. -/
def candidatesWithRootMark (P : Endpoints) (shapes : Fin 4 → List DischargeMask)
    (opts : Fin 4 → List ℕ) (a : ℕ) : List Profile := do
  let b ← 0 :: opts 1
  let c ← 0 :: opts 2
  let d ← 0 :: opts 3
  let marks : Fin 4 → ℕ := ![a,b,c,d]
  if (2 ≤ (vertices.filter (fun v => marks v != 0)).length) &&
      vertices.all (fun v => marks v == 0 || hasDischargeMask (shapes v) marks v) then
    pure (sortedCopies (profileOfMasks P marks))
  else []

def scanShapes (P : Endpoints) : Fin 4 → List DischargeMask :=
  let cuts := geometricCuts P
  let inc v := edgeMask P (fun p => incidentBit p v)
  let circuits := circuitMasks P cuts inc
  let digons := circuits.filter (fun C => C.length == 2)
  let full := (1 <<< P.length)-1
  ![dischargeMasks circuits digons full 0,dischargeMasks circuits digons full 1,
    dischargeMasks circuits digons full 2,dischargeMasks circuits digons full 3]

def scanOptions (P : Endpoints) (shapes : Fin 4 → List DischargeMask) (v : Fin 4) : List ℕ :=
  (localMarkOptions (edgeMask P (fun p => incidentBit p v)) (geometricCuts P)).filter
    (fun m => (shapes v).any (rootMarksFit m))

/-- Enumerate the mark assignments that satisfy the cut bounds and
have a discharge partition at each marked vertex. -/
def candidatesOn (P : Endpoints) : List Profile :=
  let cuts := geometricCuts P
  let inc v := edgeMask P (fun p => incidentBit p v)
  let circuits := circuitMasks P cuts inc
  let digons := circuits.filter (fun C => C.length == 2)
  let full := (1 <<< P.length)-1
  let shapes : Fin 4 → List DischargeMask := ![
    dischargeMasks circuits digons full 0,dischargeMasks circuits digons full 1,
    dischargeMasks circuits digons full 2,dischargeMasks circuits digons full 3]
  let opts v := (localMarkOptions (inc v) cuts).filter (fun m => (shapes v).any (rootMarksFit m))
  do
    let a ← opts 0
    let b ← 0 :: opts 1
    let c ← 0 :: opts 2
    let d ← 0 :: opts 3
    let marks : Fin 4 → ℕ := ![a,b,c,d]
    if (2 ≤ (vertices.filter (fun v => marks v != 0)).length) &&
        vertices.all (fun v => marks v == 0 || hasDischargeMask (shapes v) marks v) then
      pure (sortedCopies (profileOfMasks P marks))
    else []

theorem mem_catalogueKeys_of_root_checks (P : Endpoints)
    (h : ∀ a ∈ scanOptions P (scanShapes P) 0,
      ∀ p ∈ candidatesWithRootMark P (scanShapes P) (scanOptions P (scanShapes P)) a,
        p ∈ catalogueKeys) :
    ∀ p ∈ candidatesOn P, p ∈ catalogueKeys := by
  intro p hp
  change p ∈ (scanOptions P (scanShapes P) 0).flatMap
    (candidatesWithRootMark P (scanShapes P) (scanOptions P (scanShapes P))) at hp
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
  exact h a ha p hp

/-- Validate candidates using separately computed discharge lists, mark options,
and a local list of indexed catalogue witnesses. -/
theorem mem_catalogueKeys_of_staged_checks (P : Endpoints)
    (shapes : Fin 4 → List DischargeMask) (options : Fin 4 → List ℕ)
    (keys : List (Fin catalogue.length × Fin vertexPermutations.length))
    (hShapes : scanShapes P = shapes) (hOptions : scanOptions P shapes = options)
    (hChecks : ∀ a ∈ options 0, (candidatesWithRootMark P shapes options a).all
      (fun p => keys.any (fun (i,j) => decide (p = catalogueKeyAt i j))) = true) :
    ∀ p ∈ candidatesOn P, p ∈ catalogueKeys := by
  apply mem_catalogueKeys_of_root_checks
  rw [hShapes,hOptions]
  intro a ha p hp
  have hMatch := List.all_eq_true.mp (hChecks a ha) p hp
  obtain ⟨⟨i,j⟩,_,hEq⟩ := List.any_eq_true.mp hMatch
  exact of_decide_eq_true hEq ▸ catalogueKeyAt_mem i j

def scanCandidates : List Profile :=
  (layoutsForScan.flatMap candidatesOn).eraseDups

/-- Counts for a replay with `#eval scanSummary`. The third count is
the number of distinct scan profiles absent from the verified catalogue. -/
def scanSummary : ℕ × ℕ × ℕ :=
  let candidates := scanCandidates
  let keys := catalogueKeys.eraseDups
  (layoutsForScan.length,candidates.length,
    (candidates.filter (fun p => !(keys.any (fun k => decide (k = p))))).length)

end OverfullWork.ChenShan.ThreeClassCertificate
