module

public import OverfullWork.ChenShanFanZhangCatalogueScan
public import Mathlib.Data.List.Enum

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

open Finset ShannonColouring

def indexList {n : ℕ} (C : Finset (Fin n)) : List ℕ :=
  (List.range n).filter (fun i => decide (i ∈ C.image Fin.val))

def indexMask {n : ℕ} (C : Finset (Fin n)) : ℕ :=
  maskOfIndices (indexList C)

theorem mem_indexList {n : ℕ} (C : Finset (Fin n)) (i : ℕ) :
    i ∈ indexList C ↔ ∃ e ∈ C, e.val = i := by
  simp only [indexList,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_image]
  exact ⟨And.right,fun ⟨e,he,h⟩ => ⟨h ▸ e.isLt,e,he,h⟩⟩

theorem testBit_indexMask {n : ℕ} (C : Finset (Fin n)) (i : ℕ) :
    (indexMask C).testBit i = true ↔ ∃ e ∈ C, e.val = i := by
  rw [indexMask,testBit_maskOfIndices,decide_eq_true_eq,mem_indexList]

theorem testBit_indexMask_fin {n : ℕ} (C : Finset (Fin n)) (i : Fin n) :
    (indexMask C).testBit i.val = true ↔ i ∈ C := by
  rw [testBit_indexMask]
  exact ⟨fun ⟨e,he,h⟩ => Fin.ext h ▸ he,fun he => ⟨i,he,rfl⟩⟩

theorem indexList_toFinset {n : ℕ} (C : Finset (Fin n)) :
    (indexList C).toFinset = C.image Fin.val := by
  ext i
  simp only [List.mem_toFinset,mem_indexList,mem_image]

theorem length_indexList {n : ℕ} (C : Finset (Fin n)) : (indexList C).length = C.card := by
  have hN : (indexList C).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hN,indexList_toFinset,card_image_of_injective _ Fin.val_injective]

theorem maskCard_indexMask {n : ℕ} (C : Finset (Fin n)) : maskCard (indexMask C) = C.card := by
  rw [indexMask,maskCard_maskOfIndices,indexList_toFinset,card_image_of_injective _ Fin.val_injective]

theorem indexMask_inter {n : ℕ} (A B : Finset (Fin n)) :
    indexMask (A ∩ B) = indexMask A &&& indexMask B := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases h : i < n
  · let e : Fin n := ⟨i,h⟩
    change (indexMask (A ∩ B)).testBit e.val = true ↔ (indexMask A &&& indexMask B).testBit e.val = true
    simp [Nat.testBit_land,Bool.and_eq_true,testBit_indexMask_fin]
  · simp only [Nat.testBit_land,Bool.and_eq_true,testBit_indexMask]
    exact ⟨fun ⟨e,he,hi⟩ => (h (hi ▸ e.isLt)).elim,
      fun ⟨⟨e,he,hi⟩,_⟩ => (h (hi ▸ e.isLt)).elim⟩

theorem indexMask_empty {n : ℕ} : indexMask (∅ : Finset (Fin n)) = 0 := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [testBit_indexMask]

theorem indexMask_eq_zero_iff {n : ℕ} (C : Finset (Fin n)) : indexMask C = 0 ↔ C = ∅ := by
  constructor
  · intro h
    have hc := maskCard_indexMask C
    rw [h] at hc
    exact card_eq_zero.mp hc.symm
  · rintro rfl
    exact indexMask_empty

theorem indexMask_union {n : ℕ} (A B : Finset (Fin n)) :
    indexMask (A ∪ B) = indexMask A ||| indexMask B := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases h : i < n
  · let e : Fin n := ⟨i,h⟩
    change (indexMask (A ∪ B)).testBit e.val = true ↔ (indexMask A ||| indexMask B).testBit e.val = true
    simp [Bool.or_eq_true,testBit_indexMask_fin]
  · simp only [Nat.testBit_lor,Bool.or_eq_true,testBit_indexMask]
    exact ⟨fun ⟨e,_,he⟩ => (h (he ▸ e.isLt)).elim,
      fun hh => hh.elim (fun ⟨e,_,he⟩ => (h (he ▸ e.isLt)).elim)
        (fun ⟨e,_,he⟩ => (h (he ▸ e.isLt)).elim)⟩

theorem indexMask_sdiff {n : ℕ} (A B : Finset (Fin n)) (hBA : B ⊆ A) :
    indexMask (A \ B) = indexMask A ^^^ indexMask B := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  by_cases h : i < n
  · let e : Fin n := ⟨i,h⟩
    change (indexMask (A \ B)).testBit e.val = (indexMask A ^^^ indexMask B).testBit e.val
    rw [Nat.testBit_xor]
    have hTest (D : Finset (Fin n)) : (indexMask D).testBit e.val = decide (e ∈ D) :=
      Bool.eq_iff_iff.mpr (by simp only [testBit_indexMask_fin,decide_eq_true_eq])
    simp only [hTest,mem_sdiff]
    by_cases he : e ∈ B
    · simp [he,hBA he]
    · by_cases ha : e ∈ A <;> simp [ha,he]
  · have hOff (D : Finset (Fin n)) : (indexMask D).testBit i = false :=
      Bool.eq_false_iff.mpr (fun hh => by
        obtain ⟨e,_,he⟩ := (testBit_indexMask _ _).mp hh
        exact h (he ▸ e.isLt))
    simp [hOff]

theorem indexMask_univ (n : ℕ) : indexMask (univ : Finset (Fin n)) = (1 <<< n)-1 := by
  rw [Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [testBit_indexMask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨fun ⟨e,_,h⟩ => h ▸ e.isLt,fun h => ⟨⟨i,h⟩,mem_univ _,rfl⟩⟩

theorem indexMask_singleton {n : ℕ} (v : Fin n) : indexMask ({v} : Finset (Fin n)) = 1 <<< v.val := by
  rw [Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [testBit_indexMask,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  exact ⟨fun ⟨e,he,hh⟩ => he ▸ hh,fun h => ⟨v,rfl,h⟩⟩

theorem edgeMask_eq_indexMask (P : Endpoints) (f : Fin 4 × Fin 4 → Bool) :
    edgeMask P f = indexMask ((univ : Finset (Fin P.length)).filter (fun e => f (P.get e) = true)) := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [edgeMask,testBit_maskOfIndices,decide_eq_true_eq,testBit_indexMask]
  simp only [List.mem_map,List.mem_filter,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,⟨hx,hf⟩,rfl⟩
    have hw : ∃ y ∈ P.zipIdx, f y.1 = true ∧ y.2 = x.2 := ⟨x,hx,hf,rfl⟩
    obtain ⟨j,hj,hf',h⟩ := List.exists_mem_zipIdx'.mp hw
    exact ⟨⟨j,hj⟩,hf',h⟩
  · rintro ⟨e,hf,rfl⟩
    have hw : ∃ y ∈ P.zipIdx, f y.1 = true ∧ y.2 = e.val :=
      List.exists_mem_zipIdx'.mpr ⟨e.val,e.isLt,hf,rfl⟩
    obtain ⟨x,hx,hf',h⟩ := hw
    exact ⟨x,⟨hx,hf'⟩,h⟩

theorem incident_edgeMask (P : Endpoints) (v : Fin 4) :
    edgeMask P (fun p => incidentBit p v) = indexMask (quotientIncidences P.get univ v) := by
  classical
  rw [edgeMask_eq_indexMask]
  congr 1
  apply filter_congr
  intro e _
  simp only [incidentBit,Bool.or_eq_true,beq_iff_eq,Incident]

def shoreOfMask (m : ℕ) : Finset (Fin 4) := univ.filter (fun v => m.testBit v.val = true)

theorem crossing_edgeMask (P : Endpoints) (m : ℕ) :
    edgeMask P (fun (u,v) => m.testBit u.val != m.testBit v.val) =
      indexMask (crossingCopies P.get univ (shoreOfMask m)) := by
  classical
  rw [edgeMask_eq_indexMask]
  congr 1
  apply filter_congr
  intro e _
  unfold CopyCrosses
  simp only [shoreOfMask,mem_filter,mem_univ,true_and]
  cases m.testBit (P.get e).1.val <;> cases m.testBit (P.get e).2.val <;> decide

theorem mem_geometricCuts_count (P : Endpoints) (c : ℕ × ℕ) (hc : c ∈ geometricCuts P) :
    c.2 = indexMask (crossingCopies P.get univ (shoreOfMask c.1)) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact crossing_edgeMask P _

/-- Mask intersection computes the number of incidences at a vertex in
the chosen family, including when this family is a digon. -/
theorem fragment_degree_mask (P : Endpoints) (C : Finset (Fin P.length)) (v : Fin 4) :
    maskCard (indexMask C &&& edgeMask P (fun p => incidentBit p v)) =
      (quotientIncidences P.get C v).card := by
  classical
  rw [incident_edgeMask,← indexMask_inter,maskCard_indexMask]
  congr 1
  ext e
  simp [quotientIncidences,mem_inter,mem_filter]

theorem fragment_cut_mask (P : Endpoints) (C : Finset (Fin P.length))
    (c : ℕ × ℕ) (hc : c ∈ geometricCuts P) :
    indexMask C &&& c.2 = indexMask (crossingCopies P.get C (shoreOfMask c.1)) := by
  classical
  rw [mem_geometricCuts_count P c hc,← indexMask_inter]
  congr 1
  ext e
  simp [crossingCopies,mem_inter,mem_filter]

theorem active_and_shore (A : Finset (Fin 4)) (m : ℕ) :
    indexMask A &&& m = indexMask (A ∩ shoreOfMask m) := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases hi : i < 4
  · let e : Fin 4 := ⟨i,hi⟩
    change (indexMask A &&& m).testBit e.val = true ↔
      (indexMask (A ∩ shoreOfMask m)).testBit e.val = true
    simp [Nat.testBit_land,Bool.and_eq_true,testBit_indexMask_fin,shoreOfMask]
  · simp only [Nat.testBit_land,Bool.and_eq_true,testBit_indexMask]
    exact ⟨fun ⟨⟨e,_,h⟩,_⟩ => (hi (h ▸ e.isLt)).elim,
      fun ⟨e,_,h⟩ => (hi (h ▸ e.isLt)).elim⟩

private theorem deg_pos_iff_active (P : Endpoints) (C : Finset (Fin P.length)) (v : Fin 4) :
    0 < (quotientIncidences P.get C v).card ↔ v ∈ circuitVertices P.get C := by
  classical
  simp only [circuitVertices,mem_filter,mem_univ,true_and,card_pos]

/-- A genuine loopless quotient circuit contributes its own mask to the
executable list of candidate circuits. In particular the cut test
never discards a connected circuit. -/
theorem circuitMasks_complete (P : Endpoints) (C : Finset (Fin P.length))
    (hC : IsQuotientCircuit P.get C) (hLoop : ∀ e ∈ C, (P.get e).1 ≠ (P.get e).2) :
    (⟨indexMask C,indexMask (circuitVertices P.get C),C.card⟩ : CircuitMask) ∈
      circuitMasks P (geometricCuts P) (fun v => edgeMask P (fun p => incidentBit p v)) := by
  classical
  let V := circuitVertices P.get C
  let degree v := maskCard (indexMask C &&& edgeMask P (fun p => incidentBit p v))
  have hD (v : Fin 4) : degree v = (quotientIncidences P.get C v).card := fragment_degree_mask P C v
  have hTwo (v : Fin 4) : degree v = 2 ↔ v ∈ V := by
    rw [hD]
    exact ⟨fun h => (deg_pos_iff_active P C v).mp (by omega),
      fun hv => hC.2.1 v (card_pos.mp ((deg_pos_iff_active P C v).mpr hv))⟩
  have hEven : (vertices.map degree).all (fun d => d == 0 || d == 2) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
    by_cases hv : v ∈ V
    · simp [(hTwo v).mpr hv]
    · have hZ : degree v = 0 := by
        rw [hD]
        exact Nat.eq_zero_of_not_pos (fun h => hv ((deg_pos_iff_active P C v).mp h))
      simp [hZ]
  have hActive : maskOfIndices ((vertices.filter (fun v => degree v == 2)).map Fin.val) = indexMask V := by
    apply Nat.eq_iff_testBit_eq.mpr
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [testBit_maskOfIndices,decide_eq_true_eq,testBit_indexMask]
    simp only [List.mem_map,List.mem_filter,vertices,List.mem_finRange,true_and,beq_iff_eq,hTwo]
  have hCuts : (geometricCuts P).all (fun (S,K) =>
      (indexMask V &&& S) == 0 || (indexMask V &&& S) == indexMask V || (indexMask C &&& K) != 0) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨S,K⟩ hSK
    have hRew := fragment_cut_mask P C (S,K) hSK
    change indexMask C &&& K = _ at hRew
    change (((indexMask V &&& S) == 0) || ((indexMask V &&& S) == indexMask V) ||
      ((indexMask C &&& K) != 0)) = true
    rw [hRew,active_and_shore]
    by_cases h0 : crossingCopies P.get C (shoreOfMask S) = ∅
    · have hz := (circuit_crossing_zero_iff P.get C hC (shoreOfMask S)).mp (by rw [h0,card_empty])
      rcases hz with hSub | hDis
      · have hI : V ∩ shoreOfMask S = V := inter_eq_left.mpr hSub
        simp [hI]
      · have hI : V ∩ shoreOfMask S = ∅ := disjoint_iff_inter_eq_empty.mp hDis
        simp [hI,indexMask_empty]
    · have hn : indexMask (crossingCopies P.get C (shoreOfMask S)) ≠ 0 :=
        fun hz => h0 ((indexMask_eq_zero_iff _).mp hz)
      simp [hn]
  have hUpper : C.card ≤ 4 := by
    simpa using quotient_circuit_card_le_order P.get C hLoop hC
  have hLower : 2 ≤ C.card := by
    obtain ⟨e,he⟩ := hC.1
    let v := (P.get e).1
    have hN : (quotientIncidences P.get C v).Nonempty := ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
    have hLe := card_le_card (filter_subset (fun e => Incident P.get e v) C)
    change (quotientIncidences P.get C v).card ≤ C.card at hLe
    rwa [hC.2.1 v hN] at hLe
  have hLen : C.card ∈ ([2,3,4] : List ℕ) := by
    interval_cases C.card <;> decide
  unfold circuitMasks
  apply List.mem_flatMap.mpr
  refine ⟨C.card,hLen,List.mem_flatMap.mpr ⟨indexList C,?_,?_⟩⟩
  · exact List.mem_sublistsLen.mpr ⟨List.filter_sublist,length_indexList C⟩
  · change _ ∈ (if (vertices.map degree).all (fun d => d == 0 || d == 2) then
        let active := maskOfIndices ((vertices.filter fun v => degree v == 2).map Fin.val)
        if (geometricCuts P).all (fun (S,K) =>
          (active &&& S) == 0 || (active &&& S) == active || (indexMask C &&& K) != 0) then
          ([⟨indexMask C,active,C.card⟩] : List CircuitMask) else [] else [])
    simp only [hEven,ite_true,hActive,hCuts,List.mem_singleton]
    rfl

abbrev scanCircuits (P : Endpoints) : List CircuitMask :=
  circuitMasks P (geometricCuts P) (fun v => edgeMask P (fun p => incidentBit p v))

abbrev scanDischarges (P : Endpoints) (v : Fin 4) : List DischargeMask :=
  dischargeMasks (scanCircuits P) ((scanCircuits P).filter (fun C => C.length == 2))
    ((1 <<< P.length)-1) v

/-- The executable discharge search includes any partition into a
distinguished circuit, a starting digon, a bad circuit, and the final digon
with the required intersections. -/
theorem dischargeMasks_complete (P : Endpoints) (v : Fin 4)
    (S G B H : Finset (Fin P.length))
    (hLoop : ∀ e : Fin P.length, (P.get e).1 ≠ (P.get e).2)
    (hS : IsQuotientCircuit P.get S) (hG : IsQuotientCircuit P.get G)
    (hB : IsQuotientCircuit P.get B) (hH : IsQuotientCircuit P.get H)
    (hG2 : G.card = 2) (hH2 : H.card = 2) (hSG : Disjoint S G)
    (hBSub : B ⊆ univ \ (S ∪ G)) (hRest : (univ \ (S ∪ G)) \ B = H)
    (hSv : v ∈ circuitVertices P.get S) (hBv : v ∈ circuitVertices P.get B)
    (hMeet : circuitVertices P.get S ∩ circuitVertices P.get G = {v}) :
    (⟨indexMask S,indexMask G,indexMask B,indexMask H⟩ : DischargeMask) ∈ scanDischarges P v := by
  unfold scanDischarges dischargeMasks
  simp only [List.bind_eq_flatMap,List.mem_flatMap]
  let pack (C : Finset (Fin P.length)) : CircuitMask :=
    ⟨indexMask C,indexMask (circuitVertices P.get C),C.card⟩
  have hPack (C : Finset (Fin P.length)) (hc : IsQuotientCircuit P.get C) :
      pack C ∈ scanCircuits P := circuitMasks_complete P C hc (fun e _ => hLoop e)
  have hRemain : ((1 <<< P.length)-1) ^^^ (indexMask S ||| indexMask G) =
      indexMask ((univ : Finset (Fin P.length)) \ (S ∪ G)) := by
    rw [← indexMask_univ,← indexMask_union,← indexMask_sdiff _ _ (subset_univ _)]
  refine ⟨pack S,List.mem_filter.mpr ⟨hPack S hS,(testBit_indexMask_fin _ _).mpr hSv⟩,?_⟩
  refine ⟨pack G,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hPack G hG,by simp [pack,hG2]⟩,?_⟩,?_⟩
  · change (((indexMask S &&& indexMask G) == 0) &&
      ((indexMask (circuitVertices P.get S) &&& indexMask (circuitVertices P.get G)) ==
        (1 <<< v.val))) = true
    rw [← indexMask_inter,← indexMask_inter,disjoint_iff_inter_eq_empty.mp hSG,indexMask_empty,
      hMeet,indexMask_singleton]
    simp
  refine ⟨pack B,List.mem_filter.mpr ⟨hPack B hB,?_⟩,?_⟩
  · change (((indexMask B &&& (((1 <<< P.length)-1) ^^^ (indexMask S ||| indexMask G))) ==
        indexMask B) && (indexMask (circuitVertices P.get B)).testBit v.val) = true
    rw [hRemain,← indexMask_inter,inter_eq_left.mpr hBSub]
    simp [testBit_indexMask_fin,hBv]
  change _ ∈
    (if ((scanCircuits P).filter (fun C => C.length == 2)).any (fun C =>
      C.copies == ((((1 <<< P.length)-1) ^^^ (indexMask S ||| indexMask G)) ^^^ indexMask B)) then
      [⟨indexMask S,indexMask G,indexMask B,
        (((1 <<< P.length)-1) ^^^ (indexMask S ||| indexMask G)) ^^^ indexMask B⟩] else [] :
      List DischargeMask)
  rw [hRemain,← indexMask_sdiff _ _ hBSub,hRest]
  have hFound : ((scanCircuits P).filter (fun C => C.length == 2)).any (fun C =>
      C.copies == indexMask H) = true :=
    List.any_eq_true.mpr ⟨pack H,List.mem_filter.mpr ⟨hPack H hH,by simp [pack,hH2]⟩,by simp [pack]⟩
  simp [hFound]

theorem rootMarksFit_of_card {n : ℕ} (M S G B H : Finset (Fin n))
    (hS : (S ∩ M).card = 2) (hB : (B ∩ M).card = 1) (hG : Disjoint G M) (hH : Disjoint H M) :
    rootMarksFit (indexMask M) ⟨indexMask S,indexMask G,indexMask B,indexMask H⟩ = true := by
  unfold rootMarksFit
  simp only [← indexMask_inter,maskCard_indexMask,hS,hB,
    disjoint_iff_inter_eq_empty.mp hG,disjoint_iff_inter_eq_empty.mp hH,indexMask_empty]
  decide

theorem legalAway_of_card {n : ℕ} (C : Finset (Fin n)) (M : Fin 4 → Finset (Fin n)) (v : Fin 4)
    (h : ∀ w ≠ v, (C ∩ M w).card ≤ 1) :
    legalAway (indexMask C) (fun w => indexMask (M w)) v = true := by
  apply List.all_eq_true.mpr
  intro w _
  change ((w == v) || decide (maskCard (indexMask C &&& indexMask (M w)) ≤ 1)) = true
  rw [← indexMask_inter,maskCard_indexMask]
  by_cases hw : w = v
  · simp [hw]
  · simp [hw,h w hw]

/-- A discharge witness on the indexed family passes the executable
test, including the compatibility tests at vertices other than its root. -/
theorem hasDischargeMask_of_shape {L : Type*} (P : Endpoints) (label : Fin 4 → Fin P.length → L)
    (M : Fin 4 → Finset (Fin P.length)) (v : Fin 4)
    (shape : ThreeClassCircuitShape P.get label univ (M v) v)
    (hLoop : ∀ e : Fin P.length, (P.get e).1 ≠ (P.get e).2)
    (hMark : ∀ w, M w ⊆ quotientIncidences P.get univ w)
    (hLabel : ∀ w e f, e ∈ M w → f ∈ M w → label w e = label w f)
    (hSize : (M v).card = 3) :
    hasDischargeMask (scanDischarges P v) (fun w => indexMask (M w)) v = true := by
  classical
  let a := shape.distinguished
  let g := shape.start
  let b := shape.bad
  let C := shape.blocks
  have hga : g ≠ a := shape.start_ne_distinguished
  have hba : b ≠ a := shape.bad_ne_distinguished
  have hbg : b ≠ g := shape.bad_ne_start
  let T : Finset (Fin shape.count) := {a,g,b}
  have hT : T.card = 3 := by
    dsimp only [T]
    rw [card_insert_of_notMem (by simp [hga.symm,hba.symm]),card_pair hbg.symm]
  have hRem : ((univ : Finset (Fin shape.count)) \ T).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin,hT]
    have := shape.count_eq
    omega
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((univ : Finset (Fin shape.count)) \ T).card by omega)
  have hdT := (mem_sdiff.mp hd).2
  have hda : d ≠ a := fun h => hdT (h ▸ mem_insert_self _ _)
  have hdg : d ≠ g := fun h => hdT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hdb : d ≠ b := fun h => hdT (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hAll : insert d T = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem hdT,hT,card_univ,Fintype.card_fin]
    have := shape.count_eq
    omega
  have hDis (i j : Fin shape.count) (hne : i ≠ j) : Disjoint (C i) (C j) := by
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨k,_,hk⟩ := shape.cover e (mem_univ e)
    exact hne ((hk i hi).trans (hk j hj).symm)
  have hCover (e : Fin P.length) : e ∈ C a ∨ e ∈ C g ∨ e ∈ C b ∨ e ∈ C d := by
    obtain ⟨k,hk,_⟩ := shape.cover e (mem_univ e)
    have hMem : k ∈ insert d T := hAll.symm ▸ mem_univ k
    simp only [T,mem_insert,mem_singleton] at hMem
    rcases hMem with h | h | h | h <;> rw [h] at hk <;> tauto
  have hBSub : C b ⊆ univ \ (C a ∪ C g) := by
    intro e he
    apply mem_sdiff.mpr
    exact ⟨mem_univ _,fun hu => (mem_union.mp hu).elim
      (Finset.disjoint_left.mp (hDis b a hba) he)
      (Finset.disjoint_left.mp (hDis b g hbg) he)⟩
  have hRest : (univ \ (C a ∪ C g)) \ C b = C d := by
    ext e
    simp only [mem_sdiff,mem_univ,true_and,mem_union]
    have h₁ : e ∈ C d → e ∈ C a → False := fun h => Finset.disjoint_left.mp (hDis d a hda) h
    have h₂ : e ∈ C d → e ∈ C g → False := fun h => Finset.disjoint_left.mp (hDis d g hdg) h
    have h₃ : e ∈ C d → e ∈ C b → False := fun h => Finset.disjoint_left.mp (hDis d b hdb) h
    have h₄ := hCover e
    tauto
  have hRoot (i : Fin shape.count) (hP : 0 < (M v ∩ C i).card) : v ∈ circuitVertices P.get (C i) := by
    obtain ⟨e,he⟩ := card_pos.mp hP
    obtain ⟨hm,hi⟩ := mem_inter.mp he
    exact mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨hi,(mem_filter.mp (hMark v hm)).2⟩⟩
  have hMa : (M v ∩ C a).card = 2 := by
    convert shape.marked_distinguished using 2 <;> congr!
  have hMb : (M v ∩ C b).card = 1 := by
    convert shape.marked_bad using 2 <;> congr!
  have ha : v ∈ circuitVertices P.get (C a) := hRoot a (by omega)
  have hb : v ∈ circuitVertices P.get (C b) := hRoot b (by omega)
  have hMeet : circuitVertices P.get (C a) ∩ circuitVertices P.get (C g) = {v} := by
    apply le_antisymm
    · intro x hx
      have hmem := mem_inter.mp hx
      exact shape.start_intersection
        ((@mem_inter (Fin 4) (fun a b => Classical.propDecidable (a = b)) x _ _).mpr hmem)
    · exact singleton_subset_iff.mpr
        (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,shape.start_incident⟩⟩)
  have hUnion : (M v ∩ C a) ∪ (M v ∩ C b) = M v := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint ((hDis a b hba.symm).mono inter_subset_right inter_subset_right),
      hMa,hMb,hSize]
  have hNoMark (i : Fin shape.count) (hia : i ≠ a) (hib : i ≠ b) : Disjoint (C i) (M v) := by
    apply Finset.disjoint_left.mpr
    intro e hi hm
    have hU : e ∈ (M v ∩ C a) ∪ (M v ∩ C b) := hUnion.symm ▸ hm
    rcases mem_union.mp hU with h | h
    · exact Finset.disjoint_left.mp (hDis i a hia) hi (mem_inter.mp h).2
    · exact Finset.disjoint_left.mp (hDis i b hib) hi (mem_inter.mp h).2
  have hCompat (i : Fin shape.count) (w : Fin 4) (hw : w ≠ v) :
      (C i ∩ M w).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨heC,heM⟩ := mem_inter.mp he
    obtain ⟨hfC,hfM⟩ := mem_inter.mp hf
    have heI : e ∈ quotientIncidences P.get (C i) w := mem_filter.mpr ⟨heC,(mem_filter.mp (hMark w heM)).2⟩
    have hfI : f ∈ quotientIncidences P.get (C i) w := mem_filter.mpr ⟨hfC,(mem_filter.mp (hMark w hfM)).2⟩
    by_cases hi : i = a
    · rw [hi] at heI hfI
      exact shape.distinguished_compatible_away w hw e f heI hfI (hLabel w e f heM hfM)
    · exact shape.ordinary_compatible i hi w e f heI hfI (hLabel w e f heM hfM)
  let s : DischargeMask := ⟨indexMask (C a),indexMask (C g),indexMask (C b),indexMask (C d)⟩
  have hS : s ∈ scanDischarges P v :=
    dischargeMasks_complete P v _ _ _ _ hLoop (shape.circuit a).2 (shape.circuit g).2
      (shape.circuit b).2 (shape.circuit d).2 (shape.digons g hga hbg.symm)
      (shape.digons d hda hdb) (hDis a g hga.symm) hBSub hRest ha hb hMeet
  have hRootFits : rootMarksFit (indexMask (M v)) s = true :=
    rootMarksFit_of_card _ _ _ _ _ (by simpa only [inter_comm] using hMa)
      (by simpa only [inter_comm] using hMb) (hNoMark g hga hbg.symm) (hNoMark d hda hdb)
  apply List.any_eq_true.mpr
  refine ⟨s,hS,?_⟩
  change (rootMarksFit (indexMask (M v)) s && legalAway (indexMask (C a)) _ v &&
    legalAway (indexMask (C g)) _ v && legalAway (indexMask (C b)) _ v &&
    legalAway (indexMask (C d)) _ v) = true
  simp only [hRootFits,legalAway_of_card _ M v (hCompat _),Bool.and_self]

theorem indexMask_bits {n : ℕ} (C : Finset (Fin n)) :
    (indexMask C).bitIndices.toFinset = C.image Fin.val := by
  ext i
  simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_indexMask,mem_image]

theorem localMarkOptions_of_indexed_cuts (P : Endpoints) (v : Fin 4) (M : Finset (Fin P.length))
    (hSub : M ⊆ quotientIncidences P.get univ v) (hSize : M.card = 3)
    (hDegree : (quotientIncidences P.get univ v).card = 6)
    (hCuts : ∀ X : Finset (Fin 4), 2*(M ∩ crossingCopies P.get univ X).card ≤
      (crossingCopies P.get univ X).card) :
    indexMask M ∈ localMarkOptions (edgeMask P (fun p => incidentBit p v)) (geometricCuts P) := by
  rw [incident_edgeMask]
  let inc := indexMask (quotientIncidences P.get univ v)
  let S := M.image Fin.val
  have hS : S ⊆ inc.bitIndices.toFinset := by
    rw [show inc.bitIndices.toFinset = _ from indexMask_bits _]
    exact image_mono Fin.val hSub
  have hSize' : S.card = 3 := by
    rw [show S = _ from rfl,card_image_of_injective _ Fin.val_injective,hSize]
  have hCuts' (c : ℕ × ℕ) (hc : c ∈ geometricCuts P) :
      2 * (S ∩ c.2.bitIndices.toFinset).card ≤ maskCard c.2 := by
    rw [mem_geometricCuts_count P c hc,indexMask_bits,maskCard_indexMask]
    change 2 * (M.image Fin.val ∩ _).card ≤ _
    rw [← image_inter _ _ Fin.val_injective,card_image_of_injective _ Fin.val_injective]
    exact hCuts (shoreOfMask c.1)
  have hEq : maskOfIndices (inc.bitIndices.filter (fun e => decide (e ∈ S))) = indexMask M := by
    apply Nat.eq_iff_testBit_eq.mpr
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [testBit_maskOfIndices,decide_eq_true_eq,List.mem_filter,decide_eq_true_eq]
    have hs : i ∈ S ↔ (indexMask M).testBit i = true := by
      change i ∈ M.image Fin.val ↔ _
      rw [mem_image,testBit_indexMask]
    exact ⟨fun h => hs.mp h.2,fun h => ⟨List.mem_toFinset.mp (hS (hs.mpr h)),hs.mpr h⟩⟩
  have h := localMarkOptions_complete inc (geometricCuts P) S hS hSize'
    (by rw [show inc = _ from rfl,maskCard_indexMask,hDegree]) hCuts'
  dsimp only at h
  rwa [hEq] at h

/-- Every marking on the indexed family satisfying the given cut and
discharge hypotheses is represented among the executable candidates. -/
theorem candidatesOn_complete {L : Type*} (P : Endpoints) (label : Fin 4 → Fin P.length → L)
    (M : Fin 4 → Finset (Fin P.length))
    (hLoop : ∀ e : Fin P.length, (P.get e).1 ≠ (P.get e).2)
    (hM : ∀ v, M v ⊆ quotientIncidences P.get univ v ∧
      ((M v).Nonempty → (M v).card = 3 ∧ (quotientIncidences P.get univ v).card = 6))
    (hZero : (M 0).Nonempty)
    (hCenters : 2 ≤ ((univ : Finset (Fin 4)).filter (fun v => (M v).Nonempty)).card)
    (hCuts : ∀ X v, 2 * (M v ∩ crossingCopies P.get univ X).card ≤
      (crossingCopies P.get univ X).card)
    (hLabel : ∀ v e f, e ∈ M v → f ∈ M v → label v e = label v f)
    (hShape : ∀ v, (M v).Nonempty → Nonempty (ThreeClassCircuitShape P.get label univ (M v) v)) :
    sortedCopies (profileOfMasks P (fun v => indexMask (M v))) ∈ candidatesOn P := by
  let marks (v : Fin 4) := indexMask (M v)
  let shapes : Fin 4 → List DischargeMask := ![
    scanDischarges P 0,scanDischarges P 1,scanDischarges P 2,scanDischarges P 3]
  have hShapeEq (v : Fin 4) : shapes v = scanDischarges P v := by fin_cases v <;> rfl
  have hPass (v : Fin 4) (hv : (M v).Nonempty) : hasDischargeMask (shapes v) marks v = true := by
    obtain ⟨shape⟩ := hShape v hv
    rw [hShapeEq]
    exact hasDischargeMask_of_shape P label M v shape hLoop (fun w => (hM w).1) hLabel
      ((hM v).2 hv).1
  let options (v : Fin 4) :=
    (localMarkOptions (edgeMask P (fun p => incidentBit p v)) (geometricCuts P)).filter
      (fun m => (shapes v).any (rootMarksFit m))
  have hOpt (v : Fin 4) (hv : (M v).Nonempty) : marks v ∈ options v := by
    refine List.mem_filter.mpr ⟨localMarkOptions_of_indexed_cuts P v (M v) (hM v).1
      ((hM v).2 hv).1 ((hM v).2 hv).2 (fun X => hCuts X v),?_⟩
    obtain ⟨s,hs,hTest⟩ := List.any_eq_true.mp (hPass v hv)
    simp only [Bool.and_eq_true] at hTest
    exact List.any_eq_true.mpr ⟨s,hs,hTest.1.1.1.1⟩
  have hOptOr (v : Fin 4) : marks v ∈ 0 :: options v := by
    by_cases hv : (M v).Nonempty
    · exact List.mem_cons_of_mem _ (hOpt v hv)
    · exact List.mem_cons.mpr (Or.inl ((indexMask_eq_zero_iff _).mpr (not_nonempty_iff_eq_empty.mp hv)))
  have hEq : (![marks 0,marks 1,marks 2,marks 3] : Fin 4 → ℕ) = marks := by
    funext v
    fin_cases v <;> rfl
  have hCount : 2 ≤ (vertices.filter (fun v => marks v != 0)).length := by
    have hSets : (vertices.filter (fun v => marks v != 0)).toFinset =
        (univ : Finset (Fin 4)).filter (fun v => (M v).Nonempty) := by
      ext v
      simp [vertices,marks,indexMask_eq_zero_iff,nonempty_iff_ne_empty]
    have hN : (vertices.filter (fun v => marks v != 0)).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hN,hSets]
    exact hCenters
  have hAll : vertices.all (fun v => marks v == 0 || hasDischargeMask (shapes v) marks v) = true := by
    apply List.all_eq_true.mpr
    intro v _
    by_cases hv : (M v).Nonempty
    · simp [hPass v hv]
    · have h0 : marks v = 0 := (indexMask_eq_zero_iff _).mpr (not_nonempty_iff_eq_empty.mp hv)
      simp [h0]
  unfold candidatesOn candidatesWithRootMark
  simp only [List.bind_eq_flatMap,List.mem_flatMap]
  refine ⟨marks 0,hOpt 0 hZero,marks 1,hOptOr 1,marks 2,hOptOr 2,marks 3,hOptOr 3,?_⟩
  change _ ∈ (if (2 ≤ (vertices.filter (fun v => (![marks 0,marks 1,marks 2,marks 3] : Fin 4 → ℕ) v != 0)).length) &&
      vertices.all (fun v => (![marks 0,marks 1,marks 2,marks 3] : Fin 4 → ℕ) v == 0 ||
        hasDischargeMask (shapes v) ![marks 0,marks 1,marks 2,marks 3] v)
    then [sortedCopies (profileOfMasks P ![marks 0,marks 1,marks 2,marks 3])] else [])
  rw [hEq]
  simp [hCount,hAll]
  rfl

end OverfullWork.ChenShan.ThreeClassCertificate
