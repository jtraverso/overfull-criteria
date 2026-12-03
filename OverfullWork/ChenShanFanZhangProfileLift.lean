module

public import OverfullWork.ChenShanFanZhangFourClassProfiles
public import OverfullWork.ChenShanFanZhangCircuitOrder

@[expose] public section

namespace OverfullWork.ChenShan.FourClassProfiles

open Finset
open scoped Classical

variable {E : Type*}

def multiplicity (F : Finset E) (slot : E → Fin 9) : Profile :=
  fun i => (F.filter fun e => slot e = i).card

/-- Choose a distinct original copy for every step of a slot route. -/
private theorem lift_steps (slot : E → Fin 9) (F : Finset E) (W : Shape)
    (hFit : ∀ i, usage W i ≤ multiplicity F slot i) :
    ∃ R : List (E × Fin 4),
      R.map (fun p => (slot p.1, p.2)) = W ∧ (R.map Prod.fst).Nodup ∧
      ∀ e ∈ R.map Prod.fst, e ∈ F := by
  induction W generalizing F with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons p W ih =>
    rcases p with ⟨i,b⟩
    have hPos : 0 < multiplicity F slot i := by
      have h := hFit i
      simp [usage] at h
      omega
    obtain ⟨e,he⟩ := card_pos.mp hPos
    have heF := (mem_filter.mp he).1
    have hi := (mem_filter.mp he).2
    have hErase (j : Fin 9) : multiplicity (F.erase e) slot j +
        (if i = j then 1 else 0) = multiplicity F slot j := by
      unfold multiplicity
      rw [filter_erase]
      by_cases hj : i = j
      · subst j
        simp [card_erase_add_one he]
      · have hn : e ∉ F.filter (fun e => slot e = j) := by simp [hi, hj]
        simp [hj, erase_eq_of_notMem hn]
    have hFit' (j : Fin 9) : usage W j ≤ multiplicity (F.erase e) slot j := by
      have hf := hFit j
      have h := hErase j
      by_cases hij : i = j <;> simp [usage, hij] at hf h ⊢ <;> omega
    obtain ⟨R,hSlots,hCopies,hSub⟩ := ih (F.erase e) hFit'
    refine ⟨(e,b) :: R, by simpa [hi] using hSlots, ?_, ?_⟩
    · have hn : e ∉ R.map Prod.fst := fun hm => (mem_erase.mp (hSub e hm)).1 rfl
      exact List.nodup_cons.mpr ⟨hn,hCopies⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact heF
      · exact (mem_erase.mp (hSub f hf)).2

private theorem route_of_follows (slot : E → Fin 9) (ends : E → Fin 4 × Fin 4)
    (R : List (E × Fin 4)) (a z : Fin 4)
    (hEnds : ∀ e ∈ R.map Prod.fst, ends e = endpoints (slot e) ∨
      ends e = (endpoints (slot e)).swap)
    (h : follows a (R.map fun p => (slot p.1,p.2)) z = true) :
    CopyRoute ends a R z := by
  induction R generalizing a with
  | nil =>
    have heq : a = z := beq_iff_eq.mp h
    subst z
    exact .nil _
  | cons p R ih =>
    rcases p with ⟨e,b⟩
    simp only [List.map_cons, follows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hPair : endpoints (slot e) = (a,b) ∨ endpoints (slot e) = (b,a) :=
      h.1.imp (fun he => Prod.ext he.1 he.2) (fun he => Prod.ext he.2 he.1)
    have hCopy : ends e = (a,b) ∨ ends e = (b,a) := by
      rcases hEnds e List.mem_cons_self with he | he <;>
        rcases hPair with hp | hp <;> simp [he,hp]
    exact .cons hCopy (ih b (fun f hf => hEnds f (List.mem_cons_of_mem _ hf)) h.2)

private theorem route_multiplicity (slot : E → Fin 9) (R : List (E × Fin 4))
    (hCopies : (R.map Prod.fst).Nodup)
    (i : Fin 9) :
    multiplicity (R.map Prod.fst).toFinset slot i =
      usage (R.map fun p => (slot p.1,p.2)) i := by
  rw [multiplicity, hCopies.card_eq_countP, usage, List.count_eq_countP,
    List.countP_map, List.map_map, List.countP_map]
  simp only [Function.comp_def, Bool.beq_eq_decide_eq]

private theorem multiplicity_sdiff (slot : E → Fin 9) {C F : Finset E} (hCF : C ⊆ F)
    (i : Fin 9) : multiplicity (F \ C) slot i + multiplicity C slot i = multiplicity F slot i := by
  unfold multiplicity
  have hEq : (F \ C).filter (fun e => slot e = i) =
      (F.filter fun e => slot e = i) \ (C.filter fun e => slot e = i) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [hEq, card_sdiff_of_subset (filter_subset_filter _ hCF)]
  exact Nat.sub_add_cancel (card_le_card (filter_subset_filter _ hCF))

/-- Transfer a partition of slots to a partition of the original copies.
The compatibility argument can use the actual route and its slot pattern. -/
theorem lift_partition {L : Type*} (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L)
    (slot : E → Fin 9) (F : Finset E)
    (hEnds : ∀ e ∈ F, ends e = endpoints (slot e) ∨ ends e = (endpoints (slot e)).swap)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hCompat : ∀ (a : Fin 4) (R : List (E × Fin 4)),
      (∀ e ∈ R.map Prod.fst, e ∈ F) → (R.map Prod.fst).Nodup →
      CopyRoute ends a R a → legal (a,R.map fun p => (slot p.1,p.2)) = true →
      RespectsIncidenceClasses ends label (R.map Prod.fst).toFinset)
    (parts : List (Fin 4 × Shape)) (hLegal : ∀ c ∈ parts, legal c = true)
    (hSum : ∀ i, (parts.map (fun c => usage c.2 i)).sum = multiplicity F slot i) :
    HasCompatibleCircuitDecomposition ends label F := by
  induction parts generalizing F with
  | nil =>
    have hEmpty : F = ∅ := eq_empty_iff_forall_notMem.mpr (fun e he => by
      have hz := hSum (slot e)
      have hp : 0 < multiplicity F slot (slot e) := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
      simp at hz
      omega)
    subst F
    exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
  | cons c parts ih =>
    rcases c with ⟨a,W⟩
    have hFit (i : Fin 9) : usage W i ≤ multiplicity F slot i := by
      have hi := hSum i
      simp only [List.map_cons,List.sum_cons] at hi
      omega
    obtain ⟨R,hSlots,hCopies,hSub⟩ := lift_steps slot F W hFit
    have hLegalR : legal (a,R.map fun p => (slot p.1,p.2)) = true := by
      rw [hSlots]
      exact hLegal _ List.mem_cons_self
    have hCopy := hCompat a R hSub hCopies
    have hFlags := hLegalR
    simp only [legal, List.length_map, List.map_map, Bool.and_eq_true, decide_eq_true_eq] at hFlags
    have hRoute := route_of_follows slot ends R a a (fun e he => hEnds e (hSub e he)) hFlags.1.2
    let C : Finset E := (R.map Prod.fst).toFinset
    have hCF : C ⊆ F := fun e he => hSub e (List.mem_toFinset.mp he)
    have hNon : R ≠ [] := by
      intro hn
      simpa [hn] using hFlags.1.1.1
    have hCirc := (hRoute.closed_circuit hNon hCopies hFlags.1.1.2
      (fun e he => hLoop e (hCF he))).1
    have hGood : RespectsIncidenceClasses ends label C := hCopy hRoute hLegalR
    have hSum' (i : Fin 9) : (parts.map (fun c => usage c.2 i)).sum =
        multiplicity (F \ C) slot i := by
      have hi := hSum i
      simp only [List.map_cons,List.sum_cons] at hi
      have hr := multiplicity_sdiff slot hCF i
      have hCard := route_multiplicity slot R hCopies i
      rw [hSlots] at hCard
      change multiplicity C slot i = _ at hCard
      omega
    have hRF : F \ C ⊆ F := sdiff_subset
    have hRest := ih (F \ C) (fun e he => hEnds e (hRF he)) (fun e he => hLoop e (hRF he))
      (fun a R hR => hCompat a R fun e he => hRF (hR e he))
      (fun c hc => hLegal c (List.mem_cons_of_mem _ hc)) hSum'
    obtain ⟨n,D,hD,hCover⟩ := hRest
    have hOne : HasCompatibleCircuitDecomposition ends label C := by
      refine ⟨1,fun _ => C,fun _ => ⟨Subset.rfl,hCirc,hGood⟩,?_⟩
      exact fun e he => ⟨0,he,fun i _ => Subsingleton.elim i 0⟩
    obtain ⟨m,B,hB,hCoverB⟩ := hOne
    simpa only [HasCompatibleCircuitDecomposition, union_sdiff_of_subset hCF] using
      combine_disjoint_compatible_decompositions ends label C (F \ C)
        disjoint_sdiff m n B D hB hD hCoverB hCover

private theorem mark_at_zero (i : Fin 9) (hi : marked i = true) :
    (endpoints i).1 = 0 := by
  revert hi
  fin_cases i <;> decide

/-- Away from zero all labels are distinct. At zero the marked copies
are exactly those with the distinguished label. -/
theorem singleton_center_compatible {L : Type*}
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (ell : L)
    (slot : E → Fin 9) (F : Finset E)
    (hEnds : ∀ e ∈ F, ends e = endpoints (slot e) ∨ ends e = (endpoints (slot e)).swap)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hMarked : ∀ e ∈ quotientIncidences ends F 0, marked (slot e) = true ↔ label 0 e = ell)
    (hOther : ∀ v ≠ 0, ∀ e f, e ∈ quotientIncidences ends F v →
      f ∈ quotientIncidences ends F v → label v e = label v f → e = f)
    (a : Fin 4) (R : List (E × Fin 4))
    (hSub : ∀ e ∈ R.map Prod.fst, e ∈ F) (hCopies : (R.map Prod.fst).Nodup)
    (hRoute : CopyRoute ends a R a)
    (hLegal : legal (a,R.map fun p => (slot p.1,p.2)) = true) :
    RespectsIncidenceClasses ends label (R.map Prod.fst).toFinset := by
  let D : Finset E := (R.map Prod.fst).toFinset
  have hDF : D ⊆ F := fun e he => hSub e (List.mem_toFinset.mp he)
  have hIF (v : Fin 4) : quotientIncidences ends D v ⊆ quotientIncidences ends F v :=
    filter_subset_filter _ hDF
  simp only [legal,List.length_map,List.map_map,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    ← List.countP_eq_length_filter,List.countP_map] at hLegal
  have hNon : R ≠ [] := by intro hn; simpa [hn] using hLegal.1.1.1
  have hLoopD : ∀ e ∈ D, (ends e).1 ≠ (ends e).2 := fun e he => hLoop e (hDF he)
  have hDeg := (hRoute.closed_circuit hNon hCopies hLegal.1.1.2 hLoopD).2
  intro v e f he hf hEq
  by_cases hv : v = 0
  · subst v
    let A := quotientIncidences ends D 0
    let M := D.filter (fun e => marked (slot e) = true)
    have hMA : M ⊆ A := by
      intro e he
      obtain ⟨heD,hm⟩ := mem_filter.mp he
      have h0 := mark_at_zero _ hm
      apply mem_filter.mpr
      refine ⟨heD,?_⟩
      rcases hEnds e (hDF heD) with hp | hp
      · exact Or.inl (by simpa [hp] using h0)
      · exact Or.inr (by simpa [hp] using h0)
    change e ∈ A at he
    change f ∈ A at hf
    have hA : A.card = 2 * List.count (0 : Fin 4) (R.map Prod.snd) := by
      simpa only [List.count_eq_countP, Bool.beq_eq_decide_eq] using hDeg 0
    have hCountPos : 0 < List.count (0 : Fin 4) (R.map Prod.snd) := by
      have hPos : 0 < A.card := card_pos.mpr ⟨e,he⟩
      omega
    have hZero : (R.map Prod.snd).contains 0 = true :=
      List.contains_iff_mem.mpr (List.count_pos_iff.mp hCountPos)
    have hCnt : List.count (0 : Fin 4) (R.map Prod.snd) ≤ 1 :=
      List.nodup_iff_count_le_one.mp hLegal.1.1.2 0
    have hTwo : A.card = 2 := by omega
    have hOne : M.card = 1 := by
      change ((R.map Prod.fst).toFinset.filter (fun e => marked (slot e) = true)).card = 1
      rw [hCopies.card_eq_countP,List.countP_map]
      have hm := hLegal.2
      change R.countP (fun p => marked (slot p.1)) =
        (if (R.map Prod.snd).contains 0 then 1 else 0) at hm
      simpa only [Function.comp_def, Bool.decide_coe,hZero,ite_true] using hm
    have hRest : (A \ M).card = 1 := by
      rw [card_sdiff_of_subset hMA,hOne,hTwo]
    have heClass := hMarked e (hIF 0 he)
    have hfClass := hMarked f (hIF 0 hf)
    by_cases hBelongs : label 0 e = ell
    · have heM : e ∈ M := mem_filter.mpr ⟨(mem_filter.mp he).1,heClass.mpr hBelongs⟩
      have hfM : f ∈ M := mem_filter.mpr ⟨(mem_filter.mp hf).1,hfClass.mpr (hEq.symm.trans hBelongs)⟩
      exact card_le_one.mp (by omega : M.card ≤ 1) e heM f hfM
    · have heM : e ∉ M := fun hm => hBelongs (heClass.mp (mem_filter.mp hm).2)
      have hfM : f ∉ M := fun hm => hBelongs (hEq.trans (hfClass.mp (mem_filter.mp hm).2))
      exact card_le_one.mp (by omega : (A \ M).card ≤ 1) e (mem_sdiff.mpr ⟨he,heM⟩)
        f (mem_sdiff.mpr ⟨hf,hfM⟩)
  · exact hOther v hv e f (hIF v he) (hIF v hf) hEq

/-- The profile certificate yields compatible circuits on the input copies. -/
theorem decompose_singleton_center_profile {L : Type*}
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (ell : L)
    (slot : E → Fin 9) (F : Finset E)
    (hEnds : ∀ e ∈ F, ends e = endpoints (slot e) ∨ ends e = (endpoints (slot e)).swap)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hMarked : ∀ e ∈ quotientIncidences ends F 0, marked (slot e) = true ↔ label 0 e = ell)
    (hOther : ∀ v ≠ 0, ∀ e f, e ∈ quotientIncidences ends F v →
      f ∈ quotientIncidences ends F v → label v e = label v f → e = f)
    (r : ℕ) (hr : r = 3 ∨ r = 4)
    (hMarkedCount : multiplicity F slot 0 + multiplicity F slot 2 + multiplicity F slot 4 = r)
    (hUnmarkedCount : multiplicity F slot 1 + multiplicity F slot 3 + multiplicity F slot 5 = r)
    (hRest : multiplicity F slot 6 + multiplicity F slot 7 + multiplicity F slot 8 ≤ 5)
    (hAdmissible : admissible (multiplicity F slot) = true) :
    HasCompatibleCircuitDecomposition ends label F := by
  obtain ⟨parts,hLegal,hSum⟩ :=
    exists_legal_partition _ r hr hMarkedCount hUnmarkedCount hRest hAdmissible
  exact lift_partition ends label slot F hEnds hLoop
    (singleton_center_compatible ends label ell slot F hEnds hLoop hMarked hOther) parts hLegal hSum

end OverfullWork.ChenShan.FourClassProfiles
