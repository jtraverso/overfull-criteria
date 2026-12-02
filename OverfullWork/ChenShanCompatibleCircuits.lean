module

public import ShannonColouring.Defs

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {V Q E : Type*}

/-- Selected edge copies incident with a quotient vertex. -/
noncomputable def quotientIncidences (ends : E → Q × Q) (C : Finset E) (q : Q) : Finset E :=
  C.filter (fun e => Incident ends e q)

/-- The simple support of a family of edge copies, used only for
connectivity. Its incidence counts are still calculated on copies. -/
def quotientCopySupport (ends : E → Q × Q) (C : Finset E) : SimpleGraph Q :=
  fromEdgeSet {f | ∃ e ∈ C, s((ends e).1,(ends e).2) = f}

/-- A circuit is a nonempty connected 2-regular family of copies.
Two parallel copies constitute a circuit on two vertices. -/
def IsQuotientCircuit (ends : E → Q × Q) (C : Finset E) : Prop :=
  C.Nonempty ∧
  (∀ q, (quotientIncidences ends C q).Nonempty → (quotientIncidences ends C q).card = 2) ∧
  ∀ q r, (quotientIncidences ends C q).Nonempty → (quotientIncidences ends C r).Nonempty →
    (quotientCopySupport ends C).Reachable q r

/-- Compatibility at a quotient vertex. An incidence label identifies
the original endpoint, with a common new label for the virtual copies. -/
def RespectsIncidenceClasses {L : Type*} (ends : E → Q × Q) (label : Q → E → L)
    (C : Finset E) : Prop :=
  ∀ q i j, i ∈ quotientIncidences ends C q → j ∈ quotientIncidences ends C q →
    label q i = label q j → i = j

/-- A compatible circuit lifts to a matching after retaining the
original copies. The virtual copies can be discarded. -/
theorem compatible_circuit_lifts_to_matching {L : Type*}
    (part : V → Q) (orig : E → V × V) (ends : E → Q × Q)
    (label : Q → E → L) (C real : Finset E)
    (hProj : ∀ e ∈ real, ends e = (part (orig e).1,part (orig e).2))
    (hLabel : ∀ v i j, i ∈ real → j ∈ real → Incident orig i v → Incident orig j v →
      label (part v) i = label (part v) j)
    (hCompat : RespectsIncidenceClasses ends label C) :
    ∀ v, ((C ∩ real).filter (fun e => Incident orig e v)).card ≤ 1 := by
  intro v
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hIC,hIR⟩ := mem_inter.mp (mem_filter.mp hi).1
  obtain ⟨hJC,hJR⟩ := mem_inter.mp (mem_filter.mp hj).1
  have hMaps (e : E) (he : e ∈ real) (h : Incident orig e v) : Incident ends e (part v) := by
    unfold Incident at h ⊢
    rw [hProj e he]
    exact h.imp (congrArg part) (congrArg part)
  exact hCompat (part v) i j
    (mem_filter.mpr ⟨hIC,hMaps i hIR (mem_filter.mp hi).2⟩)
    (mem_filter.mpr ⟨hJC,hMaps j hJR (mem_filter.mp hj).2⟩)
    (hLabel v i j hIR hJR (mem_filter.mp hi).2 (mem_filter.mp hj).2)

/-- A loopless quotient circuit has as many copies as active vertices,
hence at most four copies in the quotients in §5.2.2. -/
theorem quotient_circuit_card_le_order [Fintype Q] (ends : E → Q × Q) (C : Finset E)
    (hLoopless : ∀ e ∈ C, (ends e).1 ≠ (ends e).2)
    (hC : IsQuotientCircuit ends C) :
    C.card ≤ Fintype.card Q := by
  have hInc : (∑ q : Q, (quotientIncidences ends C q).card) = 2*C.card := by
    simp only [quotientIncidences,card_filter]
    rw [sum_comm]
    have hEach (e : E) (he : e ∈ C) :
        (∑ q : Q, if Incident ends e q then (1:ℕ) else 0) = 2 := by
      have hs : (univ.filter fun q => Incident ends e q) = {(ends e).1,(ends e).2} := by
        ext q
        simp [Incident,eq_comm]
      rw [← card_filter,hs,card_pair (hLoopless e he)]
    rw [sum_congr rfl hEach]
    simp [Nat.mul_comm]
  have hDegree (q : Q) : (quotientIncidences ends C q).card ≤ 2 := by
    by_cases h : (quotientIncidences ends C q).Nonempty
    · exact (hC.2.1 q h).le
    · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      omega
  have hBound := sum_le_sum (s := (univ : Finset Q)) (fun q _ => hDegree q)
  rw [hInc] at hBound
  simp only [sum_const,Nat.nsmul_eq_mul,card_univ] at hBound
  omega

/-- Incidence classes for original endpoints, using one new class
for all virtual copies. Quotient incidences are loopless on real copies. -/
noncomputable def originalEndpointClass (part : V → Q) (orig : E → V × V)
    (real : Finset E) (q : Q) (e : E) : V ⊕ Unit :=
  if e ∈ real then
    Sum.inl (if part (orig e).1 = q then (orig e).1 else (orig e).2)
  else Sum.inr ()

theorem originalEndpointClass_of_incident (part : V → Q) (orig : E → V × V)
    (real : Finset E) {e : E} (he : e ∈ real) (v : V) (hv : Incident orig e v)
    (hSep : part (orig e).1 ≠ part (orig e).2) :
    originalEndpointClass part orig real (part v) e = Sum.inl v := by
  rcases hv with h | h
  · subst v
    simp [originalEndpointClass,he]
  · subst v
    simp [originalEndpointClass,he,hSep]

theorem original_class_compatible_circuit_lifts
    (part : V → Q) (orig : E → V × V) (ends : E → Q × Q) (C real : Finset E)
    (hProj : ∀ e ∈ real, ends e = (part (orig e).1,part (orig e).2))
    (hLoopless : ∀ e ∈ real, (ends e).1 ≠ (ends e).2)
    (hCompat : RespectsIncidenceClasses ends (originalEndpointClass part orig real) C) :
    ∀ v, ((C ∩ real).filter (fun e => Incident orig e v)).card ≤ 1 := by
  apply compatible_circuit_lifts_to_matching part orig ends _ C real hProj _ hCompat
  intro v i j hi hj hvi hvj
  have hSep (e : E) (he : e ∈ real) : part (orig e).1 ≠ part (orig e).2 := by
    simpa only [hProj e he] using hLoopless e he
  rw [originalEndpointClass_of_incident part orig real hi v hvi (hSep i hi),
    originalEndpointClass_of_incident part orig real hj v hvj (hSep j hj)]

/-- In the odd case of Lemma 5.18 all virtual copies go between the
same two parts and share one incidence class at each end. A compatible
circuit therefore uses at most one virtual copy. -/
theorem compatible_circuit_virtual_card_le_one
    (part : V → Q) (orig : E → V × V) (ends : E → Q × Q) (C real : Finset E) (q : Q)
    (hVirtual : ∀ e ∈ C, e ∉ real → Incident ends e q)
    (hCompat : RespectsIncidenceClasses ends (originalEndpointClass part orig real) C) :
    (C \ real).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiC,hiR⟩ := mem_sdiff.mp hi
  obtain ⟨hjC,hjR⟩ := mem_sdiff.mp hj
  exact hCompat q i j
    (mem_filter.mpr ⟨hiC,hVirtual i hiC hiR⟩)
    (mem_filter.mpr ⟨hjC,hVirtual j hjC hjR⟩)
    (by simp [originalEndpointClass,hiR,hjR])

/-- The quotient incidences of the resulting matching have the same
parity as those of the discarded virtual copies, at each part. -/
theorem circuit_real_incidence_parity
    (ends : E → Q × Q) (C real : Finset E) (q : Q) (hCircuit : IsQuotientCircuit ends C)
    (hVirtual : (C \ real).card ≤ 1) :
    (quotientIncidences ends (C ∩ real) q).card % 2 =
      (quotientIncidences ends (C \ real) q).card := by
  have hReal : quotientIncidences ends (C ∩ real) q = quotientIncidences ends C q ∩ real := by
    ext e
    simp only [quotientIncidences,mem_filter,mem_inter]
    tauto
  have hVirt : quotientIncidences ends (C \ real) q = quotientIncidences ends C q \ real := by
    ext e
    simp only [quotientIncidences,mem_filter,mem_sdiff]
    tauto
  have hTotal := card_sdiff_add_card_inter (quotientIncidences ends C q) real
  rw [← hReal,← hVirt] at hTotal
  have hOne : (quotientIncidences ends (C \ real) q).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans hVirtual
  by_cases h : (quotientIncidences ends C q).Nonempty
  · rw [hCircuit.2.1 q h] at hTotal
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hTotal
    omega

/-- Strip the virtual copies from a compatible decomposition. Every real
copy occurs exactly once, and each resulting matching has bounded size. -/
theorem compatible_decomposition_lifts [Fintype Q] {I : Type*}
    (part : V → Q) (orig : E → V × V) (ends : E → Q × Q) (real : Finset E)
    (C : I → Finset E)
    (hProj : ∀ e ∈ real, ends e = (part (orig e).1,part (orig e).2))
    (hLoopless : ∀ i e, e ∈ C i → (ends e).1 ≠ (ends e).2)
    (hRealLoopless : ∀ e ∈ real, (ends e).1 ≠ (ends e).2)
    (hCircuit : ∀ i, IsQuotientCircuit ends (C i))
    (hCompat : ∀ i, RespectsIncidenceClasses ends (originalEndpointClass part orig real) (C i))
    (hCover : ∀ e ∈ real, ∃! i, e ∈ C i) :
    (∀ i v, (((C i) ∩ real).filter (fun e => Incident orig e v)).card ≤ 1) ∧
    (∀ i, ((C i) ∩ real).card ≤ Fintype.card Q) ∧
    (∀ e, e ∈ real ↔ ∃! i, e ∈ (C i) ∩ real) := by
  refine ⟨fun i => original_class_compatible_circuit_lifts part orig ends (C i) real
    hProj hRealLoopless (hCompat i), ?_, ?_⟩
  · intro i
    exact (card_le_card inter_subset_left).trans
      (quotient_circuit_card_le_order ends (C i) (hLoopless i) (hCircuit i))
  · intro e
    constructor
    · intro he
      obtain ⟨i,hi,hUnique⟩ := hCover e he
      exact ⟨i,mem_inter.mpr ⟨hi,he⟩,fun j hj => hUnique j (mem_inter.mp hj).1⟩
    · rintro ⟨i,hi,_⟩
      exact (mem_inter.mp hi).2

end OverfullWork.ChenShan
