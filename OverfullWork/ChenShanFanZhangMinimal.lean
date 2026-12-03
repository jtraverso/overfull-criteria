module

public import OverfullWork.ChenShanQuotientSeparators

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {Q E L M : Type*}

/-- The edge copies admit a partition into circuits that meet each
incidence class at most once. -/
def HasCompatibleCircuitDecomposition
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Finset E),
    (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
    (∀ e ∈ F, ∃! i, e ∈ C i)

/-- Each incidence class of the first labeling lies inside an incidence
class of the second. The comparison only concerns incident copies in F. -/
def IncidenceRefines (ends : E → Q × Q) (F : Finset E) (fine : Q → E → L) (coarse : Q → E → M) :
    Prop :=
  ∀ v e f, e ∈ quotientIncidences ends F v → f ∈ quotientIncidences ends F v →
    fine v e = fine v f → coarse v e = coarse v f

theorem IncidenceRefines.refl (ends : E → Q × Q) (F : Finset E) (label : Q → E → L) :
    IncidenceRefines ends F label label := fun _ _ _ _ _ h => h

theorem IncidenceRefines.trans {N : Type*} {ends : E → Q × Q} {F : Finset E}
    {a : Q → E → L} {b : Q → E → M} {c : Q → E → N}
    (hab : IncidenceRefines ends F a b) (hbc : IncidenceRefines ends F b c) :
    IncidenceRefines ends F a c :=
  fun v e f he hf h => hbc v e f he hf (hab v e f he hf h)

theorem IncidenceRefines.mono {ends : E → Q × Q} {A F : Finset E}
    {fine : Q → E → L} {coarse : Q → E → M}
    (h : IncidenceRefines ends F fine coarse) (hAF : A ⊆ F) :
    IncidenceRefines ends A fine coarse := by
  intro v e f he hf heq
  have hSub : quotientIncidences ends A v ⊆ quotientIncidences ends F v :=
    filter_subset_filter _ hAF
  exact h v e f (hSub he) (hSub hf) heq

theorem IncidenceRefines.cutAdmissible {ends : E → Q × Q} {F : Finset E}
    {fine : Q → E → L} {coarse : Q → E → M}
    (h : IncidenceRefines ends F fine coarse) (hAdm : CutAdmissible ends coarse F) :
    CutAdmissible ends fine F := by
  intro S v l
  let C := classCutCopies ends fine F S v l
  change 2 * C.card ≤ _
  by_cases hc : C.Nonempty
  · obtain ⟨x,hx⟩ := hc
    have hFull : quotientIncidences ends (crossingCopies ends F S) v ⊆ quotientIncidences ends F v :=
      filter_subset_filter _ (filter_subset _ _)
    have hSub : C ⊆ classCutCopies ends coarse F S v (coarse v x) := by
      intro e he
      obtain ⟨heI,heL⟩ := mem_filter.mp he
      obtain ⟨hxI,hxL⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨heI,h v e x (hFull heI) (hFull hxI) (heL.trans hxL.symm)⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans (hAdm S v (coarse v x))
  · rw [not_nonempty_iff_eq_empty.mp hc,card_empty,mul_zero]
    exact Nat.zero_le _

theorem IncidenceRefines.decomposition {ends : E → Q × Q} {F : Finset E}
    {fine : Q → E → L} {coarse : Q → E → M}
    (h : IncidenceRefines ends F fine coarse) (hD : HasCompatibleCircuitDecomposition ends coarse F) :
    HasCompatibleCircuitDecomposition ends fine F := by
  obtain ⟨k,C,hC,hCover⟩ := hD
  refine ⟨k,C,?_,hCover⟩
  intro i
  obtain ⟨hSub,hCirc,hComp⟩ := hC i
  refine ⟨hSub,hCirc,?_⟩
  intro v e f he hf heq
  exact hComp v e f he hf ((h.mono hSub) v e f he hf heq)

/-- The equal-label ordered pairs of incident copies at a vertex. -/
noncomputable def incidenceClassPairs (ends : E → Q × Q) (F : Finset E)
    (label : Q → E → L) (v : Q) : Finset (E × E) :=
  ((quotientIncidences ends F v) ×ˢ (quotientIncidences ends F v)).filter
    (fun p => label v p.1 = label v p.2)

private theorem incidenceClassPairs_subset {ends : E → Q × Q} {F : Finset E}
    {fine : Q → E → L} {coarse : Q → E → M} (h : IncidenceRefines ends F fine coarse) (v : Q) :
    incidenceClassPairs ends F fine v ⊆ incidenceClassPairs ends F coarse v := by
  intro p hp
  obtain ⟨hpI,hpEq⟩ := mem_filter.mp hp
  obtain ⟨he,hf⟩ := mem_product.mp hpI
  exact mem_filter.mpr ⟨hpI,h v p.1 p.2 he hf hpEq⟩

/-- A strict refinement loses at least one equal-label pair of incident
copies, and never introduces such a pair. -/
theorem incidence_refinement_strict_card_lt [Fintype Q]
    {ends : E → Q × Q} {F : Finset E} {fine : Q → E → L} {coarse : Q → E → M}
    (h : IncidenceRefines ends F fine coarse) (hStrict : ¬ IncidenceRefines ends F coarse fine) :
    (∑ v, (incidenceClassPairs ends F fine v).card) <
      ∑ v, (incidenceClassPairs ends F coarse v).card := by
  unfold IncidenceRefines at hStrict
  push Not at hStrict
  obtain ⟨v,e,f,he,hf,hEq,hNe⟩ := hStrict
  apply sum_lt_sum (fun w _ => card_le_card (incidenceClassPairs_subset h w))
  refine ⟨v,mem_univ _,card_lt_card (Finset.ssubset_iff_subset_ne.mpr  ⟨incidenceClassPairs_subset h v,?_⟩)⟩
  intro heq
  have hMem : (e,f) ∈ incidenceClassPairs ends F coarse v :=
    mem_filter.mpr ⟨mem_product.mpr ⟨he,hf⟩,hEq⟩
  have hFine : (e,f) ∈ incidenceClassPairs ends F fine v := heq.symm ▸ hMem
  exact hNe (mem_filter.mp hFine).2

/-- Name each class by a representative copy. This preserves all
incidence classes even if the original label type is infinite. -/
noncomputable def nameIncidenceClass (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (v : Q) (e : E) : E :=
  letI : Nonempty E := ⟨e⟩
  Classical.epsilon (fun f => f ∈ quotientIncidences ends F v ∧ label v f = label v e)

theorem nameIncidenceClass_eq_iff (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (v : Q) {e f : E} (he : e ∈ quotientIncidences ends F v) (hf : f ∈ quotientIncidences ends F v) :
    nameIncidenceClass ends F label v e = nameIncidenceClass ends F label v f ↔ label v e = label v f := by
  have hRep (x : E) (hx : x ∈ quotientIncidences ends F v) :
      label v (nameIncidenceClass ends F label v x) = label v x := by
    let : Nonempty E := ⟨x⟩
    have hExist : ∃ f : E, f ∈ quotientIncidences ends F v ∧ label v f = label v x :=
      ⟨x,hx,rfl⟩
    exact (Classical.epsilon_spec hExist).2
  constructor
  · intro h
    rw [← hRep e he,← hRep f hf,h]
  · intro h
    unfold nameIncidenceClass
    simp only [h]

/-- A counterexample minimal under deleting copies and refining incidence
classes, in the sense of Fan–Zhang, Definition 2.1. -/
def IsMinimalIncidenceCounterexample (ends : E → Q × Q) (F : Finset E) (label : Q → E → E) :
    Prop :=
  (∀ v, Even (quotientIncidences ends F v).card) ∧ CutAdmissible ends label F ∧
    ¬ HasCompatibleCircuitDecomposition ends label F ∧
    ∀ (A : Finset E) (fine : Q → E → E), A ⊆ F →
      IncidenceRefines ends A fine label →
      (A ⊂ F ∨ ¬ IncidenceRefines ends A label fine) →
      (∀ v, Even (quotientIncidences ends A v).card) → CutAdmissible ends fine A →
      HasCompatibleCircuitDecomposition ends fine A

/-- The finite copy and class measures realize the minimal
counterexample selection of Fan–Zhang on any fixed ambient copy set. -/
theorem exists_minimal_incidence_counterexample [Fintype Q]
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card) (hAdm : CutAdmissible ends label F)
    (hBad : ¬ HasCompatibleCircuitDecomposition ends label F) :
    ∃ A ⊆ F, ∃ fine : Q → E → E, IncidenceRefines ends A fine label ∧
      IsMinimalIncidenceCounterexample ends A fine := by
  let P (n : ℕ) := ∃ A ⊆ F, A.card = n ∧ ∃ fine : Q → E → E,
    IncidenceRefines ends A fine label ∧ (∀ v, Even (quotientIncidences ends A v).card) ∧
      CutAdmissible ends fine A ∧ ¬ HasCompatibleCircuitDecomposition ends fine A
  let initial := nameIncidenceClass ends F label
  have hForward : IncidenceRefines ends F initial label :=
    fun v _ _ he hf => (nameIncidenceClass_eq_iff ends F label v he hf).mp
  have hBackward : IncidenceRefines ends F label initial :=
    fun v _ _ he hf => (nameIncidenceClass_eq_iff ends F label v he hf).mpr
  have hP : ∃ n, P n := ⟨F.card,F,Subset.rfl,rfl,initial,hForward,hEven,
    hForward.cutAdmissible hAdm,fun hd => hBad (hBackward.decomposition hd)⟩
  obtain ⟨A,hAF,hCard,fine,hRef,hEvenA,hAdmA,hBadA⟩ := Nat.find_spec hP
  let rank (c : Q → E → E) := ∑ v, (incidenceClassPairs ends A c v).card
  let R (n : ℕ) := ∃ c : Q → E → E, rank c = n ∧ IncidenceRefines ends A c label ∧
    CutAdmissible ends c A ∧ ¬ HasCompatibleCircuitDecomposition ends c A
  have hR : ∃ n, R n := ⟨rank fine,fine,rfl,hRef,hAdmA,hBadA⟩
  obtain ⟨c,hRank,hCoarse,hAdmC,hBadC⟩ := Nat.find_spec hR
  refine ⟨A,hAF,c,hCoarse,hEvenA,hAdmC,hBadC,?_⟩
  intro B d hBA hDC hSmaller hEvenB hAdmB
  by_contra hBadB
  have hOrig := hDC.trans (hCoarse.mono hBA)
  have hFound : P B.card := ⟨B,hBA.trans hAF,rfl,d,hOrig,hEvenB,hAdmB,hBadB⟩
  have hMin := Nat.find_min' hP hFound
  have hEqBA : B = A := eq_of_subset_of_card_le hBA (hCard.trans_le hMin)
  subst B
  have hStrict : ¬ IncidenceRefines ends A c d := by simpa using hSmaller
  have hLt := incidence_refinement_strict_card_lt hDC hStrict
  have hNew : R (rank d) := ⟨d,rfl,hOrig,hAdmB,hBadB⟩
  have hMinRank := Nat.find_min' hR hNew
  exact (not_lt_of_ge hMinRank) (show rank d < Nat.find hR from hRank ▸ hLt)

theorem IsMinimalIncidenceCounterexample.decomposition_of_strict_refinement
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (fine : Q → E → M) (hRef : IncidenceRefines ends F fine label)
    (hStrict : ¬ IncidenceRefines ends F label fine) :
    HasCompatibleCircuitDecomposition ends fine F := by
  let c := nameIncidenceClass ends F fine
  have hForward : IncidenceRefines ends F c fine :=
    fun v _ _ he hf => (nameIncidenceClass_eq_iff ends F fine v he hf).mp
  have hBackward : IncidenceRefines ends F fine c :=
    fun v _ _ he hf => (nameIncidenceClass_eq_iff ends F fine v he hf).mpr
  have hCoarse := hForward.trans hRef
  have hNot : ¬ IncidenceRefines ends F label c := fun he => hStrict (he.trans hForward)
  exact hBackward.decomposition (h.2.2.2 F c Subset.rfl hCoarse (Or.inr hNot) h.1 (hCoarse.cutAdmissible h.2.1))

/-- Split one incidence off its class, at just one endpoint. -/
noncomputable def dischargeIncidence (label : Q → E → L) (q : Q) (x : E) (v : Q) (e : E) : Option L :=
  if v = q ∧ e = x then none else some (label v e)

theorem dischargeIncidence_refines (ends : E → Q × Q) (F : Finset E)
    (label : Q → E → L) (q : Q) (x : E) :
    IncidenceRefines ends F (dischargeIncidence label q x) label := by
  intro v e f _ _ h
  unfold dischargeIncidence at h
  split at h <;> split at h
  · rename_i he hf
    rw [he.2,hf.2]
  · contradiction
  · contradiction
  · exact Option.some.inj h

/-- At a minimal counterexample a nontrivial class can be discharged
at one copy. The resulting admissible system has a compatible
decomposition, as at the start of Fan–Zhang §6. -/
theorem IsMinimalIncidenceCounterexample.discharge
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (v : Q) (x y : E) (hx : x ∈ quotientIncidences ends F v)
    (hy : y ∈ quotientIncidences ends F v) (hne : x ≠ y) (hEq : label v x = label v y) :
    HasCompatibleCircuitDecomposition ends (dischargeIncidence label v x) F := by
  apply h.decomposition_of_strict_refinement _ (dischargeIncidence_refines ends F label v x)
  intro hBack
  have hc := hBack v x y hx hy hEq
  simp [dischargeIncidence,hne.symm] at hc

theorem IsMinimalIncidenceCounterexample.residual_not_admissible
    {ends : E → Q × Q} {F C : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label) (hSub : C ⊆ F)
    (hCirc : IsQuotientCircuit ends C) (hComp : RespectsIncidenceClasses ends label C) :
    ¬ CutAdmissible ends label (F \ C) := by
  intro hGood
  have hSmall : F \ C ⊂ F := by
    obtain ⟨e,he⟩ := hCirc.1
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro heq
    exact (mem_sdiff.mp (heq.symm ▸ hSub he)).2 he
  obtain ⟨k,B,hB,hCover⟩ := h.2.2.2 (F \ C) label sdiff_subset (IncidenceRefines.refl _ _ _)
    (Or.inl hSmall) (even_sdiff_compatible_circuit ends F C hSub h.1 hCirc) hGood
  exact h.2.2.1 (prepend_compatible_circuit ends label F C hSub hCirc hComp k B hB hCover)

/-- Restoring a discharged incidence can create a conflict only in
the circuit containing the discharged copy, at the chosen endpoint. -/
theorem dischargeIncidence_conflict
    {ends : E → Q × Q} {C : Finset E} {label : Q → E → L} {v : Q} {x : E}
    (h : RespectsIncidenceClasses ends (dischargeIncidence label v x) C)
    (hBad : ¬ RespectsIncidenceClasses ends label C) :
    ∃ y, x ∈ quotientIncidences ends C v ∧ y ∈ quotientIncidences ends C v ∧
      x ≠ y ∧ label v x = label v y := by
  unfold RespectsIncidenceClasses at hBad
  push Not at hBad
  obtain ⟨w,e,f,he,hf,hEq,hNe⟩ := hBad
  by_cases hv : w = v
  · subst w
    by_cases he' : e = x
    · subst e
      exact ⟨f,he,hf,hNe,hEq⟩
    by_cases hf' : f = x
    · subst f
      exact ⟨e,hf,he,hNe.symm,hEq.symm⟩
    exact (hNe (h v e f he hf (by simp [dischargeIncidence,he',hf',hEq]))).elim
  · exact (hNe (h w e f he hf (by simp [dischargeIncidence,hv,hEq]))).elim

/-- In a discharged circuit partition of a minimal counterexample,
there is exactly one circuit incompatible with the original labeling.
Its two incidences at the discharged vertex lie in the original class. -/
theorem IsMinimalIncidenceCounterexample.discharge_distinguished_circuit
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (v : Q) (x y : E) (hx : x ∈ quotientIncidences ends F v)
    (hy : y ∈ quotientIncidences ends F v) (hne : x ≠ y) (hEq : label v x = label v y) :
    ∃ (k : ℕ) (C : Fin k → Finset E) (i : Fin k) (z : E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧
        RespectsIncidenceClasses ends (dischargeIncidence label v x) (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) ∧
      quotientIncidences ends (C i) v = {x,z} ∧ x ≠ z ∧ label v x = label v z ∧
      ∀ j, j ≠ i → RespectsIncidenceClasses ends label (C j) := by
  obtain ⟨k,C,hC,hCover⟩ := h.discharge v x y hx hy hne hEq
  have hExists : ∃ i, ¬ RespectsIncidenceClasses ends label (C i) := by
    by_contra hn
    push Not at hn
    exact h.2.2.1 ⟨k,C,fun i => ⟨(hC i).1,(hC i).2.1,hn i⟩,hCover⟩
  obtain ⟨i,hi⟩ := hExists
  obtain ⟨z,hxi,hzi,hxz,hxzLabel⟩ := dischargeIncidence_conflict (hC i).2.2 hi
  have hXi : x ∈ C i := (mem_filter.mp hxi).1
  have hPair : quotientIncidences ends (C i) v = {x,z} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hxi (singleton_subset_iff.mpr hzi)
    · rw [card_pair hxz,(hC i).2.1.2.1 v ⟨x,hxi⟩]
  refine ⟨k,C,i,z,hC,hCover,hPair,hxz,hxzLabel,?_⟩
  intro j hj
  by_contra hBad
  obtain ⟨_,hxj,_,_,_⟩ := dischargeIncidence_conflict (hC j).2.2 hBad
  obtain ⟨p,_,hp⟩ := hCover x (mem_filter.mp hx).1
  exact hj ((hp j (mem_filter.mp hxj).1).trans (hp i hXi).symm)

private theorem card_eq_sum_circuit_parts
    {I : Type*} [Fintype I] (T : Finset E) (C : I → Finset E)
    (hCover : ∀ e ∈ T, ∃! i, e ∈ C i) :
    T.card = ∑ j, (T ∩ C j).card := by
  have hUnion : (univ : Finset I).biUnion (fun i => T ∩ C i) = T := by
    ext e
    exact ⟨fun he => by obtain ⟨i,_,hi⟩ := mem_biUnion.mp he; exact (mem_inter.mp hi).1,
      fun he => by obtain ⟨i,hi,_⟩ := hCover e he; exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨he,hi⟩⟩⟩
  calc
    T.card = ((univ : Finset I).biUnion (fun i => T ∩ C i)).card := congrArg card hUnion.symm
    _ = ∑ j, (T ∩ C j).card := card_biUnion ?_
  intro i _ j _ hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨w,_,hw⟩ := hCover e (mem_inter.mp he).1
  exact hne ((hw i (mem_inter.mp he).2).trans (hw j (mem_inter.mp hf).2).symm)

/-- The original class meets the distinguished circuit twice, meets
exactly r - 2 other circuits once, and misses another circuit through
the discharged vertex. These are the initial counts in Fan–Zhang §§5–6. -/
theorem IsMinimalIncidenceCounterexample.discharge_circuit_counts
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (x y : E) (hx : x ∈ quotientIncidences ends F v)
    (hy : y ∈ quotientIncidences ends F v) (hne : x ≠ y) (hEq : label v x = label v y) :
    let T := (quotientIncidences ends F v).filter (fun e => label v e = label v x)
    ∃ (k : ℕ) (C : Fin k → Finset E) (i : Fin k),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧
        RespectsIncidenceClasses ends (dischargeIncidence label v x) (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) ∧
      x ∈ T ∩ C i ∧ (T ∩ C i).card = 2 ∧
      (∀ j, j ≠ i → RespectsIncidenceClasses ends label (C j)) ∧
      (univ.filter (fun j => (T ∩ C j).card = 1)).card + 2 = T.card ∧
      ∃ j, j ≠ i ∧ (quotientIncidences ends (C j) v).Nonempty ∧ T ∩ C j = ∅ := by
  intro T
  let I := quotientIncidences ends F v
  obtain ⟨k,C,i,z,hC,hCover,hi,hxz,hxzLabel,hCompat⟩ :=
    h.discharge_distinguished_circuit v x y hx hy hne hEq
  let D (j : Fin k) := T ∩ C j
  have hT : T ⊆ I := filter_subset _ _
  have hIF : I ⊆ F := filter_subset _ _
  have hDInc (j : Fin k) : D j ⊆ quotientIncidences ends (C j) v := by
    intro e he
    obtain ⟨heT,heC⟩ := mem_inter.mp he
    exact mem_filter.mpr ⟨heC,(mem_filter.mp (hT heT)).2⟩
  have hIncl (e : E) (he : e ∈ quotientIncidences ends (C i) v)
      (hEq' : label v e = label v x) : e ∈ D i := by
    obtain ⟨heC,heI⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(hC i).1 heC,heI⟩,hEq'⟩,heC⟩
  have hXi : x ∈ quotientIncidences ends (C i) v := hi.symm ▸ mem_insert_self _ _
  have hZi : z ∈ quotientIncidences ends (C i) v := hi.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hxD := hIncl _ hXi rfl
  have hzD := hIncl _ hZi hxzLabel.symm
  have hDC : (D i).card = 2 := by
    have hl := card_le_card (hDInc i)
    rw [hi,card_pair hxz] at hl
    have hg := card_le_card (insert_subset hxD (singleton_subset_iff.mpr hzD))
    rw [card_pair hxz] at hg
    omega
  have hDC' (j : Fin k) (hj : j ≠ i) : (D j).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have hl := (mem_filter.mp (mem_inter.mp he).1).2
    have hr := (mem_filter.mp (mem_inter.mp hf).1).2
    exact hCompat j hj v e f (hDInc j he) (hDInc j hf) (hl.trans hr.symm)
  let B := univ.filter (fun j => (D j).card = 1)
  have hMass : T.card = ∑ j, (D j).card :=
    card_eq_sum_circuit_parts T C (fun e he => hCover e (hIF (hT he)))
  have hSum : T.card = 2 + B.card := by
    rw [hMass]
    calc
      _ = ∑ j, ((if j = i then 2 else 0) + (if j ∈ B then 1 else 0)) := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp [B,hDC]
        · have hc := hDC' j hj
          by_cases he : (D j).card = 1
          · simp [B,hj,he]
          · have hz : (D j).card = 0 := by omega
            simp [B,hj,hz]
      _ = 2 + B.card := by
        have hSingle : ((univ : Finset (Fin k)).filter (fun j => j = i)) = {i} := by ext j; simp
        rw [sum_add_distrib,← sum_filter,hSingle]
        simp
  have hAdm : 2 * T.card ≤ I.card := by
    have hc := h.2.1 {v} v (label v x)
    unfold classCutCopies at hc
    rw [crossingCopies_singleton_eq_incident ends F v hLoop] at hc
    have hSelf : quotientIncidences ends I v = I := filter_eq_self.mpr (fun e he => (mem_filter.mp he).2)
    change 2 * ((quotientIncidences ends I v).filter (fun e => label v e = label v x)).card ≤ I.card at hc
    simpa only [hSelf] using hc
  let A := univ.filter (fun j => (quotientIncidences ends (C j) v).Nonempty)
  have hMassV : I.card = 2 * A.card := by
    have he (j : Fin k) : I ∩ C j = quotientIncidences ends (C j) v := by
      ext e
      exact ⟨fun hx => mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩,
        fun hx => by obtain ⟨hc,hv⟩ := mem_filter.mp hx
                     exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hC j).1 hc,hv⟩,hc⟩⟩
    rw [card_eq_sum_circuit_parts I C (fun e he => hCover e (hIF he))]
    simp only [he]
    calc
      _ = ∑ j, (if (quotientIncidences ends (C j) v).Nonempty then 2 else 0) := by
        apply sum_congr rfl
        intro j _
        split
        · exact (hC j).2.1.2.1 v (by assumption)
        · rename_i hn
          have hz : quotientIncidences ends (C j) v = ∅ := not_nonempty_iff_eq_empty.mp hn
          rw [hz,card_empty]
      _ = 2 * A.card := by rw [← sum_filter]; simp [A,Nat.mul_comm]
  refine ⟨k,C,i,hC,hCover,hxD,hDC,hCompat,?_,?_⟩
  · change B.card + 2 = T.card
    omega
  by_contra hNo
  push Not at hNo
  have hAB : A ⊆ insert i B := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (Or.inl hji)
    have hNZ : (D j).Nonempty := hNo j hji (mem_filter.mp hj).2
    have hPos := card_pos.mpr hNZ
    have hBound := hDC' j hji
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have hc := card_le_card hAB
  have hNot : i ∉ B := by simp [B,hDC]
  rw [card_insert_of_notMem hNot] at hc
  omega

/-- A minimal counterexample cannot split into two nonempty edge sets
whose supports share at most one vertex. No bound on the support size
is needed because minimality decomposes both sides. -/
theorem IsMinimalIncidenceCounterexample.no_small_separator
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (A B : Finset E) (S T : Finset Q)
    (hA : A.Nonempty) (hB : B.Nonempty) (hDis : Disjoint A B) (hUnion : A ∪ B = F)
    (hEndsA : ∀ e ∈ A, (ends e).1 ∈ S ∧ (ends e).2 ∈ S)
    (hEndsB : ∀ e ∈ B, (ends e).1 ∈ T ∧ (ends e).2 ∈ T)
    (hSep : (S ∩ T).card ≤ 1) : False := by
  have hUnion' : B ∪ A = F := (union_comm _ _).trans hUnion
  have hSep' : (T ∩ S).card ≤ 1 := by rwa [inter_comm]
  obtain ⟨hEvenA,hAdmA⟩ := even_admissible_separator_side ends label A B S T hEndsA hEndsB hSep
    (by simpa only [hUnion] using hLoop) (by simpa only [hUnion] using h.1)
    (by simpa only [hUnion] using h.2.1)
  obtain ⟨hEvenB,hAdmB⟩ := even_admissible_separator_side ends label B A T S hEndsB hEndsA hSep'
    (by simpa only [hUnion'] using hLoop) (by simpa only [hUnion'] using h.1)
    (by simpa only [hUnion'] using h.2.1)
  have hASub : A ⊆ F := hUnion ▸ subset_union_left
  have hBSub : B ⊆ F := hUnion ▸ subset_union_right
  have hAStrict : A ⊂ F := by
    obtain ⟨e,he⟩ := hB
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hASub,fun heq =>
      (Finset.disjoint_left.mp hDis) (heq.symm ▸ hBSub he) he⟩
  have hBStrict : B ⊂ F := by
    obtain ⟨e,he⟩ := hA
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hBSub,fun heq =>
      (Finset.disjoint_left.mp hDis) he (heq.symm ▸ hASub he)⟩
  obtain ⟨m,C,hC,hCoverC⟩ := h.2.2.2 A label hASub (IncidenceRefines.refl _ _ _)
    (Or.inl hAStrict) hEvenA hAdmA
  obtain ⟨n,D,hD,hCoverD⟩ := h.2.2.2 B label hBSub (IncidenceRefines.refl _ _ _)
    (Or.inl hBStrict) hEvenB hAdmB
  exact h.2.2.1 (hUnion ▸ combine_disjoint_compatible_decompositions ends label A B hDis
    m n C D hC hD hCoverC hCoverD)

/-- The crossing and class counts are additive across a partition
of the original copies. -/
theorem circuit_partition_cut_counts
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    {I : Type*} [Fintype I] (C : I → Finset E) (hC : ∀ i, C i ⊆ F)
    (hCover : ∀ e ∈ F, ∃! i, e ∈ C i) (X : Finset Q) (v : Q) (l : L) :
    (crossingCopies ends F X).card = ∑ i, (crossingCopies ends (C i) X).card ∧
      (classCutCopies ends label F X v l).card =
        ∑ i, (classCutCopies ends label (C i) X v l).card := by
  let T := crossingCopies ends F X
  let A := classCutCopies ends label F X v l
  have hT : T ⊆ F := filter_subset _ _
  have hA : A ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
  have hTC (i : I) : T ∩ C i = crossingCopies ends (C i) X := by
    ext e
    exact ⟨fun he => mem_filter.mpr ⟨(mem_inter.mp he).2,(mem_filter.mp (mem_inter.mp he).1).2⟩,
      fun he => by obtain ⟨hc,he⟩ := mem_filter.mp he
                   exact mem_inter.mpr ⟨mem_filter.mpr ⟨hC i hc,he⟩,hc⟩⟩
  have hAC (i : I) : A ∩ C i = classCutCopies ends label (C i) X v l := by
    ext e
    constructor
    · intro he
      obtain ⟨heA,heC⟩ := mem_inter.mp he
      obtain ⟨heI,heL⟩ := mem_filter.mp heA
      obtain ⟨heT,heV⟩ := mem_filter.mp heI
      have hCross : e ∈ crossingCopies ends (C i) X := hTC i ▸ mem_inter.mpr ⟨heT,heC⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hCross,heV⟩,heL⟩
    · intro he
      obtain ⟨heI,heL⟩ := mem_filter.mp he
      obtain ⟨heT,heV⟩ := mem_filter.mp heI
      have heTC : e ∈ T ∩ C i := (hTC i).symm ▸ heT
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp heTC).1,heV⟩,heL⟩,
        (mem_inter.mp heTC).2⟩
  constructor
  · rw [card_eq_sum_circuit_parts T C (fun e he => hCover e (hT he))]
    exact sum_congr rfl (fun i _ => congrArg card (hTC i))
  · rw [card_eq_sum_circuit_parts A C (fun e he => hCover e (hT (hA he)))]
    exact sum_congr rfl (fun i _ => congrArg card (hAC i))

/-- Each quotient circuit has even incidence degrees. -/
theorem IsQuotientCircuit.evenIncidences {ends : E → Q × Q} {C : Finset E}
    (hC : IsQuotientCircuit ends C) (v : Q) : Even (quotientIncidences ends C v).card := by
  by_cases hn : (quotientIncidences ends C v).Nonempty
  · rw [hC.2.1 v hn]
    decide
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Even.zero

/-- A partition into compatible even blocks certifies every cut
inequality, including after several circuits have been merged. -/
theorem cutAdmissible_of_even_compatible_partition {I : Type*} [Fintype I]
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L) (C : I → Finset E)
    (hSub : ∀ i, C i ⊆ F) (hCover : ∀ e ∈ F, ∃! i, e ∈ C i)
    (hEven : ∀ i v, Even (quotientIncidences ends (C i) v).card)
    (hComp : ∀ i, RespectsIncidenceClasses ends label (C i))
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    CutAdmissible ends label F := by
  intro X v l
  obtain ⟨hTotal,hClass⟩ := circuit_partition_cut_counts ends F label C hSub hCover X v l
  rw [hTotal,hClass,mul_sum]
  apply sum_le_sum
  intro i _
  have hCross := Nat.even_iff.mp (even_crossingCopies ends (C i) X
    (fun e he => hLoop e (hSub i he)) (hEven i))
  have hClass := compatible_classCutCopies_card_le_one ends label (C i) (hComp i) X v l
  have hSub' : classCutCopies ends label (C i) X v l ⊆ crossingCopies ends (C i) X :=
    (filter_subset _ _).trans (filter_subset _ _)
  have := card_le_card hSub'
  omega

/-- A compatible circuit partition certifies every cut inequality. -/
theorem HasCompatibleCircuitDecomposition.cutAdmissible
    {ends : E → Q × Q} {F : Finset E} {label : Q → E → L}
    (h : HasCompatibleCircuitDecomposition ends label F)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    CutAdmissible ends label F := by
  obtain ⟨k,C,hC,hCover⟩ := h
  exact cutAdmissible_of_even_compatible_partition ends F label C (fun i => (hC i).1) hCover
    (fun i v => (hC i).2.1.evenIncidences v) (fun i => (hC i).2.2) hLoop

/-- When undoing a discharge, only the original class of the
discharged incidence needs to be tested on each cut. -/
theorem cutAdmissible_of_discharge
    (ends : E → Q × Q) (F : Finset E) (label : Q → E → L) (v : Q) (x : E)
    (hFine : CutAdmissible ends (dischargeIncidence label v x) F)
    (hRestored : ∀ X, 2 * (classCutCopies ends label F X v (label v x)).card ≤ (crossingCopies ends F X).card) :
    CutAdmissible ends label F := by
  intro X w l
  by_cases hw : w = v ∧ l = label v x
  · obtain ⟨rfl,rfl⟩ := hw
    exact hRestored X
  have hClass : classCutCopies ends label F X w l =
      classCutCopies ends (dischargeIncidence label v x) F X w (some l) := by
    ext e
    have hEq : label w e = l ↔ dischargeIncidence label v x w e = some l := by
      unfold dischargeIncidence
      by_cases he : w = v ∧ e = x
      · obtain ⟨rfl,rfl⟩ := he
        have hne : label w e ≠ l := fun h => hw ⟨rfl,h.symm⟩
        simp [hne]
      · rw [ite_eq_right he,Option.some_inj]
    let I := quotientIncidences ends (crossingCopies ends F X) w
    have hBefore : e ∈ classCutCopies ends label F X w l ↔ e ∈ I ∧ label w e = l :=
      @mem_filter E (fun a => label w a = l) (Classical.decPred _) I e
    have hAfter : e ∈ classCutCopies ends (dischargeIncidence label v x) F X w (some l) ↔
        e ∈ I ∧ dischargeIncidence label v x w e = some l :=
      @mem_filter E (fun a => dischargeIncidence label v x w a = some l) (Classical.decPred _) I e
    exact hBefore.trans ((and_congr_right fun _ => hEq).trans hAfter.symm)
  rw [hClass]
  exact hFine X w (some l)

end OverfullWork.ChenShan
