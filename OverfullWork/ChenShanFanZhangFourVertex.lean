module

public import OverfullWork.ChenShanFanZhangRootedLayoutTable
public import OverfullWork.ChenShanFanZhangMarkedLayoutCertificate
public import OverfullWork.ChenShanFanZhangMarkedChecks1
public import OverfullWork.ChenShanFanZhangMarkedLayout6
public import OverfullWork.ChenShanFanZhangMarkedLayout9
public import OverfullWork.ChenShanFanZhangMarkedLayout10
public import OverfullWork.ChenShanFanZhangMarkedLayout11
public import OverfullWork.ChenShanFanZhangMarkedLayout16
public import OverfullWork.ChenShanFanZhangMarkedLayout17
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

theorem rootedLayoutTable_checked :
    ∀ P ∈ rootedLayoutTable, (∀ v, 4 ≤ layoutDegree P v) →
      ∀ p ∈ candidatesOn P, p ∈ catalogueKeys := by
  intro P hP hDegree
  simp only [rootedLayoutTable,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Layout0.checked
  · exact Layout1.checked
  · exact Layout2.checked
  · exfalso
    have h := hDegree 3
    exact (show ¬ 4 ≤ layoutDegree (layoutFromCounts 3 3 0 3 0 0) 3 from by decide_cbv) h
  · exfalso
    have h := hDegree 3
    exact (show ¬ 4 ≤ layoutDegree (layoutFromCounts 3 3 0 2 1 1) 3 from by decide_cbv) h
  · exact Layout5.checked
  · exact Layout6.checked
  · exfalso
    have h := hDegree 3
    exact (show ¬ 4 ≤ layoutDegree (layoutFromCounts 3 2 1 3 0 1) 3 from by decide_cbv) h
  · exact Layout8.checked
  · exact Layout9.checked
  · exact Layout10.checked
  · exact Layout11.checked
  · exact Layout12.checked
  · exact elevenCopyLayout_candidates_mem_catalogueKeys
  · exact Layout14.checked
  · exact Layout15.checked
  · exact Layout16.checked
  · exact Layout17.checked

end OverfullWork.ChenShan.ThreeClassCertificate

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

/-- A loopless even quotient on at most four vertices with admissible
incidence-class cut counts has a compatible circuit decomposition. -/
theorem compatible_decomposition_of_order_le_four {Q E L : Type*} [Fintype Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ v, Even (quotientIncidences ends F v).card)
    (hAdm : CutAdmissible ends label F) :
    HasCompatibleCircuitDecomposition ends label F :=
  ThreeClassCertificate.compatible_decomposition_of_order_le_four_of_rooted_layouts_minDegree
    ThreeClassCertificate.rootedLayoutTable ThreeClassCertificate.exists_rooted_layout_representative
    ThreeClassCertificate.rootedLayoutTable_checked ends label F hOrder hLoop hEven hAdm

/-- Complete the circuit step of Lemma 5.18 when the actual quotient
has at most four parts, including the augmented odd case. -/
theorem QuotientParts.exists_crossing_matchings_with_support_of_order_le_four
    {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (P : QuotientParts V Q) (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k)
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (hParity : P.HasPartParity) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2)
    (hOrder : Fintype.card Q ≤ 4) :
    ∃ (n : ℕ) (A : Fin n → Finset (MultiGraph.GeneralCopies.Copies M)) (t : Fin n → ℕ),
      (∀ i v, ((A i).filter (fun e => Incident (MultiGraph.GeneralCopies.ends M) e v)).card ≤ 1) ∧
      (∀ i, (A i).card ≤ 4 ∧ t i ≤ 1) ∧
      (∀ i, A i ⊆ P.real M) ∧
      (∀ i q, (quotientIncidences (fun e =>
        let p := MultiGraph.GeneralCopies.ends M e
        (P.part p.1,P.part p.2)) (A i) q).card ≤ 2) ∧
      (∀ e, e ∈ P.real M ↔ ∃! i, e ∈ A i) ∧
      ((univ : Finset (Fin n)).filter (fun i => t i = 1)).card =
        (if P.oddCase then k else 0) ∧
      (∀ i q, (quotientIncidences (fun e =>
        let p := MultiGraph.GeneralCopies.ends M e
        (P.part p.1,P.part p.2)) (A i) q).card % 2 =
          if q = P.join.1 ∨ q = P.join.2 then t i else 0) := by
  obtain ⟨hEven,hAdm⟩ := P.isEven_admissible M hReg hOdd hParity hJoin
  obtain ⟨n,C,hC,hCov⟩ := compatible_decomposition_of_order_le_four
    (P.quotientEnds M) (P.label M) (P.edges M k) hOrder
    (fun _ he => P.loopless M k hJoin he) hEven hAdm
  obtain ⟨hMatch,hSize,hCover,hVirtual,hParts⟩ := P.lift_decomposition M k C hJoin
    (fun i => (hC i).1) (fun i => (hC i).2.1) (fun i => (hC i).2.2) hCov
  let paths := (univ : Finset (Fin n)).filter (fun i => (C i).toRight.card = 1)
  let place (e : Fin (if P.oddCase then k else 0)) := (hVirtual e).exists.choose
  have hPlace (e : Fin (if P.oddCase then k else 0)) :
      (C (place e)).toRight = {e} := (hVirtual e).exists.choose_spec
  let f (e : Fin (if P.oddCase then k else 0)) : ↥paths :=
    ⟨place e,mem_filter.mpr ⟨mem_univ _,by rw [hPlace,card_singleton]⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' h
      apply singleton_injective
      calc
        {e} = (C (place e)).toRight := (hPlace e).symm
        _ = (C (place e')).toRight := congrArg (fun i => (C i).toRight) (congrArg Subtype.val h)
        _ = {e'} := hPlace e'
    · intro i
      obtain ⟨e,he⟩ := card_eq_one.mp (mem_filter.mp i.property).2
      obtain ⟨j,_,hUnique⟩ := hVirtual e
      exact ⟨e,Subtype.ext ((hUnique _ (hPlace e)).trans (hUnique _ he).symm)⟩
  have hPathCount : paths.card = (if P.oddCase then k else 0) := by
    simpa using (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  refine ⟨n,fun i => (C i).toLeft,fun i => (C i).toRight.card,hMatch,
    fun i => ⟨(hSize i).trans hOrder,(P.circuit_original_matching M k (C i)
      (hC i).1 (hC i).2.2).2⟩,?_,?_,hCover,hPathCount,hParts⟩
  · intro i e he
    have hh : (Sum.inl e : P.Edge M k) ∈ P.edges M k := (hC i).1 (mem_toLeft.mp he)
    exact inl_mem_disjSum.mp hh
  · intro i q
    let inc := quotientIncidences (P.quotientEnds M) (C i) q
    have hBound : inc.card ≤ 2 := by
      by_cases h : inc.Nonempty
      · exact ((hC i).2.1.2.1 q h).le
      · simp [not_nonempty_iff_eq_empty.mp h]
    apply le_trans _ hBound
    apply card_le_card_of_injOn (Sum.inl : MultiGraph.GeneralCopies.Copies M → P.Edge M k)
    · intro e he
      obtain ⟨hc,hv⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_toLeft.mp hc,hv⟩
    · intro _ _ _ _ h
      exact Sum.inl_injective h


theorem QuotientParts.exists_crossing_matchings_of_order_le_four
    {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (P : QuotientParts V Q) (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k)
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (hParity : P.HasPartParity) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2)
    (hOrder : Fintype.card Q ≤ 4) :
    ∃ (n : ℕ) (A : Fin n → Finset (MultiGraph.GeneralCopies.Copies M)) (t : Fin n → ℕ),
      (∀ i v, ((A i).filter (fun e => Incident (MultiGraph.GeneralCopies.ends M) e v)).card ≤ 1) ∧
      (∀ i, (A i).card ≤ 4 ∧ t i ≤ 1) ∧
      (∀ e, e ∈ P.real M ↔ ∃! i, e ∈ A i) ∧
      ((univ : Finset (Fin n)).filter (fun i => t i = 1)).card =
        (if P.oddCase then k else 0) ∧
      (∀ i q, (quotientIncidences (fun e =>
        let p := MultiGraph.GeneralCopies.ends M e
        (P.part p.1,P.part p.2)) (A i) q).card % 2 =
          if q = P.join.1 ∨ q = P.join.2 then t i else 0) := by
  obtain ⟨n,A,t,hMatch,hSize,_,_,hCover,hVirtual,hParity'⟩ :=
    P.exists_crossing_matchings_with_support_of_order_le_four M hReg hOdd hParity hJoin hOrder
  exact ⟨n,A,t,hMatch,hSize,hCover,hVirtual,hParity'⟩

end OverfullWork.ChenShan
