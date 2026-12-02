module

public import OverfullWork.GeneralCopies
public import OverfullWork.ChenShanCompatibleCut
public import OverfullWork.ChenShanCompatibleCircuits

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring MultiGraph.GeneralCopies
open scoped Classical

variable {V Q E L : Type*} [Fintype V] [DecidableEq V]

/-- An edge crosses a cut if exactly one endpoint belongs to the shore. -/
def CopyCrosses (S : Finset Q) (p : Q × Q) : Prop :=
  (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)

noncomputable def crossingCopies (ends : E → Q × Q) (F : Finset E) (S : Finset Q) : Finset E :=
  F.filter (fun e => CopyCrosses S (ends e))

noncomputable def classCutCopies (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (S : Finset Q) (q : Q) (l : L) : Finset E :=
  (quotientIncidences ends (crossingCopies ends F S) q).filter (fun e => label q e = l)

private theorem mem_classCutCopies (ends : E → Q × Q) (label : Q → E → L)
    (F : Finset E) (S : Finset Q) (q : Q) (l : L) (e : E) :
    e ∈ classCutCopies ends label F S q l ↔
      e ∈ quotientIncidences ends (crossingCopies ends F S) q ∧ label q e = l :=
  mem_filter

/-- The admissibility condition (5.17) on the labeled edge copies. -/
def CutAdmissible (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) : Prop :=
  ∀ S q l, 2 * (classCutCopies ends label F S q l).card ≤ (crossingCopies ends F S).card

private theorem copies_between_card (M : MultiGraph V) (S T : Finset V) (hST : Disjoint S T) :
    ((univ : Finset (Copies M)).filter (fun e =>
      ((ends M e).1 ∈ S ∧ (ends M e).2 ∈ T) ∨
      ((ends M e).2 ∈ S ∧ (ends M e).1 ∈ T))).card =
      ∑ v ∈ S, ∑ w ∈ T, M.mult s(v,w) := by
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  have hf : Set.InjOn f ↑(S ×ˢ T) := by
    intro x hx y hy he
    have hx' := mem_product.mp (show x ∈ S ×ˢ T from hx)
    have hy' := mem_product.mp (show y ∈ S ×ˢ T from hy)
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · have heq : x.1 = y.2 := congrArg Prod.fst h
      exact ((disjoint_left.mp hST) hx'.1 (heq ▸ hy'.2)).elim
  have hmem (e : Copies M) : e.1 ∈ (S ×ˢ T).image f ↔
      (((ends M e).1 ∈ S ∧ (ends M e).2 ∈ T) ∨
      ((ends M e).2 ∈ S ∧ (ends M e).1 ∈ T)) := by
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,he⟩
      have he' : f x = s((ends M e).1,(ends M e).2) := he.trans (endpoints_eq e.1).symm
      rcases Sym2.mk_eq_mk_iff.mp he' with h | h
      · exact Or.inl (mem_product.mp (h ▸ hx))
      · exact Or.inr (mem_product.mp (h ▸ hx))
    · rintro (h | h)
      · exact ⟨ends M e,mem_product.mpr h,endpoints_eq e.1⟩
      · exact ⟨(ends M e).swap,mem_product.mpr h,(Sym2.eq_swap).trans (endpoints_eq e.1)⟩
  simp_rw [← hmem]
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun e _ => edge_fibre_card M e),
    sum_image hf, sum_product]

theorem original_cut_copy_card (M : MultiGraph V) (S : Finset V) :
    (crossingCopies (ends M) univ S).card = M.cutSize S := by
  rw [MultiGraph.cutSize,← copies_between_card M S Sᶜ disjoint_compl_right]
  apply congrArg Finset.card
  ext e
  simp [crossingCopies,CopyCrosses]
  grind

theorem original_cut_incidence_copy_card (M : MultiGraph V) (S : Finset V) (v : V) :
    (quotientIncidences (ends M) (crossingCopies (ends M) univ S) v).card =
      crossingIncidence M S v := by
  let T := if v ∈ S then Sᶜ else S
  have hs : v ∉ T := by by_cases hv : v ∈ S <;> simp [T,hv]
  have hd : Disjoint ({v} : Finset V) T := by simpa using hs
  rw [crossingIncidence, ← sum_singleton (a := v) (f := fun a => ∑ w ∈ T, M.mult s(a,w)),
    ← copies_between_card M {v} T hd]
  apply congrArg Finset.card
  simp only [quotientIncidences,crossingCopies,filter_filter]
  ext e
  by_cases hv : v ∈ S <;> simp [T,hv,CopyCrosses,Incident] <;> grind

/-- The quotient of Step 3. Its real copies are the original edges
between different parts. If two parts are odd, the virtual copies
form a bundle of size equal to the regular degree. -/
structure QuotientParts (V Q : Type*) where
  part : V → Q
  oddCase : Bool
  join : Q × Q

namespace QuotientParts

variable (P : QuotientParts V Q)

noncomputable def shore (X : Finset Q) : Finset V := univ.filter (fun v => P.part v ∈ X)

abbrev Edge (M : MultiGraph V) (k : ℕ) :=
  Copies M ⊕ Fin (if P.oddCase then k else 0)

noncomputable def real (M : MultiGraph V) : Finset (Copies M) :=
  univ.filter (fun e => P.part (ends M e).1 ≠ P.part (ends M e).2)

noncomputable def edges (M : MultiGraph V) (k : ℕ) : Finset (P.Edge M k) :=
  (P.real M).disjSum univ

noncomputable def quotientEnds (M : MultiGraph V) {k : ℕ} : P.Edge M k → Q × Q
  | .inl e => (P.part (ends M e).1,P.part (ends M e).2)
  | .inr _ => P.join

noncomputable def label (M : MultiGraph V) {k : ℕ} (q : Q) : P.Edge M k → V ⊕ Unit
  | .inl e => Sum.inl (if P.part (ends M e).1 = q then (ends M e).1 else (ends M e).2)
  | .inr _ => Sum.inr ()

omit [DecidableEq V] in
theorem loopless (M : MultiGraph V) (k : ℕ) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2)
    {e : P.Edge M k} (he : e ∈ P.edges M k) :
    (P.quotientEnds M e).1 ≠ (P.quotientEnds M e).2 := by
  cases e with
  | inl e => simpa [quotientEnds,edges,real] using he
  | inr e =>
    apply hJoin
    by_contra h
    have hz := e.isLt
    simp [h] at hz

theorem quotient_cut_card (M : MultiGraph V) (k : ℕ) (X : Finset Q) :
    (crossingCopies (P.quotientEnds M) (P.edges M k) X).card =
      M.cutSize (P.shore X) + if P.oddCase = true ∧ CopyCrosses X P.join then k else 0 := by
  have h : crossingCopies (P.quotientEnds M) (P.edges M k) X =
      (crossingCopies (ends M) univ (P.shore X)).disjSum
        (univ.filter (fun _ => CopyCrosses X P.join)) := by
    ext e
    cases e with
    | inl e =>
      simp [crossingCopies,CopyCrosses,shore,edges,real,quotientEnds]
      grind
    | inr e =>
      rw [crossingCopies, mem_filter, inr_mem_disjSum, mem_filter, edges, inr_mem_disjSum]
      simp only [mem_univ,true_and,quotientEnds]
  rw [h,card_disjSum,original_cut_copy_card]
  congr 1
  by_cases hx : CopyCrosses X P.join <;> cases P.oddCase <;> simp [hx]

/-- For each vertex incidence class, the original cut count is exact
when the vertex belongs to the incidence's part, and zero otherwise. -/
theorem quotient_real_class_card (M : MultiGraph V) (k : ℕ) (X : Finset Q) (q : Q) (v : V) :
    (classCutCopies (P.quotientEnds M) (P.label M) (P.edges M k) X q (Sum.inl v)).card =
      if P.part v = q then crossingIncidence M (P.shore X) v else 0 := by
  let F := (quotientIncidences (ends M) (crossingCopies (ends M) univ (P.shore X)) v).filter
    (fun _ => P.part v = q)
  have h : classCutCopies (P.quotientEnds M) (P.label M) (P.edges M k) X q (Sum.inl v) =
      F.disjSum ∅ := by
    ext e
    cases e with
    | inl e =>
      simp [F,classCutCopies,quotientIncidences,crossingCopies,CopyCrosses,Incident,label,real,edges,
        quotientEnds,shore]
      split <;> grind
    | inr e =>
      rw [mem_classCutCopies,inr_mem_disjSum]
      simp [label]
  rw [h,card_disjSum,card_empty,add_zero]
  by_cases hv : P.part v = q <;> simp [F,hv,original_cut_incidence_copy_card]

omit [DecidableEq V] in
theorem quotient_virtual_class_card (M : MultiGraph V) (k : ℕ) (X : Finset Q) (q : Q) :
    (classCutCopies (P.quotientEnds M) (P.label M) (P.edges M k) X q (Sum.inr ())).card =
      if P.oddCase = true ∧ CopyCrosses X P.join ∧ (P.join.1 = q ∨ P.join.2 = q) then k else 0 := by
  have h : classCutCopies (P.quotientEnds M) (P.label M) (P.edges M k) X q (Sum.inr ()) =
      (∅ : Finset (Copies M)).disjSum (univ.filter
        (fun _ => CopyCrosses X P.join ∧ (P.join.1 = q ∨ P.join.2 = q))) := by
    ext e
    cases e with
    | inl e =>
      rw [mem_classCutCopies,inl_mem_disjSum]
      simp only [label,reduceCtorEq,and_false,notMem_empty]
    | inr e =>
      rw [mem_classCutCopies,quotientIncidences,mem_filter,crossingCopies,mem_filter,
        edges,inr_mem_disjSum,inr_mem_disjSum,mem_filter]
      simp [quotientEnds,Incident,label]
  rw [h,card_disjSum,card_empty,zero_add]
  by_cases hx : CopyCrosses X P.join ∧ (P.join.1 = q ∨ P.join.2 = q) <;>
    cases P.oddCase <;> simp [hx]

/-- The two designated parts are odd in the augmented case. Every
other part is even. -/
def HasPartParity : Prop :=
  ∀ q, Odd (P.shore {q}).card ↔ P.oddCase = true ∧ (P.join.1 = q ∨ P.join.2 = q)

omit [DecidableEq V] in
theorem odd_shore_iff (hParity : P.HasPartParity)
    (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2) (X : Finset Q) :
    Odd (P.shore X).card ↔ P.oddCase = true ∧ CopyCrosses X P.join := by
  have hSum : (∑ q ∈ X,(P.shore {q}).card) = (P.shore X).card := by
    simpa [shore] using sum_card_fiberwise_eq_card_filter (univ : Finset V) X P.part
  rw [← hSum,Nat.odd_iff]
  have hRows (q : Q) : (P.shore {q}).card =
      2 * ((P.shore {q}).card / 2) +
        if P.oddCase = true ∧ (P.join.1 = q ∨ P.join.2 = q) then 1 else 0 := by
    have h := hParity q
    rw [Nat.odd_iff] at h
    split
    · rename_i hp
      have hmod := h.mpr hp
      omega
    · rename_i hp
      have hmod := h.not.mpr hp
      omega
  rw [sum_congr rfl (fun q _ => hRows q),sum_add_distrib,← mul_sum]
  rw [Nat.add_mod]
  simp only [Nat.mul_mod_right,zero_add,Nat.mod_mod]
  by_cases hb : P.oddCase = true
  · simp only [hb,true_and]
    have hTerm (q : Q) : (if P.join.1 = q ∨ P.join.2 = q then 1 else 0 : ℕ) =
        (if P.join.1 = q then 1 else 0) + (if P.join.2 = q then 1 else 0) := by
      by_cases h₁ : P.join.1 = q <;> by_cases h₂ : P.join.2 = q
      · exact (hJoin hb (h₁.trans h₂.symm)).elim
      all_goals simp [h₁,h₂]
    simp_rw [hTerm,sum_add_distrib,sum_ite_eq]
    unfold CopyCrosses
    by_cases h₁ : P.join.1 ∈ X <;> by_cases h₂ : P.join.2 ∈ X <;> simp [h₁,h₂]
  · simp [hb]

theorem isEven_admissible (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k)
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (hParity : P.HasPartParity) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2) :
    (∀ q, Even (quotientIncidences (P.quotientEnds M) (P.edges M k) q).card) ∧
      CutAdmissible (P.quotientEnds M) (P.label M) (P.edges M k) := by
  have hInc (v : V) (S : Finset V) : crossingIncidence M S v ≤ k := by
    unfold crossingIncidence
    rw [← hReg v, M.degree_eq_sum_mult]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hCutEven (X : Finset Q) : Even (crossingCopies (P.quotientEnds M) (P.edges M k) X).card := by
    rw [P.quotient_cut_card,Nat.even_iff]
    have h := M.regular_cut_identity hReg (P.shore X)
    rw [M.twiceInternal_eq] at h
    by_cases hs : P.oddCase = true ∧ CopyCrosses X P.join
    · have ho := Nat.odd_iff.mp ((P.odd_shore_iff hParity hJoin X).mpr hs)
      have hm := congrArg (fun n : ℕ => n % 2) h
      simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at hm
      rw [Nat.mul_mod,ho,mul_one] at hm
      rw [show (if P.oddCase = true ∧ CopyCrosses X P.join then k else 0) = k by simp [hs]]
      omega
    · have he : (P.shore X).card % 2 = 0 := by
        have hn := (P.odd_shore_iff hParity hJoin X).not.mpr hs
        rw [Nat.odd_iff] at hn
        omega
      have hm := congrArg (fun n : ℕ => n % 2) h
      simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at hm
      rw [Nat.mul_mod,he,mul_zero,Nat.zero_mod] at hm
      simpa [hs] using hm
  constructor
  · intro q
    convert hCutEven {q} using 2
    ext e
    have hf := P.loopless M k hJoin (e := e)
    simp [quotientIncidences,crossingCopies,CopyCrosses,Incident]
    grind
  · intro X q l
    rw [P.quotient_cut_card]
    by_cases hs : P.oddCase = true ∧ CopyCrosses X P.join
    · have ho := (P.odd_shore_iff hParity hJoin X).mpr hs
      rw [show (if P.oddCase = true ∧ CopyCrosses X P.join then k else 0) = k by simp [hs]]
      apply twice_class_le_augmented_odd_cut M hOdd _ ho
      cases l with
      | inl v =>
        rw [P.quotient_real_class_card]
        split
        · exact hInc v _
        · exact Nat.zero_le _
      | inr u =>
        cases u
        rw [P.quotient_virtual_class_card]
        split <;> omega
    · have he : Even (P.shore X).card := by
        have hn := (P.odd_shore_iff hParity hJoin X).not.mpr hs
        rw [Nat.odd_iff] at hn
        rw [Nat.even_iff]
        omega
      rw [show (if P.oddCase = true ∧ CopyCrosses X P.join then k else 0) = 0 by simp [hs],add_zero]
      cases l with
      | inl v =>
        rw [P.quotient_real_class_card]
        split
        · exact twice_crossing_le_cut_of_even M hReg hOdd _ he v
        · simp
      | inr u =>
        cases u
        have hn : ¬ (P.oddCase = true ∧ CopyCrosses X P.join ∧
            (P.join.1 = q ∨ P.join.2 = q)) := fun h => hs ⟨h.1,h.2.1⟩
        simp [P.quotient_virtual_class_card,hn]

omit [DecidableEq V] in
private theorem label_eq_original (M : MultiGraph V) (k : ℕ) (e : Copies M)
    (he : e ∈ P.real M) (v : V) (hv : Incident (ends M) e v) :
    P.label M (P.part v) (Sum.inl e : P.Edge M k) = Sum.inl v := by
  have hn := (mem_filter.mp he).2
  rcases hv with h | h
  · subst v
    simp [label]
  · subst v
    simp [label,hn]

omit [DecidableEq V] in
/-- The original edges of a compatible quotient circuit form a matching.
All virtual edges lie in a single incidence class at each end. -/
theorem circuit_original_matching (M : MultiGraph V) (k : ℕ) (C : Finset (P.Edge M k))
    (hSub : C ⊆ P.edges M k)
    (hC : RespectsIncidenceClasses (P.quotientEnds M) (P.label M) C) :
    (∀ v, (C.toLeft.filter (fun e => Incident (ends M) e v)).card ≤ 1) ∧
      C.toRight.card ≤ 1 := by
  have hReal (e : Copies M) (he : Sum.inl e ∈ C) : e ∈ P.real M :=
    inl_mem_disjSum.mp (hSub he)
  constructor
  · intro v
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨haC,haV⟩ := mem_filter.mp ha
    obtain ⟨hbC,hbV⟩ := mem_filter.mp hb
    have ha' := mem_toLeft.mp haC
    have hb' := mem_toLeft.mp hbC
    have hInc (e : Copies M) (he : Incident (ends M) e v) :
        Incident (P.quotientEnds M) (Sum.inl e : P.Edge M k) (P.part v) :=
      he.imp (congrArg P.part) (congrArg P.part)
    have he := hC (P.part v) (Sum.inl a) (Sum.inl b)
      (mem_filter.mpr ⟨ha',hInc a haV⟩) (mem_filter.mpr ⟨hb',hInc b hbV⟩)
      ((P.label_eq_original M k a (hReal a ha') v haV).trans
        (P.label_eq_original M k b (hReal b hb') v hbV).symm)
    exact Sum.inl.inj he
  · apply card_le_one.mpr
    intro a ha b hb
    have hInc (i : Fin (if P.oddCase then k else 0)) :
        Incident (P.quotientEnds M) (Sum.inr i : P.Edge M k) P.join.1 := Or.inl rfl
    exact Sum.inr.inj (hC P.join.1 (Sum.inr a) (Sum.inr b)
      (mem_filter.mpr ⟨mem_toRight.mp ha,hInc a⟩)
      (mem_filter.mpr ⟨mem_toRight.mp hb,hInc b⟩) rfl)

omit [DecidableEq V] in
/-- A compatible circuit with a virtual copy meets the two joined parts
oddly. Every other incidence count is even. -/
theorem circuit_original_part_parity (M : MultiGraph V) (k : ℕ) (C : Finset (P.Edge M k))
    (hSub : C ⊆ P.edges M k) (hCir : IsQuotientCircuit (P.quotientEnds M) C)
    (hC : RespectsIncidenceClasses (P.quotientEnds M) (P.label M) C) (q : Q) :
    (quotientIncidences (fun e => (P.part (ends M e).1,P.part (ends M e).2)) C.toLeft q).card % 2 =
      if q = P.join.1 ∨ q = P.join.2 then C.toRight.card else 0 := by
  let I := quotientIncidences (fun e => (P.part (ends M e).1,P.part (ends M e).2)) C.toLeft q
  have hInc : quotientIncidences (P.quotientEnds M) C q =
      I.disjSum (if q = P.join.1 ∨ q = P.join.2 then C.toRight else ∅) := by
    ext e
    cases e with
    | inl e =>
      rw [inl_mem_disjSum,quotientIncidences,mem_filter]
      change (_ ∧ _) ↔ e ∈ quotientIncidences _ C.toLeft q
      rw [quotientIncidences,mem_filter,mem_toLeft]
      rfl
    | inr e =>
      rw [inr_mem_disjSum,quotientIncidences,mem_filter,← mem_toRight]
      have he : Incident (P.quotientEnds M) (Sum.inr e : P.Edge M k) q ↔
          q = P.join.1 ∨ q = P.join.2 := by
        exact ⟨fun h => h.imp Eq.symm Eq.symm,fun h => h.imp Eq.symm Eq.symm⟩
      rw [he]
      by_cases h : q = P.join.1 ∨ q = P.join.2 <;> simp [h]
  have hDeg : Even (quotientIncidences (P.quotientEnds M) C q).card := by
    by_cases h : (quotientIncidences (P.quotientEnds M) C q).Nonempty
    · rw [hCir.2.1 q h]
      decide
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      decide
  have hBound := (P.circuit_original_matching M k C hSub hC).2
  rw [hInc,card_disjSum,Nat.even_iff] at hDeg
  change I.card % 2 = _
  by_cases h : q = P.join.1 ∨ q = P.join.2 <;> simp [h] at hDeg ⊢ <;> omega

omit [DecidableEq V] in
/-- Lift an actual partition of the quotient into compatible circuits.
The lifted matchings partition the original crossing copies, and the
virtual copies index distinct members of the partition. -/
theorem lift_decomposition [Fintype Q] {I : Type*} (M : MultiGraph V) (k : ℕ)
    (C : I → Finset (P.Edge M k)) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2)
    (hSub : ∀ i, C i ⊆ P.edges M k)
    (hCirc : ∀ i, IsQuotientCircuit (P.quotientEnds M) (C i))
    (hCompat : ∀ i, RespectsIncidenceClasses (P.quotientEnds M) (P.label M) (C i))
    (hCover : ∀ e ∈ P.edges M k, ∃! i, e ∈ C i) :
    (∀ i v, ((C i).toLeft.filter (fun e => Incident (ends M) e v)).card ≤ 1) ∧
    (∀ i, (C i).toLeft.card ≤ Fintype.card Q) ∧
    (∀ e, e ∈ P.real M ↔ ∃! i, e ∈ (C i).toLeft) ∧
    (∀ e : Fin (if P.oddCase then k else 0), ∃! i, (C i).toRight = {e}) ∧
    (∀ i q,
      (quotientIncidences (fun e => (P.part (ends M e).1,P.part (ends M e).2))
        (C i).toLeft q).card % 2 =
        if q = P.join.1 ∨ q = P.join.2 then (C i).toRight.card else 0) := by
  have hMatch (i : I) := P.circuit_original_matching M k (C i) (hSub i) (hCompat i)
  refine ⟨fun i => (hMatch i).1,?_,?_,?_,
    fun i => P.circuit_original_part_parity M k (C i) (hSub i) (hCirc i) (hCompat i)⟩
  · intro i
    apply card_toLeft_le.trans
    exact quotient_circuit_card_le_order _ _ (fun _ he => P.loopless M k hJoin (hSub i he))
      (hCirc i)
  · intro e
    constructor
    · intro he
      simpa only [mem_toLeft] using hCover (Sum.inl e) (inl_mem_disjSum.mpr he)
    · rintro ⟨i,hi,_⟩
      exact inl_mem_disjSum.mp (hSub i (mem_toLeft.mp hi))
  · intro e
    obtain ⟨i,hi,hUnique⟩ := hCover (Sum.inr e) (inr_mem_disjSum.mpr (mem_univ e))
    have he := mem_toRight.mpr hi
    refine ⟨i,?_,?_⟩
    · apply eq_singleton_iff_unique_mem.mpr
      exact ⟨he,fun _ hf => card_le_one.mp (hMatch i).2 _ hf _ he⟩
    · intro j hj
      apply hUnique j
      rw [← mem_toRight,hj]
      exact mem_singleton_self e

end QuotientParts

end OverfullWork.ChenShan
