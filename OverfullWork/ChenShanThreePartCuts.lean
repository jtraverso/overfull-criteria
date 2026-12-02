module

public import OverfullWork.ChenShanTwoPartCircuits

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E Q L : Type*}

theorem crossingCopies_compl [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (F : Finset E) (X : Finset Q) :
    crossingCopies ends F Xᶜ = crossingCopies ends F X := by
  ext e
  rw [crossingCopies,crossingCopies,mem_filter,mem_filter]
  simp only [CopyCrosses,mem_compl,not_not]
  tauto

theorem crossingCopies_singleton_eq_incident
    (ends : E → Q × Q) (F : Finset E) (q : Q)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    crossingCopies ends F {q} = quotientIncidences ends F q := by
  ext e
  rw [crossingCopies,quotientIncidences,mem_filter,mem_filter]
  simp only [CopyCrosses,Incident,mem_singleton]
  constructor
  · exact fun h => ⟨h.1,h.2.imp And.left And.left⟩
  · rintro ⟨he,h | h⟩
    · exact ⟨he,Or.inl ⟨h,fun hn => hLoop e he (h.trans hn.symm)⟩⟩
    · exact ⟨he,Or.inr ⟨h,fun hn => hLoop e he (hn.trans h.symm)⟩⟩

/-- All nontrivial cuts of a quotient on at most three vertices
are singleton cuts or their complements. The test retains classes at
both ends of each cut. -/
theorem cutAdmissible_iff_singletons_of_order_le_three [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 3) :
    CutAdmissible ends label F ↔
      ∀ q v l, 2 * (classCutCopies ends label F {q} v l).card ≤
        (crossingCopies ends F {q}).card := by
  refine ⟨fun h q => h {q},?_⟩
  intro h X v l
  have hZero (S : Finset Q) (hc : crossingCopies ends F S = ∅) :
      2 * (classCutCopies ends label F S v l).card ≤ (crossingCopies ends F S).card := by
    unfold classCutCopies
    rw [hc]
    simp [quotientIncidences]
  rcases X.eq_empty_or_nonempty with hX | hX
  · apply hZero
    simp [hX,crossingCopies,CopyCrosses]
  rcases Xᶜ.eq_empty_or_nonempty with hY | hY
  · apply hZero
    have hFull : X = univ := by
      rw [← compl_compl X,hY,compl_empty]
    simp [hFull,crossingCopies,CopyCrosses]
  have hSize : X.card + Xᶜ.card = Fintype.card Q := by simp
  have hx := card_pos.mpr hX
  have hy := card_pos.mpr hY
  by_cases hx1 : X.card = 1
  · obtain ⟨q,rfl⟩ := card_eq_one.mp hx1
    exact h q v l
  · have hy1 : Xᶜ.card = 1 := by omega
    obtain ⟨q,hq⟩ := card_eq_one.mp hy1
    have hc : crossingCopies ends F X = crossingCopies ends F {q} :=
      (crossingCopies_compl ends F X).symm.trans (congrArg _ hq)
    simpa only [classCutCopies,hc] using h q v l

/-- A singleton cut at a leaf already gives the complete cut test for
the parallel bundle at that leaf. -/
theorem cutAdmissible_bundle_of_cut
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (X : Finset Q)
    (a b : Q)
    (hEnds : ∀ e ∈ crossingCopies ends F X, ends e = (a,b) ∨ ends e = (b,a))
    (hAdm : CutAdmissible ends label F) :
    CutAdmissible ends label (crossingCopies ends F X) := by
  intro S v l
  let B := crossingCopies ends F X
  have hSame (e : E) (he : e ∈ B) : CopyCrosses S (ends e) ↔ CopyCrosses S (a,b) := by
    rcases hEnds e he with h | h <;> simp [CopyCrosses,h,or_comm]
  by_cases h : CopyCrosses S (a,b)
  · have hc : crossingCopies ends B S = B :=
      filter_eq_self.mpr (fun e he => (hSame e he).mpr h)
    simpa only [classCutCopies,show crossingCopies ends (crossingCopies ends F X) S =
      crossingCopies ends F X from hc] using hAdm X v l
  · have hc : crossingCopies ends B S = ∅ :=
      filter_eq_empty_iff.mpr (fun e he hCross => h ((hSame e he).mp hCross))
    change 2 * (classCutCopies ends label B S v l).card ≤ (crossingCopies ends B S).card
    unfold classCutCopies
    rw [hc]
    simp [quotientIncidences]

/-- If a cut consists of one even parallel bundle, it decomposes
into compatible digons using the original cut inequalities. -/
theorem exists_compatible_decomposition_of_bundle_cut [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (X : Finset Q)
    (a b : Q) (hab : a ≠ b)
    (hEnds : ∀ e ∈ crossingCopies ends F X, ends e = (a,b) ∨ ends e = (b,a))
    (hEven : Even (crossingCopies ends F X).card) (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ crossingCopies ends F X ∧ IsQuotientCircuit ends (C i) ∧
        RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ crossingCopies ends F X, ∃! i, e ∈ C i) := by
  apply exists_compatible_decomposition_two_parts ends label (crossingCopies ends F X) a b
    hab hEnds _ (cutAdmissible_bundle_of_cut ends label F X a b hEnds hAdm)
  have he : quotientIncidences ends (crossingCopies ends F X) a = crossingCopies ends F X :=
    filter_eq_self.mpr (fun e he => by rcases hEnds e he with h | h <;> simp [Incident,h])
  rwa [he]

/-- When only two bundles occur on three vertices, the support
is a path and the two singleton cuts can be decomposed separately. -/
theorem exists_compatible_decomposition_of_three_part_path [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (a b c : Q) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hEnds : ∀ e ∈ F, (ends e = (a,b) ∨ ends e = (b,a)) ∨
      (ends e = (c,b) ∨ ends e = (b,c)))
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  let A := crossingCopies ends F {a}
  let B := crossingCopies ends F {c}
  have hA (e : E) : e ∈ A ↔ e ∈ F ∧ (ends e = (a,b) ∨ ends e = (b,a)) := by
    change e ∈ F.filter (fun e => CopyCrosses {a} (ends e)) ↔ _
    rw [mem_filter]
    by_cases he : e ∈ F
    · rcases hEnds e he with (h | h) | (h | h) <;>
        simp [CopyCrosses,he,h,Ne.symm hab,hac.symm]
    · simp [he]
  have hB (e : E) : e ∈ B ↔ e ∈ F ∧ (ends e = (c,b) ∨ ends e = (b,c)) := by
    change e ∈ F.filter (fun e => CopyCrosses {c} (ends e)) ↔ _
    rw [mem_filter]
    by_cases he : e ∈ F
    · rcases hEnds e he with (h | h) | (h | h) <;>
        simp [CopyCrosses,he,h,hbc,hac]
    · simp [he]
  have hDis (e : E) (ha : e ∈ A) (hb : e ∈ B) : False := by
    have ha' := ((hA e).mp ha).2
    have hb' := ((hB e).mp hb).2
    rcases ha' with h | h <;> rw [h] at hb' <;> simp_all
  have hL : ∀ e ∈ F, (ends e).1 ≠ (ends e).2 := by
    intro e he
    rcases hEnds e he with (h | h) | (h | h) <;> simp [h,hab,hab.symm,hbc,hbc.symm]
  have haEven : Even A.card := by
    rw [show A = quotientIncidences ends F a from
      crossingCopies_singleton_eq_incident ends F a hL]
    exact hEven a
  have hbEven : Even B.card := by
    rw [show B = quotientIncidences ends F c from
      crossingCopies_singleton_eq_incident ends F c hL]
    exact hEven c
  obtain ⟨m,D,hD,hDc⟩ := exists_compatible_decomposition_of_bundle_cut ends label F {a}
    a b hab (fun e he => ((hA e).mp he).2) haEven hAdm
  obtain ⟨n,G,hG,hGc⟩ := exists_compatible_decomposition_of_bundle_cut ends label F {c}
    c b hbc.symm (fun e he => ((hB e).mp he).2) hbEven hAdm
  let S := Sum.elim D G
  let equiv := finSumFinEquiv (m := m) (n := n)
  refine ⟨m+n,S ∘ equiv.symm,?_,?_⟩
  · intro i
    change S (equiv.symm i) ⊆ F ∧ IsQuotientCircuit ends (S (equiv.symm i)) ∧
      RespectsIncidenceClasses ends label (S (equiv.symm i))
    cases hi : equiv.symm i with
    | inl j => exact ⟨fun _ he => ((hA _).mp ((hD j).1 he)).1,(hD j).2⟩
    | inr j => exact ⟨fun _ he => ((hB _).mp ((hG j).1 he)).1,(hG j).2⟩
  · intro e he
    suffices h : ∃! j, e ∈ S j by
      obtain ⟨j,hj,hUniq⟩ := h
      refine ⟨equiv j,by simpa using hj,?_⟩
      intro i hi
      exact equiv.symm.injective (by simpa using hUniq (equiv.symm i) hi)
    rcases hEnds e he with ha | hb
    · have heA := (hA e).mpr ⟨he,ha⟩
      obtain ⟨j,hj,hUnique⟩ := hDc e heA
      refine ⟨.inl j,hj,?_⟩
      intro i hi
      cases i with
      | inl i => exact congrArg Sum.inl (hUnique i hi)
      | inr i => exact (hDis e heA ((hG i).1 hi)).elim
    · have heB := (hB e).mpr ⟨he,hb⟩
      obtain ⟨j,hj,hUnique⟩ := hGc e heB
      refine ⟨.inr j,hj,?_⟩
      intro i hi
      cases i with
      | inl i => exact (hDis e ((hD i).1 hi) heB).elim
      | inr i => exact congrArg Sum.inr (hUnique i hi)

/-- Count the removed and surviving copies of a cut and one of its
incidence classes. All counts retain the original copy labels. -/
theorem cut_copy_counts_sdiff (ends : E → Q × Q) (label : Q → E → L)
    (F C : Finset E) (hC : C ⊆ F) (X : Finset Q) (v : Q) (l : L) :
    ((crossingCopies ends (F \ C) X).card + (crossingCopies ends C X).card =
      (crossingCopies ends F X).card) ∧
    ((classCutCopies ends label (F \ C) X v l).card +
      (classCutCopies ends label C X v l).card = (classCutCopies ends label F X v l).card) := by
  have hSub (e : E) (he : e ∈ C) : e ∈ F := hC he
  have hCut :
      (crossingCopies ends (F \ C) X).card + (crossingCopies ends C X).card =
        (crossingCopies ends F X).card := by
    let B := crossingCopies ends F X
    have hDiff : crossingCopies ends (F \ C) X = B \ C := by
      ext e
      simp [crossingCopies,B]
      grind
    have hInter : crossingCopies ends C X = B ∩ C := by
      ext e
      simp [crossingCopies,B]
      grind
    rw [hDiff,hInter,card_sdiff_add_card_inter]
  have hClass :
      (classCutCopies ends label (F \ C) X v l).card +
        (classCutCopies ends label C X v l).card =
        (classCutCopies ends label F X v l).card := by
    let B := classCutCopies ends label F X v l
    have hDiff : classCutCopies ends label (F \ C) X v l = B \ C := by
      ext e
      simp [classCutCopies,quotientIncidences,crossingCopies,B]
      grind
    have hInter : classCutCopies ends label C X v l = B ∩ C := by
      ext e
      simp [classCutCopies,quotientIncidences,crossingCopies,B]
      grind
    rw [hDiff,hInter,card_sdiff_add_card_inter]
  exact ⟨hCut,hClass⟩

/-- A compatible circuit can be removed from an admissible even
quotient on at most three vertices exactly when it hits every tight
class on each singleton cut it crosses. Classes at other vertices
are included in the test. -/
theorem cutAdmissible_sdiff_circuit_iff_of_order_le_three [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F C : Finset E)
    (hOrder : Fintype.card Q ≤ 3) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hC : C ⊆ F) (hCirc : IsQuotientCircuit ends C)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    CutAdmissible ends label (F \ C) ↔
      ∀ q v l, (crossingCopies ends C {q}).Nonempty →
        2 * (classCutCopies ends label F {q} v l).card =
          (crossingCopies ends F {q}).card →
        (classCutCopies ends label C {q} v l).Nonempty := by
  have hCutEven (q : Q) : Even (crossingCopies ends F {q}).card := by
    rw [crossingCopies_singleton_eq_incident ends F q hLoop]
    exact hEven q
  have hCircCount (q : Q) (h : (crossingCopies ends C {q}).Nonempty) :
      (crossingCopies ends C {q}).card = 2 := by
    have he := crossingCopies_singleton_eq_incident ends C q (fun e he => hLoop e (hC he))
    rw [he] at h ⊢
    exact hCirc.2.1 _ h
  rw [cutAdmissible_iff_singletons_of_order_le_three ends label (F \ C) hOrder]
  constructor
  · intro h q v l hNe hTight
    obtain ⟨hc,ha⟩ := cut_copy_counts_sdiff ends label F C hC {q} v l
    have hnew := h q v l
    have htwo := hCircCount q hNe
    exact card_pos.mp (by omega)
  · intro h q v l
    obtain ⟨hc,ha⟩ := cut_copy_counts_sdiff ends label F C hC {q} v l
    have hold := hAdm {q} v l
    by_cases hNe : (crossingCopies ends C {q}).Nonempty
    · have htwo := hCircCount q hNe
      by_cases ht : 2 * (classCutCopies ends label F {q} v l).card =
          (crossingCopies ends F {q}).card
      · have hp := card_pos.mpr (h q v l hNe ht)
        omega
      · have he := Nat.even_iff.mp (hCutEven q)
        omega
    · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hNe)
      omega

theorem even_sdiff_compatible_circuit
    (ends : E → Q × Q) (F C : Finset E) (hSub : C ⊆ F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (hC : IsQuotientCircuit ends C) :
    ∀ q, Even (quotientIncidences ends (F \ C) q).card := by
  intro q
  let I := quotientIncidences ends F q
  have hs (e : E) (he : e ∈ C) : e ∈ F := hSub he
  have hDiff : quotientIncidences ends (F \ C) q = I \ C := by
    ext e
    simp [quotientIncidences,I]
    grind
  have hInter : quotientIncidences ends C q = I ∩ C := by
    ext e
    simp [quotientIncidences,I]
    grind
  have he : Even (quotientIncidences ends C q).card := by
    by_cases h : (quotientIncidences ends C q).Nonempty
    · rw [hC.2.1 q h]
      decide
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      decide
  have hn := card_sdiff_add_card_inter I C
  rw [← hDiff,← hInter] at hn
  have hf := Nat.even_iff.mp (hEven q)
  have hc := Nat.even_iff.mp he
  change _ = (quotientIncidences ends F q).card at hn
  rw [Nat.even_iff]
  omega

/-- Induction on copies. A removable compatible circuit yields
a decomposition when every nonempty even admissible residual
has such a circuit. -/
theorem exists_compatible_decomposition_of_admissible_deletion
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hFind : ∀ A ⊆ F, A.Nonempty → (∀ q, Even (quotientIncidences ends A q).card) →
      CutAdmissible ends label A →
      ∃ C ⊆ A, IsQuotientCircuit ends C ∧ RespectsIncidenceClasses ends label C ∧
        CutAdmissible ends label (A \ C)) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  suffices h : ∀ A ⊆ F, (∀ q, Even (quotientIncidences ends A q).card) →
      CutAdmissible ends label A →
      ∃ (k : ℕ) (C : Fin k → Finset E),
        (∀ i, C i ⊆ A ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
        (∀ e ∈ A, ∃! i, e ∈ C i) from h F Subset.rfl hEven hAdm
  intro A
  induction A using Finset.strongInductionOn
  rename_i A ih
  intro hA hAEven hAAdm
  by_cases hNe : A.Nonempty
  · obtain ⟨C,hC,hCirc,hCompat,hResidual⟩ := hFind A hA hNe hAEven hAAdm
    have hSub : A \ C ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      obtain ⟨e,he⟩ := hCirc.1
      intro h
      have hx : e ∈ A \ C := h.symm ▸ hC he
      exact (mem_sdiff.mp hx).2 he
    obtain ⟨k,D,hD,hCover⟩ := ih (A \ C) hSub (sdiff_subset.trans hA)
      (even_sdiff_compatible_circuit ends A C hC hAEven hCirc) hResidual
    let G : Fin (k+1) → Finset E := Fin.cases C D
    refine ⟨k+1,G,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hC,hCirc,hCompat⟩
      · exact ⟨(hD j).1.trans sdiff_subset,(hD j).2⟩
    · intro e he
      by_cases heC : e ∈ C
      · refine ⟨0,heC,fun i => Fin.cases (fun _ => rfl) (fun j hj => ?_) i⟩
        exact ((mem_sdiff.mp ((hD j).1 hj)).2 heC).elim
      · obtain ⟨j,hj,hUnique⟩ := hCover e (mem_sdiff.mpr ⟨he,heC⟩)
        refine ⟨j.succ,hj,fun i => Fin.cases (fun hi => (heC hi).elim) (fun l hl => ?_) i⟩
        exact congrArg Fin.succ (hUnique l hl)
  · exact ⟨0,Fin.elim0,fun i => i.elim0,fun e he => (hNe ⟨e,he⟩).elim⟩

/-- The decomposition on at most three vertices reduces to finding one
compatible circuit hitting the tight classes on the cuts it crosses.
The recursive call stays on the same vertex set and deletes actual copies. -/
theorem exists_compatible_decomposition_of_removable_circuit [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hFind : ∀ A ⊆ F, A.Nonempty → (∀ q, Even (quotientIncidences ends A q).card) →
      CutAdmissible ends label A →
      ∃ C ⊆ A, IsQuotientCircuit ends C ∧ RespectsIncidenceClasses ends label C ∧
        ∀ q v l, (crossingCopies ends C {q}).Nonempty →
          2 * (classCutCopies ends label A {q} v l).card =
            (crossingCopies ends A {q}).card →
          (classCutCopies ends label C {q} v l).Nonempty) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  apply exists_compatible_decomposition_of_admissible_deletion ends label F hEven hAdm
  intro A hA hNe hAEven hAAdm
  obtain ⟨C,hC,hCirc,hCompat,hTight⟩ := hFind A hA hNe hAEven hAAdm
  refine ⟨C,hC,hCirc,hCompat,?_⟩
  exact (cutAdmissible_sdiff_circuit_iff_of_order_le_three ends label A C hOrder
    (fun e he => hLoop e (hA he)) hC hCirc hAEven hAAdm).mpr hTight

end OverfullWork.ChenShan
