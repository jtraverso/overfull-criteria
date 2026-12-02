module

public import OverfullWork.ChenShanAugmentedQuotient
public import OverfullWork.CopyColouringExtraction
public import OverfullWork.PaletteAlignment

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

private theorem equitable_mass_two {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k)
    (heq : C.IsEquitable) (hm : M.edgeCount = 2*k) (i : Fin k) :
    C.colourMass i = 2 := by
  have hTotal := C.sum_colourMass
  rw [hm] at hTotal
  by_contra hn
  rcases (ne_iff_lt_or_gt.mp hn) with h | h
  · have hAll (j : Fin k) : C.colourMass j ≤ 2 := (heq j i).trans (by omega)
    have ht := sum_lt_sum (fun j (_ : j ∈ univ) => hAll j) ⟨i,mem_univ _,h⟩
    simp [hTotal,Nat.mul_comm] at ht
  · have hAll (j : Fin k) : 2 ≤ C.colourMass j := by
      have hj := heq i j
      omega
    have ht := sum_lt_sum (fun j (_ : j ∈ univ) => hAll j) ⟨i,mem_univ _,h⟩
    simp [hTotal,Nat.mul_comm] at ht

private theorem labelled_colour_card_le_mass {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k)
    (c : MultiGraph.GeneralCopies.Copies M → Fin k)
    (hc : IsProperEdgeColouring (MultiGraph.GeneralCopies.ends M) c)
    (hOcc : ∀ e, C.col e.1 (c e) = 1) (i : Fin k) :
    (univ.filter (fun e => c e = i)).card ≤ C.colourMass i := by
  have hSum := sum_card_fiberwise_eq_card_filter (univ.filter (fun e => c e = i))
    (univ : Finset (Sym2 V)) (fun e => e.1)
  simp only [mem_univ,filter_true] at hSum
  rw [← hSum]
  unfold MultiGraph.EdgeColoring.colourMass MultiGraph.edgeCount
  apply sum_le_sum
  intro e _
  change _ ≤ C.col e i
  let F := (univ.filter (fun p => c p = i)).filter
    (fun p : MultiGraph.GeneralCopies.Copies M => p.1 = e)
  change F.card ≤ _
  have hOne : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hae⟩ := mem_filter.mp ha
    obtain ⟨hb,hbe⟩ := mem_filter.mp hb
    by_contra h
    let v := (MultiGraph.GeneralCopies.endpoints e).1
    have hv : v ∈ e := by
      rw [← MultiGraph.GeneralCopies.endpoints_eq e]
      simp [v]
    exact hc a b h ⟨v,(MultiGraph.GeneralCopies.incident_iff M a v).mpr (hae.symm ▸ hv),
      (MultiGraph.GeneralCopies.incident_iff M b v).mpr (hbe.symm ▸ hv)⟩
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  by_cases h : F.Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hi,he⟩ := mem_filter.mp hp
    have hcol := hOcc p
    rw [he,(mem_filter.mp hi).2] at hcol
    rwa [hcol]
  · rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)]
    exact Nat.zero_le _

private theorem labelled_colour_card_eq_mass {V : Type*} [Fintype V] [DecidableEq V]
    {M : MultiGraph V} {k : ℕ} (C : M.EdgeColoring k)
    (c : MultiGraph.GeneralCopies.Copies M → Fin k)
    (hc : IsProperEdgeColouring (MultiGraph.GeneralCopies.ends M) c)
    (hOcc : ∀ e, C.col e.1 (c e) = 1) (i : Fin k) :
    (univ.filter (fun e => c e = i)).card = C.colourMass i := by
  have hLe := labelled_colour_card_le_mass C c hc hOcc
  have hSum : (∑ j, (univ.filter (fun e => c e = j)).card) = M.edgeCount := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp [Fintype.card_sigma,MultiGraph.edgeCount]
  by_contra hn
  have hlt := lt_of_le_of_ne (hLe i) hn
  have h := sum_lt_sum (fun j (_ : j ∈ univ) => hLe j) ⟨i,mem_univ _,hlt⟩
  rw [hSum,C.sum_colourMass] at h
  exact (lt_irrefl _ h)

/-- Pair copies across a two-part quotient. The two labels are the
incidence classes at the two quotient vertices. Each color class of the
auxiliary bipartite multigraph consists of exactly two original copies. -/
theorem exists_balanced_incidence_pairing {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    (left : E → L) (right : E → R) (k : ℕ) (hCount : Fintype.card E = 2*k)
    (hL : ∀ l, (univ.filter (fun e => left e = l)).card ≤ k)
    (hR : ∀ r, (univ.filter (fun e => right e = r)).card ≤ k) :
    ∃ c : E → Fin k, (∀ i, (univ.filter (fun e => c e = i)).card = 2) ∧
      ∀ a b, c a = c b → (left a = left b ∨ right a = right b) → a = b := by
  let edge : E → Sym2 (L ⊕ R) := fun e => s(Sum.inl (left e),Sum.inr (right e))
  let F (p : Sym2 (L ⊕ R)) := univ.filter (fun e => edge e = p)
  let M : MultiGraph (L ⊕ R) := {
    mult := fun p => (F p).card
    loopless := by
      intro p hp
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      rw [← (mem_filter.mp he).2] at hp
      change (s(Sum.inl (left e),Sum.inr (right e))).IsDiag at hp
      rw [Sym2.mk_isDiag_iff] at hp
      exact Sum.inl_ne_inr hp }
  let A : Finset (L ⊕ R) := (univ : Finset L).map Function.Embedding.inl
  have hBi : M.IsBipartiteOn A := by
    intro a b h
    change (F s(a,b)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hEq : edge e = s(a,b) := (mem_filter.mp he).2
    rcases Sym2.eq_iff.mp hEq with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · subst a; subst b
      simp [A] at h
    · subst a; subst b
      simp [A] at h
  have hDeg (v : L ⊕ R) : M.degree v = (univ.filter (fun e => v ∈ edge e)).card := by
    change (∑ p ∈ univ.filter (fun p => v ∈ p), (F p).card) = _
    simp only [F,sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    ext e
    simp
  have hBound (v : L ⊕ R) : M.degree v ≤ k := by
    rw [hDeg]
    cases v with
    | inl l =>
      have he : univ.filter (fun e => Sum.inl l ∈ edge e) =
          univ.filter (fun e => left e = l) := by
        ext e
        simp [edge,Sym2.mem_iff,eq_comm]
      rw [he]
      exact hL l
    | inr r =>
      have he : univ.filter (fun e => Sum.inr r ∈ edge e) =
          univ.filter (fun e => right e = r) := by
        ext e
        simp [edge,Sym2.mem_iff,eq_comm]
      rw [he]
      exact hR r
  have hMass : M.edgeCount = 2*k := by
    change (∑ p, (F p).card) = _
    rw [show (∑ p, (F p).card) = Fintype.card E by
      simp only [F,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,card_univ]]
    exact hCount
  obtain ⟨C⟩ := M.exists_edgeColoring_of_bipartite A k hBi hBound
  obtain ⟨B,hB⟩ := C.exists_equitable
  obtain ⟨c,hProper,hOcc⟩ := B.exists_labelled_copy_colouring
  let index (p : Sym2 (L ⊕ R)) : {e // edge e = p} ≃ Fin (M.mult p) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      have he : {e // edge e = p} ≃ ↥(F p) :=
        Equiv.subtypeEquivRight (fun e => ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,
          fun h => (mem_filter.mp h).2⟩)
      exact (Fintype.card_congr he).trans (Fintype.card_coe _))
  let lift := (Equiv.sigmaFiberEquiv edge).symm.trans (Equiv.sigmaCongrRight index)
  have hLift (e : E) : (lift e).1 = edge e := rfl
  refine ⟨c ∘ lift,?_,?_⟩
  · intro i
    have he : (univ.filter (fun e => (c ∘ lift) e = i)).card =
        (univ.filter (fun e => c e = i)).card := by
      apply card_bij (fun e _ => lift e)
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
      · intro e _ f _ h
        exact lift.injective h
      · intro a ha
        refine ⟨lift.symm a,mem_filter.mpr ⟨mem_univ _,?_⟩,lift.apply_symm_apply a⟩
        simpa using (mem_filter.mp ha).2
    rw [he,labelled_colour_card_eq_mass B c hProper hOcc,equitable_mass_two B hB hMass]
  · intro a b he hc
    by_contra hn
    have hi : ∃ v, v ∈ edge a ∧ v ∈ edge b := by
      rcases hc with h | h
      · exact ⟨Sum.inl (left a),by simp [edge],by simp [edge,h]⟩
      · exact ⟨Sum.inr (right a),by simp [edge],by simp [edge,h]⟩
    obtain ⟨v,ha,hb⟩ := hi
    apply hProper (lift a) (lift b) (fun hh => hn (lift.injective hh)) _ he
    exact ⟨v,(MultiGraph.GeneralCopies.incident_iff M _ _).mpr ((hLift a).symm ▸ ha),
      (MultiGraph.GeneralCopies.incident_iff M _ _).mpr ((hLift b).symm ▸ hb)⟩

/-- The two-vertex case of the compatible circuit decomposition used in
Chen–Shan Theorem 5.16. Parallel copies are partitioned into digons. -/
theorem exists_compatible_decomposition_two_parts {E Q L : Type*} [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (q r : Q) (hqr : q ≠ r)
    (hEnds : ∀ e ∈ F, ends e = (q,r) ∨ ends e = (r,q))
    (hEven : Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  have hInc (e : E) (he : e ∈ F) (v : Q) :
      Incident ends e v ↔ q = v ∨ r = v := by
    rcases hEnds e he with h | h <;> simp [Incident,h,or_comm]
  have hAll (A : Finset E) (hA : A ⊆ F) (v : Q) (hv : q = v ∨ r = v) :
      quotientIncidences ends A v = A := by
    exact filter_eq_self.mpr (fun e he => (hInc e (hA he) v).mpr hv)
  rw [hAll F Subset.rfl q (Or.inl rfl)] at hEven
  obtain ⟨k,hk⟩ := hEven
  have hCross : crossingCopies ends F ({q} : Finset Q) = F := by
    apply filter_eq_self.mpr
    intro e he
    rcases hEnds e he with h | h <;> simp [CopyCrosses,h,Ne.symm hqr]
  have hBound (v : Q) (hv : q = v ∨ r = v) (l : L) :
      ((univ : Finset ↥F).filter (fun e => label v e.val = l)).card ≤ k := by
    have he : ((univ : Finset ↥F).filter (fun e => label v e.val = l)).map
        (Function.Embedding.subtype _) = F.filter (fun e => label v e = l) := by
      ext e
      simp [and_comm]
    have ha := hAdm ({q} : Finset Q) v l
    unfold classCutCopies at ha
    rw [hCross,hAll F Subset.rfl v hv,← he,card_map] at ha
    omega
  obtain ⟨c,hCard,hProper⟩ := exists_balanced_incidence_pairing
    (fun e : ↥F => label q e) (fun e : ↥F => label r e) k (by rw [Fintype.card_coe]; omega)
    (hBound q (Or.inl rfl)) (hBound r (Or.inr rfl))
  let C (i : Fin k) := (univ.filter (fun e => c e = i)).map (Function.Embedding.subtype _)
  have hMem (i : Fin k) (e : E) : e ∈ C i ↔ ∃ he : e ∈ F, c ⟨e,he⟩ = i := by
    simp [C]
  have hSub (i : Fin k) : C i ⊆ F := by
    intro e he
    obtain ⟨hF,_⟩ := (hMem i e).mp he
    exact hF
  have hTwo (i : Fin k) : (C i).card = 2 := by simp only [C,card_map,hCard]
  have hActive (i : Fin k) (v : Q) (hv : (quotientIncidences ends (C i) v).Nonempty) :
      q = v ∨ r = v := by
    obtain ⟨e,he⟩ := hv
    exact (hInc e (hSub i (mem_filter.mp he).1) v).mp (mem_filter.mp he).2
  refine ⟨k,C,?_,?_⟩
  · intro i
    have hNe : (C i).Nonempty := card_pos.mp (by rw [hTwo]; decide : 0 < (C i).card)
    refine ⟨hSub i,⟨hNe,?_,?_⟩,?_⟩
    · intro v h
      rw [hAll (C i) (hSub i) v (hActive _ _ h),hTwo]
    · intro a b ha hb
      obtain ⟨e,he⟩ := hNe
      have hs : (quotientCopySupport ends (C i)).Adj q r := by
        rw [quotientCopySupport,fromEdgeSet_adj]
        refine ⟨⟨e,he,?_⟩,hqr⟩
        rcases hEnds e (hSub i he) with h | h
        · rw [h]
        · rw [h,Sym2.eq_swap]
      rcases hActive i a ha with rfl | rfl <;> rcases hActive i b hb with rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact hs.reachable
      · exact hs.symm.reachable
      · exact SimpleGraph.Reachable.rfl
    · intro v e f he hf hLabel
      have he' := mem_filter.mp he
      have hf' := mem_filter.mp hf
      obtain ⟨hE,hce⟩ := (hMem i e).mp he'.1
      obtain ⟨hF,hcf⟩ := (hMem i f).mp hf'.1
      have hEq : c ⟨e,hE⟩ = c ⟨f,hF⟩ := hce.trans hcf.symm
      refine congrArg (fun d : ↥F => d.val) (hProper ⟨e,hE⟩ ⟨f,hF⟩ hEq ?_)
      rcases (hInc e hE v).mp he'.2 with rfl | rfl
      · exact Or.inl hLabel
      · exact Or.inr hLabel
  · intro e he
    exact ⟨c ⟨e,he⟩,(hMem _ e).mpr ⟨he,rfl⟩,fun j hj => by
      obtain ⟨_,hj'⟩ := (hMem j e).mp hj
      exact hj'.symm⟩

/-- Fan–Zhang's conclusion for a loopless even quotient of order at
most two. The empty quotient has the empty decomposition. -/
theorem exists_compatible_decomposition_of_order_le_two
    {E Q L : Type*} [Fintype Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 2)
    (hLoopless : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  by_cases hF : F.Nonempty
  · obtain ⟨e,he⟩ := hF
    let q := (ends e).1
    let r := (ends e).2
    have hqr : q ≠ r := hLoopless e he
    have hAll : ({q,r} : Finset Q) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,card_pair hqr]
      exact hOrder
    have hIn (v : Q) : v = q ∨ v = r := by
      have h : v ∈ ({q,r} : Finset Q) := by rw [hAll]; exact mem_univ _
      simpa only [mem_insert,mem_singleton] using h
    apply exists_compatible_decomposition_two_parts ends label F q r hqr _ (hEven q) hAdm
    intro f hf
    have hn := hLoopless f hf
    have h₁ := hIn (ends f).1
    have h₂ := hIn (ends f).2
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (hn (h₁.trans h₂.symm)).elim
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)
    · exact (hn (h₁.trans h₂.symm)).elim
  · exact ⟨0,Fin.elim0,fun i => i.elim0,fun e he => (hF ⟨e,he⟩).elim⟩

/-- Complete the circuit step of Lemma 5.18 when the actual quotient
has at most two parts, including the augmented odd case. -/
theorem QuotientParts.exists_crossing_matchings_of_order_le_two
    {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (P : QuotientParts V Q) (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k)
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (hParity : P.HasPartParity) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2)
    (hOrder : Fintype.card Q ≤ 2) :
    ∃ (n : ℕ) (A : Fin n → Finset (MultiGraph.GeneralCopies.Copies M)) (t : Fin n → ℕ),
      (∀ i v, ((A i).filter (fun e => Incident (MultiGraph.GeneralCopies.ends M) e v)).card ≤ 1) ∧
      (∀ i, (A i).card ≤ 2 ∧ t i ≤ 1) ∧
      (∀ e, e ∈ P.real M ↔ ∃! i, e ∈ A i) ∧
      (∀ i q, (quotientIncidences (fun e =>
        let p := MultiGraph.GeneralCopies.ends M e
        (P.part p.1,P.part p.2)) (A i) q).card % 2 =
          if q = P.join.1 ∨ q = P.join.2 then t i else 0) := by
  obtain ⟨hEven,hAdm⟩ := P.isEven_admissible M hReg hOdd hParity hJoin
  obtain ⟨n,C,hC,hCov⟩ := exists_compatible_decomposition_of_order_le_two
    (P.quotientEnds M) (P.label M) (P.edges M k) hOrder
    (fun _ he => P.loopless M k hJoin he) hEven hAdm
  obtain ⟨hMatch,hSize,hCover,_,hParts⟩ := P.lift_decomposition M k C hJoin
    (fun i => (hC i).1) (fun i => (hC i).2.1) (fun i => (hC i).2.2) hCov
  exact ⟨n,fun i => (C i).toLeft,fun i => (C i).toRight.card,hMatch,
    fun i => ⟨(hSize i).trans hOrder,(P.circuit_original_matching M k (C i)
      (hC i).1 (hC i).2.2).2⟩,hCover,hParts⟩

end OverfullWork.ChenShan
