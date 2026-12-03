module

public import OverfullWork.ChenShanFourPartCuts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E Q L : Type*}

/-- Recover a decomposition on a small vertex support, retaining all
original edge labels. Isolated ambient vertices play no role. -/
theorem exists_compatible_decomposition_on_small_support [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (S : Finset Q)
    (hOrder : S.card ≤ 3)
    (hEnds : ∀ e ∈ F, (ends e).1 ∈ S ∧ (ends e).2 ∈ S)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card) (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  by_cases hNe : F.Nonempty
  · obtain ⟨e₀,he₀⟩ := hNe
    let q₀ : ↥S := ⟨(ends e₀).1,(hEnds e₀ he₀).1⟩
    let loc (e : E) : ↥S × ↥S :=
      if h : e ∈ F then ⟨⟨(ends e).1,(hEnds e h).1⟩,⟨(ends e).2,(hEnds e h).2⟩⟩ else (q₀,q₀)
    have hProj (e : E) (he : e ∈ F) :
        ((loc e).1.val,(loc e).2.val) = ends e := by
      simp [loc,he]
    have hInc (e : E) (he : e ∈ F) (v : ↥S) :
        Incident loc e v ↔ Incident ends e v.val := by
      unfold Incident
      have h₁ := congrArg Prod.fst (hProj e he)
      have h₂ := congrArg Prod.snd (hProj e he)
      exact ⟨fun h => h.imp (fun h => h₁.symm.trans (congrArg Subtype.val h))
        (fun h => h₂.symm.trans (congrArg Subtype.val h)),
        fun h => h.imp (fun h => Subtype.ext (h₁.trans h)) (fun h => Subtype.ext (h₂.trans h))⟩
    have hIncSet (A : Finset E) (hA : A ⊆ F) (v : ↥S) :
        quotientIncidences loc A v = quotientIncidences ends A v.val := by
      ext e
      rw [quotientIncidences,quotientIncidences,mem_filter,mem_filter]
      exact ⟨fun ⟨h,hi⟩ => ⟨h,(hInc e (hA h) v).mp hi⟩,
        fun ⟨h,hi⟩ => ⟨h,(hInc e (hA h) v).mpr hi⟩⟩
    let emb : ↥S ↪ Q := Function.Embedding.subtype _
    have hCross (X : Finset ↥S) :
        crossingCopies loc F X = crossingCopies ends F (X.map emb) := by
      ext e
      rw [crossingCopies,crossingCopies,mem_filter,mem_filter]
      by_cases he : e ∈ F
      · have h₁ := congrArg Prod.fst (hProj e he)
        have h₂ := congrArg Prod.snd (hProj e he)
        have hI (v : ↥S) : v.val ∈ X.map emb ↔ v ∈ X := by
          change emb v ∈ X.map emb ↔ v ∈ X
          constructor
          · intro hm
            obtain ⟨w,hw,heq⟩ := mem_map.mp hm
            exact emb.injective heq ▸ hw
          · exact fun hv => mem_map.mpr ⟨v,hv,rfl⟩
        change (e ∈ F ∧ CopyCrosses X (loc e)) ↔ _
        simp only [he,true_and,CopyCrosses,← h₁,← h₂,hI]
      · simp [he]
    let locLabel : ↥S → E → L := fun v e => label v.val e
    have hLocAdm : CutAdmissible loc locLabel F := by
      intro X v l
      have hCut := hCross X
      have hA : crossingCopies loc F X ⊆ F := filter_subset _ _
      have hTest := hAdm (X.map emb) v.val l
      unfold classCutCopies at hTest ⊢
      rw [hIncSet _ hA v,hCut]
      exact hTest
    have hLocLoop (e : E) (he : e ∈ F) : (loc e).1 ≠ (loc e).2 := by
      intro h
      apply hLoop e he
      rw [← hProj e he]
      exact congrArg Subtype.val h
    obtain ⟨k,C,hC,hCover⟩ := exists_compatible_decomposition_of_order_le_three loc locLabel F
      (by simpa using hOrder) hLocLoop (fun v => hIncSet F Subset.rfl v ▸ hEven v.val) hLocAdm
    refine ⟨k,C,fun i => ?_,hCover⟩
    obtain ⟨hSub,hCir,hComp⟩ := hC i
    have hActive (v : Q) (hv : (quotientIncidences ends (C i) v).Nonempty) : v ∈ S := by
      obtain ⟨e,he⟩ := hv
      have h := hEnds e (hSub (mem_filter.mp he).1)
      rcases (mem_filter.mp he).2 with hc | hc
      · exact hc ▸ h.1
      · exact hc ▸ h.2
    let hHom : quotientCopySupport loc (C i) →g quotientCopySupport ends (C i) := {
      toFun := Subtype.val
      map_rel' := by
        intro u v huv
        rw [quotientCopySupport,fromEdgeSet_adj] at huv ⊢
        obtain ⟨⟨e,he,heq⟩,hne⟩ := huv
        refine ⟨⟨e,he,?_⟩,fun h => hne (Subtype.ext h)⟩
        have hm := congrArg (Sym2.map (Subtype.val : ↥S → Q)) heq
        simp only [Sym2.map_mk] at hm
        rw [← hProj e (hSub he)]
        exact hm }
    refine ⟨hSub,⟨hCir.1,?_,?_⟩,?_⟩
    · intro v hv
      let u : ↥S := ⟨v,hActive v hv⟩
      have hI := hIncSet _ hSub u
      exact hI ▸ hCir.2.1 u (hI.symm ▸ hv)
    · intro v w hv hw
      let u : ↥S := ⟨v,hActive v hv⟩
      let t : ↥S := ⟨w,hActive w hw⟩
      have hm := (hCir.2.2 u t ((hIncSet _ hSub u).symm ▸ hv)
        ((hIncSet _ hSub t).symm ▸ hw)).map hHom
      change (quotientCopySupport ends (C i)).Reachable v w at hm
      exact hm
    · intro v e d he hd hl
      let u : ↥S := ⟨v,hActive v ⟨e,he⟩⟩
      have hI := hIncSet _ hSub u
      exact hComp u e d (hI.symm ▸ he) (hI.symm ▸ hd) hl
  · exact ⟨0,Fin.elim0,fun i => i.elim0,fun e he => (hNe ⟨e,he⟩).elim⟩

/-- A cut of one side extends across a separator of order at most
one by putting all vertices of the other side on the same shore. -/
theorem exists_shore_extending_separator [DecidableEq Q]
    (ends : E → Q × Q) (A B : Finset E) (S T X : Finset Q)
    (hS : ∀ e ∈ A, (ends e).1 ∈ S ∧ (ends e).2 ∈ S)
    (hT : ∀ e ∈ B, (ends e).1 ∈ T ∧ (ends e).2 ∈ T) (hSep : (S ∩ T).card ≤ 1) :
    ∃ Z : Finset Q, crossingCopies ends (A ∪ B) Z = crossingCopies ends A X := by
  let H : Prop := (X ∩ S ∩ T).Nonempty
  let Z := if H then (X ∩ S) ∪ T else X ∩ S
  have hSame (v : Q) (hv : v ∈ S) : v ∈ Z ↔ v ∈ X := by
    by_cases h : H
    · constructor
      · intro hz
        have hz' : v ∈ (X ∩ S) ∪ T := by simpa [Z,h] using hz
        rcases mem_union.mp hz' with hvX | hvT
        · exact (mem_inter.mp hvX).1
        · obtain ⟨u,hu⟩ := h
          have hu' := mem_inter.mp hu
          have huXS := mem_inter.mp hu'.1
          have he := card_le_one.mp hSep v (mem_inter.mpr ⟨hv,hvT⟩) u
            (mem_inter.mpr ⟨huXS.2,hu'.2⟩)
          exact he.symm ▸ huXS.1
      · intro hx
        simp [Z,h,hx,hv]
    · simp [Z,h,hv]
  have hSameT (v : Q) (hv : v ∈ T) : v ∈ Z ↔ H := by
    by_cases h : H
    · simp [Z,h,hv]
    · constructor
      · intro hz
        have hz' : v ∈ X ∩ S := by simpa [Z,h] using hz
        exact ⟨v,mem_inter.mpr ⟨hz',hv⟩⟩
      · exact fun hn => (h hn).elim
  refine ⟨Z,?_⟩
  ext e
  rw [crossingCopies,crossingCopies,mem_filter,mem_filter,mem_union]
  have ha (he : e ∈ A) : CopyCrosses Z (ends e) ↔ CopyCrosses X (ends e) := by
    simp only [CopyCrosses,hSame _ (hS e he).1,hSame _ (hS e he).2]
  have hb (he : e ∈ B) : ¬ CopyCrosses Z (ends e) := by
    simp [CopyCrosses,hSameT _ (hT e he).1,hSameT _ (hT e he).2]
  constructor
  · rintro ⟨he | he,hcross⟩
    · exact ⟨he,(ha he).mp hcross⟩
    · exact (hb he hcross).elim
  · exact fun ⟨he,hcross⟩ => ⟨Or.inl he,(ha he).mpr hcross⟩

/-- Even degrees and all forbidden-class inequalities restrict to
each side of an order-zero or order-one separator. -/
theorem even_admissible_separator_side [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (A B : Finset E) (S T : Finset Q)
    (hS : ∀ e ∈ A, (ends e).1 ∈ S ∧ (ends e).2 ∈ S)
    (hT : ∀ e ∈ B, (ends e).1 ∈ T ∧ (ends e).2 ∈ T) (hSep : (S ∩ T).card ≤ 1)
    (hLoop : ∀ e ∈ A ∪ B, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends (A ∪ B) q).card)
    (hAdm : CutAdmissible ends label (A ∪ B)) :
    (∀ q, Even (quotientIncidences ends A q).card) ∧ CutAdmissible ends label A := by
  constructor
  · intro q
    obtain ⟨Z,hZ⟩ := exists_shore_extending_separator ends A B S T {q} hS hT hSep
    rw [← crossingCopies_singleton_eq_incident ends A q (fun e he => hLoop e (mem_union_left _ he)),← hZ]
    exact even_crossingCopies ends (A ∪ B) Z hLoop hEven
  · intro X q l
    obtain ⟨Z,hZ⟩ := exists_shore_extending_separator ends A B S T X hS hT hSep
    have ho := hAdm Z q l
    unfold classCutCopies at ho ⊢
    rwa [hZ] at ho

/-- Combine compatible circuit decompositions on disjoint sets of copies. -/
theorem combine_disjoint_compatible_decompositions
    (ends : E → Q × Q) (label : Q → E → L) (A B : Finset E)
    (hDis : Disjoint A B)
    (m n : ℕ) (C : Fin m → Finset E) (D : Fin n → Finset E)
    (hC : ∀ i, C i ⊆ A ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i))
    (hD : ∀ i, D i ⊆ B ∧ IsQuotientCircuit ends (D i) ∧ RespectsIncidenceClasses ends label (D i))
    (hCoverA : ∀ e ∈ A, ∃! i, e ∈ C i) (hCoverB : ∀ e ∈ B, ∃! i, e ∈ D i) :
    ∃ (k : ℕ) (J : Fin k → Finset E),
      (∀ i, J i ⊆ A ∪ B ∧ IsQuotientCircuit ends (J i) ∧ RespectsIncidenceClasses ends label (J i)) ∧
      (∀ e ∈ A ∪ B, ∃! i, e ∈ J i) := by
  let U := Sum.elim C D
  let equiv := finSumFinEquiv (m := m) (n := n)
  refine ⟨m+n,U ∘ equiv.symm,?_,?_⟩
  · intro i
    change U (equiv.symm i) ⊆ A ∪ B ∧ IsQuotientCircuit ends (U (equiv.symm i)) ∧
      RespectsIncidenceClasses ends label (U (equiv.symm i))
    cases hi : equiv.symm i with
    | inl j => exact ⟨fun _ he => mem_union_left _ ((hC j).1 he),(hC j).2⟩
    | inr j => exact ⟨fun _ he => mem_union_right _ ((hD j).1 he),(hD j).2⟩
  · intro e he
    suffices h : ∃! j, e ∈ U j by
      obtain ⟨j,hj,hUniq⟩ := h
      refine ⟨equiv j,by simpa using hj,?_⟩
      intro i hi
      exact equiv.symm.injective (by simpa using hUniq (equiv.symm i) hi)
    rcases mem_union.mp he with heA | heB
    · obtain ⟨j,hj,hUnique⟩ := hCoverA e heA
      refine ⟨.inl j,hj,?_⟩
      intro i hi
      cases i with
      | inl i => exact congrArg Sum.inl (hUnique i hi)
      | inr i => exact (Finset.disjoint_left.mp hDis heA ((hD i).1 hi)).elim
    · obtain ⟨j,hj,hUnique⟩ := hCoverB e heB
      refine ⟨.inr j,hj,?_⟩
      intro i hi
      cases i with
      | inl i => exact (Finset.disjoint_left.mp hDis ((hC i).1 hi) heB).elim
      | inr i => exact congrArg Sum.inr (hUnique i hi)

/-- Append one compatible circuit to a decomposition of its complement. -/
theorem prepend_compatible_circuit
    (ends : E → Q × Q) (label : Q → E → L) (F D : Finset E) (hD : D ⊆ F)
    (hCirc : IsQuotientCircuit ends D) (hCompat : RespectsIncidenceClasses ends label D)
    (k : ℕ) (C : Fin k → Finset E)
    (hC : ∀ j, C j ⊆ F \ D ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j))
    (hCover : ∀ e ∈ F \ D, ∃! j, e ∈ C j) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  simpa only [union_sdiff_of_subset hD] using combine_disjoint_compatible_decompositions ends label D
    (F \ D) disjoint_sdiff 1 k (fun _ => D) C (fun _ => ⟨Subset.rfl,hCirc,hCompat⟩) hC
    (fun e he => ⟨0,he,fun j _ => Subsingleton.elim j 0⟩) hCover

/-- Decompose two small supports separated by at most one common
vertex. The result works on the original edge copies and labels. -/
theorem exists_compatible_decomposition_of_small_separator [DecidableEq Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (S T : Finset Q)
    (hS : S.card ≤ 3) (hT : T.card ≤ 3) (hSep : (S ∩ T).card ≤ 1)
    (hCover : ∀ e ∈ F, ((ends e).1 ∈ S ∧ (ends e).2 ∈ S) ∨
      ((ends e).1 ∈ T ∧ (ends e).2 ∈ T))
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  let A := F.filter (fun e => (ends e).1 ∈ S ∧ (ends e).2 ∈ S)
  let B := F \ A
  have hUnion : A ∪ B = F := by
    rw [show B = F \ A from rfl,union_comm,sdiff_union_of_subset (filter_subset _ _)]
  have hUnion' : B ∪ A = F := (union_comm _ _).trans hUnion
  have hEndsA (e : E) (he : e ∈ A) : (ends e).1 ∈ S ∧ (ends e).2 ∈ S := (mem_filter.mp he).2
  have hEndsB (e : E) (he : e ∈ B) : (ends e).1 ∈ T ∧ (ends e).2 ∈ T := by
    obtain ⟨heF,heA⟩ := mem_sdiff.mp he
    exact (hCover e heF).elim (fun h => (heA (mem_filter.mpr ⟨heF,h⟩)).elim) id
  have hLoopA (e : E) (he : e ∈ A) : (ends e).1 ≠ (ends e).2 :=
    hLoop e ((mem_filter.mp he).1)
  have hLoopB (e : E) (he : e ∈ B) : (ends e).1 ≠ (ends e).2 :=
    hLoop e ((mem_sdiff.mp he).1)
  have hSep' : (T ∩ S).card ≤ 1 := by rwa [inter_comm]
  obtain ⟨hEvenA,hAdmA⟩ := even_admissible_separator_side ends label A B S T
    hEndsA hEndsB hSep (by simpa only [hUnion] using hLoop)
    (by simpa only [hUnion] using hEven) (by simpa only [hUnion] using hAdm)
  obtain ⟨hEvenB,hAdmB⟩ := even_admissible_separator_side ends label B A T S
    hEndsB hEndsA hSep' (by simpa only [hUnion'] using hLoop)
    (by simpa only [hUnion'] using hEven) (by simpa only [hUnion'] using hAdm)
  obtain ⟨m,C,hC,hCA⟩ := exists_compatible_decomposition_on_small_support
    ends label A S hS hEndsA hLoopA hEvenA hAdmA
  obtain ⟨n,D,hD,hDB⟩ := exists_compatible_decomposition_on_small_support
    ends label B T hT hEndsB hLoopB hEvenB hAdmB
  have hDis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e he hf
    exact (mem_sdiff.mp hf).2 he
  simpa only [hUnion] using combine_disjoint_compatible_decompositions ends label A B hDis
    m n C D hC hD hCA hDB

/-- A disconnected quotient, or a quotient disconnected by deleting
one vertex, has a compatible circuit decomposition on at most four
vertices. The two supports are extracted from reachability. -/
theorem exists_compatible_decomposition_of_disconnection
    [Fintype Q] [DecidableEq Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (K : Finset Q)
    (hOrder : Fintype.card Q ≤ 4) (hK : K.card ≤ 1)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (x y : {v : Q // v ∉ K})
    (hDisc : ¬ ((quotientCopySupport ends F).induce {v | v ∉ K}).Reachable x y) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  let H := (quotientCopySupport ends F).induce {v | v ∉ K}
  let P (v : Q) : Prop := ∃ hv : v ∉ K, H.Reachable x ⟨v,hv⟩
  let U := univ.filter P
  let S := K ∪ U
  let T := K ∪ Uᶜ
  have hMem (v : Q) : v ∈ U ↔ P v := by
    unfold U
    rw [mem_filter]
    simp only [mem_univ,true_and]
  have hX : x.val ∈ U := (hMem _).mpr ⟨x.property,SimpleGraph.Reachable.rfl⟩
  have hY : y.val ∉ U := by
    intro h
    obtain ⟨_,hr⟩ := (hMem _).mp h
    exact hDisc hr
  have hyS : y.val ∉ S := fun h => (mem_union.mp h).elim y.property hY
  have hxT : x.val ∉ T := fun h => (mem_union.mp h).elim x.property (fun h => (mem_compl.mp h) hX)
  have hs : S.card ≤ 3 := by
    have hLt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ S,fun h => hyS (h.symm ▸ mem_univ y.val)⟩)
    rw [card_univ] at hLt
    omega
  have ht : T.card ≤ 3 := by
    have hLt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ T,fun h => hxT (h.symm ▸ mem_univ x.val)⟩)
    rw [card_univ] at hLt
    omega
  have hSep : (S ∩ T).card ≤ 1 := by
    refine (card_le_card ?_).trans hK
    intro v hv
    have hh := mem_inter.mp hv
    rcases mem_union.mp hh.1 with h | h
    · exact h
    · rcases mem_union.mp hh.2 with hk | hn
      · exact hk
      · exact ((mem_compl.mp hn) h).elim
  have hAdj (e : E) (he : e ∈ F) (hp : (ends e).1 ∉ K) (hq : (ends e).2 ∉ K) :
      ((ends e).1 ∈ U ↔ (ends e).2 ∈ U) := by
    have hG : (quotientCopySupport ends F).Adj (ends e).1 (ends e).2 := by
      rw [quotientCopySupport,fromEdgeSet_adj]
      exact ⟨⟨e,he,rfl⟩,hLoop e he⟩
    have hH : H.Adj ⟨(ends e).1,hp⟩ ⟨(ends e).2,hq⟩ := hG
    rw [hMem,hMem]
    exact ⟨fun ⟨_,h⟩ => ⟨hq,h.trans hH.reachable⟩,
      fun ⟨_,h⟩ => ⟨hp,h.trans hH.symm.reachable⟩⟩
  have hCover (e : E) (he : e ∈ F) :
      ((ends e).1 ∈ S ∧ (ends e).2 ∈ S) ∨ ((ends e).1 ∈ T ∧ (ends e).2 ∈ T) := by
    by_cases hp : (ends e).1 ∈ K
    · by_cases hq : (ends e).2 ∈ U
      · exact Or.inl ⟨mem_union_left _ hp,mem_union_right _ hq⟩
      · exact Or.inr ⟨mem_union_left _ hp,mem_union_right _ (mem_compl.mpr hq)⟩
    · by_cases hq : (ends e).2 ∈ K
      · by_cases hpU : (ends e).1 ∈ U
        · exact Or.inl ⟨mem_union_right _ hpU,mem_union_left _ hq⟩
        · exact Or.inr ⟨mem_union_right _ (mem_compl.mpr hpU),mem_union_left _ hq⟩
      · have h := hAdj e he hp hq
        by_cases hpU : (ends e).1 ∈ U
        · exact Or.inl ⟨mem_union_right _ hpU,mem_union_right _ (h.mp hpU)⟩
        · exact Or.inr ⟨mem_union_right _ (mem_compl.mpr hpU),
            mem_union_right _ (mem_compl.mpr (fun hqU => hpU (h.mpr hqU)))⟩
  exact exists_compatible_decomposition_of_small_separator ends label F S T
    hs ht hSep hCover hLoop hEven hAdm

/-- A vertex of support degree at most one supplies a separator by
deleting its neighbors. The degrees used here ignore multiplicities. -/
theorem exists_compatible_decomposition_of_support_degree_le_one
    [Fintype Q] [DecidableEq Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q = 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (v : Q) (hv : (quotientCopySupport ends F).degree v ≤ 1) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  let G := quotientCopySupport ends F
  let K := G.neighborFinset v
  have hK : K.card ≤ 1 := by simpa [K,card_neighborFinset_eq_degree,G] using hv
  have hvK : v ∉ K := fun h => G.irrefl ((mem_neighborFinset G v v).mp h)
  have hY : ∃ w : Q, w ∉ insert v K := by
    by_contra! h
    have hEq : insert v K = univ := eq_univ_of_forall h
    have hCard := card_insert_le v K
    have he : (insert v K).card = 4 := by rw [hEq,card_univ,hOrder]
    omega
  obtain ⟨w,hw⟩ := hY
  have hwK : w ∉ K := fun h => hw (mem_insert_of_mem h)
  let v' : {x : Q // x ∉ K} := ⟨v,hvK⟩
  let w' : {x : Q // x ∉ K} := ⟨w,hwK⟩
  have hNe : v' ≠ w' := fun h =>
    hw (mem_insert.mpr (Or.inl (congrArg Subtype.val h).symm))
  have hEmpty : (G.induce {v | v ∉ K}).neighborSet v' = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u h
    exact u.property ((mem_neighborFinset G v u.val).mpr h)
  exact exists_compatible_decomposition_of_disconnection ends label F K hOrder.le hK
    hLoop hEven hAdm v' w' (not_reachable_of_neighborSet_left_eq_empty hNe hEmpty)

/-- The support of a four-vertex obstruction has minimum degree two.
Equivalently, the missing edges form a matching of size at most two. -/
theorem support_compl_degree_le_one_of_four_part_obstruction
    [Fintype Q] [DecidableEq Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q = 4)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hNo : ¬ ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i)) :
    (∀ v, ((quotientCopySupport ends F)ᶜ).degree v ≤ 1) ∧
      ((quotientCopySupport ends F)ᶜ).edgeFinset.card ≤ 2 := by
  have hDegreeCompl (v : Q) : ((quotientCopySupport ends F)ᶜ).degree v ≤ 1 := by
    rw [SimpleGraph.degree_compl,hOrder]
    by_contra hn
    have hDegree : (quotientCopySupport ends F).degree v ≤ 1 := by omega
    exact hNo (exists_compatible_decomposition_of_support_degree_le_one
      ends label F hOrder hLoop hEven hAdm v hDegree)
  refine ⟨hDegreeCompl,?_⟩
  have hs := sum_le_sum (s := (univ : Finset Q)) (fun v _ => hDegreeCompl v)
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  simp only [sum_const,card_univ,Nat.nsmul_eq_mul,mul_one,hOrder] at hs
  omega

end OverfullWork.ChenShan
