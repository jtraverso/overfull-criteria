module

public import OverfullWork.ChenShanFanZhangMaskCoverage

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {Q E L : Type*}

noncomputable def indexedCopies {n : ℕ} {F : Finset E} (φ : Fin n ≃ ↥F) (A : Finset E) : Finset (Fin n) :=
  univ.filter (fun e => (φ e).val ∈ A)

theorem mem_indexedCopies {n : ℕ} {F : Finset E} (φ : Fin n ≃ ↥F) (A : Finset E) (e : Fin n) :
    e ∈ indexedCopies φ A ↔ (φ e).val ∈ A := by
  simp only [indexedCopies,mem_filter,mem_univ,true_and]

theorem card_indexedCopies {n : ℕ} {F A : Finset E} (φ : Fin n ≃ ↥F) (hAF : A ⊆ F) :
    (indexedCopies φ A).card = A.card := by
  let γ : Fin n ↪ E := φ.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  have hImg : (indexedCopies φ A).map γ = A := by
    ext e
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_indexedCopies φ A i).mp hi
    · intro he
      obtain ⟨a,ha⟩ := φ.surjective ⟨e,hAF he⟩
      exact mem_map.mpr ⟨a,(mem_indexedCopies φ A a).mpr (by rwa [ha]),congrArg Subtype.val ha⟩
  calc
    (indexedCopies φ A).card = ((indexedCopies φ A).map γ).card := (card_map _).symm
    _ = A.card := congrArg Finset.card hImg

private theorem nonempty_indexed_iff {n : ℕ} {F C : Finset E} (φ : Fin n ≃ ↥F)
    (hC : C ⊆ F) : (indexedCopies φ C).Nonempty ↔ C.Nonempty := by
  rw [← card_pos,← card_pos,card_indexedCopies φ hC]

section ShapeTransport

variable (ends : E → Q × Q) (F : Finset E) (P : Endpoints)
  (π : Fin 4 ≃ Q) (φ : Fin P.length ≃ ↥F)
  (hEnds : ∀ e, let pair := P.get e
    ends (φ e).val = (π pair.1,π pair.2) ∨ ends (φ e).val = (π pair.2,π pair.1))

include hEnds

theorem indexed_incidence (C : Finset E) (v : Fin 4) :
    quotientIncidences P.get (indexedCopies φ C) v =
      indexedCopies φ (quotientIncidences ends C (π v)) := by
  ext e
  simp only [quotientIncidences,mem_filter,mem_indexedCopies]
  rcases hEnds e with h | h <;> simp [Incident,h,π.injective.eq_iff,or_comm]

theorem indexed_crossing (C : Finset E) (X : Finset (Fin 4)) :
    crossingCopies P.get (indexedCopies φ C) X =
      indexedCopies φ (crossingCopies ends C (X.map π.toEmbedding)) := by
  ext e
  simp only [crossingCopies,mem_filter,mem_indexedCopies]
  rcases hEnds e with h | h <;> simp [CopyCrosses,h,or_comm]

variable [Fintype Q]

theorem indexed_circuit (C : Finset E) (hC : C ⊆ F) (hc : IsQuotientCircuit ends C) :
    IsQuotientCircuit P.get (indexedCopies φ C) := by
  have hInc v := indexed_incidence ends F P π φ hEnds C v
  have hSub (v : Fin 4) : quotientIncidences ends C (π v) ⊆ F := (filter_subset _ _).trans hC
  refine ⟨(nonempty_indexed_iff φ hC).mpr hc.1,?_,?_⟩
  · intro v hv
    rw [hInc v,card_indexedCopies φ (hSub v)]
    rw [hInc v] at hv
    exact hc.2.1 _ ((nonempty_indexed_iff φ (hSub v)).mp hv)
  · intro a b ha hb
    rw [hInc a] at ha
    rw [hInc b] at hb
    have hr := hc.2.2 (π a) (π b)
      ((nonempty_indexed_iff φ (hSub a)).mp ha)
      ((nonempty_indexed_iff φ (hSub b)).mp hb)
    let hom : quotientCopySupport ends C →g quotientCopySupport P.get (indexedCopies φ C) :=
      ⟨π.symm,by
        intro u v huv
        obtain ⟨hne,e,he,hee⟩ := (support_adj_iff_copy _ _ _ _).mp huv
        obtain ⟨c,hc⟩ := φ.surjective ⟨e,hC he⟩
        refine (support_adj_iff_copy _ _ _ _).mpr ⟨fun h => hne (π.symm.injective h),
          c,(mem_indexedCopies φ C c).mpr (by rwa [hc]),?_⟩
        have hPair := hEnds c
        dsimp only at hPair
        rw [hc] at hPair
        let mp := Prod.map π.symm π.symm
        have hPair' : mp (ends e) = P.get c ∨ mp (ends e) = (P.get c).swap := by
          rcases hPair with h | h
          · exact Or.inl (by simp [mp,h])
          · exact Or.inr (by simp [mp,h,Prod.swap])
        have hEdge' : mp (ends e) = (π.symm u,π.symm v) ∨ mp (ends e) = (π.symm v,π.symm u) := by
          rcases hee with h | h
          · exact Or.inl (congrArg mp h)
          · exact Or.inr (congrArg mp h)
        rcases hPair' with h | h <;> rcases hEdge' with hh | hh
        · exact Or.inl (h.symm.trans hh)
        · exact Or.inr (h.symm.trans hh)
        · exact Or.inr (by simpa using congrArg Prod.swap (h.symm.trans hh))
        · exact Or.inl (by simpa using congrArg Prod.swap (h.symm.trans hh))⟩
    simpa [hom] using hr.map hom

/-- Discharge shapes survive both the enumeration of copies and a
renaming of the four quotient vertices. -/
theorem indexed_shape (label : Q → E → L) (M : Finset E) (v : Fin 4)
    (shape : ThreeClassCircuitShape ends label F M (π v)) :
    Nonempty (ThreeClassCircuitShape P.get (fun w e => label (π w) (φ e).val)
      univ (indexedCopies φ M) v) := by
  let C := shape.blocks
  have hInc (i : Fin shape.count) (w : Fin 4) :=
    indexed_incidence ends F P π φ hEnds (C i) w
  have hSub (i : Fin shape.count) (w : Fin 4) :
      quotientIncidences ends (C i) (π w) ⊆ F := (filter_subset _ _).trans (shape.circuit i).1
  have hActive (i : Fin shape.count) (w : Fin 4) :
      w ∈ circuitVertices P.get (indexedCopies φ (C i)) ↔ π w ∈ circuitVertices ends (C i) := by
    simp only [circuitVertices,mem_filter,mem_univ,true_and,hInc]
    exact nonempty_indexed_iff φ (hSub i w)
  have hCard (i : Fin shape.count) :
      (indexedCopies φ M ∩ indexedCopies φ (C i)).card = (M ∩ C i).card := by
    have hEq : indexedCopies φ M ∩ indexedCopies φ (C i) = indexedCopies φ (M ∩ C i) := by
      ext x
      simp only [mem_inter,mem_indexedCopies]
    rw [hEq,card_indexedCopies φ (inter_subset_right.trans (shape.circuit i).1)]
  have hProp (i : Fin shape.count) (w : Fin 4) (e f : Fin P.length)
      (he : e ∈ quotientIncidences P.get (indexedCopies φ (C i)) w)
      (hf : f ∈ quotientIncidences P.get (indexedCopies φ (C i)) w) :
      (φ e).val ∈ quotientIncidences ends (C i) (π w) ∧
        (φ f).val ∈ quotientIncidences ends (C i) (π w) := by
    rw [hInc] at he hf
    exact ⟨(mem_indexedCopies _ _ _).mp he,(mem_indexedCopies _ _ _).mp hf⟩
  refine ⟨{
    count := shape.count
    count_eq := shape.count_eq
    blocks := fun i => indexedCopies φ (C i)
    distinguished := shape.distinguished
    start := shape.start
    bad := shape.bad
    start_ne_distinguished := shape.start_ne_distinguished
    bad_ne_distinguished := shape.bad_ne_distinguished
    bad_ne_start := shape.bad_ne_start
    circuit := fun i => ⟨subset_univ _,indexed_circuit ends F P π φ hEnds (C i)
      (shape.circuit i).1 (shape.circuit i).2⟩
    cover := fun e _ => by simpa only [mem_indexedCopies] using shape.cover (φ e).val (φ e).property
    marked_distinguished := by
      convert (hCard shape.distinguished).trans shape.marked_distinguished using 2
      congr!
    marked_bad := by
      convert (hCard shape.bad).trans shape.marked_bad using 2
      congr!
    ordinary_compatible := ?_
    distinguished_compatible_away := ?_
    digons := fun i hi hj => (card_indexedCopies φ (shape.circuit i).1).trans (shape.digons i hi hj)
    start_incident := ?_
    start_intersection := ?_ }⟩
  · intro i hi w e f he hf heq
    have hp := hProp i w e f he hf
    exact φ.injective (Subtype.ext (shape.ordinary_compatible i hi (π w) _ _ hp.1 hp.2 heq))
  · intro w hw e f he hf heq
    have hp := hProp shape.distinguished w e f he hf
    exact φ.injective (Subtype.ext (shape.distinguished_compatible_away (π w)
      (fun h => hw (π.injective h)) _ _ hp.1 hp.2 heq))
  · rw [hInc]
    exact (nonempty_indexed_iff φ (hSub shape.start v)).mpr shape.start_incident
  · intro w hw
    obtain ⟨ha,hb⟩ := (@mem_inter (Fin 4)
      (fun a b => Classical.propDecidable (a = b)) w _ _).mp hw
    have hm := shape.start_intersection (mem_inter.mpr
      ⟨(hActive _ _).mp ha,(hActive _ _).mp hb⟩)
    have hwv : w = v := π.injective (mem_singleton.mp hm)
    subst w
    exact mem_singleton_self _

/-- The scan covers the marked profiles of the original copies once their
four vertices and endpoints have been given coordinates. -/
theorem candidatesOn_of_original_copies (label : Q → E → L) (M : Q → Finset E)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hM : ∀ v, M v ⊆ quotientIncidences ends F v ∧
      ((M v).Nonempty → (M v).card = 3 ∧ (quotientIncidences ends F v).card = 6))
    (hZero : (M (π 0)).Nonempty)
    (hCenters : 2 ≤ ((univ : Finset Q).filter (fun v => (M v).Nonempty)).card)
    (hCuts : ∀ X v, 2 * (M v ∩ crossingCopies ends F X).card ≤ (crossingCopies ends F X).card)
    (hLabel : ∀ v e f, e ∈ M v → f ∈ M v → label v e = label v f)
    (hShape : ∀ v, (M v).Nonempty → Nonempty (ThreeClassCircuitShape ends label F (M v) v)) :
    sortedCopies (profileOfMasks P (fun v => indexMask (indexedCopies φ (M (π v))))) ∈
      candidatesOn P := by
  let A (v : Fin 4) := indexedCopies φ (M (π v))
  have hMF (v : Q) : M v ⊆ F := (hM v).1.trans (filter_subset _ _)
  have hA (v : Fin 4) : (A v).Nonempty ↔ (M (π v)).Nonempty :=
    nonempty_indexed_iff φ (hMF (π v))
  have hU : indexedCopies φ F = univ := by
    ext e
    simp [(φ e).property, mem_indexedCopies]
  have hI (v : Fin 4) :
      quotientIncidences P.get univ v = indexedCopies φ (quotientIncidences ends F (π v)) := by
    rw [← hU]
    exact indexed_incidence ends F P π φ hEnds F v
  have hMaps : ((univ : Finset (Fin 4)).filter (fun v => (A v).Nonempty)).map π.toEmbedding =
      (univ : Finset Q).filter (fun v => (M v).Nonempty) := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, hA, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hv
      exact ⟨π.symm v,by simpa using hv,π.apply_symm_apply v⟩
  apply candidatesOn_complete P (fun w e => label (π w) (φ e).val) A
  · intro e he
    apply hLoop _ (φ e).property
    rcases hEnds e with h | h
    · rw [h]
      exact congrArg π he
    · rw [h]
      exact congrArg π he.symm
  · intro v
    rw [hI]
    refine ⟨?_,?_⟩
    · intro e he
      exact (mem_indexedCopies _ _ _).mpr ((hM (π v)).1 ((mem_indexedCopies _ _ _).mp he))
    · intro hv
      have hSub : quotientIncidences ends F (π v) ⊆ F := filter_subset _ _
      rw [card_indexedCopies φ (hMF (π v)),card_indexedCopies φ hSub]
      exact (hM (π v)).2 ((hA v).mp hv)
  · exact (hA 0).mpr hZero
  · rw [← hMaps,card_map] at hCenters
    exact hCenters
  · intro X v
    have hCross : crossingCopies P.get univ X =
        indexedCopies φ (crossingCopies ends F (X.map π.toEmbedding)) := by
      rw [← hU]
      exact indexed_crossing ends F P π φ hEnds F X
    have hSub : crossingCopies ends F (X.map π.toEmbedding) ⊆ F := filter_subset _ _
    have hInt : A v ∩ indexedCopies φ (crossingCopies ends F (X.map π.toEmbedding)) =
        indexedCopies φ (M (π v) ∩ crossingCopies ends F (X.map π.toEmbedding)) := by
      ext e
      simp only [A,mem_inter,mem_indexedCopies]
    rw [hCross,hInt,card_indexedCopies φ (inter_subset_right.trans hSub),card_indexedCopies φ hSub]
    exact hCuts _ _
  · intro v e f he hf
    exact hLabel (π v) _ _ ((mem_indexedCopies _ _ _).mp he) ((mem_indexedCopies _ _ _).mp hf)
  · intro v hv
    obtain ⟨shape⟩ := hShape (π v) ((hA v).mp hv)
    exact indexed_shape ends F P π φ hEnds label (M (π v)) v shape

end ShapeTransport
end OverfullWork.ChenShan.ThreeClassCertificate
