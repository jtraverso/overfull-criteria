module

public import OverfullWork.ChenShanFanZhangCircuitOrder

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

universe u

variable {E Q Q' : Type*} {L : Type u}

section Relabel

def renamedEnds (ends : E → Q × Q) (φ : Q ≃ Q') (e : E) : Q' × Q' :=
  (φ (ends e).1, φ (ends e).2)

theorem renamed_incidence (ends : E → Q × Q) (φ : Q ≃ Q') (F : Finset E) (v : Q) :
    quotientIncidences (renamedEnds ends φ) F (φ v) = quotientIncidences ends F v := by
  apply filter_congr
  intro e _
  simp [Incident, renamedEnds]

theorem renamed_admissible (ends : E → Q × Q) (label : Q → E → L)
    (φ : Q ≃ Q') (F : Finset E) (h : CutAdmissible ends label F) :
    CutAdmissible (renamedEnds ends φ) (fun v => label (φ.symm v)) F := by
  intro S v l
  let T := S.map φ.symm.toEmbedding
  have hCross : crossingCopies (renamedEnds ends φ) F S = crossingCopies ends F T := by
    apply filter_congr
    intro e _
    simp [CopyCrosses,renamedEnds,T]
  obtain ⟨w,rfl⟩ := φ.surjective v
  simpa only [classCutCopies,hCross,renamed_incidence,Equiv.symm_apply_apply] using h T w l

theorem decomposition_of_rename (ends : E → Q × Q) (label : Q → E → L)
    (φ : Q ≃ Q') (F : Finset E)
    (h : HasCompatibleCircuitDecomposition (renamedEnds ends φ) (fun v => label (φ.symm v)) F) :
    HasCompatibleCircuitDecomposition ends label F := by
  obtain ⟨k,C,hC,hCover⟩ := h
  refine ⟨k,C,?_,hCover⟩
  intro i
  obtain ⟨hSub,⟨hNon,hDeg,hReach⟩,hCompat⟩ := hC i
  let hom : quotientCopySupport (renamedEnds ends φ) (C i) →g quotientCopySupport ends (C i) := ⟨φ.symm, by
      intro a b hab
      obtain ⟨hne,e,he,hee⟩ := (support_adj_iff_copy _ _ _ _).mp hab
      refine (support_adj_iff_copy _ _ _ _).mpr ⟨fun hn => hne (φ.symm.injective hn),e,he,?_⟩
      let changeEnds := Prod.map φ.symm φ.symm
      rcases hee with hp | hp
      · exact Or.inl (by simpa [renamedEnds,changeEnds] using congrArg changeEnds hp)
      · exact Or.inr (by simpa [renamedEnds,changeEnds] using congrArg changeEnds hp)⟩
  refine ⟨hSub,⟨hNon,?_,?_⟩,?_⟩
  · intro v hv
    simpa only [renamed_incidence] using
      hDeg (φ v) ((renamed_incidence ends φ (C i) v).symm ▸ hv)
  · intro v w hv hw
    have hr := hReach (φ v) (φ w)
      ((renamed_incidence ends φ (C i) v).symm ▸ hv)
      ((renamed_incidence ends φ (C i) w).symm ▸ hw)
    simpa [hom] using hr.map hom
  · intro v e f he hf heq
    exact hCompat (φ v) e f ((renamed_incidence ends φ (C i) v).symm ▸ he)
      ((renamed_incidence ends φ (C i) v).symm ▸ hf) (by simpa using heq)

end Relabel

/-- Transport a decomposition on indexed copies to a prescribed family.
The coordinate map can reverse any individual edge. Only label equality
on incident copies is needed. -/
theorem compatible_decomposition_of_copy_coordinates
    {I K : Type*} [Fintype I]
    (modelEnds : I → Q' × Q') (modelLabel : Q' → I → K)
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (π : Q' ≃ Q) (φ : I ≃ ↥F)
    (hEnds : ∀ e, ends (φ e).val = (π (modelEnds e).1,π (modelEnds e).2) ∨
      ends (φ e).val = (π (modelEnds e).2,π (modelEnds e).1))
    (hLabel : ∀ v e f, Incident modelEnds e v → Incident modelEnds f v →
      label (π v) (φ e).val = label (π v) (φ f).val → modelLabel v e = modelLabel v f)
    (hD : HasCompatibleCircuitDecomposition modelEnds modelLabel univ) :
    HasCompatibleCircuitDecomposition ends label F := by
  let γ : I ↪ E := φ.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  have hEnds' (e : I) : ends (γ e) = (π (modelEnds e).1,π (modelEnds e).2) ∨
      ends (γ e) = (π (modelEnds e).2,π (modelEnds e).1) := hEnds e
  have hIncident (e : I) (v : Q') : Incident ends (γ e) (π v) ↔ Incident modelEnds e v := by
    rcases hEnds' e with h | h <;> simp [Incident,h,π.injective.eq_iff,or_comm]
  have hMap (A : Finset I) (v : Q') :
      quotientIncidences ends (A.map γ) (π v) = (quotientIncidences modelEnds A v).map γ := by
    unfold quotientIncidences
    rw [filter_map]
    exact congrArg (fun B : Finset I => B.map γ) (filter_congr (fun e _ => hIncident e v))
  let hom (A : Finset I) : quotientCopySupport modelEnds A →g quotientCopySupport ends (A.map γ) := by
    refine ⟨π,?_⟩
    intro a b hab
    obtain ⟨hne,e,he,hp⟩ := (support_adj_iff_copy _ _ _ _).mp hab
    refine (support_adj_iff_copy _ _ _ _).mpr
      ⟨fun hn => hne (π.injective hn),γ e,mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases hp with hp | hp <;> rcases hEnds' e with he | he <;> simp [hp,he]
  obtain ⟨k,C,hC,hCover⟩ := hD
  refine ⟨k,fun i => (C i).map γ,?_,?_⟩
  · intro i
    obtain ⟨_,⟨hNon,hDegree,hReach⟩,hComp⟩ := hC i
    refine ⟨?_,⟨hNon.map,?_,?_⟩,?_⟩
    · intro e he
      obtain ⟨c,_,rfl⟩ := mem_map.mp he
      exact (φ c).property
    · intro v hv
      obtain ⟨w,rfl⟩ := π.surjective v
      rw [hMap] at hv ⊢
      rw [card_map]
      exact hDegree w (by simpa using hv)
    · intro v w hv hw
      obtain ⟨a,rfl⟩ := π.surjective v
      obtain ⟨b,rfl⟩ := π.surjective w
      rw [hMap] at hv hw
      exact (hReach _ _ (by simpa using hv) (by simpa using hw)).map (hom _)
    · intro v e f he hf hEq
      obtain ⟨w,rfl⟩ := π.surjective v
      rw [hMap] at he hf
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hf
      exact congrArg γ (hComp w a b ha hb (hLabel w a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 hEq))
  · intro e he
    obtain ⟨c,hc⟩ := φ.surjective ⟨e,he⟩
    have hγ : γ c = e := congrArg Subtype.val hc
    rw [← hγ]
    simpa only [mem_map,γ.injective.eq_iff,exists_eq_right] using hCover c (mem_univ c)

/-- Recode the labels of the given copies into a finite type, preserving
equality of labels on incidences in both directions. -/
theorem exists_finite_incidence_labels [Fintype Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) :
    ∃ (K : Type u) (_ : Fintype K) (coded : Q → E → K),
      IncidenceRefines ends F coded label ∧ IncidenceRefines ends F label coded := by
  let codes := (univ : Finset Q).biUnion (fun w => F.image (label w))
  have hCode (w : Q) (e : E) (he : e ∈ F) : label w e ∈ codes :=
    mem_biUnion.mpr ⟨w,mem_univ w,mem_image_of_mem _ he⟩
  let coded (w : Q) (e : E) : ↥codes ⊕ Unit :=
    if he : e ∈ F then Sum.inl ⟨label w e,hCode w e he⟩ else Sum.inr ()
  have hEquiv (w : Q) (e f : E) (he : e ∈ quotientIncidences ends F w)
      (hf : f ∈ quotientIncidences ends F w) : coded w e = coded w f ↔ label w e = label w f := by
    simp [coded,(mem_filter.mp he).1,(mem_filter.mp hf).1,Subtype.ext_iff]
  have hFwd : IncidenceRefines ends F coded label :=
    fun w e f he hf => (hEquiv w e f he hf).mp
  have hBack : IncidenceRefines ends F label coded :=
    fun w e f he hf => (hEquiv w e f he hf).mpr
  exact ⟨↥codes ⊕ Unit, inferInstance, coded, hFwd, hBack⟩

/-- The small-support theorem only needs the finitely many labels
that occur on the given copies. -/
theorem compatible_decomposition_of_order_le_three [Fintype Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E)
    (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ w, Even (quotientIncidences ends F w).card)
    (hAdm : CutAdmissible ends label F) :
    HasCompatibleCircuitDecomposition ends label F := by
  obtain ⟨K,hK,coded,hFwd,hBack⟩ := exists_finite_incidence_labels ends label F
  letI : Fintype K := hK
  exact hBack.decomposition (exists_compatible_decomposition_on_small_support ends coded F univ
    (by simpa only [card_univ] using hOrder) (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
    hLoop hEven (hFwd.cutAdmissible hAdm))

end OverfullWork.ChenShan
