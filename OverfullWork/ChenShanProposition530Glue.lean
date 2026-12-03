module

public import OverfullWork.ChenShanProposition530OddLeaf

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l
variable {V : Type u} {Q : Type l} [Fintype V]

noncomputable local instance (priority := high) glueCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

private theorem lemma530_cut_at_hub
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (b : Bool) (e : ↥(lemma530CentralCopies P G F)) :
    Incident (lemma530CentralEnds P G F) e (.inr b) ↔
      CopyCrosses (P.shore {lemma530CentralPart P (.inr b)}) (ends G e.val) := by
  let q := lemma530CentralPart P (.inr b)
  have hn : ¬ (P.part (ends G e.val).1 = q ∧ P.part (ends G e.val).2 = q) := by
    intro h
    exact (mem_filter.mp e.property).2
      (((lemma530_central_point_hub P hJoin _ b).mpr h.1).trans
        ((lemma530_central_point_hub P hJoin _ b).mpr h.2).symm)
  simp only [Incident,lemma530CentralEnds,lemma530_central_point_hub P hJoin,CopyCrosses,
    QuotientParts.shore,mem_filter,mem_univ,true_and,mem_singleton]
  change (_ = q ∨ _ = q) ↔ (_ = q ∧ _ ≠ q) ∨ (_ = q ∧ _ ≠ q)
  tauto

private theorem lemma530_crossing_mem_central
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (q : Q) (e : Copies G)
    (he : e ∈ crossingCopies (ends G) F (P.shore {q})) :
    e ∈ lemma530CentralCopies P G F := by
  obtain ⟨heF,heC⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨heF,?_⟩
  intro h
  have hPart := congrArg (lemma530CentralPart P) h
  rw [lemma530_central_part_point P hJoin,lemma530_central_part_point P hJoin] at hPart
  simp [CopyCrosses,QuotientParts.shore,hPart] at heC

/-- Read the central factorization on the original copies. Each leaf
receives one boundary edge of each color. -/
theorem lemma530_extract_central_palette
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (k : ℕ)
    (hReg : (lemma530CentralGraph P G F).IsRegularOfDegree k)
    (hColor : Nonempty ((lemma530CentralGraph P G F).EdgeColoring k)) :
    ∃ D : Fin k → Finset (Copies G),
      (∀ c, D c ⊆ lemma530CentralCopies P G F) ∧
      (Pairwise fun c d => Disjoint (D c) (D d)) ∧
      (univ.biUnion D = lemma530CentralCopies P G F) ∧
      (∀ c (v : ↥(lemma530CentralOrdinary P)),
        (quotientIncidences (ends G) (D c) v.val).card = 1) ∧
      ∀ (b : Bool) c,
        (crossingCopies (ends G) (D c) (P.shore {lemma530CentralPart P (.inr b)})).card = 1 := by
  let E := ↥(lemma530CentralCopies P G F)
  let ep := lemma530CentralEnds P G F
  have hn (e : E) : (ep e).1 ≠ (ep e).2 := (mem_filter.mp e.property).2
  obtain ⟨col,hCol⟩ := boundary_labelled_perfect_palette ep hn k hReg hColor
  let D := fun c => (univ.filter (fun e : E => col e = c)).image Subtype.val
  have hMem (c : Fin k) (e : Copies G) : e ∈ D c ↔ ∃ he, col ⟨e,he⟩ = c := by
    simp only [D,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,ha⟩,hc,rfl⟩
      exact ⟨ha,hc⟩
    · rintro ⟨he,h⟩
      exact ⟨⟨e,he⟩,h,rfl⟩
  refine ⟨D,fun c e he => ((hMem c e).mp he).choose,?_,?_,?_,?_⟩
  · intro c d h
    apply Finset.disjoint_left.mpr
    intro e hc hd
    obtain ⟨_,hc⟩ := (hMem c e).mp hc
    obtain ⟨_,hd⟩ := (hMem d e).mp hd
    exact h (hc.symm.trans hd)
  · ext e
    simp only [mem_biUnion,mem_univ,true_and,hMem]
    exact ⟨fun ⟨_,he,_⟩ => he,fun he => ⟨col ⟨e,he⟩,he,rfl⟩⟩
  · intro c v
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hCol (.inl v) c
    have hi (t : E) : Incident ep t (.inl v) ↔ Incident (ends G) t.val v.val := by
      simp only [Incident,ep,lemma530CentralEnds,lemma530_central_point_ordinary]
    apply card_eq_one.mpr
    refine ⟨e.val,?_⟩
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hxD,hxI⟩ := mem_filter.mp hx
      obtain ⟨hxc,hxC⟩ := (hMem c x).mp hxD
      exact congrArg Subtype.val (hu ⟨x,hxc⟩ ⟨(hi _).mpr hxI,hxC⟩)
    · rintro rfl
      exact mem_filter.mpr ⟨(hMem c _).mpr ⟨e.property,heC⟩,(hi e).mp heI⟩
  · intro b c
    obtain ⟨e,⟨heI,heC⟩,hu⟩ := hCol (.inr b) c
    have hi := lemma530_cut_at_hub P G F hJoin b
    apply card_eq_one.mpr
    refine ⟨e.val,?_⟩
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hxD,hxI⟩ := mem_filter.mp hx
      obtain ⟨hxc,hxC⟩ := (hMem c x).mp hxD
      exact congrArg Subtype.val (hu ⟨x,hxc⟩ ⟨(hi _).mpr hxI,hxC⟩)
    · rintro rfl
      exact mem_filter.mpr ⟨(hMem c _).mpr ⟨e.property,heC⟩,(hi e).mp heI⟩

set_option maxHeartbeats 650000 in
/-- Combine the central palette and the two aligned odd leaves on the
original residual copies. A shared boundary copy appears once. -/
theorem lemma530_glue_two_odd_pieces
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (hJoin : P.join.1 ≠ P.join.2) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hCentral : (lemma530CentralGraph P G F).IsRegularOfDegree k)
    (hColor : Nonempty ((lemma530CentralGraph P G F).EdgeColoring k))
    (hLeaf : ∀ b : Bool, let S := P.shore {lemma530CentralPart P (.inr b)}
      Nonempty ((boundaryContractedPiece G F S).EdgeColoring k)) :
    ∃ H : Fin k → Finset (Copies G),
      (∀ c, H c ⊆ F) ∧
      (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
      Pairwise fun c d => Disjoint (H c) (H d) := by
  let S (b : Bool) := P.shore {lemma530CentralPart P (.inr b)}
  obtain ⟨D,hD,hDis,hCover,hOrd,hSingle⟩ :=
    lemma530_extract_central_palette P G F hJoin k hCentral hColor
  let B (b : Bool) (c : Fin k) := crossingCopies (ends G) (D c) (S b)
  have hCross (b : Bool) : crossingCopies (ends G) F (S b) = univ.biUnion (B b) := by
    have he : crossingCopies (ends G) F (S b) =
        crossingCopies (ends G) (lemma530CentralCopies P G F) (S b) := by
      ext e
      constructor
      · intro h
        exact mem_filter.mpr ⟨lemma530_crossing_mem_central P G F hJoin _ e h,(mem_filter.mp h).2⟩
      · intro h
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    rw [he,← hCover]
    exact filter_biUnion _ _ _
  have hAlign (b : Bool) := lemma530_align_odd_leaf_palette G F (S b) k (B b) (hSingle b)
    (fun _ _ h => (hDis h).mono (filter_subset _ _) (filter_subset _ _)) (hCross b)
    (boundary_contracted_regular G F (S b) k hReg (by
      rw [hCross b,card_biUnion]
      · have hOne (c : Fin k) : (B b c).card = 1 := hSingle b c
        simp [hOne]
      · exact fun _ _ _ _ h => (hDis h).mono (filter_subset _ _) (filter_subset _ _))) (hLeaf b)
  choose J hJ hJPerfect hJDis hAgree using hAlign
  let H (c : Fin k) := (D c ∪ J false c) ∪ J true c
  have hS (v : V) (b : Bool) :
      v ∈ S b ↔ lemma530CentralPoint P v = .inr b := by
    rw [lemma530_central_point_hub P hJoin]
    simp [S,QuotientParts.shore]
  have hSOrd (v : V) : v ∈ lemma530CentralOrdinary P ↔ v ∉ S false ∧ v ∉ S true := by
    simp [lemma530CentralOrdinary,S,QuotientParts.shore,lemma530CentralPart]
  have hSeparate (b d : Bool) (h : b ≠ d) (v : V) (hv : v ∈ S b) : v ∉ S d := by
    intro hv'
    exact h (Sum.inr.inj (((hS v b).mp hv).symm.trans ((hS v d).mp hv')))
  have hDAt (b : Bool) (c : Fin k) (e : Copies G) (v : V) (hv : v ∈ S b)
      (hi : Incident (ends G) e v) (he : e ∈ D c) : e ∈ J b c := by
    have hInc : Incident (lemma530CentralEnds P G F) ⟨e,hD c he⟩ (.inr b) := by
      obtain h | h := hi
      · exact Or.inl ((hS _ _).mp (h.symm ▸ hv))
      · exact Or.inr ((hS _ _).mp (h.symm ▸ hv))
    have hx : e ∈ B b c := mem_filter.mpr ⟨he,(lemma530_cut_at_hub P G F hJoin b _).mp hInc⟩
    rw [← hAgree b c] at hx
    exact (mem_filter.mp hx).1
  have hJOutside (b : Bool) (c : Fin k) (e : Copies G) (v : V) (hv : v ∉ S b)
      (hi : Incident (ends G) e v) (he : e ∈ J b c) : e ∈ D c := by
    have hOne := (mem_filter.mp (hJ b c he)).2
    change (ends G e).1 = v ∨ (ends G e).2 = v at hi
    have hOther : (ends G e).1 ∉ S b ∨ (ends G e).2 ∉ S b :=
      by
        rcases hi with h | h
        · left
          rwa [h]
        · right
          rwa [h]
    have hx : e ∈ crossingCopies (ends G) (J b c) (S b) := by
      refine mem_filter.mpr ⟨he,?_⟩
      unfold CopyCrosses
      tauto
    rw [hAgree b c] at hx
    exact (mem_filter.mp hx).1
  have hAtLeaf (b : Bool) (c : Fin k) (e : Copies G) (v : V)
      (hv : v ∈ S b) (hi : Incident (ends G) e v) :
      e ∈ H c ↔ e ∈ J b c := by
    have hBase : e ∈ D c → e ∈ J b c := hDAt b c e v hv hi
    have hMove (d : Bool) (hd : b ≠ d) (he : e ∈ J d c) : e ∈ J b c :=
      hBase (hJOutside d c e v (hSeparate b d hd v hv) hi he)
    simp only [H,mem_union]
    cases b
    · exact ⟨fun h => h.elim (fun h' => h'.elim hBase id) (hMove true (by decide)),
        fun h => Or.inl (Or.inr h)⟩
    · exact ⟨fun h => h.elim (fun h' => h'.elim hBase (hMove false (by decide))) id,Or.inr⟩
  have hAtOrd (c : Fin k) (e : Copies G) (v : V) (hv : v ∈ lemma530CentralOrdinary P)
      (hi : Incident (ends G) e v) : e ∈ H c ↔ e ∈ D c := by
    obtain ⟨hv₀,hv₁⟩ := (hSOrd v).mp hv
    simp only [H,mem_union]
    exact ⟨fun h => h.elim (fun h' => h'.elim id (hJOutside false c e v hv₀ hi))
      (hJOutside true c e v hv₁ hi),fun h => Or.inl (Or.inl h)⟩
  refine ⟨H,?_,?_,?_⟩
  · intro c e he
    exact (mem_union.mp he).elim
      (fun h => (mem_union.mp h).elim (fun hx => (mem_filter.mp (hD c hx)).1)
        (fun hx => (mem_filter.mp (hJ false c hx)).1))
      (fun h => (mem_filter.mp (hJ true c h)).1)
  · intro c v
    have hc (K : Finset (Copies G))
        (h : ∀ e, Incident (ends G) e v → (e ∈ H c ↔ e ∈ K)) :
        quotientIncidences (ends G) (H c) v = quotientIncidences (ends G) K v := by
      ext e
      constructor
      · intro he
        obtain ⟨heH,heI⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(h e heI).mp heH,heI⟩
      · intro he
        obtain ⟨heK,heI⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(h e heI).mpr heK,heI⟩
    by_cases hv₀ : v ∈ S false
    · rw [hc (J false c) (fun e => hAtLeaf false c e v hv₀)]
      exact hJPerfect false c v hv₀
    by_cases hv₁ : v ∈ S true
    · rw [hc (J true c) (fun e => hAtLeaf true c e v hv₁)]
      exact hJPerfect true c v hv₁
    have hv := (hSOrd v).mpr ⟨hv₀,hv₁⟩
    rw [hc (D c) (fun e => hAtOrd c e v hv)]
    exact hOrd c ⟨v,hv⟩
  · intro c d hd
    apply Finset.disjoint_left.mpr
    intro e heC heD
    let v := (ends G e).1
    have hi : Incident (ends G) e v := Or.inl rfl
    by_cases hv₀ : v ∈ S false
    · exact Finset.disjoint_left.mp (hJDis false hd) ((hAtLeaf false c e v hv₀ hi).mp heC)
        ((hAtLeaf false d e v hv₀ hi).mp heD)
    by_cases hv₁ : v ∈ S true
    · exact Finset.disjoint_left.mp (hJDis true hd) ((hAtLeaf true c e v hv₁ hi).mp heC)
        ((hAtLeaf true d e v hv₁ hi).mp heD)
    have hv := (hSOrd v).mpr ⟨hv₀,hv₁⟩
    exact Finset.disjoint_left.mp (hDis hd) ((hAtOrd c e v hv hi).mp heC) ((hAtOrd d e v hv hi).mp heD)

/-- An edge-disjoint family of perfect matchings with as many colors
as the residual degree factors the residual graph. -/
theorem lemma530_factor_residual_palette
    (G : MultiGraph V) (F : Finset (Copies G)) (k : ℕ)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (H : Fin k → Finset (Copies G)) (hH : ∀ c, H c ⊆ F)
    (hPerfect : ∀ c v, (quotientIncidences (ends G) (H c) v).card = 1)
    (hDis : Pairwise fun c d => Disjoint (H c) (H d)) :
    ∃ C : (boundaryGraphOfCopies G F).EdgeColoring k, C.IsFactorization := by
  let U := univ.biUnion H
  have hUF : U ⊆ F := by
    intro e he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact hH c hc
  have hInc (v : V) : quotientIncidences (ends G) U v = quotientIncidences (ends G) F v := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ hUF)
    have hc : (quotientIncidences (ends G) U v).card = k := by
      unfold quotientIncidences U
      rw [filter_biUnion,card_biUnion]
      · have hOne (c : Fin k) : ((H c).filter (fun e => Incident (ends G) e v)).card = 1 :=
          hPerfect c v
        simp [hOne]
      · exact fun _ _ _ _ h => (hDis h).mono (filter_subset _ _) (filter_subset _ _)
    change (quotientIncidences (ends G) F v).card ≤ (quotientIncidences (ends G) U v).card
    rw [hc,← boundary_graph_of_copies_degree,hReg]
  have hMem (e : ↥F) : ∃ c, e.val ∈ H c := by
    have he : e.val ∈ quotientIncidences (ends G) F (ends G e.val).1 :=
      mem_filter.mpr ⟨e.property,Or.inl rfl⟩
    rw [← hInc] at he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp (mem_filter.mp he).1
    exact ⟨c,hc⟩
  let col (e : ↥F) := (hMem e).choose
  have hCol (e : ↥F) (c : Fin k) : col e = c ↔ e.val ∈ H c := by
    constructor
    · intro h
      exact h ▸ (hMem e).choose_spec
    · intro h
      by_contra hn
      exact Finset.disjoint_left.mp (hDis hn) (hMem e).choose_spec h
  apply boundary_factorization_of_perfect_palette G F k hReg col
  intro v c
  obtain ⟨e,he⟩ := card_eq_one.mp (hPerfect c v)
  have hh : e ∈ quotientIncidences (ends G) (H c) v := he.symm ▸ mem_singleton_self e
  obtain ⟨heH,heI⟩ := mem_filter.mp hh
  let e' : ↥F := ⟨e,hH c heH⟩
  refine ⟨e',⟨heI,(hCol e' c).mpr heH⟩,?_⟩
  rintro z ⟨hzI,hzC⟩
  apply Subtype.ext
  exact mem_singleton.mp (he ▸ mem_filter.mpr ⟨(hCol z c).mp hzC,hzI⟩)

omit [Fintype V] in
/-- With three or four part labels, the two ordinary slots cover every
label outside the contracted pair. One slot may be empty. -/
theorem lemma530_two_odd_choose_ordinary [Fintype Q] (P : QuotientParts V Q)
    (hJoin : P.join.1 ≠ P.join.2) (hLo : 3 ≤ Fintype.card Q) (hHi : Fintype.card Q ≤ 4) :
    ∃ b₀ b₁ : Q, b₀ ≠ b₁ ∧ b₀ ≠ P.join.1 ∧ b₀ ≠ P.join.2 ∧
      ∀ q, q ≠ P.join.1 → q ≠ P.join.2 → q = b₀ ∨ q = b₁ := by
  let E := (univ : Finset Q) \ {P.join.1,P.join.2}
  have hCard : E.card = Fintype.card Q - 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair hJoin]
  have hMem (q : Q) : q ∈ E ↔ q ≠ P.join.1 ∧ q ≠ P.join.2 := by simp [E]
  obtain ⟨b₀,hb₀⟩ := card_pos.mp (show 0 < E.card by omega)
  by_cases h : (E.erase b₀).Nonempty
  · obtain ⟨b₁,hb₁⟩ := h
    have hd := (mem_erase.mp hb₁).1
    have hE : E = {b₀,b₁} := by
      symm
      apply eq_of_subset_of_card_le
      · exact (show ({b₀,b₁} : Finset Q) ⊆ E from by
          intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · exact hb₀
          · exact (mem_singleton.mp hq).symm ▸ (mem_erase.mp hb₁).2)
      · rw [card_pair hd.symm]
        omega
    exact ⟨b₀,b₁,hd.symm,((hMem _).mp hb₀).1,((hMem _).mp hb₀).2,fun q h₀ h₁ => by
      have hq := (hMem q).mpr ⟨h₀,h₁⟩
      simpa only [hE,mem_insert,mem_singleton] using hq⟩
  · exact ⟨b₀,P.join.1,((hMem _).mp hb₀).1,((hMem _).mp hb₀).1,((hMem _).mp hb₀).2,
      fun q h₀ h₁ => Or.inl (by
        by_contra hh
        exact h ⟨q,mem_erase.mpr ⟨hh,(hMem q).mpr ⟨h₀,h₁⟩⟩⟩)⟩

/-- For simple residuals the crossing incidence bound gives a lower
bound on the induced support degree. -/
theorem lemma530_residual_core_degree (G : MultiGraph V) (F : Finset (Copies G))
    (k a : ℕ) (S : Finset V) (hSimple : ∀ e, G.mult e ≤ 1)
    (hReg : (boundaryGraphOfCopies G F).IsRegularOfDegree k)
    (hExt : ∀ v ∈ S, crossingIncidence G S v ≤ a)
    (v : ↥S) :
    k-a ≤ ((boundaryGraphOfCopies G F).supportGraph.induce (S : Set V)).degree v := by
  let R := boundaryGraphOfCopies G F
  let P := R.supportGraph.induce (S : Set V)
  have hMon : ∀ e, R.mult e ≤ G.mult e := boundary_graph_of_copies_mult_le G F
  have hCard : P.degree v = R.degreeInto S v.val := by
    rw [← card_neighborFinset_eq_degree]
    have hFilter : P.neighborFinset v = univ.filter (fun w => P.Adj v w) := by
      ext w
      simp
    rw [hFilter,card_filter,MultiGraph.degreeInto,← sum_coe_sort S (fun w => R.mult s(v.val,w))]
    refine sum_congr rfl (fun w _ => ?_)
    have hLe := (hMon s(v.val,w.val)).trans (hSimple s(v.val,w.val))
    split
    · rename_i h
      change 0 < R.mult s(v.val,w.val) at h
      omega
    · rename_i h
      change ¬ 0 < R.mult s(v.val,w.val) at h
      omega
  have hLe : crossingIncidence R S v.val ≤ crossingIncidence G S v.val := by
    unfold crossingIncidence
    exact sum_le_sum (fun w _ => hMon _)
  have hEq : R.degreeInto S v.val + crossingIncidence R S v.val = k := by
    rw [crossingIncidence,ite_eq_left v.property,← MultiGraph.degreeInto,
      MultiGraph.degreeInto_add_compl,hReg]
  have hA := hLe.trans (hExt v.val v.property)
  rw [hCard]
  omega

set_option maxHeartbeats 1200000 in
/-- Case 2 of Proposition 5.30 with uniform thresholds for three or
four ordinary expanding parts and exactly two odd parts. -/
theorem chen_shan_proposition530_two_odd (β ν τ : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ β/8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (h a : ℕ),
      let n := Fintype.card V
      let S (q : Q) := P.shore {q}
      N ≤ n → β*n ≤ (h : ℝ) → (a : ℝ) ≤ δ*n →
      G.IsRegularOfDegree h → G.NoOddOverfull h → (∀ x, G.mult x ≤ 1) →
      3 ≤ Fintype.card Q → Fintype.card Q ≤ 4 → P.oddCase = true →
      P.HasPartParity → P.join.1 ≠ P.join.2 →
      (∀ q, β*n ≤ (S q).card) →
      (∀ q (v : ↥(S q)), h-a ≤ (G.supportGraph.induce (S q : Set V)).degree v) →
      (∀ q, ExpandsInside (G.supportGraph.induce (S q : Set V)) ν τ univ) →
      ∃ C : G.EdgeColoring h, C.IsFactorization := by
  let σ := β/32
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨εP,ν',NP,hεP,hν',hPack⟩ :=
    exists_lemma530_two_odd_completed_palette.{u,l} β (β/4) ν τ σ hβ hβOne
      (by positivity) hν hντ hτ hσ
  let μ := min ν' σ
  have hμ : 0 < μ := lt_min hν' hσ
  let α := β/4
  have hα : 0 < α := by dsimp [α]; positivity
  have hαOne : α ≤ 1 := by dsimp [α]; linarith
  have hσα : σ ≤ α/8 := by dsimp [σ,α]; linarith
  obtain ⟨εC,NC,hεC,hFactorC⟩ := lemma530_two_odd_central_factorization.{u,l}
    α μ σ hα hαOne hμ (min_le_right _ _) hσα
  obtain ⟨εL,NL,hεL,hFactorL⟩ := lemma530_odd_leaf_factorization.{u}
    α μ σ hα hαOne hμ (min_le_right _ _) hσα
  let εF := min εC εL
  have hεF : 0 < εF := lt_min hεC hεL
  let NF := max NC NL
  let δ := min (β/3200) (min (εP * β^2 / 3200) (εF*β/2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let B := max 100 (max (NP : ℝ) NF)
  let T := max B (max (48/εP) (2/εF))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (T/β) (1/(μ*β)^2))
  refine ⟨δ,N,hδ,?_⟩
  intro V Q _ _ P G h a n S hn hd ha hReg hNo hSimple hLo hOrder hVirtual hParity hJoin hParts hMin hExpand
  have hN' : max (T/β) (1/(μ*β)^2) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hT : T < β*n := by
    have hT' := (le_max_left (T/β) (1/(μ*β)^2)).trans_lt hN'
    linarith [(div_lt_iff₀ hβ).mp hT']
  have hB : B < β*n := (le_max_left _ _).trans_lt hT
  have h100 : 100 < β*(n : ℝ) := (le_max_left _ _).trans_lt hB
  have hnPos : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega,Nat.cast_zero,mul_zero] at h100
    norm_num at h100
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hNPart (q : Q) : NP ≤ (S q).card ∧ NF ≤ (S q).card := by
    have h := (le_max_right (100 : ℝ) (max (NP : ℝ) NF)).trans hB.le
    exact ⟨by exact_mod_cast ((le_max_left (NP : ℝ) NF).trans (h.trans (hParts q))),
      by exact_mod_cast ((le_max_right (NP : ℝ) NF).trans (h.trans (hParts q)))⟩
  have h48 : 48 ≤ εP * (β*n) := by
    exact (div_le_iff₀ hεP).mp ((le_max_left (48/εP) (2/εF)).trans
      ((le_max_right B _).trans hT.le)) |>.trans_eq (mul_comm _ _)
  have h2 : 2 ≤ εF * (β*n) := by
    exact (div_le_iff₀ hεF).mp ((le_max_right (48/εP) (2/εF)).trans
      ((le_max_right B _).trans hT.le)) |>.trans_eq (mul_comm _ _)
  have hh : 100 ≤ h := by exact_mod_cast (h100.le.trans hd)
  have hhN : h ≤ n := by
    obtain ⟨v,_⟩ := card_pos.mp (by simpa [n] using hnPos : 0 < (univ : Finset V).card)
    have hk := G.supportGraph.degree_lt_card_verts v
    rw [← MultiGraph.degree_ofSimpleGraph,G.of_supportGraph hSimple,hReg] at hk
    exact hk.le
  let r := (h+99)/100
  have hrHi : 2*r ≤ h := by dsimp [r]; omega
  have hrLo : h ≤ 100*r := by dsimp [r]; omega
  have hrPos : 0 < r := by omega
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hrPos
  have hRoom : 16*a < r := by
    have ha' := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
    have hLo : (h : ℝ) ≤ 100*r := by exact_mod_cast hrLo
    have hL := hd.trans hLo
    have hlt : 16*(a : ℝ) < r := by linarith
    exact_mod_cast hlt
  have hSmall : (a : ℝ) ≤ εP * β^2 * n / 3200 := by
    have ha' := ha.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hnR.le)
    linarith
  have hBudget (q : Q) : (a : ℝ) ≤ εP * (S q).card := by
    have hβ₂ : β^2 ≤ β := by nlinarith
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ₂ hnR.le) hεP.le
    have hn' := mul_le_mul_of_nonneg_left (hParts q) hεP.le
    nlinarith only [hSmall,hm,hn',show 0 ≤ εP*β^2*n by positivity]
  have hBound (q : Q) :
      ((8 + 16 * (n*a/r + 1) : ℕ) : ℝ) ≤ εP * (S q).card := by
    have hrL : β*n ≤ 100*(r : ℝ) := hd.trans (by exact_mod_cast hrLo)
    have hDiv : ((n*a/r : ℕ) : ℝ) * r ≤ (n : ℝ)*a := by
      exact_mod_cast Nat.div_mul_le_self (n*a) r
    have hL := mul_le_mul_of_nonneg_right hrL (show (0 : ℝ) ≤ (n*a/r : ℕ) by positivity)
    have hD : β * ((n*a/r : ℕ) : ℝ) ≤ 100*a := by
      apply le_of_mul_le_mul_right _ hnR
      nlinarith only [hL,hDiv]
    have hSmall' := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ (1600 : ℝ) by norm_num)
    have hD' : 16 * ((n*a/r : ℕ) : ℝ) ≤ εP * (β*n)/2 := by
      apply le_of_mul_le_mul_left _ hβ
      nlinarith only [hD,hSmall']
    have hq := mul_le_mul_of_nonneg_left (hParts q) hεP.le
    push_cast
    linarith
  have hOdd (X : Finset V) (hX : Odd X.card) : h ≤ G.cutSize X :=
    le_of_not_gt fun hc => (not_lt_of_ge (hNo X hX)) ((G.odd_overfull_iff_small_cut hReg X hX).mpr hc)
  have hLocal (q : Q) (v : ↥(S q)) := boundary_core_support_degree_and_exterior G (S q) h a hReg
    _ le_rfl (hMin q) v
  have hReserve (q : Q) : (r : ℝ) ≤ (h : ℝ) - β / 4 * (S q).card := by
    have hM : ((S q).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S q)
    have hM' := mul_le_mul_of_nonneg_left hM hβ.le
    have hR : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    linarith
  obtain ⟨H,L,hPerfect,hPair,hRReg,hLeft,hRExp,hLDis,hLMatch,hLInc⟩ :=
    hPack P G h a r hReg hOdd hParity hVirtual hJoin hOrder hRoom (by omega)
      (fun q v hv => (hLocal q ⟨v,hv⟩).2) (fun q => (hNPart q).1)
      (fun q => ((mul_le_mul_of_nonneg_left
        (by exact_mod_cast card_le_univ (S q) : ((S q).card : ℝ) ≤ n) hβ.le)).trans hd)
      hReserve (fun q v => (hLocal q v).1.trans (hBudget q)) hExpand hBound hBudget
  let left : Finset (Copies G) := univ \ univ.biUnion H
  let R := boundaryGraphOfCopies G left
  let k := h-r
  have hkPos : 0 < h-r := by omega
  have hkR : ((h-r : ℕ) : ℝ) = (h : ℝ) - r := by exact_mod_cast (Nat.cast_sub (show r ≤ h by omega) : _)
  have hRes (q : Q) : β * (S q).card ≤ (h : ℝ) := by
    have hM : ((S q).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (S q)
    exact (mul_le_mul_of_nonneg_left hM hβ.le).trans hd
  have hReport (q : Q) : (β/2) * (S q).card ≤ ((h-r : ℕ) : ℝ) := by
    rw [hkR]
    have hR : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    linarith [hRes q]
  have hRange (q : Q) : σ * (S q).card ≤ ((h-r : ℕ) : ℝ)/10 := by
    dsimp [σ]
    linarith [hReport q]
  have hScale (q : Q) : ((h-r : ℕ) : ℝ) < (μ * (S q).card)^2 := by
    have hLarge := (le_max_right (T/β) (1/(μ*β)^2)).trans_lt hN'
    have hL := (div_lt_iff₀ (by positivity : 0 < (μ*β)^2)).mp hLarge
    have hQuad : (n : ℝ) < (μ*(β*n))^2 := by
      have h' := mul_lt_mul_of_pos_left hL hnR
      nlinarith only [h']
    have hp := mul_le_mul_of_nonneg_left (hParts q) hμ.le
    have hOrder' : (μ*(β*n))^2 ≤ (μ * (S q).card)^2 := by gcongr
    exact (show ((h-r : ℕ) : ℝ) ≤ n by exact_mod_cast (Nat.sub_le h r).trans hhN).trans_lt
      (hQuad.trans_le hOrder')
  have hSmallF : (a : ℝ) ≤ εF*β*n/2 := by
    have hz := ha.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hnR.le)
    linarith only [hz]
  have hErrF (q : Q) : (a : ℝ) + 1 ≤ εF * (S q).card := by
    have hh := mul_le_mul_of_nonneg_left (hParts q) hεF.le
    linarith only [hSmallF,h2,hh]
  have h10 : 10*a ≤ k := by
    have hh := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
    have hk₀ : β*n/2 ≤ (k : ℝ) := by
      have hr₀ : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
      change β*n/2 ≤ ((h-r : ℕ) : ℝ)
      rw [hkR]
      linarith only [hd,hr₀]
    exact_mod_cast (show (10:ℝ)*a ≤ (k : ℝ) by linarith only [hh,hk₀])
  have hRMin (q : Q) (v : ↥(S q)) :
      k-a ≤ (R.supportGraph.induce (S q : Set V)).degree v :=
    lemma530_residual_core_degree G left k a (S q) hSimple hRReg
      (fun w hw => (hLocal q ⟨w,hw⟩).2) v
  have hExp (q : Q) : ExpandsInside (R.supportGraph.induce (S q : Set V)) μ σ univ :=
    expandsInside_mono_margin _ (min_le_left _ _) (hRExp q)
  obtain ⟨b₀,b₁,hb,hb₀,hb₁,hLabels⟩ := lemma530_two_odd_choose_ordinary P hJoin hLo hOrder
  let W := Lemma530CentralVertex P
  have hB₀ : (lemma530CentralCore P b₀).Nonempty := by
    have hs : 0 < (S b₀).card := by
      have hz := (mul_pos hβ hnR).trans_le (hParts b₀)
      exact_mod_cast hz
    obtain ⟨v,hv⟩ := card_pos.mp hs
    exact ⟨lemma530CentralCoreEquiv P b₀ hb₀ hb₁ ⟨v,hv⟩,
      (lemma530CentralCoreEquiv P b₀ hb₀ hb₁ ⟨v,hv⟩).property⟩
  have hWLow : (S b₀).card ≤ Fintype.card W := by
    have he : (S b₀).card = (lemma530CentralCore P b₀).card := by
      simpa only [S,Fintype.card_coe] using Fintype.card_congr (lemma530CentralCoreEquiv P b₀ hb₀ hb₁)
    rw [he]
    exact card_le_univ _
  have hWHigh : Fintype.card W ≤ 2*n := by
    change Fintype.card (↥(lemma530CentralOrdinary P) ⊕ Bool) ≤ 2*n
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool]
    have hs := card_le_univ (lemma530CentralOrdinary P)
    omega
  have hCentralEven (q : Q) (hq₀ : q ≠ P.join.1) (hq₁ : q ≠ P.join.2) :
      Even ((univ : Finset V).filter (fun v => P.part v = q)).card := by
    have hone : ¬ Odd (S q).card := fun h => ((hParity q).mp h).2.elim
      (fun he => hq₀ he.symm) (fun he => hq₁ he.symm)
    have he : S q = (univ : Finset V).filter (fun v => P.part v = q) := by
      ext v
      simp [S,QuotientParts.shore]
    rw [← he]
    exact Nat.not_odd_iff_even.mp hone
  have hWide (m : ℕ) (hm : m ≤ 2*n) : α * (m : ℝ) ≤ β*n/2 := by
    have hz := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ 2*n by exact_mod_cast hm) hα.le
    dsimp [α] at hz ⊢
    nlinarith only [hz]
  have hkWide : β*n/2 ≤ (k : ℝ) := by
    have hr₀ : 2*(r : ℝ) ≤ h := by exact_mod_cast hrHi
    change β*n/2 ≤ ((h-r : ℕ) : ℝ)
    rw [hkR]
    linarith only [hd,hr₀]
  have hErr (q : Q) (m : ℕ) (hm : (S q).card ≤ m) (e : ℝ) (he : εF ≤ e) :
      (a : ℝ) + 1 ≤ e*m :=
    (hErrF q).trans ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (hεF.le.trans he)))
  obtain ⟨C,_⟩ := hFactorC P G left k a L hJoin hRReg hLeft hLDis hLMatch hLInc
    b₀ b₁ hb hB₀ (fun v => hLabels _ (mem_filter.mp v.property).2.1 (mem_filter.mp v.property).2.2)
    hCentralEven hkPos h10 (((le_max_left _ _).trans (hNPart b₀).2).trans hWLow)
    ((hWide _ hWHigh).trans hkWide) (hErr b₀ _ hWLow εC (min_le_left _ _)) (by
      intro d q S' K hNon
      obtain ⟨w,hw⟩ := hNon
      obtain ⟨v,_,hv⟩ := (mem_filter.mp hw).2
      obtain ⟨_,hv₀,hv₁⟩ := mem_filter.mp v.property
      refine ⟨hv ▸ hv₀,hv ▸ hv₁,?_,hRMin q,hExp q,hRange q,hScale q⟩
      exact (hWide _ hWHigh).trans (by linarith only [hParts q,show 0 ≤ β*n by positivity]))
  have hLeaf (b : Bool) : let q := lemma530CentralPart P (.inr b)
      Nonempty ((boundaryContractedPiece G left (S q)).EdgeColoring k) := by
    intro q
    let m := Fintype.card (Option ↥(S q))
    have hm : m = (S q).card+1 := by simp [m,Fintype.card_option,Fintype.card_coe]
    have hmLo : (S q).card ≤ m := by omega
    have hs := card_le_univ (S q)
    have hmHi : m ≤ 2*n := by omega
    have hq : q = P.join.1 ∨ q = P.join.2 := by cases b <;> simp [q,lemma530CentralPart]
    have hOddQ : Odd (S q).card := (hParity q).mpr ⟨hVirtual,hq.imp Eq.symm Eq.symm⟩
    have hCutQ := lemma530_two_odd_leaf_boundary_card P G left k L hLeft hLDis hLInc q hq
    obtain ⟨D,_⟩ := hFactorL G left (S q) k a hOddQ hRReg hCutQ hkPos h10
      (((le_max_right _ _).trans (hNPart q).2).trans hmLo)
      ((hWide _ hmHi).trans hkWide)
      ((hWide _ hmHi).trans (by linarith only [hParts q,show 0 ≤ β*n by positivity]))
      (hErr q _ hmLo εL (min_le_right _ _)) (hRMin q) (hExp q) (hRange q) (hScale q)
    exact ⟨D⟩
  have hCentral := lemma530_two_odd_central_regular P G left k L hJoin hRReg hLeft hLDis hLInc
  obtain ⟨J,hJ,hJP,hJD⟩ := lemma530_glue_two_odd_pieces P G left hJoin k hRReg hCentral ⟨C⟩ hLeaf
  obtain ⟨D,_⟩ := lemma530_factor_residual_palette G left k hRReg J hJ hJP hJD
  exact boundary_restore_deleted_palette G h hReg (by simp; omega) H hPerfect hPair
    (by simpa only [Fintype.card_fin] using (⟨D⟩ : Nonempty (R.EdgeColoring (h-r))))

/-- Case 2 on the actual covering partition produced before
Proposition 5.30. -/
theorem chen_shan_proposition530_two_odd_parts (β ν τ : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ β/8) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q] [Nonempty Q]
        (G : MultiGraph V) (U : Q → Finset V) (h a : ℕ) (q₀ q₁ : Q),
      let n := Fintype.card V
      N ≤ n → β*n ≤ (h : ℝ) → (a : ℝ) ≤ δ*n →
      G.IsRegularOfDegree h → G.NoOddOverfull h → (∀ x, G.mult x ≤ 1) →
      3 ≤ Fintype.card Q → Fintype.card Q ≤ 4 →
      (Pairwise fun i j => Disjoint (U i) (U j)) → univ.biUnion U = univ →
      q₀ ≠ q₁ → (∀ q, Odd (U q).card ↔ q₀ = q ∨ q₁ = q) →
      (∀ q, β*n ≤ (U q).card) →
      (∀ q (v : ↥(U q)), h-a ≤ (G.supportGraph.induce (U q : Set V)).degree v) →
      (∀ q, ExpandsInside (G.supportGraph.induce (U q : Set V)) ν τ univ) →
      ∃ C : G.EdgeColoring h, C.IsFactorization := by
  obtain ⟨δ,N,hδ,hFactor⟩ := chen_shan_proposition530_two_odd.{u,l} β ν τ hβ hβOne hν hντ hτ
  refine ⟨δ,N,hδ,?_⟩
  intro V Q _ _ _ G U h a q₀ q₁ n hn hd ha hReg hNo hSimple hLo hOrder hDis hCover hJoin
    hOdd hParts hMin hExpand
  let P := {ordinaryQuotient U with oddCase := true, join := (q₀,q₁)}
  have hShore (q : Q) : P.shore {q} = U q := ordinary_quotient_shore_eq U hDis hCover q
  have hAll (q : Q) :
      (∀ v : ↥(P.shore {q}), h-a ≤ (G.supportGraph.induce (P.shore {q} : Set V)).degree v) ∧
      ExpandsInside (G.supportGraph.induce (P.shore {q} : Set V)) ν τ univ := by
    let f (S : Finset V) : Prop :=
      (∀ v : ↥S, h-a ≤ (G.supportGraph.induce (S : Set V)).degree v) ∧
      ExpandsInside (G.supportGraph.induce (S : Set V)) ν τ univ
    exact (congrArg f (hShore q)).mpr (show f (U q) from ⟨hMin q,hExpand q⟩)
  have hParity : P.HasPartParity := by
    intro q
    rw [hShore q]
    simpa only [P,true_and] using hOdd q
  exact hFactor P G h a hn hd ha hReg hNo hSimple hLo hOrder rfl hParity hJoin
    (fun q => by dsimp only; rw [hShore q]; exact hParts q) (fun q => (hAll q).1) (fun q => (hAll q).2)

end OverfullWork.ChenShan
