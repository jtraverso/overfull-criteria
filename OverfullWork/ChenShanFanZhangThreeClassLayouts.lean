module

public import OverfullWork.ChenShanFanZhangThreeClassStructure
public import OverfullWork.ChenShanFanZhangCircuitWords

@[expose] public section

namespace OverfullWork.ChenShan

open Finset ShannonColouring
open scoped Classical

def digonWords (v : Fin 4) : List (List (Fin 4)) :=
  (rootedCircuitWords v).filter (fun W => W.length == 1)

def closedWordEdges (v : Fin 4) (W : List (Fin 4)) : List (Fin 4 × Fin 4) :=
  wordEdges v (W ++ [v])

/-- List the endpoint layouts with a fixed distinguished circuit
and starting digon. -/
def threeClassLayoutsFrom (v : Fin 4) (S G : List (Fin 4)) : List (List (Fin 4 × Fin 4)) := do
  if (v :: S).toFinset ∩ (v :: G).toFinset ⊆ ({v} : Finset (Fin 4)) then
    let B ← rootedCircuitWords v
    let w ← List.finRange 4
    let H ← digonWords w
    pure (closedWordEdges v S ++ closedWordEdges v G ++ closedWordEdges v B ++ closedWordEdges w H)
  else []

/-- Enumerate the endpoint layouts by listing the distinguished circuit,
the starting digon, the bad circuit, and the second digon, in that order. -/
def threeClassLayouts (v : Fin 4) : List (List (Fin 4 × Fin 4)) := do
  let S ← rootedCircuitWords v
  let G ← digonWords v
  threeClassLayoutsFrom v S G

private theorem digon_word_length {E : Type*}
    (ends : E → Fin 4 × Fin 4) (C : Finset E) (v : Fin 4) (W : List (Fin 4))
    (L : List E) (hN : L.Nodup) (hCover : L.toFinset = C)
    (hPairs : List.Forall₂ (fun e p => ends e = p ∨ ends e = p.swap) L (closedWordEdges v W))
    (hSize : C.card = 2) :
    W.length = 1 := by
  have hL := List.toFinset_card_of_nodup hN
  rw [hCover,hSize] at hL
  have hLen := hPairs.length_eq
  simp only [closedWordEdges,wordEdges_length,List.length_append,List.length_singleton] at hLen
  omega

/-- Every discharge partition has one of the listed layouts. The
ordered list contains all original copies exactly once. -/
theorem ThreeClassCircuitShape.exists_listed_layout {E L : Type*}
    {ends : E → Fin 4 × Fin 4} {label : Fin 4 → E → L} {F M : Finset E} {v : Fin 4}
    (shape : ThreeClassCircuitShape ends label F M v)
    (hMarked : M ⊆ quotientIncidences ends F v)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    ∃ P ∈ threeClassLayouts v, ∃ L : List E, L.Nodup ∧ L.toFinset = F ∧
      List.Forall₂ (fun e p => ends e = p ∨ ends e = p.swap) L P := by
  let i := shape.distinguished
  let j := shape.start
  let b := shape.bad
  let C := shape.blocks
  have hji : j ≠ i := shape.start_ne_distinguished
  have hbi : b ≠ i := shape.bad_ne_distinguished
  have hbj : b ≠ j := shape.bad_ne_start
  let T : Finset (Fin shape.count) := {i,j,b}
  have hT : T.card = 3 := by
    dsimp only [T]
    rw [card_insert_of_notMem (by simp [hji.symm,hbi.symm]),card_pair hbj.symm]
  have hRem : ((univ : Finset (Fin shape.count)) \ T).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin,hT]
    have := shape.count_eq
    omega
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((univ : Finset (Fin shape.count)) \ T).card by omega)
  have hdT := (mem_sdiff.mp hd).2
  have hdi : d ≠ i := fun h => hdT (h ▸ mem_insert_self _ _)
  have hdj : d ≠ j := fun h => hdT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hdb : d ≠ b := fun h => hdT (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hAll : insert d T = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem hdT,hT,card_univ,Fintype.card_fin]
    have := shape.count_eq
    omega
  have hDegreeRoot (t : Fin shape.count) (hPos : 0 < (M ∩ C t).card) :
      (quotientIncidences ends (C t) v).Nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp hPos
    obtain ⟨heM,heC⟩ := mem_inter.mp he
    exact ⟨e,mem_filter.mpr ⟨heC,(mem_filter.mp (hMarked heM)).2⟩⟩
  have hS0 : 0 < (M ∩ C i).card := by
    rw [show (M ∩ C i).card = 2 from shape.marked_distinguished]
    decide
  have hB0 : 0 < (M ∩ C b).card := by
    rw [show (M ∩ C b).card = 1 from shape.marked_bad]
    decide
  have hWord (t : Fin shape.count) (w : Fin 4) (hw : (quotientIncidences ends (C t) w).Nonempty) :=
    exists_rooted_word_of_circuit ends (C t) w (shape.circuit t).2 hw
      (fun e he => hLoop e ((shape.circuit t).1 he))
  obtain ⟨S,hS,LS,hSN,hSC,hSP,hSV⟩ := hWord i v (hDegreeRoot i hS0)
  obtain ⟨G,hG,LG,hGN,hGC,hGP,hGV⟩ := hWord j v shape.start_incident
  obtain ⟨B,hB,LB,hBN,hBC,hBP,_⟩ := hWord b v (hDegreeRoot b hB0)
  obtain ⟨e,he⟩ := (shape.circuit d).2.1
  let w := (ends e).1
  have heW : (quotientIncidences ends (C d) w).Nonempty :=
    ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
  obtain ⟨H,hH,LH,hHN,hHC,hHP,_⟩ := hWord d w heW
  have hG' : G ∈ digonWords v := List.mem_filter.mpr
    ⟨hG,beq_iff_eq.mpr (digon_word_length ends _ _ _ _ hGN hGC hGP (shape.digons j hji hbj.symm))⟩
  have hH' : H ∈ digonWords w := List.mem_filter.mpr
    ⟨hH,beq_iff_eq.mpr (digon_word_length ends _ _ _ _ hHN hHC hHP (shape.digons d hdi hdb))⟩
  have hInter : (v :: S).toFinset ∩ (v :: G).toFinset ⊆ ({v} : Finset (Fin 4)) := by
    rw [← hSV,← hGV]
    intro x hx
    have hh := mem_inter.mp hx
    exact shape.start_intersection ((@mem_inter (Fin 4) (fun a b => Classical.propDecidable (a = b))
      x _ _).mpr hh)
  let P := closedWordEdges v S ++ closedWordEdges v G ++ closedWordEdges v B ++ closedWordEdges w H
  have hP : P ∈ threeClassLayouts v := by
    unfold threeClassLayouts threeClassLayoutsFrom
    simp only [List.bind_eq_flatMap,List.mem_flatMap]
    refine ⟨S,hS,G,hG',?_⟩
    rw [ite_eq_left hInter]
    simp only [List.mem_flatMap]
    exact ⟨B,hB,w,List.mem_finRange _,H,hH',List.mem_singleton.mpr rfl⟩
  have hDis (a c : Fin shape.count) (hne : a ≠ c) (L L' : List E)
      (hL : L.toFinset = C a) (hL' : L'.toFinset = C c) : L.Disjoint L' := by
    intro e he hf
    have hEa : e ∈ C a := hL ▸ List.mem_toFinset.mpr he
    have hEc : e ∈ C c := hL' ▸ List.mem_toFinset.mpr hf
    obtain ⟨m,_,hm⟩ := shape.cover e ((shape.circuit a).1 hEa)
    exact hne ((hm a hEa).trans (hm c hEc).symm)
  have hN₁ : (LS ++ LG).Nodup := hSN.append hGN (hDis i j hji.symm LS LG hSC hGC)
  have hN₂ : (LS ++ LG ++ LB).Nodup := hN₁.append hBN (by
    intro e he hf
    rcases List.mem_append.mp he with he | he
    · exact hDis i b hbi.symm LS LB hSC hBC he hf
    · exact hDis j b hbj.symm LG LB hGC hBC he hf)
  have hN₃ : (LS ++ LG ++ LB ++ LH).Nodup := hN₂.append hHN (by
    intro e he hf
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact hDis i d hdi.symm LS LH hSC hHC he hf
    · exact hDis j d hdj.symm LG LH hGC hHC he hf
    · exact hDis b d hdb.symm LB LH hBC hHC he hf)
  refine ⟨P,hP,LS ++ LG ++ LB ++ LH,hN₃,?_,List.rel_append (List.rel_append (List.rel_append hSP hGP) hBP) hHP⟩
  simp only [List.toFinset_append,hSC,hGC,hBC,hHC]
  apply le_antisymm
  · exact union_subset (union_subset (union_subset (shape.circuit i).1 (shape.circuit j).1)
      (shape.circuit b).1) (shape.circuit d).1
  · intro e he
    obtain ⟨t,ht,_⟩ := shape.cover e he
    have htAll : t ∈ insert d T := hAll.symm ▸ mem_univ t
    simp only [T,mem_insert,mem_singleton] at htAll
    simp only [mem_union]
    rcases htAll with h | h | h | h <;> rw [h] at ht <;> tauto

/-- Index the original copies in the order of a listed endpoint layout. -/
theorem ThreeClassCircuitShape.exists_layout_coordinates {E L : Type*}
    {ends : E → Fin 4 × Fin 4} {label : Fin 4 → E → L} {F M : Finset E} {v : Fin 4}
    (shape : ThreeClassCircuitShape ends label F M v)
    (hMarked : M ⊆ quotientIncidences ends F v)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    ∃ P ∈ threeClassLayouts v, ∃ φ : Fin P.length ≃ ↥F,
      ∀ e, ends (φ e).val = P.get e ∨ ends (φ e).val = (P.get e).swap := by
  obtain ⟨P,hP,L,hN,hF,hPairs⟩ := shape.exists_listed_layout hMarked hLoop
  let fromList (i : Fin L.length) : ↥F := ⟨L.get i, hF ▸ List.mem_toFinset.mpr (L.get_mem i)⟩
  have hInj : Function.Injective fromList := fun _ _ h => hN.injective_get (congrArg Subtype.val h)
  have hSurj : Function.Surjective fromList := by
    intro e
    have he : e.val ∈ L := List.mem_toFinset.mp (hF.symm ▸ e.property)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨P,hP,(finCongr hPairs.length_eq.symm).trans (Equiv.ofBijective fromList ⟨hInj,hSurj⟩),?_⟩
  intro e
  exact hPairs.get (hPairs.length_eq.symm ▸ e.isLt) e.isLt

/-- At each vertex the marking consists of either no copies or three
incident copies. These choices can be enumerated by a powerset of
fixed cardinality. -/
def markingOptions (P : List (Fin 4 × Fin 4)) (v : Fin 4) :
    Finset (Finset (Fin P.length)) :=
  insert ∅ ((univ.filter (fun e => (P.get e).1 = v ∨ (P.get e).2 = v)).powersetCard 3)

/-- The original marked incidences are among the listed choices on
the listed endpoint layout. -/
theorem ThreeClassCircuitShape.exists_listed_marking {E : Type*}
    {ends : E → Fin 4 × Fin 4} {label : Fin 4 → E → E} {F : Finset E}
    {M : Fin 4 → Finset E} {v : Fin 4}
    (shape : ThreeClassCircuitShape ends label F (M v) v)
    (hMarks : ∀ w, M w ⊆ quotientIncidences ends F w ∧ ((M w).card = 0 ∨ (M w).card = 3))
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2) :
    ∃ P ∈ threeClassLayouts v, ∃ (φ : Fin P.length ≃ ↥F) (codes : Fin 4 → Finset (Fin P.length)),
      (∀ e, ends (φ e).val = P.get e ∨ ends (φ e).val = (P.get e).swap) ∧
      (∀ w, codes w ∈ markingOptions P w) ∧
      ∀ w e, e ∈ codes w ↔ (φ e).val ∈ M w := by
  obtain ⟨P,hP,φ,hEnds⟩ := shape.exists_layout_coordinates (hMarks v).1 hLoop
  let codes (w : Fin 4) := univ.filter (fun e : Fin P.length => (φ e).val ∈ M w)
  have hCode (w : Fin 4) (e : Fin P.length) : e ∈ codes w ↔ (φ e).val ∈ M w := by
    simp only [codes,mem_filter,mem_univ,true_and]
  refine ⟨P,hP,φ,codes,hEnds,?_,hCode⟩
  intro w
  let γ : Fin P.length ↪ E := φ.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  have hImg : (codes w).map γ = M w := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact (hCode w f).mp hf
    · intro he
      have heF : e ∈ F := (mem_filter.mp ((hMarks w).1 he)).1
      obtain ⟨f,hf⟩ := φ.surjective ⟨e,heF⟩
      exact mem_map.mpr ⟨f,(hCode w f).mpr (by rw [hf]; exact he),congrArg Subtype.val hf⟩
  have hCard : (codes w).card = (M w).card := by rw [← hImg,card_map]
  rcases (hMarks w).2 with hz | h3
  · exact mem_insert.mpr (Or.inl (card_eq_zero.mp (hCard.trans hz)))
  · refine mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨?_,hCard.trans h3⟩))
    intro e he
    have hI := (mem_filter.mp ((hMarks w).1 ((hCode w e).mp he))).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hEnds e with hh | hh
    · simpa [Incident,hh] using hI
    · simpa [Incident,hh,or_comm] using hI

/-- Endpoint coordinates preserve degrees, cut sizes, and marked cut sizes,
even when some copies are oriented in the opposite order. -/
theorem layout_counts_preserved {E : Type*} (ends : E → Fin 4 × Fin 4) (F : Finset E)
    (P : List (Fin 4 × Fin 4)) (φ : Fin P.length ≃ ↥F)
    (M : Fin 4 → Finset E) (codes : Fin 4 → Finset (Fin P.length))
    (hEnds : ∀ e, ends (φ e).val = P.get e ∨ ends (φ e).val = (P.get e).swap)
    (hCode : ∀ w e, e ∈ codes w ↔ (φ e).val ∈ M w) :
    (∀ w, (quotientIncidences P.get univ w).card = (quotientIncidences ends F w).card) ∧
    (∀ S, (crossingCopies P.get univ S).card = (crossingCopies ends F S).card) ∧
    ∀ S w, (crossingCopies P.get univ S ∩ codes w).card = (crossingCopies ends F S ∩ M w).card := by
  let γ : Fin P.length ↪ E := φ.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  have hPreserve (A : Finset (Fin P.length)) (B : Finset E) (hBF : B ⊆ F)
      (hEq : ∀ e, e ∈ A ↔ (φ e).val ∈ B) : A.card = B.card := by
    have hMap : A.map γ = B := by
      ext e
      constructor
      · intro he
        obtain ⟨f,hf,rfl⟩ := mem_map.mp he
        exact (hEq f).mp hf
      · intro he
        obtain ⟨f,hf⟩ := φ.surjective ⟨e,hBF he⟩
        exact mem_map.mpr ⟨f,(hEq f).mpr (by rw [hf]; exact he),congrArg Subtype.val hf⟩
    rw [← hMap,card_map]
  have hDeg (w : Fin 4) (e : Fin P.length) :
      e ∈ quotientIncidences P.get univ w ↔ (φ e).val ∈ quotientIncidences ends F w := by
    unfold quotientIncidences
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and,(φ e).property]
    rcases hEnds e with h | h <;> simp [h,Incident,or_comm]
  have hCross (S : Finset (Fin 4)) (e : Fin P.length) :
      e ∈ crossingCopies P.get univ S ↔ (φ e).val ∈ crossingCopies ends F S := by
    unfold crossingCopies
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and,(φ e).property]
    rcases hEnds e with h | h <;> simp [h,CopyCrosses,or_comm]
  refine ⟨fun w => hPreserve _ _ (filter_subset _ _) (hDeg w),
    fun S => hPreserve _ _ (filter_subset _ _) (hCross S),?_⟩
  intro S w
  apply hPreserve (crossingCopies P.get univ S ∩ codes w)
    (crossingCopies ends F S ∩ M w) (inter_subset_left.trans (filter_subset _ _))
  intro e
  rw [mem_inter,mem_inter]
  exact and_congr (hCross S e) (hCode w e)

end OverfullWork.ChenShan
