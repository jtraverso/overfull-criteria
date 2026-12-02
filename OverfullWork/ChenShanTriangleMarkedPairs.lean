module

public import OverfullWork.ChenShanTriangleDigons

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {E L R : Type*}

/-- Choose one copy from each of two designated left classes and require
one designated right class. The union of the left classes must meet
the right class and also contain a copy outside it. -/
theorem exists_label_pair_covering_two_left_one_right
    (B : Finset E) (left : E → L) (right : E → R) (u v : L) (r : R)
    (hu : ∃ e ∈ B, left e = u) (hv : ∃ e ∈ B, left e = v)
    (hr : ∃ e ∈ B, (left e = u ∨ left e = v) ∧ right e = r)
    (hn : ∃ e ∈ B, (left e = u ∨ left e = v) ∧ right e ≠ r) :
    ∃ e ∈ B, ∃ f ∈ B, left e = u ∧ left f = v ∧ right e ≠ right f ∧
      (right e = r ∨ right f = r) := by
  obtain ⟨x,hx,hxL,hxR⟩ := hr
  obtain ⟨y,hy,hyL,hyR⟩ := hn
  rcases hxL with hxL | hxL
  · rcases hyL with hyL | hyL
    · obtain ⟨z,hz,hzL⟩ := hv
      by_cases hzR : right z = r
      · exact ⟨y,hy,z,hz,hyL,hzL,fun h => hyR (h.trans hzR),Or.inr hzR⟩
      · exact ⟨x,hx,z,hz,hxL,hzL,fun h => hzR (h.symm.trans hxR),Or.inl hxR⟩
    · exact ⟨x,hx,y,hy,hxL,hyL,fun h => hyR (h.symm.trans hxR),Or.inl hxR⟩
  · rcases hyL with hyL | hyL
    · exact ⟨y,hy,x,hx,hyL,hxL,fun h => hyR (h.trans hxR),Or.inr hxR⟩
    · obtain ⟨z,hz,hzL⟩ := hu
      by_cases hzR : right z = r
      · exact ⟨z,hz,y,hy,hzL,hyL,fun h => hyR (h.symm.trans hzR),Or.inl hzR⟩
      · exact ⟨z,hz,x,hx,hzL,hxL,fun h => hzR (h.trans hxR),Or.inr hxR⟩

/-- With two prescribed labels on each side, incidences between the
prescribed labels suffice as soon as all four labels occur there. -/
theorem exists_label_pair_covering_two_each
    (B : Finset E) (left : E → L) (right : E → R) (u v : L) (s t : R)
    (hu : ∃ e ∈ B, left e = u ∧ (right e = s ∨ right e = t))
    (hv : ∃ e ∈ B, left e = v ∧ (right e = s ∨ right e = t))
    (hs : ∃ e ∈ B, (left e = u ∨ left e = v) ∧ right e = s)
    (ht : ∃ e ∈ B, (left e = u ∨ left e = v) ∧ right e = t) :
    ∃ e ∈ B, ∃ f ∈ B, left e = u ∧ left f = v ∧
      ((right e = s ∧ right f = t) ∨ (right e = t ∧ right f = s)) := by
  obtain ⟨e,he,heu,heR⟩ := hu
  obtain ⟨f,hf,hfv,hfR⟩ := hv
  rcases heR with heR | heR
  · rcases hfR with hfR | hfR
    · obtain ⟨g,hg,hgL,hgR⟩ := ht
      rcases hgL with h | h
      · exact ⟨g,hg,f,hf,h,hfv,Or.inr ⟨hgR,hfR⟩⟩
      · exact ⟨e,he,g,hg,heu,h,Or.inl ⟨heR,hgR⟩⟩
    · exact ⟨e,he,f,hf,heu,hfv,Or.inl ⟨heR,hfR⟩⟩
  · rcases hfR with hfR | hfR
    · exact ⟨e,he,f,hf,heu,hfv,Or.inr ⟨heR,hfR⟩⟩
    · obtain ⟨g,hg,hgL,hgR⟩ := hs
      rcases hgL with h | h
      · exact ⟨g,hg,f,hf,h,hfv,Or.inl ⟨hgR,hfR⟩⟩
      · exact ⟨e,he,g,hg,heu,h,Or.inr ⟨heR,hgR⟩⟩

/-- Cardinality suffices to supply the four incidences used in the
two-label selection. Every marked fiber is larger than the complement
of the opposite marked pair. -/
theorem exists_label_pair_covering_two_each_of_card
    (B : Finset E) (left : E → L) (right : E → R) (u v : L) (s t : R)
    (hL : ∀ l, l = u ∨ l = v →
      (B.filter (fun e => right e ≠ s ∧ right e ≠ t)).card <
        (B.filter (fun e => left e = l)).card)
    (hR : ∀ r, r = s ∨ r = t →
      (B.filter (fun e => left e ≠ u ∧ left e ≠ v)).card <
        (B.filter (fun e => right e = r)).card) :
    ∃ e ∈ B, ∃ f ∈ B, left e = u ∧ left f = v ∧
      ((right e = s ∧ right f = t) ∨ (right e = t ∧ right f = s)) := by
  have hLeft (l : L) (hl : l = u ∨ l = v) :
      ∃ e ∈ B, left e = l ∧ (right e = s ∨ right e = t) := by
    by_contra! h
    have hSub : B.filter (fun e => left e = l) ⊆
        B.filter (fun e => right e ≠ s ∧ right e ≠ t) := by
      intro e he
      obtain ⟨heB,heL⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨heB,h e heB heL⟩
    exact (hL l hl).not_ge (card_le_card hSub)
  have hRight (r : R) (hr : r = s ∨ r = t) :
      ∃ e ∈ B, (left e = u ∨ left e = v) ∧ right e = r := by
    by_contra! h
    have hSub : B.filter (fun e => right e = r) ⊆
        B.filter (fun e => left e ≠ u ∧ left e ≠ v) := by
      intro e he
      obtain ⟨heB,heR⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨heB,?_,?_⟩
      · exact fun hl => h e heB (Or.inl hl) heR
      · exact fun hl => h e heB (Or.inr hl) heR
    exact (hR r hr).not_ge (card_le_card hSub)
  exact exists_label_pair_covering_two_each B left right u v s t
    (hLeft _ (Or.inl rfl)) (hLeft _ (Or.inr rfl))
    (hRight _ (Or.inl rfl)) (hRight _ (Or.inr rfl))

/-- A strictly largest bundle has a removable digon when exactly two
labels at each endpoint are required by the tight cuts. -/
theorem exists_removable_digon_of_two_tight_labels_each {Q : Type*}
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hA : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (hB : (parallelBundle ends F b c).card < (parallelBundle ends F a b).card)
    (u v s t : L) (huv : u ≠ v) (hst : s ≠ t)
    (hMa : ∀ l, (l = u ∨ l = v) ↔ ∃ q, (q = a ∨ q = b) ∧
      2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card)
    (hMb : ∀ l, (l = s ∨ l = t) ↔ ∃ q, (q = a ∨ q = b) ∧
      2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hVertices' (x : Q) : x = b ∨ x = a ∨ x = c := by
    rcases hVertices x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨qu,hqu,hu⟩ := (hMa u).mp (Or.inl rfl)
  obtain ⟨qv,hqv,hv⟩ := (hMa v).mp (Or.inr rfl)
  obtain ⟨qs,hqs,hs⟩ := (hMb s).mp (Or.inl rfl)
  obtain ⟨qt,hqt,ht⟩ := (hMb t).mp (Or.inr rfl)
  have hALoss := (two_tight_bundle_labels_complement ends label F a b c qu qv
    hab hac hbc hLoop hVertices u v huv hqu hqv hu hv).1
  have hBLoss := (two_tight_bundle_labels_complement ends label F b a c qs qt
    hab.symm hbc hac hLoop hVertices' s t hst hqs.symm hqt.symm hs ht).1
  rw [parallelBundle_comm ends F b a] at hBLoss
  have hLeft (l : L) (hl : l = u ∨ l = v) :
      ((parallelBundle ends F a b).filter (fun e => label b e ≠ s ∧ label b e ≠ t)).card <
        ((parallelBundle ends F a b).filter (fun e => label a e = l)).card := by
    obtain ⟨q,hq,hT⟩ := (hMa l).mp hl
    have hCount := (tight_bundle_label_count ends label F a b c q
      hab hac hbc hLoop hVertices l hq hT).1
    omega
  have hRight (l : L) (hl : l = s ∨ l = t) :
      ((parallelBundle ends F a b).filter (fun e => label a e ≠ u ∧ label a e ≠ v)).card <
        ((parallelBundle ends F a b).filter (fun e => label b e = l)).card := by
    obtain ⟨q,hq,hT⟩ := (hMb l).mp hl
    have hCount := (tight_bundle_label_count ends label F b a c q
      hab.symm hbc hac hLoop hVertices' l hq.symm hT).1
    rw [parallelBundle_comm ends F b a] at hCount
    omega
  obtain ⟨e,he,f,hf,heu,hfv,hM⟩ := exists_label_pair_covering_two_each_of_card
    (parallelBundle ends F a b) (label a) (label b) u v s t hLeft hRight
  have hdA : label a e ≠ label a f := by simpa [heu,hfv] using huv
  have hdB : label b e ≠ label b f := by
    rcases hM with h | h
    · simpa [h.1,h.2] using hst
    · simpa [h.1,h.2] using hst.symm
  apply removable_digon_of_tight_label_coverage ends label F a b c hab hac hbc hOrder
    hLoop hVertices hEven hAdm hA hB e f he hf hdA hdB
  · intro q l hq hT
    rcases (hMa l).mpr ⟨q,hq,hT⟩ with h | h
    · exact Or.inl (heu.trans h.symm)
    · exact Or.inr (hfv.trans h.symm)
  · intro q l hq hT
    rcases (hMb l).mpr ⟨q,hq,hT⟩ with h | h
    · exact hM.elim (fun h' => Or.inl (h'.1.trans h.symm)) (fun h' => Or.inr (h'.2.trans h.symm))
    · exact hM.elim (fun h' => Or.inr (h'.2.trans h.symm)) (fun h' => Or.inl (h'.1.trans h.symm))

/-- If two labels are required at the first endpoint and at most one
at the second, the marked rows contain a removable digon. -/
theorem exists_removable_digon_of_two_tight_labels_one_side {Q : Type*}
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hA : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (hB : (parallelBundle ends F b c).card < (parallelBundle ends F a b).card)
    (u v w : L) (huv : u ≠ v)
    (hMa : ∀ l, (l = u ∨ l = v) ↔ ∃ q, (q = a ∨ q = b) ∧
      2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card)
    (hMb : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card →
      l = w) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  let B := parallelBundle ends F a b
  let P (e : E) := label a e = u ∨ label a e = v
  have hVertices' (x : Q) : x = b ∨ x = a ∨ x = c := by
    rcases hVertices x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨qu,hqu,hu⟩ := (hMa u).mp (Or.inl rfl)
  obtain ⟨qv,hqv,hv⟩ := (hMa v).mp (Or.inr rfl)
  have hLoss := (two_tight_bundle_labels_complement ends label F a b c qu qv
    hab hac hbc hLoop hVertices u v huv hqu hqv hu hv).1
  have hCompl : (B.filter (fun e => ¬ P e)).card =
      (B.filter (fun e => label a e ≠ u ∧ label a e ≠ v)).card := by
    apply congrArg Finset.card
    ext e
    rw [mem_filter,mem_filter]
    unfold P
    tauto
  have hPart := card_filter_add_card_filter_not (s := B) P
  rw [hCompl] at hPart
  dsimp only [B] at hPart
  have hOccurs (l : L) (hl : l = u ∨ l = v) : ∃ e ∈ B, label a e = l := by
    obtain ⟨q,hq,hT⟩ := (hMa l).mp hl
    have hCount := (tight_bundle_label_count ends label F a b c q
      hab hac hbc hLoop hVertices l hq hT).1
    obtain ⟨e,he⟩ := card_pos.mp (by omega :
      0 < ((parallelBundle ends F a b).filter (fun e => label a e = l)).card)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hInside : ∃ r, (∃ e ∈ B, P e ∧ label b e = r) ∧
      ∀ q l, q = a ∨ q = b →
        2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card →
        l = r := by
    by_cases h : ∃ q, (q = a ∨ q = b) ∧
        2 * (classCutCopies ends label F {q} b w).card = (crossingCopies ends F {q}).card
    · obtain ⟨q,hq,ht⟩ := h
      refine ⟨w,?_,hMb⟩
      have hCount := (tight_bundle_label_count ends label F b a c q hab.symm hbc hac
        hLoop hVertices' w hq.symm ht).1
      rw [parallelBundle_comm ends F b a] at hCount
      by_contra! hn
      have hSub : B.filter (fun e => label b e = w) ⊆ B.filter (fun e => ¬P e) := by
        intro e he
        obtain ⟨hE,hL⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hE,fun hp => hn e hE hp hL⟩
      have hLe := card_le_card hSub
      rw [hCompl] at hLe
      dsimp only [B] at hLe
      omega
    · obtain ⟨e,he,hu⟩ := hOccurs u (Or.inl rfl)
      refine ⟨label b e,⟨e,he,Or.inl hu,rfl⟩,?_⟩
      intro q l hq ht
      have hEq := hMb q l hq ht
      exact (h ⟨q,hq,hEq ▸ ht⟩).elim
  obtain ⟨r,hr,hCover⟩ := hInside
  have hOutside : ∃ e ∈ B, P e ∧ label b e ≠ r := by
    by_contra! hn
    have hSub : B.filter P ⊆ B.filter (fun e => label b e = r) := by
      intro e he
      obtain ⟨hE,hP⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hE,hn e hE hP⟩
    have hLe := card_le_card hSub
    dsimp only [B] at hLe
    have hCap := bundle_label_degree_bound ends label F b a c hab.symm hbc hac
      hLoop hVertices' hAdm r
    rw [parallelBundle_comm ends F b a] at hCap
    omega
  obtain ⟨e,he,f,hf,heu,hfv,hd,hR⟩ :=
    exists_label_pair_covering_two_left_one_right B (label a) (label b) u v r
      (hOccurs u (Or.inl rfl)) (hOccurs v (Or.inr rfl)) hr hOutside
  have hdA : label a e ≠ label a f := by simpa [heu,hfv] using huv
  apply removable_digon_of_tight_label_coverage ends label F a b c hab hac hbc hOrder
    hLoop hVertices hEven hAdm hA hB e f he hf hdA hd
  · intro q l hq hT
    rcases (hMa l).mpr ⟨q,hq,hT⟩ with h | h
    · exact Or.inl (heu.trans h.symm)
    · exact Or.inr (hfv.trans h.symm)
  · intro q l hq hT
    rw [hCover q l hq hT]
    exact hR

/-- For three vertices, a unique largest parallel bundle always
contains a compatible digon whose removal preserves cut admissibility. -/
theorem exists_removable_digon_of_unique_largest_bundle {Q : Type*}
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hA : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (hB : (parallelBundle ends F b c).card < (parallelBundle ends F a b).card) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hVertices' (x : Q) : x = b ∨ x = a ∨ x = c := by
    rcases hVertices x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hA' := hA
  have hB' := hB
  rw [← parallelBundle_comm ends F b a] at hA' hB'
  have ha := tight_bundle_labels_are_single_or_pair ends label F a b c
    hab hac hbc hLoop hVertices hA
  have hb := tight_bundle_labels_are_single_or_pair ends label F b a c
    hab.symm hbc hac hLoop hVertices' hB'
  dsimp only at ha hb
  rcases ha with ⟨u,hu⟩ | ⟨u,v,huv,hM⟩
  · rcases hb with ⟨s,hs⟩ | ⟨s,t,hst,hN⟩
    · exact exists_removable_digon_of_larger_bundle ends label F a b c hab hac hbc hOrder
        hLoop hVertices hEven hAdm hA hB u s (fun q l hq ht => hu l ⟨q,hq,ht⟩)
        (fun q l hq ht => hs l ⟨q,hq.symm,ht⟩)
    · rw [← parallelBundle_comm ends F b a]
      exact exists_removable_digon_of_two_tight_labels_one_side ends label F b a c
        hab.symm hbc hac hOrder hLoop hVertices' hEven hAdm hB' hA' s t u hst hN
        (fun q l hq ht => hu l ⟨q,hq.symm,ht⟩)
  · rcases hb with ⟨s,hs⟩ | ⟨s,t,hst,hN⟩
    · exact exists_removable_digon_of_two_tight_labels_one_side ends label F a b c
        hab hac hbc hOrder hLoop hVertices hEven hAdm hA hB u v s huv hM
        (fun q l hq ht => hs l ⟨q,hq.symm,ht⟩)
    · apply exists_removable_digon_of_two_tight_labels_each ends label F a b c
        hab hac hbc hOrder hLoop hVertices hEven hAdm hA hB u v s t huv hst hM
      intro l
      rw [hN l]
      exact ⟨fun ⟨q,hq,ht⟩ => ⟨q,hq.symm,ht⟩,fun ⟨q,hq,ht⟩ => ⟨q,hq.symm,ht⟩⟩

end OverfullWork.ChenShan
