module

public import OverfullWork.ChenShanThreePartCuts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E Q L R : Type*}

theorem exists_label_pair_covering
    (B : Finset E) (left : E → L) (right : E → R) (l : L) (r : R)
    (hL : ∃ e ∈ B, ∃ f ∈ B, left e ≠ left f)
    (hR : ∃ e ∈ B, ∃ f ∈ B, right e ≠ right f)
    (hl : ∃ e ∈ B, left e = l) (hr : ∃ e ∈ B, right e = r) :
    ∃ e ∈ B, ∃ f ∈ B, left e ≠ left f ∧ right e ≠ right f ∧
      (left e = l ∨ left f = l) ∧ (right e = r ∨ right f = r) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hL
  obtain ⟨u,hu,v,hv,huv⟩ := hR
  have hPair : ∃ a ∈ B, ∃ b ∈ B, left a ≠ left b ∧ right a ≠ right b := by
    by_cases h : right x = right y
    · have hz : ∃ z ∈ B, right z ≠ right x := by
        by_cases hh : right u = right x
        · exact ⟨v,hv,fun h => huv (hh.trans h.symm)⟩
        · exact ⟨u,hu,hh⟩
      obtain ⟨z,hz,hRz⟩ := hz
      by_cases hLz : left z = left x
      · exact ⟨z,hz,y,hy,fun hh => hxy (hLz.symm.trans hh),fun hh => hRz (hh.trans h.symm)⟩
      · exact ⟨z,hz,x,hx,hLz,hRz⟩
    · exact ⟨x,hx,y,hy,hxy,h⟩
  obtain ⟨a,ha,b,hb,habL,habR⟩ := hPair
  obtain ⟨p,hp,hlp⟩ := hl
  have hLeft : ∃ a ∈ B, ∃ b ∈ B, left a = l ∧ left a ≠ left b ∧ right a ≠ right b := by
    by_cases hla : left a = l
    · exact ⟨a,ha,b,hb,hla,habL,habR⟩
    by_cases hlb : left b = l
    · exact ⟨b,hb,a,ha,hlb,habL.symm,habR.symm⟩
    by_cases hpa : right p = right a
    · exact ⟨p,hp,b,hb,hlp,fun h => hlb (h.symm.trans hlp),fun h => habR (hpa.symm.trans h)⟩
    · exact ⟨p,hp,a,ha,hlp,fun h => hla (h.symm.trans hlp),hpa⟩
  obtain ⟨d,hd,e,he,hld,hdeL,hdeR⟩ := hLeft
  obtain ⟨z,hz,hrz⟩ := hr
  by_cases h : right d = r ∨ right e = r
  · exact ⟨d,hd,e,he,hdeL,hdeR,Or.inl hld,h⟩
  by_cases hzd : left z = left d
  · exact ⟨z,hz,e,he,fun h => hdeL (hzd.symm.trans h),fun h' => h (Or.inr (h'.symm.trans hrz)),
      Or.inl (hzd.trans hld),Or.inl hrz⟩
  · exact ⟨d,hd,z,hz,(fun h => hzd h.symm),fun h' => h (Or.inl (h'.trans hrz)),Or.inl hld,Or.inr hrz⟩

/-- The copies with a given unordered pair of endpoints. -/
noncomputable def parallelBundle (ends : E → Q × Q) (F : Finset E) (a b : Q) : Finset E :=
  F.filter (fun e => ends e = (a,b) ∨ ends e = (b,a))

theorem mem_parallelBundle (ends : E → Q × Q) (F : Finset E) (a b : Q) (e : E) :
    e ∈ parallelBundle ends F a b ↔ e ∈ F ∧ (ends e = (a,b) ∨ ends e = (b,a)) :=
  mem_filter

theorem bundle_incident (ends : E → Q × Q) (F : Finset E) (a b : Q) (e : E)
    (he : e ∈ parallelBundle ends F a b) (v : Q) :
    Incident ends e v ↔ a = v ∨ b = v := by
  rcases ((mem_parallelBundle ends F a b e).mp he).2 with h | h <;> simp [Incident,h,or_comm]

private theorem bundle_star (ends : E → Q × Q) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) :
    crossingCopies ends F {a} = parallelBundle ends F a b ∪ parallelBundle ends F a c := by
  rw [crossingCopies_singleton_eq_incident ends F a hLoop]
  ext e
  rw [mem_union,mem_parallelBundle,mem_parallelBundle,quotientIncidences,mem_filter]
  have h₁ := hVertices (ends e).1
  have h₂ := hVertices (ends e).2
  by_cases he : e ∈ F
  · have hne := hLoop e he
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
      simp [he,Incident,h₁,h₂,Prod.ext_iff,hab,hab.symm,hac,hac.symm,hbc,hbc.symm] at *
  · simp [he]

theorem bundle_star_card (ends : E → Q × Q) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) :
    (crossingCopies ends F {a}).card =
      (parallelBundle ends F a b).card + (parallelBundle ends F a c).card := by
  rw [bundle_star ends F a b c hab hac hbc hLoop hVertices]
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro e he hf
  have hb := (bundle_incident ends F a b e he b).mpr (Or.inr rfl)
  rcases (bundle_incident ends F a c e hf b).mp hb with h | h
  · exact hab h
  · exact hbc h.symm

private theorem classCutCopies_subset_star_bundle (ends : E → Q × Q) (label : Q → E → L)
    (F : Finset E) (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (l : L) :
    classCutCopies ends label F {a} c l ⊆ parallelBundle ends F a c := by
  intro e he
  unfold classCutCopies quotientIncidences at he
  obtain ⟨he, _⟩ := mem_filter.mp he
  obtain ⟨he,hc⟩ := mem_filter.mp he
  rw [bundle_star ends F a b c hab hac hbc hLoop hVertices] at he
  rcases mem_union.mp he with h | h
  · exact (((bundle_incident ends F a b e h c).mp hc).elim hac hbc).elim
  · exact h

theorem parallelBundle_comm (ends : E → Q × Q) (F : Finset E) (a b : Q) :
    parallelBundle ends F a b = parallelBundle ends F b a := by
  ext e
  simp only [mem_parallelBundle,or_comm]

/-- A strictly largest bundle prevents a tight class at the third
vertex on the cut at either end of the bundle. -/
theorem classCutCopies_third_strict_of_larger_bundle (ends : E → Q × Q)
    (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hLarge : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card) (l : L) :
    2 * (classCutCopies ends label F {a} c l).card < (crossingCopies ends F {a}).card := by
  have h := card_le_card (classCutCopies_subset_star_bundle ends label F a b c
    hab hac hbc hLoop hVertices l)
  rw [bundle_star_card ends F a b c hab hac hbc hLoop hVertices]
  omega

private theorem exists_distinct_labels_of_larger_bundle (ends : E → Q × Q)
    (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hLarge : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ e ∈ parallelBundle ends F a b, ∃ f ∈ parallelBundle ends F a b, label a e ≠ label a f := by
  by_contra! h
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (parallelBundle ends F a b).card)
  have hSub : parallelBundle ends F a b ⊆ classCutCopies ends label F {a} a (label a e) := by
    intro f hf
    unfold classCutCopies quotientIncidences
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,h f hf e he⟩
    · rw [bundle_star ends F a b c hab hac hbc hLoop hVertices]
      exact mem_union_left _ hf
    · exact (bundle_incident ends F a b f hf a).mpr (Or.inl rfl)
  have hb := card_le_card hSub
  have ha := hAdm {a} a (label a e)
  rw [bundle_star_card ends F a b c hab hac hbc hLoop hVertices] at ha
  omega

private theorem parallel_pair_is_compatible_circuit
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b : Q) (e f : E)
    (hab : a ≠ b) (he : e ∈ parallelBundle ends F a b) (hf : f ∈ parallelBundle ends F a b)
    (hA : label a e ≠ label a f) (hB : label b e ≠ label b f) :
    IsQuotientCircuit ends {e,f} ∧ RespectsIncidenceClasses ends label {e,f} := by
  have hne : e ≠ f := fun h => hA (congrArg (label a) h)
  have hMembership (x : E) (hx : x ∈ ({e,f} : Finset E)) :
      x ∈ parallelBundle ends F a b := by
    rcases mem_insert.mp hx with rfl | h
    · exact he
    · rw [mem_singleton.mp h]
      exact hf
  have hType (v : Q) (hv : (quotientIncidences ends {e,f} v).Nonempty) : a = v ∨ b = v := by
    obtain ⟨x,hx⟩ := hv
    exact (bundle_incident ends F a b x (hMembership x (mem_filter.mp hx).1) v).mp
      (mem_filter.mp hx).2
  constructor
  · refine ⟨⟨e,mem_insert_self _ _⟩,?_,?_⟩
    · intro v hv
      have h : quotientIncidences ends {e,f} v = {e,f} :=
        filter_eq_self.mpr (fun x hx =>
          (bundle_incident ends F a b x (hMembership x hx) v).mpr (hType v hv))
      rw [h,card_pair hne]
    · intro v w hv hw
      have ha : (quotientCopySupport ends {e,f}).Adj a b := by
        rw [quotientCopySupport,fromEdgeSet_adj]
        refine ⟨⟨e,mem_insert_self _ _,?_⟩,hab⟩
        rcases ((mem_parallelBundle ends F a b e).mp he).2 with h | h
        · rw [h]
        · rw [h,Sym2.eq_swap]
      rcases hType v hv with rfl | rfl <;> rcases hType w hw with rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact ha.reachable
      · exact ha.symm.reachable
      · exact SimpleGraph.Reachable.rfl
  · intro v x y hx hy hEq
    obtain ⟨hxC,hxV⟩ := mem_filter.mp hx
    obtain ⟨hyC,_⟩ := mem_filter.mp hy
    have hv := (bundle_incident ends F a b x (hMembership _ hxC) v).mp hxV
    have hDiff : label v e ≠ label v f := by
      rcases hv with rfl | rfl
      · exact hA
      · exact hB
    simp only [mem_insert,mem_singleton] at hxC hyC
    rcases hxC with rfl | rfl <;> rcases hyC with rfl | rfl
    · rfl
    · exact (hDiff hEq).elim
    · exact (hDiff hEq.symm).elim
    · rfl

private theorem parallel_member_in_class_cut
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b : Q) (e : E)
    (he : e ∈ parallelBundle ends F a b) (D : Finset E) (heD : e ∈ D)
    (hab : a ≠ b) (q v : Q) (hq : q = a ∨ q = b) (hv : a = v ∨ b = v)
    (l : L) (hl : label v e = l) :
    e ∈ classCutCopies ends label D {q} v l := by
  unfold classCutCopies quotientIncidences crossingCopies
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heD,?_⟩,
    (bundle_incident ends F a b e he v).mpr hv⟩,hl⟩
  rcases ((mem_parallelBundle ends F a b e).mp he).2 with h | h <;>
    rcases hq with rfl | rfl <;> simp [CopyCrosses,h,hab,hab.symm]

private theorem tight_label_occurs_in_larger_bundle
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c q : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hA : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (l : L) (hq : q = a ∨ q = b)
    (hT : 2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card) :
    ∃ e ∈ parallelBundle ends F a b, label a e = l := by
  rcases hq with h | h
  · subst q
    by_contra! hn
    have hs : classCutCopies ends label F {a} a l ⊆ parallelBundle ends F a c := by
      intro e he
      unfold classCutCopies quotientIncidences at he
      obtain ⟨he,hl⟩ := mem_filter.mp he
      have hCross := (mem_filter.mp he).1
      rw [bundle_star ends F a b c hab hac hbc hLoop hVertices] at hCross
      exact (mem_union.mp hCross).elim (fun h => (hn e h hl).elim) id
    have hc := card_le_card hs
    rw [bundle_star_card ends F a b c hab hac hbc hLoop hVertices] at hT
    omega
  · subst q
    have hv (x : Q) : x = b ∨ x = c ∨ x = a := by
      rcases hVertices x with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hs := classCutCopies_subset_star_bundle ends label F b c a hbc hab.symm hac.symm
      hLoop hv l
    rw [parallelBundle_comm ends F b a] at hs
    have hPos : 0 < (classCutCopies ends label F {b} a l).card := by
      rw [bundle_star_card ends F b c a hbc hab.symm hac.symm hLoop hv,
        parallelBundle_comm ends F b a] at hT
      omega
    obtain ⟨e,he⟩ := card_pos.mp hPos
    exact ⟨e,hs he,(mem_filter.mp he).2⟩

/-- A compatible pair is removable when it covers the tight labels
at its endpoints and the relevant cuts have no tight third-vertex class. -/
theorem removable_digon_of_tight_label_coverage_of_third_strict
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hThird : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} c l).card < (crossingCopies ends F {q}).card)
    (e f : E) (he : e ∈ parallelBundle ends F a b) (hf : f ∈ parallelBundle ends F a b)
    (hea : label a e ≠ label a f) (heb : label b e ≠ label b f)
    (ha : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card →
      label a e = l ∨ label a f = l)
    (hb : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card →
      label b e = l ∨ label b f = l) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hC := parallel_pair_is_compatible_circuit ends label F a b e f hab he hf hea heb
  have hSub : ({e,f} : Finset E) ⊆ parallelBundle ends F a b := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he
    · exact hf
  have hSF : ({e,f} : Finset E) ⊆ F := fun x hx =>
    ((mem_parallelBundle ends F a b x).mp (hSub hx)).1
  refine ⟨{e,f},hSub,card_pair (fun h => hea (congrArg (label a) h)),hC.1,hC.2,?_⟩
  apply (cutAdmissible_sdiff_circuit_iff_of_order_le_three ends label F {e,f} hOrder hLoop
    hSF hC.1 hEven hAdm).mpr
  intro q v l hNe hT
  have hq : q = a ∨ q = b := by
    obtain ⟨x,hx⟩ := hNe
    have hi := (mem_filter.mp hx).2
    have hInc : Incident ends x q := by
      simp only [CopyCrosses,mem_singleton] at hi
      exact hi.imp And.left And.left
    exact ((bundle_incident ends F a b x (hSub (mem_filter.mp hx).1) q).mp hInc).imp
      Eq.symm Eq.symm
  rcases hVertices v with hv | hv | hv
  · subst v
    rcases ha q l hq hT with hs | hs
    · exact ⟨e,parallel_member_in_class_cut ends label F a b e he _ (mem_insert_self _ _)
        hab q a hq (Or.inl rfl) l hs⟩
    · exact ⟨f,parallel_member_in_class_cut ends label F a b f hf _ (mem_insert_of_mem (mem_singleton_self _))
        hab q a hq (Or.inl rfl) l hs⟩
  · subst v
    rcases hb q l hq hT with hs | hs
    · exact ⟨e,parallel_member_in_class_cut ends label F a b e he _ (mem_insert_self _ _)
        hab q b hq (Or.inr rfl) l hs⟩
    · exact ⟨f,parallel_member_in_class_cut ends label F a b f hf _ (mem_insert_of_mem (mem_singleton_self _))
        hab q b hq (Or.inr rfl) l hs⟩
  · subst v
    exact ((hThird q l hq).ne hT).elim

/-- A compatible pair in the strictly largest bundle is removable
once it covers the tight incidence labels at both ends. -/
theorem removable_digon_of_tight_label_coverage
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hA : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (hB : (parallelBundle ends F b c).card < (parallelBundle ends F a b).card)
    (e f : E) (he : e ∈ parallelBundle ends F a b) (hf : f ∈ parallelBundle ends F a b)
    (hea : label a e ≠ label a f) (heb : label b e ≠ label b f)
    (ha : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card →
      label a e = l ∨ label a f = l)
    (hb : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card →
      label b e = l ∨ label b f = l) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hVertices' (x : Q) : x = b ∨ x = a ∨ x = c := by
    rcases hVertices x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hB' : (parallelBundle ends F b c).card < (parallelBundle ends F b a).card := by
    rwa [parallelBundle_comm ends F b a]
  apply removable_digon_of_tight_label_coverage_of_third_strict ends label F a b c
    hab hOrder hLoop hVertices hEven hAdm _ e f he hf hea heb ha hb
  intro q l hq
  rcases hq with h | h
  · subst q
    exact classCutCopies_third_strict_of_larger_bundle ends label F a b c
      hab hac hbc hLoop hVertices hA l
  · subst q
    exact classCutCopies_third_strict_of_larger_bundle ends label F b a c
      hab.symm hbc hac hLoop hVertices' hB' l

set_option maxHeartbeats 400000 in
/-- In the strictly largest bundle, a removable compatible digon
exists when the tight classes on the two relevant cuts specify at most
one label at each endpoint. -/
theorem exists_removable_digon_of_larger_bundle
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hA : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card)
    (hB : (parallelBundle ends F b c).card < (parallelBundle ends F a b).card)
    (la lb : L)
    (hTa : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card →
      l = la)
    (hTb : ∀ q l, q = a ∨ q = b →
      2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card →
      l = lb) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hVertices' (x : Q) : x = b ∨ x = a ∨ x = c := by
    rcases hVertices x with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hx := exists_distinct_labels_of_larger_bundle ends label F a b c
    hab hac hbc hLoop hVertices hA hAdm
  have hB' : (parallelBundle ends F b c).card < (parallelBundle ends F b a).card := by
    rwa [parallelBundle_comm ends F b a]
  have hy := exists_distinct_labels_of_larger_bundle ends label F b a c
    hab.symm hbc hac hLoop hVertices' hB' hAdm
  rw [parallelBundle_comm ends F b a] at hy
  obtain ⟨x,hxB⟩ := card_pos.mp (by omega : 0 < (parallelBundle ends F a b).card)
  have chooseLabel (v : Q) (base : L)
      (hOccurs : ∀ q l, q = a ∨ q = b →
        2 * (classCutCopies ends label F {q} v l).card = (crossingCopies ends F {q}).card →
        ∃ e ∈ parallelBundle ends F a b, label v e = l)
      (hOne : ∀ q l, q = a ∨ q = b →
        2 * (classCutCopies ends label F {q} v l).card = (crossingCopies ends F {q}).card →
        l = base) :
      ∃ mark, (∃ e ∈ parallelBundle ends F a b, label v e = mark) ∧
        ∀ q l, q = a ∨ q = b →
          2 * (classCutCopies ends label F {q} v l).card = (crossingCopies ends F {q}).card →
          l = mark := by
    by_cases ht : ∃ q l, (q = a ∨ q = b) ∧
        2 * (classCutCopies ends label F {q} v l).card = (crossingCopies ends F {q}).card
    · obtain ⟨q,l,hq,ht⟩ := ht
      exact ⟨l,hOccurs q l hq ht,fun q' l' hq' ht' => (hOne q' l' hq' ht').trans
        (hOne q l hq ht).symm⟩
    · exact ⟨label v x,⟨x,hxB,rfl⟩,fun q l hq h => (ht ⟨q,l,hq,h⟩).elim⟩
  obtain ⟨ma,hma,ha⟩ := chooseLabel a la (fun q l hq ht =>
    tight_label_occurs_in_larger_bundle ends label F a b c q hab hac hbc hLoop hVertices hA l hq ht)
    hTa
  obtain ⟨mb,hmb,hb⟩ := chooseLabel b lb (fun q l hq ht => by
    rw [← parallelBundle_comm ends F b a]
    exact tight_label_occurs_in_larger_bundle ends label F b a c q
      hab.symm hbc hac hLoop hVertices' hB' l hq.symm ht) hTb
  obtain ⟨e,he,f,hf,hea,heb,hsa,hsb⟩ :=
    exists_label_pair_covering (parallelBundle ends F a b) (label a) (label b) ma mb hx hy hma hmb
  apply removable_digon_of_tight_label_coverage ends label F a b c hab hac hbc hOrder
    hLoop hVertices hEven hAdm hA hB e f he hf hea heb
  · intro q l hq ht
    rw [ha q l hq ht]
    exact hsa
  · intro q l hq ht
    rw [hb q l hq ht]
    exact hsb

theorem bundle_class_at_own_cut_card
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (l : L) :
    (classCutCopies ends label F {a} a l).card =
      ((parallelBundle ends F a b).filter (fun e => label a e = l)).card +
      ((parallelBundle ends F a c).filter (fun e => label a e = l)).card := by
  have he : classCutCopies ends label F {a} a l =
      (parallelBundle ends F a b).filter (fun e => label a e = l) ∪
      (parallelBundle ends F a c).filter (fun e => label a e = l) := by
    ext e
    unfold classCutCopies quotientIncidences
    rw [mem_filter,mem_filter,mem_union,mem_filter,mem_filter,
      bundle_star ends F a b c hab hac hbc hLoop hVertices,mem_union]
    constructor
    · rintro ⟨⟨h | h,_⟩,hl⟩
      · exact Or.inl ⟨h,hl⟩
      · exact Or.inr ⟨h,hl⟩
    · rintro (⟨h,hl⟩ | ⟨h,hl⟩)
      · exact ⟨⟨Or.inl h,(bundle_incident ends F a b e h a).mpr (Or.inl rfl)⟩,hl⟩
      · exact ⟨⟨Or.inr h,(bundle_incident ends F a c e h a).mpr (Or.inl rfl)⟩,hl⟩
  rw [he]
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro e he hf
  have ha := (mem_filter.mp he).1
  have hc := (mem_filter.mp hf).1
  have hi := (bundle_incident ends F a b e ha b).mpr (Or.inr rfl)
  rcases (bundle_incident ends F a c e hc b).mp hi with h | h
  · exact hab h
  · exact hbc h.symm

theorem bundle_class_at_opposite_cut_card
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (l : L) :
    (classCutCopies ends label F {b} a l).card =
      ((parallelBundle ends F a b).filter (fun e => label a e = l)).card := by
  have hVertices' (x : Q) : x = b ∨ x = c ∨ x = a := by
    rcases hVertices x with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hSub := classCutCopies_subset_star_bundle ends label F b c a hbc hab.symm hac.symm
    hLoop hVertices' l
  rw [parallelBundle_comm ends F b a] at hSub
  apply congrArg Finset.card
  ext e
  constructor
  · intro he
    exact mem_filter.mpr ⟨hSub he,(mem_filter.mp he).2⟩
  · intro he
    exact parallel_member_in_class_cut ends label F a b e (mem_filter.mp he).1 F
      ((mem_parallelBundle ends F a b e).mp (mem_filter.mp he).1).1
      hab b a (Or.inr rfl) (Or.inl rfl) l (mem_filter.mp he).2

/-- Translate a label saturated on either endpoint cut to its
multiplicity within the chosen bundle. The stronger equality applies
when the opposite endpoint cut is saturated. -/
theorem tight_bundle_label_count
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c q : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (l : L) (hq : q = a ∨ q = b)
    (hT : 2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card) :
    (parallelBundle ends F a b).card ≤
      2 * ((parallelBundle ends F a b).filter (fun e => label a e = l)).card +
        (parallelBundle ends F a c).card ∧
    (q = b → 2 * ((parallelBundle ends F a b).filter (fun e => label a e = l)).card =
      (parallelBundle ends F a b).card + (parallelBundle ends F b c).card) := by
  rcases hq with h | h
  · subst q
    rw [bundle_class_at_own_cut_card ends label F a b c hab hac hbc hLoop hVertices,
      bundle_star_card ends F a b c hab hac hbc hLoop hVertices] at hT
    have hs := card_le_card (filter_subset (fun e => label a e = l) (parallelBundle ends F a c))
    exact ⟨by omega,fun h => (hab h).elim⟩
  · subst q
    have hv (x : Q) : x = b ∨ x = a ∨ x = c := by
      rcases hVertices x with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [bundle_class_at_opposite_cut_card ends label F a b c hab hac hbc hLoop hVertices,
      bundle_star_card ends F b a c hab.symm hbc hac hLoop hv,
      parallelBundle_comm ends F b a] at hT
    exact ⟨by omega,fun _ => hT⟩

/-- Admissibility at a bundle endpoint bounds each label fiber by half
the full degree there. -/
theorem bundle_label_degree_bound
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hAdm : CutAdmissible ends label F) (l : L) :
    2 * ((parallelBundle ends F a b).filter (fun e => label a e = l)).card ≤
      (parallelBundle ends F a b).card + (parallelBundle ends F a c).card := by
  have h := hAdm {a} a l
  rw [bundle_class_at_own_cut_card ends label F a b c hab hac hbc hLoop hVertices,
    bundle_star_card ends F a b c hab hac hbc hLoop hVertices] at h
  omega

theorem card_label_pair_partition (B : Finset E) (f : E → L)
    (u v : L) (hne : u ≠ v) :
    (B.filter (fun e => f e = u)).card + (B.filter (fun e => f e = v)).card +
      (B.filter (fun e => f e ≠ u ∧ f e ≠ v)).card = B.card := by
  have hDis : Disjoint (B.filter (fun e => f e = u)) (B.filter (fun e => f e = v)) := by
    rw [Finset.disjoint_left]
    intro e hu hv
    exact hne ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  rw [← card_union_of_disjoint hDis]
  have hUnion : B.filter (fun e => f e = u) ∪ B.filter (fun e => f e = v) =
      B.filter (fun e => f e = u ∨ f e = v) := by
    ext e
    rw [mem_union,mem_filter,mem_filter,mem_filter]
    tauto
  rw [hUnion]
  have he : B.filter (fun e => f e ≠ u ∧ f e ≠ v) =
      B.filter (fun e => ¬(f e = u ∨ f e = v)) := by
    ext e
    rw [mem_filter,mem_filter]
    tauto
  rw [he,card_filter_add_card_filter_not]

/-- The copies outside two distinct tight labels at one endpoint are
bounded by half the positive difference of the other two bundle sizes.
When both labels are tight on the same cut they exhaust the bundle. -/
theorem two_tight_bundle_labels_complement
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c q r : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (u v : L) (huv : u ≠ v) (hq : q = a ∨ q = b) (hr : r = a ∨ r = b)
    (hu : 2 * (classCutCopies ends label F {q} a u).card = (crossingCopies ends F {q}).card)
    (hv : 2 * (classCutCopies ends label F {r} a v).card = (crossingCopies ends F {r}).card) :
    2 * ((parallelBundle ends F a b).filter (fun e => label a e ≠ u ∧ label a e ≠ v)).card ≤
      (parallelBundle ends F a c).card - (parallelBundle ends F b c).card ∧
    (q = r → ((parallelBundle ends F a b).filter (fun e => label a e ≠ u ∧ label a e ≠ v)).card = 0) := by
  have hAB := card_label_pair_partition (parallelBundle ends F a b) (label a) u v huv
  have hAC := card_label_pair_partition (parallelBundle ends F a c) (label a) u v huv
  have hU := tight_bundle_label_count ends label F a b c q hab hac hbc hLoop hVertices u hq hu
  have hV := tight_bundle_label_count ends label F a b c r hab hac hbc hLoop hVertices v hr hv
  rcases hq with hq | hq <;> rcases hr with hr | hr
  · subst q
    subst r
    rw [bundle_class_at_own_cut_card ends label F a b c hab hac hbc hLoop hVertices,
      bundle_star_card ends F a b c hab hac hbc hLoop hVertices] at hu hv
    exact ⟨by omega,fun _ => by omega⟩
  · have h := hV.2 hr
    exact ⟨by omega,fun hh => (hab (hq.symm.trans (hh.trans hr))).elim⟩
  · have h := hU.2 hq
    exact ⟨by omega,fun hh => (hab (hr.symm.trans (hh.symm.trans hq))).elim⟩
  · have h₁ := hU.2 hq
    have h₂ := hV.2 hr
    exact ⟨by omega,fun _ => by omega⟩

/-- The tight classes requiring coverage at one endpoint describe at
most two labels. If three distinct labels were required, two would be
tight on the same cut and would exhaust the bundle, excluding the third. -/
theorem tight_bundle_labels_are_single_or_pair
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hLarge : (parallelBundle ends F a c).card < (parallelBundle ends F a b).card) :
    let Tight (l : L) := ∃ q, (q = a ∨ q = b) ∧
      2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card
    (∃ w, ∀ l, Tight l → l = w) ∨
      (∃ u v, u ≠ v ∧ ∀ l, (l = u ∨ l = v) ↔ Tight l) := by
  intro Tight
  have hSame (q : Q) (hq : q = a ∨ q = b) (u v : L) (huv : u ≠ v)
      (hu : 2 * (classCutCopies ends label F {q} a u).card = (crossingCopies ends F {q}).card)
      (hv : 2 * (classCutCopies ends label F {q} a v).card = (crossingCopies ends F {q}).card)
      (l : L) (hl : Tight l) : l = u ∨ l = v := by
    by_contra! hn
    obtain ⟨s,hs,hT⟩ := hl
    obtain ⟨e,he,hl⟩ := tight_label_occurs_in_larger_bundle ends label F a b c s
      hab hac hbc hLoop hVertices hLarge l hs hT
    have hPos : 0 < ((parallelBundle ends F a b).filter
        (fun e => label a e ≠ u ∧ label a e ≠ v)).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,by simpa [hl] using hn⟩⟩
    have hz := (two_tight_bundle_labels_complement ends label F a b c q q hab hac hbc
      hLoop hVertices u v huv hq hq hu hv).2 rfl
    omega
  by_cases h : ∃ u v, Tight u ∧ Tight v ∧ u ≠ v
  · obtain ⟨u,v,hu,hv,huv⟩ := h
    refine Or.inr ⟨u,v,huv,fun l => ⟨fun h => h.elim (fun h => h.symm ▸ hu)
      (fun h => h.symm ▸ hv),?_⟩⟩
    intro hl
    by_contra! hn
    obtain ⟨q,hq,hTu⟩ := hu
    obtain ⟨r,hr,hTv⟩ := hv
    obtain ⟨s,hs,hTl⟩ := hl
    by_cases hqr : q = r
    · subst r
      exact (hSame q hq u v huv hTu hTv l ⟨s,hs,hTl⟩).elim hn.1 hn.2
    · have hThree : s = q ∨ s = r := by grind
      rcases hThree with hEq | hEq
      · subst s
        have hv' := hSame q hq u l hn.1.symm hTu hTl v ⟨r,hr,hTv⟩
        exact hv'.elim (fun h => huv h.symm) (fun h => hn.2 h.symm)
      · subst s
        have hu' := hSame r hr v l hn.2.symm hTv hTl u ⟨q,hq,hTu⟩
        exact hu'.elim huv (fun h => hn.1 h.symm)
  · by_cases hu : ∃ u, Tight u
    · obtain ⟨u,hu⟩ := hu
      exact Or.inl ⟨u,fun l hl => by
        by_contra hn
        exact h ⟨l,u,hl,hu,hn⟩⟩
    · obtain ⟨e,_⟩ := card_pos.mp (by omega : 0 < (parallelBundle ends F a b).card)
      exact Or.inl ⟨label a e,fun l hl => (hu ⟨l,hl⟩).elim⟩

end OverfullWork.ChenShan
