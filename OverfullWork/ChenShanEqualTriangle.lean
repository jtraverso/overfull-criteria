module

public import OverfullWork.ChenShanTriangleMarkedPairs

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E Q L : Type*}

/-- If each label uses at most half of two equally sized families,
any fixed copy of the second family has a partner that hits every
label attaining the bound. -/
theorem exists_partner_covering_tight_labels
    (A B : Finset E) (f : E → L) (hSize : A.card = B.card)
    (hCap : ∀ l, (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card ≤ A.card)
    (y : E) (hy : y ∈ B) :
    ∃ x ∈ A, f x ≠ f y ∧
      ∀ l, (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card = A.card →
        f x = l ∨ f y = l := by
  let T (l : L) := (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card = A.card
  have hOne (l r : L) (hl : T l) (hr : T r) (hyL : f y ≠ l) (hyR : f y ≠ r) : l = r := by
    by_contra hn
    have hA := card_label_pair_partition A f l r hn
    have hB := card_label_pair_partition B f l r hn
    have hp : 0 < (B.filter (fun e => f e ≠ l ∧ f e ≠ r)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hyL,hyR⟩⟩
    unfold T at hl hr
    omega
  by_cases h : ∃ l, T l ∧ f y ≠ l
  · obtain ⟨l,hl,hyl⟩ := h
    have hLess : (B.filter (fun e => f e = l)).card < B.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro hEq
      have hMem : y ∈ B.filter (fun e => f e = l) := hEq.symm ▸ hy
      exact hyl (mem_filter.mp hMem).2
    have hPos : 0 < (A.filter (fun e => f e = l)).card := by
      unfold T at hl
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    obtain ⟨hx,heq⟩ := mem_filter.mp hx
    refine ⟨x,hx,fun hEq => hyl (hEq.symm.trans heq),?_⟩
    intro r hr
    by_cases hry : f y = r
    · exact Or.inr hry
    · exact Or.inl (heq.trans (hOne l r hl hr hyl hry))
  · have hNe : (A.filter (fun e => f e ≠ f y)).Nonempty := by
      by_contra hn
      have hAll : A.filter (fun e => f e = f y) = A := by
        apply filter_eq_self.mpr
        intro x hx
        by_contra hxy
        exact hn ⟨x,mem_filter.mpr ⟨hx,hxy⟩⟩
      have hc := hCap (f y)
      rw [hAll] at hc
      have hp : 0 < (B.filter (fun e => f e = f y)).card :=
        card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
      omega
    obtain ⟨x,hx⟩ := hNe
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,
      fun l hl => Or.inr (by by_contra hn; exact h ⟨l,hl,hn⟩)⟩

private theorem parallel_bundle_pair_ne (ends : E → Q × Q) (F : Finset E) (a b c : Q)
    (hbc : b ≠ c) (hab : a ≠ b) (e f : E)
    (he : e ∈ parallelBundle ends F a b) (hf : f ∈ parallelBundle ends F a c) : e ≠ f := by
  intro h
  subst f
  have hb := (bundle_incident ends F a b e he b).mpr (Or.inr rfl)
  exact ((bundle_incident ends F a c e hf b).mp hb).elim hab (fun h => hbc h.symm)

/-- Three selected copies of a triangle form a compatible circuit if their labels differ at each vertex. -/
theorem triangle_is_compatible_circuit
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e f g : E) (he : e ∈ parallelBundle ends F a b) (hf : f ∈ parallelBundle ends F a c)
    (hg : g ∈ parallelBundle ends F b c)
    (ha : label a e ≠ label a f) (hb : label b e ≠ label b g) (hc : label c f ≠ label c g) :
    IsQuotientCircuit ends {e,f,g} ∧ RespectsIncidenceClasses ends label {e,f,g} := by
  have hEf := parallel_bundle_pair_ne ends F a b c hbc hab e f he hf
  have hEg := parallel_bundle_pair_ne ends F b a c hac hab.symm e g
    (by rwa [parallelBundle_comm ends F b a]) hg
  have hFg := parallel_bundle_pair_ne ends F c a b hab hac.symm f g
    (by rwa [parallelBundle_comm ends F c a]) (by rwa [parallelBundle_comm ends F c b])
  have hVertices (v : Q) (hv : (quotientIncidences ends {e,f,g} v).Nonempty) :
      v = a ∨ v = b ∨ v = c := by
    obtain ⟨d,hd⟩ := hv
    obtain ⟨hD,hInc⟩ := mem_filter.mp hd
    simp only [mem_insert,mem_singleton] at hD
    rcases hD with hd | hd | hd
    · rw [hd] at hInc
      rcases (bundle_incident ends F a b e he v).mp hInc with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
    · rw [hd] at hInc
      rcases (bundle_incident ends F a c f hf v).mp hInc with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h.symm)
    · rw [hd] at hInc
      rcases (bundle_incident ends F b c g hg v).mp hInc with h | h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
  have hI (v : Q) (hv : (quotientIncidences ends {e,f,g} v).Nonempty) : v = a ∧ quotientIncidences ends {e,f,g} v = {e,f} ∨
      v = b ∧ quotientIncidences ends {e,f,g} v = {e,g} ∨
      v = c ∧ quotientIncidences ends {e,f,g} v = {f,g} := by
    have he' := bundle_incident ends F a b e he v
    have hf' := bundle_incident ends F a c f hf v
    have hg' := bundle_incident ends F b c g hg v
    rcases hVertices v hv with hv | hv | hv
    · refine Or.inl ⟨hv,?_⟩
      ext x
      rw [quotientIncidences,mem_filter]
      simp only [mem_insert,mem_singleton]
      subst v
      grind
    · refine Or.inr (Or.inl ⟨hv,?_⟩)
      ext x
      rw [quotientIncidences,mem_filter]
      simp only [mem_insert,mem_singleton]
      subst v
      grind
    · refine Or.inr (Or.inr ⟨hv,?_⟩)
      ext x
      rw [quotientIncidences,mem_filter]
      simp only [mem_insert,mem_singleton]
      subst v
      grind
  have hAdj (x y : Q) (d : E) (hd : d ∈ ({e,f,g} : Finset E))
      (hdf : d ∈ parallelBundle ends F x y) (hxy : x ≠ y) :
      (quotientCopySupport ends {e,f,g}).Adj x y := by
    rw [quotientCopySupport,fromEdgeSet_adj]
    refine ⟨⟨d,hd,?_⟩,hxy⟩
    rcases ((mem_parallelBundle ends F x y d).mp hdf).2 with h | h
    · rw [h]
    · rw [h,Sym2.eq_swap]
  constructor
  · refine ⟨⟨e,mem_insert_self _ _⟩,?_,?_⟩
    · intro x hx
      rcases hI x hx with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
      · rw [h,card_pair hEf]
      · rw [h,card_pair hEg]
      · rw [h,card_pair hFg]
    · intro x y hx hy
      have hab' := (hAdj a b e (by simp) he hab).reachable
      have hac' := (hAdj a c f (by simp) hf hac).reachable
      have hbc' := (hAdj b c g (by simp) hg hbc).reachable
      rcases hVertices x hx with hx | hx | hx <;> rcases hVertices y hy with hy | hy | hy <;>
        rw [hx,hy] <;>
        first | exact hab' | exact hac' | exact hbc' | exact hab'.symm |
          exact hac'.symm | exact hbc'.symm
  · intro x d d' hd hd' h
    have hinj (i j : E) (hi : d ∈ ({i,j} : Finset E)) (hj : d' ∈ ({i,j} : Finset E))
        (hne : label x i ≠ label x j) : d = d' := by
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    rcases hI x ⟨d,hd⟩ with ⟨hx,hI⟩ | ⟨hx,hI⟩ | ⟨hx,hI⟩ <;> rw [hI] at hd hd'
    · exact hinj e f hd hd' (hx.symm ▸ ha)
    · exact hinj e g hd hd' (hx.symm ▸ hb)
    · exact hinj f g hd hd' (hx.symm ▸ hc)

/-- A chosen triangle crosses each singleton cut at all parts it meets,
and a selected edge in that cut contributes to its labeled class. -/
private theorem candidate_class_hit
    (ends : E → Q × Q) (label : Q → E → L) (F D : Finset E) (a b : Q)
    (hab : a ≠ b) (e : E) (he : e ∈ parallelBundle ends F a b) (heD : e ∈ D)
    (q v : Q) (hq : q = a ∨ q = b) (hv : v = a ∨ v = b) (l : L) (hl : label v e = l) :
    (classCutCopies ends label D {q} v l).Nonempty := by
  refine ⟨e,?_⟩
  unfold classCutCopies quotientIncidences crossingCopies
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heD,?_⟩,
    (bundle_incident ends F a b e he v).mpr (hv.imp Eq.symm Eq.symm)⟩,hl⟩
  rcases ((mem_parallelBundle ends F a b e).mp he).2 with h | h <;>
    rcases hq with rfl | rfl <;> simp [CopyCrosses,h,hab,hab.symm]

private theorem exists_equal_bundle_partner
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (hAdm : CutAdmissible ends label F)
    (hSize : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (y : E) (hy : y ∈ parallelBundle ends F a c) :
    ∃ x ∈ parallelBundle ends F a b, label a x ≠ label a y ∧
      ∀ l, 2 * (classCutCopies ends label F {a} a l).card = (crossingCopies ends F {a}).card →
        label a x = l ∨ label a y = l := by
  have hCut := bundle_star_card ends F a b c hab hac hbc hLoop hVertices
  have hClass (l : L) := bundle_class_at_own_cut_card ends label F a b c
    hab hac hbc hLoop hVertices l
  have hCap (l : L) :
      ((parallelBundle ends F a b).filter (fun e => label a e = l)).card +
        ((parallelBundle ends F a c).filter (fun e => label a e = l)).card ≤
          (parallelBundle ends F a b).card := by
    have h := hAdm {a} a l
    rw [hCut,hClass] at h
    omega
  obtain ⟨x,hx,hNe,hHit⟩ := exists_partner_covering_tight_labels _ _ (label a) hSize hCap y hy
  refine ⟨x,hx,hNe,?_⟩
  intro l hT
  rw [hCut,hClass] at hT
  exact hHit l (by omega)

private theorem equal_bundle_opposite_tight_label
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = b ∨ x = a ∨ x = c)
    (hSize : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (l : L)
    (hT : 2 * (classCutCopies ends label F {a} b l).card = (crossingCopies ends F {a}).card)
    (e : E) (he : e ∈ parallelBundle ends F a b) : label b e = l := by
  rw [bundle_class_at_opposite_cut_card ends label F b a c hab.symm hbc hac hLoop hVertices,
    parallelBundle_comm ends F b a,
    bundle_star_card ends F a b c hab hac hbc hLoop
      (fun x => (hVertices x).elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))] at hT
  have hAll : (parallelBundle ends F a b).filter (fun e => label b e = l) =
      parallelBundle ends F a b :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have he' : e ∈ (parallelBundle ends F a b).filter (fun e => label b e = l) := hAll.symm ▸ he
  exact (mem_filter.mp he').2

theorem mono_equal_bundle_compatible_and_hits
    (A B : Finset E) (f : E → L) (hSize : A.card = B.card)
    (hCap : ∀ l, (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card ≤ A.card)
    (d : L) (hMono : ∀ e ∈ A, f e = d) (x y : E) (hx : x ∈ A) (hy : y ∈ B) :
    f x ≠ f y ∧ ∀ l, (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card = A.card →
      f x = l ∨ f y = l := by
  have he : A.filter (fun e => f e = d) = A := filter_eq_self.mpr hMono
  have hZero := hCap d
  rw [he] at hZero
  constructor
  · intro h
    have hp : 0 < (B.filter (fun e => f e = d)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,h.symm.trans (hMono x hx)⟩⟩
    omega
  · intro l ht
    by_cases hl : l = d
    · exact Or.inl ((hMono x hx).trans hl.symm)
    · have hEmpty : A.filter (fun e => f e = l) = ∅ :=
        filter_eq_empty_iff.mpr (fun e he h => hl (h.symm.trans (hMono e he)))
      rw [hEmpty,card_empty,zero_add] at ht
      have hAll : B.filter (fun e => f e = l) = B :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hy' : y ∈ B.filter (fun e => f e = l) := hAll.symm ▸ hy
      exact Or.inr (mem_filter.mp hy').2

private theorem triangle_hits_tight_cut_of_equal_arms
    (ends : E → Q × Q) (label : Q → E → L) (F D : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hSize : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (x y : E) (hx : x ∈ parallelBundle ends F a b) (hy : y ∈ parallelBundle ends F a c)
    (hxD : x ∈ D) (hyD : y ∈ D)
    (hOwn : ∀ l, 2 * (classCutCopies ends label F {a} a l).card = (crossingCopies ends F {a}).card →
      label a x = l ∨ label a y = l)
    (v : Q) (l : L)
    (ht : 2 * (classCutCopies ends label F {a} v l).card = (crossingCopies ends F {a}).card) :
    (classCutCopies ends label D {a} v l).Nonempty := by
  rcases hVertices v with hv | hv | hv
  · subst v
    rcases hOwn l ht with h | h
    · exact candidate_class_hit ends label F D a b hab x hx hxD a a (Or.inl rfl) (Or.inl rfl) l h
    · exact candidate_class_hit ends label F D a c hac y hy hyD a a (Or.inl rfl) (Or.inl rfl) l h
  · subst v
    have h := equal_bundle_opposite_tight_label ends label F a b c hab hac hbc
      hLoop (fun q => by have h := hVertices q; tauto) hSize l ht x hx
    exact candidate_class_hit ends label F D a b hab x hx hxD a b (Or.inl rfl) (Or.inr rfl) l h
  · subst v
    have h := equal_bundle_opposite_tight_label ends label F a c b hac hab hbc.symm
      hLoop (fun q => by have h := hVertices q; tauto) hSize.symm l ht y hy
    exact candidate_class_hit ends label F D a c hac y hy hyD a c (Or.inl rfl) (Or.inr rfl) l h

/-- On three equally sized bundles, if one incidence class contains
a whole bundle at one endpoint, any edge of the opposite bundle
extends to a compatible removable triangle. -/
theorem exists_removable_triangle_of_equal_bundles_of_mono
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (hAdm : CutAdmissible ends label F)
    (hAB : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (hAC : (parallelBundle ends F a c).card = (parallelBundle ends F b c).card)
    (l₀ : L) (hMono : ∀ e ∈ parallelBundle ends F a b, label a e = l₀)
    (g : E) (hg : g ∈ parallelBundle ends F b c) :
    ∃ D ⊆ F, g ∈ D ∧ D.card = 3 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hAB' : (parallelBundle ends F b a).card = (parallelBundle ends F b c).card := by
    rw [parallelBundle_comm ends F b a,hAB,hAC]
  have hAC' : (parallelBundle ends F c a).card = (parallelBundle ends F c b).card := by
    rw [parallelBundle_comm ends F c a,parallelBundle_comm ends F c b,hAC]
  have hVb (x : Q) : x = b ∨ x = a ∨ x = c := by have h := hVertices x; tauto
  have hVc (x : Q) : x = c ∨ x = a ∨ x = b := by have h := hVertices x; tauto
  have hg' : g ∈ parallelBundle ends F c b := by rwa [parallelBundle_comm ends F c b]
  obtain ⟨e,he',heb,hOwnB⟩ := exists_equal_bundle_partner ends label F b a c hab.symm hbc hac
    hLoop hVb hAdm hAB' g hg
  obtain ⟨f,hf',hfc,hOwnC⟩ := exists_equal_bundle_partner ends label F c a b hac.symm hbc.symm hab
    hLoop hVc hAdm hAC' g hg'
  have he : e ∈ parallelBundle ends F a b := by rwa [parallelBundle_comm ends F a b]
  have hf : f ∈ parallelBundle ends F a c := by rwa [parallelBundle_comm ends F a c]
  have hCutA := bundle_star_card ends F a b c hab hac hbc hLoop hVertices
  have hClassA (l : L) := bundle_class_at_own_cut_card ends label F a b c hab hac hbc hLoop hVertices l
  have hCapA (l : L) :
      ((parallelBundle ends F a b).filter (fun e => label a e = l)).card +
        ((parallelBundle ends F a c).filter (fun e => label a e = l)).card ≤
          (parallelBundle ends F a b).card := by
    have h := hAdm {a} a l
    rw [hCutA,hClassA] at h
    omega
  obtain ⟨hea,hOwnA'⟩ := mono_equal_bundle_compatible_and_hits _ _ (label a)
    hAB hCapA l₀ hMono e f he hf
  have hOwnA (l : L)
      (ht : 2 * (classCutCopies ends label F {a} a l).card = (crossingCopies ends F {a}).card) :
      label a e = l ∨ label a f = l := by
    rw [hClassA,hCutA] at ht
    exact hOwnA' l (by omega)
  let D : Finset E := {e,f,g}
  have heD : e ∈ D := by simp [D]
  have hfD : f ∈ D := by simp [D]
  have hgD : g ∈ D := by simp [D]
  have hD : D ⊆ F := by
    intro x hx
    simp only [D,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ((mem_parallelBundle ends F a b _).mp he).1
    · exact ((mem_parallelBundle ends F a c _).mp hf).1
    · exact ((mem_parallelBundle ends F b c _).mp hg).1
  have hCard : D.card = 3 := by
    have hEf := parallel_bundle_pair_ne ends F a b c hbc hab e f he hf
    have hEg := parallel_bundle_pair_ne ends F b a c hac hab.symm e g he' hg
    have hFg := parallel_bundle_pair_ne ends F c a b hab hac.symm f g hf' hg'
    rw [show D = insert e {f,g} by rfl,card_insert_of_notMem (by simp [hEf,hEg]),card_pair hFg]
  have hCirc := triangle_is_compatible_circuit ends label F a b c hab hac hbc
    e f g he hf hg hea heb hfc
  have hEven (q : Q) : Even (quotientIncidences ends F q).card := by
    rw [← crossingCopies_singleton_eq_incident ends F q hLoop]
    rcases hVertices q with h | h | h
    · rw [h,hCutA,← hAB]
      exact ⟨_,rfl⟩
    · rw [h,bundle_star_card ends F b a c hab.symm hbc hac hLoop hVb,← hAB']
      exact ⟨_,rfl⟩
    · rw [h,bundle_star_card ends F c a b hac.symm hbc.symm hab hLoop hVc,← hAC']
      exact ⟨_,rfl⟩
  refine ⟨D,hD,hgD,hCard,hCirc.1,hCirc.2,?_⟩
  apply (cutAdmissible_sdiff_circuit_iff_of_order_le_three ends label F D
    hOrder hLoop hD hCirc.1 hEven hAdm).mpr
  intro q v l _ ht
  rcases hVertices q with h | h | h
  · subst q
    exact triangle_hits_tight_cut_of_equal_arms ends label F D a b c hab hac hbc
      hLoop hVertices hAB e f he hf heD hfD hOwnA v l ht
  · subst q
    exact triangle_hits_tight_cut_of_equal_arms ends label F D b a c hab.symm hbc hac
      hLoop hVb hAB' e g he' hg heD hgD hOwnB v l ht
  · subst q
    exact triangle_hits_tight_cut_of_equal_arms ends label F D c a b hac.symm hbc.symm hab
      hLoop hVc hAC' f g hf' hg' hfD hgD hOwnC v l ht

/-- Data for choosing one or two prescribed incidence labels in a bundle. -/
def SupportedBundleMarks (B : Finset E) (f : E → L) (T : L → Prop) : Prop :=
  (∃ u, (∃ e ∈ B, f e = u) ∧ ∀ l, T l → l = u) ∨
  (∃ u v, u ≠ v ∧ (∃ e ∈ B, f e = u) ∧ (∃ e ∈ B, f e = v) ∧
    (∀ e ∈ B, f e = u ∨ f e = v) ∧ ∀ l, T l → l = u ∨ l = v)

theorem supportedBundleMarks_of_exhaustion
    (B : Finset E) (f : E → L) (T : L → Prop) (hNe : B.Nonempty)
    (hMem : ∀ l, T l → ∃ e ∈ B, f e = l)
    (hExhaust : ∀ u v, T u → T v → u ≠ v → ∀ e ∈ B, f e = u ∨ f e = v) :
    SupportedBundleMarks B f T := by
  by_cases h : ∃ u v, T u ∧ T v ∧ u ≠ v
  · obtain ⟨u,v,hu,hv,huv⟩ := h
    have hf := hExhaust u v hu hv huv
    refine Or.inr ⟨u,v,huv,hMem u hu,hMem v hv,hf,?_⟩
    intro l hl
    obtain ⟨e,he,hEq⟩ := hMem l hl
    simpa only [hEq] using hf e he
  · by_cases ht : ∃ l, T l
    · obtain ⟨u,hu⟩ := ht
      exact Or.inl ⟨u,hMem u hu,fun l hl => by by_contra hn; exact h ⟨l,u,hl,hu,hn⟩⟩
    · obtain ⟨e,he⟩ := hNe
      exact Or.inl ⟨f e,⟨e,he,rfl⟩,fun l hl => (ht ⟨l,hl⟩).elim⟩

private theorem equal_bundle_marks_supported
    (A B : Finset E) (f : E → L) (hSize : A.card = B.card)
    (hVarA : ∃ e ∈ A, ∃ d ∈ A, f e ≠ f d)
    (hVarB : ∃ e ∈ B, ∃ d ∈ B, f e ≠ f d) :
    let T (l : L) := (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card = A.card
    SupportedBundleMarks A f T := by
  intro T
  have hMem (l : L) (hT : T l) : ∃ e ∈ A, f e = l := by
    unfold T at hT
    have hLess : (B.filter (fun e => f e = l)).card < B.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro h
      obtain ⟨e,he,d,hd,hne⟩ := hVarB
      have he' : e ∈ B.filter (fun e => f e = l) := h.symm ▸ he
      have hd' : d ∈ B.filter (fun e => f e = l) := h.symm ▸ hd
      exact hne ((mem_filter.mp he').2.trans (mem_filter.mp hd').2.symm)
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (A.filter (fun e => f e = l)).card)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨e,he,_,_,_⟩ := hVarA
  refine supportedBundleMarks_of_exhaustion A f T ⟨e,he⟩ hMem ?_
  intro u v hu hv huv d hd
  have hA := card_label_pair_partition A f u v huv
  have hB := card_label_pair_partition B f u v huv
  by_contra! hn
  have hp : 0 < (A.filter (fun e => f e ≠ u ∧ f e ≠ v)).card :=
    card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,hn⟩⟩
  unfold T at hu hv
  omega

private theorem exists_pair_covering_exhaustive_rows {P S : Type*}
    (B : Finset E) (l : E → P) (r : E → S) (a b : P) (c : S)
    (ha : ∃ e ∈ B, l e = a) (hb : ∃ e ∈ B, l e = b)
    (hAll : ∀ e ∈ B, l e = a ∨ l e = b) (hc : ∃ e ∈ B, r e = c)
    (hVar : ∃ e ∈ B, ∃ d ∈ B, r e ≠ r d) :
    ∃ e ∈ B, ∃ f ∈ B, l e = a ∧ l f = b ∧ r e ≠ r f ∧ (r e = c ∨ r f = c) := by
  obtain ⟨e,he,hc⟩ := hc
  obtain ⟨x,hx,y,hy,hVar⟩ := hVar
  have hn : ∃ d ∈ B, (l d = a ∨ l d = b) ∧ r d ≠ c := by
    by_cases h : r x = c
    · exact ⟨y,hy,hAll y hy,fun hy => hVar (h.trans hy.symm)⟩
    · exact ⟨x,hx,hAll x hx,h⟩
  exact exists_label_pair_covering_two_left_one_right B l r a b c ha hb
    ⟨e,he,hAll e he,hc⟩ hn

/-- Choose a compatible pair covering the required labels on
both sides when two required labels exhaust the corresponding side. -/
theorem exists_pair_covering_supported_bundle_marks {R : Type*}
    (B : Finset E) (left : E → L) (right : E → R) (T : L → Prop) (U : R → Prop)
    (hL : ∃ e ∈ B, ∃ d ∈ B, left e ≠ left d)
    (hR : ∃ e ∈ B, ∃ d ∈ B, right e ≠ right d)
    (hLeft : SupportedBundleMarks B left T) (hRight : SupportedBundleMarks B right U) :
    ∃ e ∈ B, ∃ f ∈ B, left e ≠ left f ∧ right e ≠ right f ∧
      (∀ l, T l → left e = l ∨ left f = l) ∧
      (∀ r, U r → right e = r ∨ right f = r) := by
  rcases hLeft with ⟨u,hu,hCovL⟩ | ⟨u,v,huv,hu,hv,hAllL,hCovL⟩ <;>
    rcases hRight with ⟨s,hs,hCovR⟩ | ⟨s,t,hst,hs,ht,hAllR,hCovR⟩
  · obtain ⟨e,he,f,hf,hne,hnr,hl,hr⟩ := exists_label_pair_covering B left right u s hL hR hu hs
    exact ⟨e,he,f,hf,hne,hnr,fun l h => (hCovL l h).symm ▸ hl,fun r h => (hCovR r h).symm ▸ hr⟩
  · obtain ⟨e,he,f,hf,hs,ht,hn,hl⟩ := exists_pair_covering_exhaustive_rows B right left s t u hs ht hAllR hu hL
    refine ⟨e,he,f,hf,hn,fun h => hst (hs.symm.trans (h.trans ht)),
      fun l h => (hCovL l h).symm ▸ hl,?_⟩
    exact fun r h => (hCovR r h).elim (fun h => Or.inl (hs.trans h.symm))
      (fun h => Or.inr (ht.trans h.symm))
  · obtain ⟨e,he,f,hf,hu,hv,hn,hr⟩ := exists_pair_covering_exhaustive_rows B left right u v s hu hv hAllL hs hR
    refine ⟨e,he,f,hf,fun h => huv (hu.symm.trans (h.trans hv)),hn,?_,
      fun r h => (hCovR r h).symm ▸ hr⟩
    exact fun l h => (hCovL l h).elim (fun h => Or.inl (hu.trans h.symm))
      (fun h => Or.inr (hv.trans h.symm))
  · obtain ⟨e,he,hu⟩ := hu
    obtain ⟨f,hf,hv⟩ := hv
    obtain ⟨x,hx,hs⟩ := hs
    obtain ⟨y,hy,ht⟩ := ht
    obtain ⟨i,hi,j,hj,hiL,hjL,hRight⟩ := exists_label_pair_covering_two_each
      B left right u v s t ⟨e,he,hu,hAllR e he⟩ ⟨f,hf,hv,hAllR f hf⟩
      ⟨x,hx,hAllL x hx,hs⟩ ⟨y,hy,hAllL y hy,ht⟩
    refine ⟨i,hi,j,hj,fun h => huv (hiL.symm.trans (h.trans hjL)),?_,?_,?_⟩
    · rcases hRight with h | h
      · exact fun hEq => hst (h.1.symm.trans (hEq.trans h.2))
      · exact fun hEq => hst (h.2.symm.trans (hEq.symm.trans h.1))
    · exact fun l h => (hCovL l h).elim (fun h => Or.inl (hiL.trans h.symm))
        (fun h => Or.inr (hjL.trans h.symm))
    · intro r h
      rcases hRight with h' | h' <;> rcases hCovR r h with h | h
      · exact Or.inl (h'.1.trans h.symm)
      · exact Or.inr (h'.2.trans h.symm)
      · exact Or.inr (h'.2.trans h.symm)
      · exact Or.inl (h'.1.trans h.symm)

theorem exists_equal_arms_covering_digon {R : Type*}
    (B X Y : Finset E) (left : E → L) (right : E → R)
    (hX : B.card = X.card) (hY : B.card = Y.card)
    (hL : ∃ e ∈ B, ∃ d ∈ B, left e ≠ left d)
    (hR : ∃ e ∈ B, ∃ d ∈ B, right e ≠ right d)
    (hLX : ∃ e ∈ X, ∃ d ∈ X, left e ≠ left d)
    (hRY : ∃ e ∈ Y, ∃ d ∈ Y, right e ≠ right d) :
    ∃ e ∈ B, ∃ f ∈ B, left e ≠ left f ∧ right e ≠ right f ∧
      (∀ l, (B.filter (fun d => left d = l)).card + (X.filter (fun d => left d = l)).card = B.card →
        left e = l ∨ left f = l) ∧
      (∀ r, (B.filter (fun d => right d = r)).card + (Y.filter (fun d => right d = r)).card = B.card →
        right e = r ∨ right f = r) := by
  exact exists_pair_covering_supported_bundle_marks B left right _ _ hL hR
    (equal_bundle_marks_supported B X left hX hL hLX)
    (equal_bundle_marks_supported B Y right hY hR hRY)

/-- If no incidence class contains all the copies of any bundle
at either endpoint, equal bundle sizes allow a removable digon. -/
theorem exists_removable_digon_of_equal_bundles_of_nonconstant
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (hAdm : CutAdmissible ends label F)
    (hAB : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (hAC : (parallelBundle ends F a c).card = (parallelBundle ends F b c).card)
    (hVar : ∀ x y, x ≠ y →
      ∃ e ∈ parallelBundle ends F x y, ∃ d ∈ parallelBundle ends F x y, label x e ≠ label x d) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  have hVb (x : Q) : x = b ∨ x = a ∨ x = c := by have h := hVertices x; tauto
  have hVc (x : Q) : x = c ∨ x = b ∨ x = a := by have h := hVertices x; tauto
  have hBA : (parallelBundle ends F b a).card = (parallelBundle ends F b c).card := by
    rw [parallelBundle_comm ends F b a,hAB,hAC]
  have hBC : (parallelBundle ends F a b).card = (parallelBundle ends F b c).card := hAB.trans hAC
  have hVarBA := hVar b a hab.symm
  rw [parallelBundle_comm ends F b a] at hVarBA
  obtain ⟨e,he,f,hf,hea,heb,hOwnA,hOwnB⟩ := exists_equal_arms_covering_digon
    (parallelBundle ends F a b) (parallelBundle ends F a c) (parallelBundle ends F b c)
    (label a) (label b) hAB hBC (hVar a b hab) hVarBA (hVar a c hac) (hVar b c hbc)
  have hEven (q : Q) : Even (quotientIncidences ends F q).card := by
    rw [← crossingCopies_singleton_eq_incident ends F q hLoop]
    rcases hVertices q with h | h | h
    · rw [h,bundle_star_card ends F a b c hab hac hbc hLoop hVertices,← hAB]
      exact ⟨_,rfl⟩
    · rw [h,bundle_star_card ends F b a c hab.symm hbc hac hLoop hVb,← hBA]
      exact ⟨_,rfl⟩
    · rw [h,bundle_star_card ends F c b a hbc.symm hac.symm hab.symm hLoop hVc,
        parallelBundle_comm ends F c b,parallelBundle_comm ends F c a,hAC]
      exact ⟨_,rfl⟩
  have hOpp (x y z : Q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hV : ∀ q : Q, q = y ∨ q = x ∨ q = z)
      (hSize : (parallelBundle ends F x y).card = (parallelBundle ends F x z).card)
      (l : L) :
      2 * (classCutCopies ends label F {x} y l).card < (crossingCopies ends F {x}).card := by
    refine lt_of_le_of_ne (hAdm {x} y l) ?_
    intro ht
    obtain ⟨i,hi,j,hj,hNe⟩ := hVar y x hxy.symm
    rw [parallelBundle_comm ends F y x] at hi hj
    have hl := equal_bundle_opposite_tight_label ends label F x y z hxy hxz hyz hLoop hV hSize l ht
    exact hNe ((hl i hi).trans (hl j hj).symm)
  have hThird (q : Q) (l : L) (hq : q = a ∨ q = b) :
      2 * (classCutCopies ends label F {q} c l).card < (crossingCopies ends F {q}).card := by
    rcases hq with h | h
    · subst q
      exact hOpp a c b hac hab hbc.symm (fun x => by have h := hVertices x; tauto) hAB.symm l
    · subst q
      exact hOpp b c a hbc hab.symm hac.symm hVc hBA.symm l
  apply removable_digon_of_tight_label_coverage_of_third_strict ends label F a b c
    hab hOrder hLoop hVertices hEven hAdm hThird e f he hf hea heb
  · intro q l hq ht
    rcases hq with h | h
    · subst q
      rw [bundle_class_at_own_cut_card ends label F a b c hab hac hbc hLoop hVertices,
        bundle_star_card ends F a b c hab hac hbc hLoop hVertices] at ht
      exact hOwnA l (by omega)
    · subst q
      exact ((hOpp b a c hab.symm hbc hac hVertices hBA l).ne ht).elim
  · intro q l hq ht
    rcases hq with h | h
    · subst q
      exact ((hOpp a b c hab hac hbc hVb hAB l).ne ht).elim
    · subst q
      rw [bundle_class_at_own_cut_card ends label F b a c hab.symm hbc hac hLoop hVb,
        bundle_star_card ends F b a c hab.symm hbc hac hLoop hVb,
        parallelBundle_comm ends F b a] at ht
      exact hOwnB l (by omega)

/-- The three-way tie always has a removable compatible circuit.
A constant incidence label permits a triangle, and otherwise a digon
covers the tight classes on the cuts it meets. -/
theorem exists_removable_circuit_of_equal_bundles
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c) (hAdm : CutAdmissible ends label F)
    (hAB : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (hAC : (parallelBundle ends F a c).card = (parallelBundle ends F b c).card)
    (hPos : 0 < (parallelBundle ends F a b).card) :
    ∃ D ⊆ F, IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
      CutAdmissible ends label (F \ D) := by
  by_cases hVar : ∀ x y, x ≠ y →
      ∃ e ∈ parallelBundle ends F x y, ∃ d ∈ parallelBundle ends F x y, label x e ≠ label x d
  · obtain ⟨D,hD,_,hCirc,hC,hAdm'⟩ := exists_removable_digon_of_equal_bundles_of_nonconstant
      ends label F a b c hab hac hbc hOrder hLoop hVertices hAdm hAB hAC hVar
    exact ⟨D,fun e he => ((mem_parallelBundle ends F a b e).mp (hD he)).1,hCirc,hC,hAdm'⟩
  · push Not at hVar
    obtain ⟨x,y,hxy,hMono⟩ := hVar
    have hZ : ∃ z : Q, z ≠ x ∧ z ≠ y := by
      by_contra! hn
      have hh (q : Q) : q = x ∨ q = y := by
        by_cases h : q = x
        · exact Or.inl h
        · exact Or.inr (hn q h)
      have ha := hh a
      have hb := hh b
      have hc := hh c
      grind
    obtain ⟨z,hzx,hzy⟩ := hZ
    have hV (q : Q) : q = x ∨ q = y ∨ q = z := by
      by_contra! h
      have hx := hVertices x
      have hy := hVertices y
      have hz := hVertices z
      have hq := hVertices q
      grind
    have hSize (u v : Q) (huv : u ≠ v) :
        (parallelBundle ends F u v).card = (parallelBundle ends F a b).card := by
      have h₁ := hVertices u
      have h₂ := hVertices v
      have hBC := hAB.trans hAC
      rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
      all_goals first
      | exact (huv (h₁.trans h₂.symm)).elim
      | rw [h₁,h₂] <;>
          first | exact hAB.symm | exact hBC.symm |
            rw [parallelBundle_comm ends F b a] |
            rw [parallelBundle_comm ends F c a,← hAB] |
            rw [parallelBundle_comm ends F c b,← hBC]
    have hXY := hSize x y hxy
    have hXZ := hSize x z hzx.symm
    have hYZ := hSize y z hzy.symm
    obtain ⟨d,hd⟩ := card_pos.mp (by rwa [hXY] : 0 < (parallelBundle ends F x y).card)
    obtain ⟨g,hg⟩ := card_pos.mp (by rwa [hYZ] : 0 < (parallelBundle ends F y z).card)
    obtain ⟨D,hD,_,_,hCirc,hC,hAdm'⟩ := exists_removable_triangle_of_equal_bundles_of_mono
      ends label F x y z hxy hzx.symm hzy.symm hOrder hLoop hV hAdm (hXY.trans hXZ.symm)
      (hXZ.trans hYZ.symm) (label x d) (fun e he => hMono e he d hd) g hg
    exact ⟨D,hD,hCirc,hC,hAdm'⟩

end OverfullWork.ChenShan
