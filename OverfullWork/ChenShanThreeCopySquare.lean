module

public import OverfullWork.ChenShanUniformSquareDigons

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

private theorem three_copy_label_partition (C : Finset E) (f : E → L) (l : L) :
    (C.filter (fun e => f e = l)).card + (C.filter (fun e => f e ≠ l)).card = C.card := by
  have hDis : Disjoint (C.filter (fun e => f e = l)) (C.filter (fun e => f e ≠ l)) := by
    rw [Finset.disjoint_left]
    exact fun e h hn => (mem_filter.mp hn).2 (mem_filter.mp h).2
  rw [← card_union_of_disjoint hDis]
  congr 1
  ext e
  simp only [mem_union,mem_filter]
  tauto

/-- At a vertex with three copies on each side, a tight label gives
two allowed choices on each side, with every such pair compatible
and covering every tight label. Without a tight label, any fixed
copy forbids at most one copy of the opposite side. -/
private theorem three_copy_square_vertex_choices
    (A B : Finset E) (f : E → L)
    (hA : A.card = 3) (hB : B.card = 3)
    (hVarA : ∃ e ∈ A, ∃ d ∈ A, f e ≠ f d)
    (hVarB : ∃ e ∈ B, ∃ d ∈ B, f e ≠ f d)
    (hCap : ∀ l, (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card ≤ 3) :
    let Tight (l : L) := (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card = 3
    let T := ∃ l, Tight l
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A'.card = (if T then 2 else 3) ∧ B'.card = (if T then 2 else 3) ∧
      (T → ∀ a ∈ A', ∀ b ∈ B', f a ≠ f b ∧ ∀ l, Tight l → f a = l ∨ f b = l) ∧
      (¬ T → (∀ a ∈ A, (B.filter (fun b => f b = f a)).card ≤ 1) ∧
        (∀ b ∈ B, (A.filter (fun a => f a = f b)).card ≤ 1)) := by
  intro Tight T
  have hFiber (C : Finset E) (hC : C.card = 3)
      (hVar : ∃ e ∈ C, ∃ d ∈ C, f e ≠ f d) (l : L) :
      (C.filter (fun e => f e = l)).card < 3 := by
    rw [← hC]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro hEq
    obtain ⟨e,he,d,hd,hn⟩ := hVar
    exact hn ((mem_filter.mp (hEq.symm ▸ he)).2.trans (mem_filter.mp (hEq.symm ▸ hd)).2.symm)
  have hCover (l : L) (hl : Tight l) (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ B)
      (hHit : (f a = l ∧ f b ≠ l) ∨ (f a ≠ l ∧ f b = l)) :
      f a ≠ f b ∧ ∀ r, Tight r → f a = r ∨ f b = r := by
    constructor
    · rcases hHit with h | h
      · exact fun he => h.2 (he.symm.trans h.1)
      · exact fun he => h.1 (he.trans h.2)
    · intro r hr
      by_cases h : l = r
      · rcases hHit with h' | h'
        · exact Or.inl (h'.1.trans h)
        · exact Or.inr (h'.2.trans h)
      have hPA := card_label_pair_partition A f l r h
      have hPB := card_label_pair_partition B f l r h
      dsimp only [Tight] at hl hr
      by_contra! hMiss
      rcases hHit with ht | ht
      · have : 0 < (B.filter (fun e => f e ≠ l ∧ f e ≠ r)).card :=
          card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,ht.2,hMiss.2⟩⟩
        omega
      · have : 0 < (A.filter (fun e => f e ≠ l ∧ f e ≠ r)).card :=
          card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ht.1,hMiss.1⟩⟩
        omega
  by_cases hT : T
  · obtain ⟨l,hl⟩ := hT
    have hTL : T := ⟨l,hl⟩
    have h1 := hFiber A hA hVarA l
    have h2 := hFiber B hB hVarB l
    have hCount := hl
    dsimp only [Tight] at hCount
    by_cases hBig : (A.filter (fun e => f e = l)).card = 2
    · refine ⟨A.filter (fun e => f e = l),filter_subset _ _,
          B.filter (fun e => f e ≠ l),filter_subset _ _,by simp [hTL,hBig],?_,?_,?_⟩
      · have hP := three_copy_label_partition B f l
        simp only [hTL,ite_true]
        clear hTL
        omega
      · intro _ a ha b hb
        obtain ⟨ha,hla⟩ := mem_filter.mp ha
        obtain ⟨hb,hlb⟩ := mem_filter.mp hb
        exact hCover l hl a ha b hb (Or.inl ⟨hla,hlb⟩)
      · exact fun h => (h hTL).elim
    · refine ⟨A.filter (fun e => f e ≠ l),filter_subset _ _,
          B.filter (fun e => f e = l),filter_subset _ _,?_,?_,?_,?_⟩
      · have hP := three_copy_label_partition A f l
        simp only [hTL,ite_true]
        clear hTL
        omega
      · simp only [hTL,ite_true]
        omega
      · intro _ a ha b hb
        obtain ⟨ha,hla⟩ := mem_filter.mp ha
        obtain ⟨hb,hlb⟩ := mem_filter.mp hb
        exact hCover l hl a ha b hb (Or.inr ⟨hla,hlb⟩)
      · exact fun h => (h hTL).elim
  · refine ⟨A,Subset.rfl,B,Subset.rfl,by simp [hT,hA],by simp [hT,hB],
      fun h => (hT h).elim,fun _ => ⟨?_,?_⟩⟩
    · intro a ha
      have hPos : 0 < (A.filter (fun e => f e = f a)).card :=
        card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
      have hNot : ¬ Tight (f a) := fun h => hT ⟨_,h⟩
      dsimp only [Tight] at hNot
      have hLe := hCap (f a)
      omega
    · intro b hb
      have hPos : 0 < (B.filter (fun e => f e = f b)).card :=
        card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
      have hNot : ¬ Tight (f b) := fun h => hT ⟨_,h⟩
      dsimp only [Tight] at hNot
      have hLe := hCap (f b)
      omega

/-- A uniform square with three copies per bundle and no constant
incidence label has a removable quadrilateral. -/
theorem exists_removable_quadrilateral_of_three_copy_cycleFour
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hUniform : ∀ j, (cycleFourBundle ends F j).card = 3)
    (hVar : ∀ i q, q = i ∨ q = i+1 →
      ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label q e ≠ label q f) :
    ∃ D ⊆ F, D.card = 4 ∧ IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
      CutAdmissible ends label (F \ D) ∧
      ∀ j, (cycleFourBundle ends (F \ D) j).card = 2 := by
  let B := cycleFourBundle ends F
  let Tight (q : Fin 4) (l : L) :=
    ((B (q-1)).filter (fun e => label q e = l)).card +
      ((B q).filter (fun e => label q e = l)).card = 3
  let T (q : Fin 4) := ∃ l, Tight q l
  have hCancel : ∀ j : Fin 4, j+1-1 = j := by decide
  have hRevert : ∀ j : Fin 4, j-1+1 = j := by decide
  have hData (q : Fin 4) :
      ∃ A' ⊆ B (q-1), ∃ B' ⊆ B q,
        A'.card = (if T q then 2 else 3) ∧ B'.card = (if T q then 2 else 3) ∧
        (T q → ∀ a ∈ A', ∀ b ∈ B', label q a ≠ label q b ∧
          ∀ l, Tight q l → label q a = l ∨ label q b = l) ∧
        (¬ T q → (∀ a ∈ B (q-1), ((B q).filter (fun b => label q b = label q a)).card ≤ 1) ∧
          (∀ b ∈ B q, ((B (q-1)).filter (fun a => label q a = label q b)).card ≤ 1)) :=
    three_copy_square_vertex_choices (B (q-1)) (B q) (label q) (hUniform _) (hUniform _)
      (hVar _ q (Or.inr (hRevert q).symm)) (hVar _ q (Or.inl rfl))
      ((cycleFour_uniform_admissible_iff_own ends label F hSupport 3 hUniform).mp hAdm q)
  choose A' hA' B' hB' hSizeA hSizeB hGood hBound using hData
  let S (i : Fin 4) := B' i ∩ A' (i+1)
  have hSA (i : Fin 4) : S i ⊆ A' (i+1) := inter_subset_right
  have hSB (i : Fin 4) : S i ⊆ B' i := inter_subset_left
  have hS (i : Fin 4) : S i ⊆ B i := (hSB i).trans (hB' i)
  let freely (q : Fin 4) : ℕ := if T q then 0 else 1
  have hRoom (i : Fin 4) : freely i + freely (i+1) < (S i).card := by
    have hUnion : B' i ∪ A' (i+1) ⊆ B i :=
      union_subset (hB' i) (by simpa only [hCancel] using hA' (i+1))
    have hSum := card_union_add_card_inter (B' i) (A' (i+1))
    have hUp := (card_le_card hUnion).trans (le_of_eq (hUniform i))
    rw [hSizeB,hSizeA] at hSum
    change _ + (S i).card = _ at hSum
    dsimp only [freely]
    by_cases h1 : T i <;> by_cases h2 : T (i+1) <;> simp only [h1,h2,ite_true,ite_false] at hSum ⊢ <;> omega
  have hChoose (i : Fin 4) (left right : Option E)
      (hL : ∀ a, left = some a → a ∈ B (i-1)) (hR : ∀ b, right = some b → b ∈ B (i+1)) :
      ∃ e ∈ S i,
        (∀ a, left = some a → ¬ T i → label i a ≠ label i e) ∧
        (∀ b, right = some b → ¬ T (i+1) → label (i+1) e ≠ label (i+1) b) := by
    let XL := (S i).filter (fun e => ∃ a, left = some a ∧ ¬ T i ∧ label i e = label i a)
    let XR := (S i).filter (fun e => ∃ b, right = some b ∧ ¬ T (i+1) ∧ label (i+1) e = label (i+1) b)
    have hXL : XL.card ≤ freely i := by
      by_cases ht : T i
      · simp [XL,freely,ht]
      · simp only [freely,ht,ite_false]
        cases left with
        | none => simp [XL]
        | some a =>
          apply le_trans (card_le_card (t := (B i).filter (fun e => label i e = label i a)) ?_)
            ((hBound i ht).1 a (hL a rfl))
          intro e he
          obtain ⟨he,a',ha',_,hEq⟩ := mem_filter.mp he
          have h : a = a' := Option.some.inj ha'
          exact mem_filter.mpr ⟨hS i he,h.symm ▸ hEq⟩
    have hXR : XR.card ≤ freely (i+1) := by
      by_cases ht : T (i+1)
      · simp [XR,freely,ht]
      · simp only [freely,ht,ite_false]
        cases right with
        | none => simp [XR]
        | some b =>
          have hBd := (hBound (i+1) ht).2 b (hR b rfl)
          rw [hCancel] at hBd
          apply le_trans (card_le_card (t := (B i).filter (fun e => label (i+1) e = label (i+1) b)) ?_) hBd
          intro e he
          obtain ⟨he,b',hb',_,hEq⟩ := mem_filter.mp he
          have h : b = b' := Option.some.inj hb'
          exact mem_filter.mpr ⟨hS i he,h.symm ▸ hEq⟩
    have hOut : ((S i) \ (XL ∪ XR)).Nonempty := by
      have hFew := (card_union_le XL XR).trans (Nat.add_le_add hXL hXR)
      exact sdiff_nonempty.mpr (fun h => (not_le_of_gt (hRoom i)) ((card_le_card h).trans hFew))
    obtain ⟨e,he⟩ := hOut
    obtain ⟨heS,heBad⟩ := mem_sdiff.mp he
    refine ⟨e,heS,?_,?_⟩
    · intro a ha ht hEq
      exact heBad (mem_union_left _ (mem_filter.mpr ⟨heS,a,ha,ht,hEq.symm⟩))
    · intro b hb ht hEq
      exact heBad (mem_union_right _ (mem_filter.mpr ⟨heS,b,hb,ht,hEq⟩))
  obtain ⟨e0,he0,_,_⟩ := hChoose 0 none none (by simp) (by simp)
  obtain ⟨e1,he1,hn1,_⟩ := hChoose 1 (some e0) none
    (fun a ha => (Option.some.inj ha) ▸ hS 0 he0) (by simp)
  obtain ⟨e2,he2,hn2,_⟩ := hChoose 2 (some e1) none
    (fun a ha => (Option.some.inj ha) ▸ hS 1 he1) (by simp)
  obtain ⟨e3,he3,hn3,hn0⟩ := hChoose 3 (some e2) (some e0)
    (fun a ha => (Option.some.inj ha) ▸ hS 2 he2) (fun b hb => (Option.some.inj hb) ▸ hS 0 he0)
  let pick : Fin 4 → E := ![e0,e1,e2,e3]
  have hPick (i : Fin 4) : pick i ∈ S i := by
    fin_cases i
    · exact he0
    · exact he1
    · exact he2
    · exact he3
  have hDistinct (q : Fin 4) : label q (pick (q-1)) ≠ label q (pick q) := by
    by_cases ht : T q
    · apply (hGood q ht _ ?_ _ (hSB q (hPick q))).1
      have h := hSA (q-1) (hPick (q-1))
      rwa [hRevert] at h
    · fin_cases q
      · exact hn0 e0 rfl ht
      · exact hn1 e0 rfl ht
      · exact hn2 e1 rfl ht
      · exact hn3 e2 rfl ht
  have hHit (q : Fin 4) (l : L) (hl : Tight q l) :
      label q (pick (q-1)) = l ∨ label q (pick q) = l := by
    have h := hSA (q-1) (hPick (q-1))
    rw [hRevert] at h
    exact (hGood q ⟨l,hl⟩ _ h _ (hSB q (hPick q))).2 l hl
  have hPB (q : Fin 4) : pick q ∈ B q := hS q (hPick q)
  obtain ⟨hSub,hCard,hCirc,hCompat⟩ := square_chosen_circuit ends label F hSupport pick hPB hDistinct
  exact ⟨univ.image pick,hSub,hCard,hCirc,hCompat,
    admissible_sdiff_of_uniform_square_choice ends label F hSupport hAdm 3 hUniform pick hPB hHit⟩

/-- Uniform bundles on a square admit a compatible circuit
decomposition for every common size. -/
theorem exists_compatible_decomposition_of_uniform_cycleFour
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  induction m using Nat.strong_induction_on generalizing F with
  | h m ih =>
    by_cases hZero : m = 0
    · refine ⟨0,Fin.elim0,fun j => j.elim0,?_⟩
      intro e he
      obtain ⟨j,hj,_⟩ := cycleFourBundle_index ends F hSupport e he
      exact ((card_pos.mpr ⟨e,hj⟩).ne' (by simpa [hZero] using hUniform j)).elim
    let B := cycleFourBundle ends F
    have hCancel : ∀ q : Fin 4, q+1-1 = q := by decide
    by_cases hVar : ∀ i q, q = i ∨ q = i+1 →
        ∃ e ∈ B i, ∃ f ∈ B i, label q e ≠ label q f
    · have hTwo : 2 ≤ m := by
        obtain ⟨e,he,f,hf,hn⟩ := hVar 0 0 (Or.inl rfl)
        have hSub : ({e,f} : Finset E) ⊆ B 0 := by
          intro d hd
          simp only [mem_insert,mem_singleton] at hd
          exact hd.elim (fun h => h.symm ▸ he) (fun h => h.symm ▸ hf)
        have h := card_le_card hSub
        rw [card_pair (fun h => hn (congrArg (label 0) h))] at h
        exact h.trans (le_of_eq (hUniform 0))
      by_cases hLarge : 4 ≤ m
      · obtain ⟨D,hD,hAdm',hSizes⟩ := exists_uniform_square_digon_layer ends label F hSupport hAdm
          m hLarge hUniform hVar
        let A := F \ univ.biUnion D
        have hSupport' : IsCycleFourSupport ends A := fun e he => hSupport e (mem_sdiff.mp he).1
        obtain ⟨k,C,hC,hCoverC⟩ := ih (m-2) (by omega) A hSupport' hAdm' hSizes
        exact combine_cycleFour_digon_layer ends label F hSupport D
          (fun j => ⟨(hD j).1,(hD j).2.2⟩) k C hC hCoverC
      · by_cases hThree : m = 3
        · obtain ⟨D,hD,_,hCirc,hCompat,hAdm',hSizes⟩ :=
            exists_removable_quadrilateral_of_three_copy_cycleFour ends label F hSupport hAdm
              (by simpa [hThree] using hUniform) hVar
          let A := F \ D
          have hSupport' : IsCycleFourSupport ends A := fun e he => hSupport e (mem_sdiff.mp he).1
          obtain ⟨k,C,hC,hCoverC⟩ := ih 2 (by omega) A hSupport' hAdm' hSizes
          have hUnion : D ∪ A = F := union_sdiff_of_subset hD
          simpa only [hUnion] using combine_disjoint_compatible_decompositions ends label D A
            disjoint_sdiff 1 k (fun _ => D) C (fun _ => ⟨Subset.rfl,hCirc,hCompat⟩) hC
            (fun e he => ⟨0,he,fun j _ => Subsingleton.elim j 0⟩) hCoverC
        · have hm : m = 2 := by omega
          exact exists_compatible_decomposition_of_two_copy_cycleFour ends label F hSupport
            (by simpa [hm] using hUniform) hVar
    · push Not at hVar
      obtain ⟨i,q,hq,hConst⟩ := hVar
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B i).card by exact (hUniform i).symm ▸ by omega)
      have hMono : (∀ e ∈ B q, label q e = label q x) ∨
          (∀ e ∈ B (q-1), label q e = label q x) := by
        rcases hq with rfl | rfl
        · exact Or.inl (fun e he => hConst e he x hx)
        · exact Or.inr (fun e he => hConst e (by rwa [hCancel] at he) x hx)
      obtain ⟨C,hC,hCover⟩ := exists_compatible_decomposition_of_uniform_cycleFour_mono_at_vertex
        ends label F hSupport hAdm m hUniform q (label q x) hMono
      exact ⟨_,C,fun j => ⟨(hC j).1,(hC j).2.2⟩,hCover⟩

/-- Equalizing the one larger bundle and applying the uniform theorem
gives a compatible circuit decomposition whenever the other three
bundles have the same size. -/
theorem exists_compatible_decomposition_of_cycleFour_one_larger_unconditional
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (i : Fin 4) (m : ℕ)
    (hLarge : m ≤ (cycleFourBundle ends F i).card)
    (hEqual : ∀ j ≠ i, (cycleFourBundle ends F j).card = m) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  have hPrev : ∀ j : Fin 4, j-1 ≠ j := by decide
  have hParity := cycleFourBundle_adjacent_parity ends F hSupport hEven i
  rw [hEqual _ (hPrev i)] at hParity
  have hGap : Even ((cycleFourBundle ends F i).card - m) := by rw [Nat.even_iff]; omega
  obtain ⟨t,ht⟩ := hGap
  have ht' : (cycleFourBundle ends F i).card = m + 2*t := by omega
  exact exists_compatible_decomposition_of_cycleFour_one_larger ends label F hSupport hAdm hEven
    i m t ht' hEqual (fun A hA hAdmA hSizes =>
      exists_compatible_decomposition_of_uniform_cycleFour ends label A
        (fun e he => hSupport e (hA he)) hAdmA m hSizes)

end OverfullWork.ChenShan
