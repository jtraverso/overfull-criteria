module

public import OverfullWork.ChenShanCycleFourDigons

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {E L : Type*}

/-- At a vertex between two uniform bundles of size at least four,
mark every tight label in both bundles and each label one below the
bound in at least one bundle. The marked labels can be covered by a
compatible pair in each bundle, independently of the opposite end. -/
theorem exists_uniform_square_digon_marks
    (A B : Finset E) (f : E → L) (m : ℕ) (hm : 4 ≤ m)
    (hA : A.card = m) (hB : B.card = m)
    (hVarA : ∃ e ∈ A, ∃ d ∈ A, f e ≠ f d)
    (hVarB : ∃ e ∈ B, ∃ d ∈ B, f e ≠ f d) :
    let total (l : L) := (A.filter (fun e => f e = l)).card + (B.filter (fun e => f e = l)).card
    ∃ P Q : L → Prop, SupportedBundleMarks A f P ∧ SupportedBundleMarks B f Q ∧
      (∀ l, total l = m → P l ∧ Q l) ∧ (∀ l, total l = m-1 → P l ∨ Q l) := by
  intro total
  have hFiberLt (C : Finset E) (hVar : ∃ e ∈ C, ∃ d ∈ C, f e ≠ f d) (l : L) :
      (C.filter (fun e => f e = l)).card < C.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩)
    intro h
    obtain ⟨e,he,d,hd,hn⟩ := hVar
    exact hn ((mem_filter.mp (h.symm ▸ he)).2.trans (mem_filter.mp (h.symm ▸ hd)).2.symm)
  have hPair (u v : L) (hne : u ≠ v) :
      total u + total v +
        (A.filter (fun e => f e ≠ u ∧ f e ≠ v)).card +
        (B.filter (fun e => f e ≠ u ∧ f e ≠ v)).card = 2*m := by
    have h1 := card_label_pair_partition A f u v hne
    have h2 := card_label_pair_partition B f u v hne
    dsimp only [total]
    omega
  have hTriple (u v w : L) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
      total u + total v + total w ≤ 2*m := by
    have hSub (C : Finset E) : C.filter (fun e => f e = w) ⊆
        C.filter (fun e => f e ≠ u ∧ f e ≠ v) := by
      intro e he
      obtain ⟨heC,hef⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨heC,hef.trans_ne huw.symm,hef.trans_ne hvw.symm⟩
    have h1 := card_le_card (hSub A)
    have h2 := card_le_card (hSub B)
    have h := hPair u v huv
    change _ + _ + ((A.filter (fun e => f e = w)).card +
      (B.filter (fun e => f e = w)).card) ≤ _
    omega
  have hEmptyCase (C : Finset E) (hC : C.card = m) : SupportedBundleMarks C f (fun _ => False) := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < C.card by omega)
    exact Or.inl ⟨f e,⟨e,he,rfl⟩,fun _ h => h.elim⟩
  have hMark (C : Finset E) (u : L) (hOcc : ∃ e ∈ C, f e = u) :
      SupportedBundleMarks C f (fun l => l = u) :=
    Or.inl ⟨u,hOcc,fun _ h => h⟩
  have hMarkTwo (C : Finset E) (u v : L) (huv : u ≠ v)
      (hVar : ∃ e ∈ C, ∃ d ∈ C, f e ≠ f d)
      (hOnly : (C.filter (fun e => f e ≠ u ∧ f e ≠ v)).card = 0) :
      SupportedBundleMarks C f (fun l => l = u ∨ l = v) := by
    have hAll (e : E) (he : e ∈ C) : f e = u ∨ f e = v := by
      by_contra! h
      exact (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,h⟩⟩).ne' hOnly
    have hOcc (x y : L) (hAll' : ∀ e ∈ C, f e = x ∨ f e = y) : ∃ e ∈ C, f e = x := by
      by_contra! hNo
      obtain ⟨e,he,d,hd,hn⟩ := hVar
      exact hn (((hAll' e he).resolve_left (hNo e he)).trans ((hAll' d hd).resolve_left (hNo d hd)).symm)
    exact Or.inr ⟨u,v,huv,hOcc u v hAll,hOcc v u (fun e he => (hAll e he).symm),hAll,fun _ h => h⟩
  have hTightOcc (u : L) (h : total u = m) :
      (∃ e ∈ A, f e = u) ∧ (∃ e ∈ B, f e = u) := by
    have h1 := hFiberLt A hVarA u
    have h2 := hFiberLt B hVarB u
    change (A.filter (fun e => f e = u)).card + (B.filter (fun e => f e = u)).card = m at h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A.filter (fun e => f e = u)).card by omega)
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (B.filter (fun e => f e = u)).card by omega)
    exact ⟨⟨e,mem_filter.mp he⟩,⟨d,mem_filter.mp hd⟩⟩
  have hNearOcc (u : L) (h : total u = m-1) :
      (∃ e ∈ A, f e = u) ∨ (∃ e ∈ B, f e = u) := by
    change (A.filter (fun e => f e = u)).card + (B.filter (fun e => f e = u)).card = m-1 at h
    by_cases ha : 0 < (A.filter (fun e => f e = u)).card
    · obtain ⟨e,he⟩ := card_pos.mp ha
      exact Or.inl ⟨e,mem_filter.mp he⟩
    · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (B.filter (fun e => f e = u)).card by omega)
      exact Or.inr ⟨e,mem_filter.mp he⟩
  by_cases hT : ∃ u, total u = m
  · obtain ⟨u,hu⟩ := hT
    have hOcc := hTightOcc u hu
    by_cases hExtra : ∃ v, v ≠ u ∧ (total v = m ∨ total v = m-1)
    · obtain ⟨v,hvu,hv⟩ := hExtra
      have hOnly (w : L) (hw : total w = m ∨ total w = m-1) : w = u ∨ w = v := by
        by_contra! hne
        have hp := hTriple u v w hvu.symm hne.1.symm hne.2.symm
        rcases hv with h | h <;> rcases hw with h' | h' <;> omega
      have hLeftRight := hPair u v hvu.symm
      have hZeroA : (A.filter (fun e => f e ≠ u ∧ f e ≠ v)).card = 0 ∨
          (B.filter (fun e => f e ≠ u ∧ f e ≠ v)).card = 0 := by
        rcases hv with h | h <;> omega
      rcases hv with hv | hv
      · refine ⟨fun l => l = u ∨ l = v,fun l => l = u ∨ l = v,
          hMarkTwo A u v hvu.symm hVarA (by omega),hMarkTwo B u v hvu.symm hVarB (by omega),?_,?_⟩
        · exact fun w hw => ⟨hOnly w (Or.inl hw),hOnly w (Or.inl hw)⟩
        · exact fun w hw => Or.inl (hOnly w (Or.inr hw))
      · have hOnlyTight (w : L) (hw : total w = m) : w = u := by
          rcases hOnly w (Or.inl hw) with h | rfl
          · exact h
          · omega
        rcases hZeroA with ha | hb
        · exact ⟨fun l => l = u ∨ l = v,fun l => l = u,
            hMarkTwo A u v hvu.symm hVarA ha,hMark B u hOcc.2,
            fun w hw => ⟨Or.inl (hOnlyTight w hw),hOnlyTight w hw⟩,fun w hw => Or.inl (hOnly w (Or.inr hw))⟩
        · exact ⟨fun l => l = u,fun l => l = u ∨ l = v,
            hMark A u hOcc.1,hMarkTwo B u v hvu.symm hVarB hb,
            fun w hw => ⟨hOnlyTight w hw,Or.inl (hOnlyTight w hw)⟩,fun w hw => Or.inr (hOnly w (Or.inr hw))⟩
    · have hOnly (w : L) (hw : total w = m ∨ total w = m-1) : w = u := by
        by_contra hn
        exact hExtra ⟨w,hn,hw⟩
      exact ⟨fun l => l = u,fun l => l = u,hMark A u hOcc.1,hMark B u hOcc.2,
        fun w hw => ⟨hOnly w (Or.inl hw),hOnly w (Or.inl hw)⟩,fun w hw => Or.inl (hOnly w (Or.inr hw))⟩
  · have hNoTight (w : L) (hw : total w = m) : False := hT ⟨w,hw⟩
    by_cases hN : ∃ u, total u = m-1
    · obtain ⟨u,hu⟩ := hN
      by_cases hN' : ∃ v, v ≠ u ∧ total v = m-1
      · obtain ⟨v,hvu,hv⟩ := hN'
        have hOnly (w : L) (hw : total w = m-1) : w = u ∨ w = v := by
          by_contra! hne
          have hp := hTriple u v w hvu.symm hne.1.symm hne.2.symm
          omega
        have hBoth (C S : Finset E) (hC : C.card = m)
            (hCount : ∀ l, total l = (C.filter (fun e => f e = l)).card +
              (S.filter (fun e => f e = l)).card)
            (huS : ¬ ∃ e ∈ S, f e = u) : ∃ e ∈ S, f e = v := by
          by_contra hvS
          have hNone (l : L) (h : ¬ ∃ e ∈ S, f e = l) :
              (S.filter (fun e => f e = l)).card = 0 := by
            by_contra! hn
            obtain ⟨e,he⟩ := card_pos.mp (show 0 < (S.filter (fun e => f e = l)).card by omega)
            exact h ⟨e,mem_filter.mp he⟩
          have h1 := hNone u huS
          have h2 := hNone v hvS
          have h3 := hCount u
          have h4 := hCount v
          have h5 := card_label_pair_partition C f u v hvu.symm
          omega
        have hPlace : ((∃ e ∈ A, f e = u) ∧ (∃ e ∈ B, f e = v)) ∨
            ((∃ e ∈ A, f e = v) ∧ (∃ e ∈ B, f e = u)) := by
          by_cases ha : ∃ e ∈ A, f e = u
          · by_cases hb : ∃ e ∈ B, f e = v
            · exact Or.inl ⟨ha,hb⟩
            · have hx := hBoth A B hA (fun _ => rfl)
              have hSwap (C S : Finset E) (hC : C.card = m)
                  (hCount : ∀ l, total l = (C.filter (fun e => f e = l)).card +
                    (S.filter (fun e => f e = l)).card)
                  (hvS : ¬ ∃ e ∈ S, f e = v) : ∃ e ∈ S, f e = u := by
                by_contra huS
                exact hvS (hBoth C S hC hCount huS)
              rcases hNearOcc v hv with hvA | hvB
              · exact Or.inr ⟨hvA,hSwap A B hA (fun _ => rfl) hb⟩
              · exact (hb hvB).elim
          · exact Or.inr ⟨hBoth B A hB (fun _ => Nat.add_comm _ _) ha,
              (hNearOcc u hu).resolve_left ha⟩
        rcases hPlace with h | h
        · exact ⟨fun l => l = u,fun l => l = v,hMark A u h.1,hMark B v h.2,
            fun w hw => (hNoTight w hw).elim,hOnly⟩
        · exact ⟨fun l => l = v,fun l => l = u,hMark A v h.1,hMark B u h.2,
            fun w hw => (hNoTight w hw).elim,fun w hw => (hOnly w hw).symm⟩
      · have hOnly (w : L) (hw : total w = m-1) : w = u := by
          by_contra hn
          exact hN' ⟨w,hn,hw⟩
        rcases hNearOcc u hu with h | h
        · exact ⟨fun l => l = u,fun _ => False,hMark A u h,hEmptyCase B hB,
            fun w hw => (hNoTight w hw).elim,fun w hw => Or.inl (hOnly w hw)⟩
        · exact ⟨fun _ => False,fun l => l = u,hEmptyCase A hA,hMark B u h,
            fun w hw => (hNoTight w hw).elim,fun w hw => Or.inr (hOnly w hw)⟩
    · exact ⟨fun _ => False,fun _ => False,hEmptyCase A hA,hEmptyCase B hB,
        fun w hw => (hNoTight w hw).elim,fun w hw => (hN ⟨w,hw⟩).elim⟩

/-- When all four bundles have size at least four and both of their
ends have nonconstant labels, we can remove one compatible digon
from each bundle simultaneously. The residual is uniform and
cut admissible. -/
theorem exists_uniform_square_digon_layer
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (hAdm : CutAdmissible ends label F)
    (m : ℕ) (hm : 4 ≤ m) (hUniform : ∀ j, (cycleFourBundle ends F j).card = m)
    (hVar : ∀ i q, q = i ∨ q = i+1 →
      ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label q e ≠ label q f) :
    ∃ D : Fin 4 → Finset E,
      (∀ j, D j ⊆ cycleFourBundle ends F j ∧ (D j).card = 2 ∧
        IsQuotientCircuit ends (D j) ∧ RespectsIncidenceClasses ends label (D j)) ∧
      CutAdmissible ends label (F \ univ.biUnion D) ∧
      ∀ j, (cycleFourBundle ends (F \ univ.biUnion D) j).card = m-2 := by
  let B := cycleFourBundle ends F
  let count (j q : Fin 4) (l : L) := ((B j).filter (fun e => label q e = l)).card
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  have hPrevNext : ∀ q : Fin 4, q-1+1 = q := by decide
  have hNextPrev : ∀ q : Fin 4, q+1-1 = q := by decide
  have hMarks (q : Fin 4) :
      ∃ P Q : L → Prop, SupportedBundleMarks (B (q-1)) (label q) P ∧
        SupportedBundleMarks (B q) (label q) Q ∧
        (∀ l, count (q-1) q l + count q q l = m → P l ∧ Q l) ∧
        (∀ l, count (q-1) q l + count q q l = m-1 → P l ∨ Q l) :=
    exists_uniform_square_digon_marks (B (q-1)) (B q) (label q) m hm
      (hUniform _) (hUniform _) (hVar _ q (Or.inr (hPrevNext q).symm)) (hVar _ q (Or.inl rfl))
  choose P Q hP hQ hTight hNear using hMarks
  have hChoose (j : Fin 4) :
      ∃ e ∈ B j, ∃ f ∈ B j, label j e ≠ label j f ∧ label (j+1) e ≠ label (j+1) f ∧
        (∀ l, Q j l → label j e = l ∨ label j f = l) ∧
        (∀ l, P (j+1) l → label (j+1) e = l ∨ label (j+1) f = l) :=
    exists_pair_covering_supported_bundle_marks (B j) (label j) (label (j+1)) (Q j) (P (j+1))
      (hVar j j (Or.inl rfl)) (hVar j (j+1) (Or.inr rfl)) (hQ j)
      (by simpa only [hNextPrev] using hP (j+1))
  choose e he f hf hLabelL hLabelR hCoverL hCoverR using hChoose
  let D (j : Fin 4) : Finset E := {e j,f j}
  let U := univ.biUnion D
  have hD (j : Fin 4) : D j ⊆ B j := by
    intro d hd
    simp only [D,mem_insert,mem_singleton] at hd
    exact hd.elim (fun h => h.symm ▸ he j) (fun h => h.symm ▸ hf j)
  have hDtwo (j : Fin 4) : (D j).card = 2 :=
    card_pair (fun h => hLabelL j (congrArg (label j) h))
  have hSupport' : IsCycleFourSupport ends (F \ U) :=
    fun d hd => hSupport d (mem_sdiff.mp hd).1
  have hBundle (j : Fin 4) : cycleFourBundle ends (F \ U) j = B j \ D j := by
    ext d
    have hUni (hd : d ∈ B j) : d ∈ U ↔ d ∈ D j := by
      rw [mem_biUnion]
      constructor
      · rintro ⟨k,_,hk⟩
        have hDF : d ∈ F := ((mem_parallelBundle ends F j (j+1) d).mp hd).1
        obtain ⟨i,_,hIndex⟩ := cycleFourBundle_index ends F hSupport d hDF
        have hEq : k = j := (hIndex k (hD k hk)).trans (hIndex j hd).symm
        rwa [hEq] at hk
      · exact fun h => ⟨j,mem_univ _,h⟩
    change d ∈ parallelBundle ends (F \ U) j (j+1) ↔ d ∈ B j \ D j
    rw [mem_parallelBundle,mem_sdiff,mem_sdiff]
    constructor
    · rintro ⟨⟨hF,hU⟩,hEnds⟩
      have hd : d ∈ B j := (mem_parallelBundle ends F j (j+1) d).mpr ⟨hF,hEnds⟩
      exact ⟨hd,fun h => hU ((hUni hd).mpr h)⟩
    · rintro ⟨hd,hN⟩
      obtain ⟨hF,hEnds⟩ := (mem_parallelBundle ends F j (j+1) d).mp hd
      exact ⟨⟨hF,fun h => hN ((hUni hd).mp h)⟩,hEnds⟩
  have hUniform' (j : Fin 4) : (cycleFourBundle ends (F \ U) j).card = m-2 := by
    rw [hBundle,card_sdiff_of_subset (hD j),hUniform j,hDtwo]
  refine ⟨D,?_,(cycleFour_uniform_admissible_iff_own ends label (F \ U) hSupport'
    (m-2) hUniform').mpr ?_,hUniform'⟩
  · intro j
    have h := parallel_pair_is_compatible_circuit ends label F j (j+1) (e j) (f j)
      (hNext j) (he j) (hf j) (hLabelL j) (hLabelR j)
    exact ⟨hD j,hDtwo j,h.1,h.2⟩
  · intro q l
    have hOld := (cycleFour_uniform_admissible_iff_own ends label F hSupport m hUniform).mp hAdm q l
    change count (q-1) q l + count q q l ≤ m at hOld
    rw [hBundle,hBundle]
    let removed (j : Fin 4) := ((D j).filter (fun d => label q d = l)).card
    have hCount (j : Fin 4) :
        ((B j \ D j).filter (fun d => label q d = l)).card + removed j = count j q l := by
      have hEq : (B j \ D j).filter (fun d => label q d = l) =
          (B j).filter (fun d => label q d = l) \
            (D j).filter (fun d => label q d = l) := by
        ext d
        simp only [mem_filter,mem_sdiff]
        tauto
      rw [hEq]
      exact card_sdiff_add_card_eq_card (filter_subset_filter _ (hD j))
    have hHit (j : Fin 4) (h : label q (e j) = l ∨ label q (f j) = l) :
        0 < removed j := by
      apply card_pos.mpr
      rcases h with h | h
      · exact ⟨e j,mem_filter.mpr ⟨mem_insert_self _ _,h⟩⟩
      · exact ⟨f j,mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),h⟩⟩
    have hLeft : P q l → 0 < removed (q-1) := by
      intro h
      apply hHit
      simpa only [hPrevNext] using hCoverR (q-1) l (by simpa only [hPrevNext] using h)
    have hRight : Q q l → 0 < removed q := fun h => hHit q (hCoverL q l h)
    have hCountL := hCount (q-1)
    have hCountR := hCount q
    by_cases hT : count (q-1) q l + count q q l = m
    · obtain ⟨hL,hR⟩ := hTight q l hT
      have := hLeft hL
      have := hRight hR
      omega
    · by_cases hN : count (q-1) q l + count q q l = m-1
      · rcases hNear q l hN with hL | hR
        · have := hLeft hL
          omega
        · have := hRight hR
          omega
      · omega

/-- Append a compatible digon layer to a decomposition of the residual. -/
theorem combine_cycleFour_digon_layer
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F) (D : Fin 4 → Finset E)
    (hD : ∀ j, D j ⊆ cycleFourBundle ends F j ∧ IsQuotientCircuit ends (D j) ∧
      RespectsIncidenceClasses ends label (D j))
    (k : ℕ) (C : Fin k → Finset E)
    (hC : ∀ j, C j ⊆ F \ univ.biUnion D ∧ IsQuotientCircuit ends (C j) ∧
      RespectsIncidenceClasses ends label (C j))
    (hCoverC : ∀ e ∈ F \ univ.biUnion D, ∃! j, e ∈ C j) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  let U := univ.biUnion D
  have hDU (j : Fin 4) : D j ⊆ U := fun e he => mem_biUnion.mpr ⟨j,mem_univ _,he⟩
  have hSub : U ⊆ F := by
    intro e he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    exact ((mem_parallelBundle ends F j (j+1) e).mp ((hD j).1 hj)).1
  have hCover (e : E) (he : e ∈ U) : ∃! j, e ∈ D j := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
    obtain ⟨q,_,hUniq⟩ := cycleFourBundle_index ends F hSupport e (hSub he)
    exact ⟨j,hj,fun i hi => (hUniq i ((hD i).1 hi)).trans (hUniq j ((hD j).1 hj)).symm⟩
  have hUnion : U ∪ (F \ U) = F := union_sdiff_of_subset hSub
  simpa only [hUnion] using combine_disjoint_compatible_decompositions ends label U (F \ U)
    disjoint_sdiff 4 k D C (fun j => ⟨hDU j,(hD j).2⟩) hC hCover hCoverC

/-- Two copies per bundle decompose into four digons when the labels
are nonconstant at every bundle endpoint. -/
theorem exists_compatible_decomposition_of_two_copy_cycleFour
    (ends : E → Fin 4 × Fin 4) (label : Fin 4 → E → L) (F : Finset E)
    (hSupport : IsCycleFourSupport ends F)
    (hTwo : ∀ j, (cycleFourBundle ends F j).card = 2)
    (hVar : ∀ i q, q = i ∨ q = i+1 →
      ∃ e ∈ cycleFourBundle ends F i, ∃ f ∈ cycleFourBundle ends F i, label q e ≠ label q f) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧ RespectsIncidenceClasses ends label (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) := by
  let B := cycleFourBundle ends F
  have hNext : ∀ q : Fin 4, q ≠ q+1 := by decide
  refine ⟨4,B,?_,fun e he => cycleFourBundle_index ends F hSupport e he⟩
  intro j
  obtain ⟨e,he,f,hf,hn⟩ := hVar j j (Or.inl rfl)
  have hef : e ≠ f := fun h => hn (congrArg (label j) h)
  have hPair : ({e,f} : Finset E) = B j := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      simp only [mem_insert,mem_singleton] at hd
      exact hd.elim (fun h => h.symm ▸ he) (fun h => h.symm ▸ hf)
    · rw [card_pair hef,hTwo j]
  have hRight : label (j+1) e ≠ label (j+1) f := by
    intro h
    obtain ⟨d,hd,g,hg,hng⟩ := hVar j (j+1) (Or.inr rfl)
    change d ∈ B j at hd
    change g ∈ B j at hg
    rw [← hPair] at hd hg
    simp only [mem_insert,mem_singleton] at hd hg
    rcases hd with rfl | rfl <;> rcases hg with rfl | rfl
    · exact hng rfl
    · exact hng h
    · exact hng h.symm
    · exact hng rfl
  have hCirc := parallel_pair_is_compatible_circuit ends label F j (j+1) e f
    (hNext j) he hf hn hRight
  refine ⟨fun d hd => ((mem_parallelBundle ends F j (j+1) d).mp hd).1,?_⟩
  rw [← hPair]
  exact hCirc

end OverfullWork.ChenShan
