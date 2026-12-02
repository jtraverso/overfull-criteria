module

public import OverfullWork.ChenShanEqualTriangle

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {Q E L : Type*}

/-- If just two bundles tie for the maximum, one of them contains a
compatible digon whose removal preserves cut admissibility. -/
theorem exists_removable_digon_of_two_way_tie
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F)
    (hTie : (parallelBundle ends F a b).card = (parallelBundle ends F a c).card)
    (hSmall : (parallelBundle ends F b c).card < (parallelBundle ends F a b).card) :
    ∃ D ⊆ parallelBundle ends F a b, D.card = 2 ∧ IsQuotientCircuit ends D ∧
      RespectsIncidenceClasses ends label D ∧ CutAdmissible ends label (F \ D) := by
  let B := parallelBundle ends F a b
  let X := parallelBundle ends F a c
  let Y := parallelBundle ends F b c
  change B.card = X.card at hTie
  change Y.card < B.card at hSmall
  have hVb (x : Q) : x = b ∨ x = a ∨ x = c := by have h := hVertices x; tauto
  have hVc (x : Q) : x = c ∨ x = a ∨ x = b := by have h := hVertices x; tauto
  have hVa' (x : Q) : x = a ∨ x = c ∨ x = b := by have h := hVertices x; tauto
  have hCutA : (crossingCopies ends F {a}).card = B.card + X.card :=
    bundle_star_card ends F a b c hab hac hbc hLoop hVertices
  have hCutB : (crossingCopies ends F {b}).card = B.card + Y.card := by
    rw [bundle_star_card ends F b a c hab.symm hbc hac hLoop hVb,
      parallelBundle_comm ends F b a]
  have hCutC : (crossingCopies ends F {c}).card = X.card + Y.card := by
    rw [bundle_star_card ends F c a b hac.symm hbc.symm hab hLoop hVc,
      parallelBundle_comm ends F c a,parallelBundle_comm ends F c b]
  have hOwnA (l : L) : (classCutCopies ends label F {a} a l).card =
      (B.filter (fun e => label a e = l)).card + (X.filter (fun e => label a e = l)).card :=
    bundle_class_at_own_cut_card ends label F a b c hab hac hbc hLoop hVertices l
  have hOwnB (l : L) : (classCutCopies ends label F {b} b l).card =
      (B.filter (fun e => label b e = l)).card + (Y.filter (fun e => label b e = l)).card := by
    rw [bundle_class_at_own_cut_card ends label F b a c hab.symm hbc hac hLoop hVb,
      parallelBundle_comm ends F b a]
  have hOppA (l : L) : (classCutCopies ends label F {b} a l).card =
      (B.filter (fun e => label a e = l)).card :=
    bundle_class_at_opposite_cut_card ends label F a b c hab hac hbc hLoop hVertices l
  have hCapA (l : L) : 2 * (B.filter (fun e => label a e = l)).card ≤ B.card + Y.card := by
    have h := hAdm {b} a l
    rwa [hOppA,hCutB] at h
  have hCapA' (l : L) : 2 * (X.filter (fun e => label a e = l)).card ≤ X.card + Y.card := by
    have h := hAdm {c} a l
    rwa [bundle_class_at_opposite_cut_card ends label F a c b hac hab hbc.symm hLoop hVa',
      hCutC] at h
  have hCapB (l : L) : 2 * (B.filter (fun e => label b e = l)).card ≤ B.card + Y.card := by
    have h := hAdm {b} b l
    rw [hOwnB,hCutB] at h
    omega
  have hOppBStrict (l : L) :
      2 * (classCutCopies ends label F {a} b l).card < (crossingCopies ends F {a}).card := by
    rw [bundle_class_at_opposite_cut_card ends label F b a c hab.symm hbc hac hLoop hVb,
      parallelBundle_comm ends F b a,hCutA]
    exact (hCapB l).trans_lt (by omega : B.card + Y.card < B.card + X.card)
  have hThird (q : Q) (l : L) (hq : q = a ∨ q = b) :
      2 * (classCutCopies ends label F {q} c l).card < (crossingCopies ends F {q}).card := by
    rcases hq with hq | hq
    · subst q
      rw [bundle_class_at_opposite_cut_card ends label F c a b hac.symm hbc.symm hab hLoop hVc,
        parallelBundle_comm ends F c a,hCutA]
      have h := bundle_label_degree_bound ends label F c a b hac.symm hbc.symm hab hLoop hVc hAdm l
      rw [parallelBundle_comm ends F c a,parallelBundle_comm ends F c b] at h
      exact h.trans_lt (by omega : X.card + Y.card < B.card + X.card)
    · subst q
      apply classCutCopies_third_strict_of_larger_bundle ends label F b a c
        hab.symm hbc hac hLoop hVb _ l
      rwa [parallelBundle_comm ends F b a]

  have hPos : 0 < B.card := by omega
  obtain ⟨e₀,he₀⟩ := card_pos.mp hPos
  have hVar (f : E → L)
      (hCap : ∀ l, 2 * (B.filter (fun e => f e = l)).card ≤ B.card + Y.card) :
      ∃ e ∈ B, ∃ d ∈ B, f e ≠ f d := by
    by_contra! h
    have heq : B.filter (fun e => f e = f e₀) = B := filter_eq_self.mpr (fun e he => h e he e₀ he₀)
    have hc := hCap (f e₀)
    rw [heq] at hc
    omega
  let TA (l : L) := ∃ q, (q = a ∨ q = b) ∧
    2 * (classCutCopies ends label F {q} a l).card = (crossingCopies ends F {q}).card
  let TB (l : L) := ∃ q, (q = a ∨ q = b) ∧
    2 * (classCutCopies ends label F {q} b l).card = (crossingCopies ends F {q}).card
  have hTa (l : L) (hl : TA l) :
      (B.filter (fun e => label a e = l)).card + (X.filter (fun e => label a e = l)).card = B.card ∨
        2 * (B.filter (fun e => label a e = l)).card = B.card + Y.card := by
    obtain ⟨q,hq,ht⟩ := hl
    rcases hq with hq | hq
    · subst q
      rw [hOwnA,hCutA] at ht
      exact Or.inl (by omega)
    · subst q
      rw [hOppA,hCutB] at ht
      exact Or.inr ht
  have hTb (l : L) (hl : TB l) :
      2 * ((B.filter (fun e => label b e = l)).card + (Y.filter (fun e => label b e = l)).card) =
        B.card + Y.card := by
    obtain ⟨q,hq,ht⟩ := hl
    rcases hq with hq | hq
    · subst q
      exact ((hOppBStrict l).ne ht).elim
    · subst q
      rwa [hOwnB,hCutB] at ht
  have hMemA (l : L) (hl : TA l) : ∃ e ∈ B, label a e = l := by
    have hc := hCapA' l
    have ht := hTa l hl
    have hp : 0 < (B.filter (fun e => label a e = l)).card := by rcases ht with h | h <;> omega
    obtain ⟨e,he⟩ := card_pos.mp hp
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hMemB (l : L) (hl : TB l) : ∃ e ∈ B, label b e = l := by
    have hc := card_le_card (filter_subset (fun e => label b e = l) Y)
    have ht := hTb l hl
    have hp : 0 < (B.filter (fun e => label b e = l)).card := by omega
    obtain ⟨e,he⟩ := card_pos.mp hp
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hMarksA : SupportedBundleMarks B (label a) TA := by
    refine supportedBundleMarks_of_exhaustion B (label a) TA ⟨e₀,he₀⟩ hMemA ?_
    intro u v hu hv huv e he
    by_contra! hn
    have hp : 0 < (B.filter (fun e => label a e ≠ u ∧ label a e ≠ v)).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩
    have hcB := card_label_pair_partition B (label a) u v huv
    have hcX := card_label_pair_partition X (label a) u v huv
    have hC₁ := hCapA' u
    have hC₂ := hCapA' v
    rcases hTa u hu with h₁ | h₁ <;> rcases hTa v hv with h₂ | h₂ <;> omega
  have hMarksB : SupportedBundleMarks B (label b) TB := by
    refine supportedBundleMarks_of_exhaustion B (label b) TB ⟨e₀,he₀⟩ hMemB ?_
    intro u v hu hv huv e he
    by_contra! hn
    have hp : 0 < (B.filter (fun e => label b e ≠ u ∧ label b e ≠ v)).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩
    have hcB := card_label_pair_partition B (label b) u v huv
    have hcY := card_label_pair_partition Y (label b) u v huv
    have h₁ := hTb u hu
    have h₂ := hTb v hv
    omega
  obtain ⟨e,he,f,hf,hea,heb,hCoverA,hCoverB⟩ := exists_pair_covering_supported_bundle_marks
    B (label a) (label b) TA TB (hVar _ hCapA) (hVar _ hCapB) hMarksA hMarksB
  exact removable_digon_of_tight_label_coverage_of_third_strict ends label F a b c
    hab hOrder hLoop hVertices hEven hAdm hThird e f he hf hea heb
    (fun q l hq ht => hCoverA l ⟨q,hq,ht⟩) (fun q l hq ht => hCoverB l ⟨q,hq,ht⟩)

private theorem exists_removable_circuit_on_three_vertices
    [Fintype Q] [DecidableEq Q]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (a b c : Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hVertices : ∀ x : Q, x = a ∨ x = b ∨ x = c)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) (hNe : F.Nonempty) :
    ∃ D ⊆ F, IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
      CutAdmissible ends label (F \ D) := by
  let M (u v : Q) := (parallelBundle ends F u v).card
  have sym (u v : Q) : M u v = M v u := congrArg Finset.card (parallelBundle_comm ends F u v)
  have hCase :
      (M a b = M a c ∧ M a c = M b c) ∨
      (M a c < M a b ∧ M b c < M a b) ∨
      (M a b < M a c ∧ M b c < M a c) ∨
      (M a b < M b c ∧ M a c < M b c) ∨
      (M a b = M a c ∧ M b c < M a b) ∨
      (M a b = M b c ∧ M a c < M a b) ∨
      (M a c = M b c ∧ M a b < M a c) := by omega
  have hUnique (x y z : Q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hV : ∀ q : Q, q = x ∨ q = y ∨ q = z) (hA : M x z < M x y) (hB : M y z < M x y) :
      ∃ D ⊆ F, IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
        CutAdmissible ends label (F \ D) := by
    obtain ⟨D,hD,_,hC,hCompat,hKeep⟩ := exists_removable_digon_of_unique_largest_bundle
      ends label F x y z hxy hxz hyz hOrder hLoop hV hEven hAdm hA hB
    exact ⟨D,fun e he => ((mem_parallelBundle ends F x y e).mp (hD he)).1,hC,hCompat,hKeep⟩
  have hTie (x y z : Q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hV : ∀ q : Q, q = x ∨ q = y ∨ q = z) (hAB : M x y = M x z) (hSmall : M y z < M x y) :
      ∃ D ⊆ F, IsQuotientCircuit ends D ∧ RespectsIncidenceClasses ends label D ∧
        CutAdmissible ends label (F \ D) := by
    obtain ⟨D,hD,_,hC,hCompat,hKeep⟩ := exists_removable_digon_of_two_way_tie ends label F
      x y z hxy hxz hyz hOrder hLoop hV hEven hAdm hAB hSmall
    exact ⟨D,fun e he => ((mem_parallelBundle ends F x y e).mp (hD he)).1,hC,hCompat,hKeep⟩
  have hVacb (x : Q) : x = a ∨ x = c ∨ x = b := by have h := hVertices x; tauto
  have hVbca (x : Q) : x = b ∨ x = c ∨ x = a := by have h := hVertices x; tauto
  have hVbac (x : Q) : x = b ∨ x = a ∨ x = c := by have h := hVertices x; tauto
  have hVcab (x : Q) : x = c ∨ x = a ∨ x = b := by have h := hVertices x; tauto
  rcases hCase with h | h | h | h | h | h | h
  · apply exists_removable_circuit_of_equal_bundles ends label F a b c hab hac hbc hOrder
      hLoop hVertices hAdm h.1 h.2
    obtain ⟨e,he⟩ := hNe
    have heL := hLoop e he
    have hp (x y : Q) (h : ends e = (x,y) ∨ ends e = (y,x)) : 0 < M x y :=
      card_pos.mpr ⟨e,(mem_parallelBundle ends F x y e).mpr ⟨he,h⟩⟩
    have h₁ := hVertices (ends e).1
    have h₂ := hVertices (ends e).2
    change 0 < M a b
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
    all_goals first
    | exact (heL (h₁.trans h₂.symm)).elim
    | exact hp a b (Or.inl (Prod.ext h₁ h₂))
    | exact hp a b (Or.inr (Prod.ext h₁ h₂))
    | rw [h.1]; exact hp a c (Or.inl (Prod.ext h₁ h₂))
    | rw [h.1]; exact hp a c (Or.inr (Prod.ext h₁ h₂))
    | rw [h.1,h.2]; exact hp b c (Or.inl (Prod.ext h₁ h₂))
    | rw [h.1,h.2]; exact hp b c (Or.inr (Prod.ext h₁ h₂))
  · exact hUnique a b c hab hac hbc hVertices h.1 h.2
  · exact hUnique a c b hac hab hbc.symm hVacb h.1 (by rw [sym c b]; exact h.2)
  · exact hUnique b c a hbc hab.symm hac.symm hVbca
      (by rw [sym b a]; exact h.1) (by rw [sym c a]; exact h.2)
  · exact hTie a b c hab hac hbc hVertices h.1 h.2
  · exact hTie b a c hab.symm hbc hac hVbac
      (by rw [sym b a]; exact h.1) (by rw [sym b a]; exact h.2)
  · exact hTie c a b hac.symm hbc.symm hab hVcab
      (by rw [sym c a,sym c b]; exact h.1) (by rw [sym c a]; exact h.2)

/-- Fan–Zhang's compatible circuit decomposition for loopless even
multigraphs on at most three vertices, on the original edge copies. -/
theorem exists_compatible_decomposition_of_order_le_three
    [Fintype Q] [DecidableEq Q] [Fintype L]
    (ends : E → Q × Q) (label : Q → E → L) (F : Finset E) (hOrder : Fintype.card Q ≤ 3)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ q, Even (quotientIncidences ends F q).card)
    (hAdm : CutAdmissible ends label F) :
    ∃ (k : ℕ) (C : Fin k → Finset E),
      (∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧ RespectsIncidenceClasses ends label (C i)) ∧
      (∀ e ∈ F, ∃! i, e ∈ C i) := by
  by_cases h : Fintype.card Q ≤ 2
  · exact exists_compatible_decomposition_of_order_le_two ends label F h hLoop hEven hAdm
  have hThree : Fintype.card Q = 3 := by omega
  let f : Fin 3 ≃ Q := Fintype.equivOfCardEq (by simp [hThree])
  have hab : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (f.injective h)
  have hac : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (f.injective h)
  have hbc : f 1 ≠ f 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (f.injective h)
  have hV (q : Q) : q = f 0 ∨ q = f 1 ∨ q = f 2 := by
    obtain ⟨i,rfl⟩ := f.surjective q
    fin_cases i <;> simp
  apply exists_compatible_decomposition_of_removable_circuit ends label F hOrder hLoop hEven hAdm
  intro A hA hNe hAEven hAAdm
  have hALoop (e : E) (he : e ∈ A) : (ends e).1 ≠ (ends e).2 := hLoop e (hA he)
  obtain ⟨D,hD,hC,hCompat,hKeep⟩ := exists_removable_circuit_on_three_vertices
    ends label A (f 0) (f 1) (f 2) hab hac hbc hOrder hALoop hV hAEven hAAdm hNe
  exact ⟨D,hD,hC,hCompat,(cutAdmissible_sdiff_circuit_iff_of_order_le_three
    ends label A D hOrder hALoop hD hC hAEven hAAdm).mp hKeep⟩

/-- Complete the circuit step of Lemma 5.18 when the actual quotient
has at most three parts, including the augmented odd case. -/
theorem QuotientParts.exists_crossing_matchings_of_order_le_three
    {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
    (P : QuotientParts V Q) (M : MultiGraph V) {k : ℕ}
    (hReg : M.IsRegularOfDegree k)
    (hOdd : ∀ S : Finset V, Odd S.card → k ≤ M.cutSize S)
    (hParity : P.HasPartParity) (hJoin : P.oddCase = true → P.join.1 ≠ P.join.2)
    (hOrder : Fintype.card Q ≤ 3) :
    ∃ (n : ℕ) (A : Fin n → Finset (MultiGraph.GeneralCopies.Copies M)) (t : Fin n → ℕ),
      (∀ i v, ((A i).filter (fun e => Incident (MultiGraph.GeneralCopies.ends M) e v)).card ≤ 1) ∧
      (∀ i, (A i).card ≤ 3 ∧ t i ≤ 1) ∧
      (∀ e, e ∈ P.real M ↔ ∃! i, e ∈ A i) ∧
      (∀ i q, (quotientIncidences (fun e =>
        let p := MultiGraph.GeneralCopies.ends M e
        (P.part p.1,P.part p.2)) (A i) q).card % 2 =
          if q = P.join.1 ∨ q = P.join.2 then t i else 0) := by
  obtain ⟨hEven,hAdm⟩ := P.isEven_admissible M hReg hOdd hParity hJoin
  obtain ⟨n,C,hC,hCov⟩ := exists_compatible_decomposition_of_order_le_three
    (P.quotientEnds M) (P.label M) (P.edges M k) hOrder
    (fun _ he => P.loopless M k hJoin he) hEven hAdm
  obtain ⟨hMatch,hSize,hCover,_,hParts⟩ := P.lift_decomposition M k C hJoin
    (fun i => (hC i).1) (fun i => (hC i).2.1) (fun i => (hC i).2.2) hCov
  exact ⟨n,fun i => (C i).toLeft,fun i => (C i).toRight.card,hMatch,
    fun i => ⟨(hSize i).trans hOrder,(P.circuit_original_matching M k (C i)
      (hC i).1 (hC i).2.2).2⟩,hCover,hParts⟩

end OverfullWork.ChenShan
