module

public import OverfullWork.ChenShanBoundarySecondPacking
public import OverfullWork.ChenShanBoundarySecondParameters

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u

variable {V : Type u} [Fintype V]

/-- Select the second palette in either parity case, with the same
interface for the exceptional completion and surplus distribution. -/
theorem exists_boundary_second_selected_palette (G : MultiGraph V) {Q : Type*}
    (P : QuotientParts V Q) (A B : Finset V) (n h r₀ a r : ℕ)
    (U : Fin n → Finset (Copies G)) (t : Fin n → ℕ)
    (hMatch : ∀ i v, (quotientIncidences (ends G) (U i) v).card ≤ 1)
    (hSize : ∀ i, (U i).card ≤ 4 ∧ t i ≤ 1)
    (hSub : ∀ i, U i ⊆ P.real G)
    (hCover : ∀ e, e ∈ P.real G ↔ ∃! i, e ∈ U i)
    (hPaths : (univ.filter (fun i => t i = 1)).card = if P.oddCase then h else 0)
    (hParity : ∀ i q, (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
      (U i) q).card % 2 = if q = P.join.1 ∨ q = P.join.2 then t i else 0)
    (hCore : ∀ v ∈ A ∪ B, crossingIncidence G (P.shore {P.part v}) v ≤ a)
    (hExceptional : ∀ v ∈ (A ∪ B)ᶜ, crossingIncidence G (P.shore {P.part v}) v ≤ h - r₀)
    (hRoom : ((A ∪ B)ᶜ : Finset V).card * (h - r₀) + 8 * max a (h - r₀) + r < h) :
    let Z := (A ∪ B)ᶜ
    let paths := (univ : Finset (Fin n)).filter (fun i => t i = 1)
    ∃ (C : Type) (selected extra : Finset C) (F : C → Finset (Copies G))
      (unused : Finset (Fin n)),
      extra ⊆ selected ∧ extra.card = r ∧
      selected.card ≤ Z.card * (h - r₀) + r ∧
      (∀ c, F c ⊆ P.real G) ∧
      (∀ c v, (quotientIncidences (ends G) (F c) v).card ≤ 1) ∧
      (∀ c, (boundaryColorVertices G (F c)).card ≤ 16) ∧
      (∀ c ∈ selected, ∀ q,
        (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (F c) q).card % 2 =
          if q = P.join.1 ∨ q = P.join.2 then (if P.oddCase then 1 else 0) else 0) ∧
      (∀ c ∈ selected, ∀ d ∈ selected, c ≠ d → Disjoint (F c) (F d)) ∧
      (∀ i ∈ unused, ∀ v ∈ Z, v ∉ boundaryColorVertices G (U i)) ∧
      (∀ c ∈ selected, ∀ i ∈ unused, Disjoint (F c) (U i)) ∧
      (selected.biUnion F ∪ unused.biUnion U = P.real G) ∧
      (unused ∩ paths).card = if P.oddCase then h - selected.card else 0 := by
  intro Z paths
  let affected := (univ : Finset (Fin n)).filter (fun c => ∃ v ∈ Z, v ∈ boundaryColorVertices G (U c))
  by_cases hOdd : P.oddCase = true
  · have hp : paths.card = h := by simpa only [hOdd,ite_true] using hPaths
    have hAll (v : V) : crossingIncidence G (P.shore {P.part v}) v ≤ max a (h - r₀) := by
      by_cases hv : v ∈ A ∪ B
      · exact (hCore v hv).trans (le_max_left _ _)
      · exact (hExceptional v (mem_compl.mpr hv)).trans (le_max_right _ _)
    obtain ⟨f,extra,hInj,hAssign,hExtra,hCard,hTotal⟩ :=
      exists_boundary_selected_colors P G U hSub hCover (fun i => (hSize i).1)
        Z paths (max a (h - r₀)) (h - r₀) r hAll hExceptional (by rw [hp]; exact hRoom)
    let selected := affected ∪ extra
    let unused := univ \ (selected ∪ (affected \ paths).image f)
    let F (c : Fin n) := if c ∈ affected \ paths then U c ∪ U (f c) else U c
    have hInj' : Set.InjOn f (↑affected \ ↑paths : Set (Fin n)) := by
      simpa only [affected,coe_sdiff] using hInj
    obtain ⟨hF,hM,hS,hP,hD,hA,hDU,hC,hLeft⟩ :=
      boundary_odd_assemble_selected_colors P G U t Z f extra hSub hCover hMatch hSize hParity
        ⟨hInj',hAssign,hExtra⟩
    refine ⟨Fin n,selected,extra,F,unused,subset_union_right,hCard,hTotal,hF,hM,hS,?_,hD,hA,hDU,hC,?_⟩
    · intro c hc q
      simpa only [hOdd,ite_true] using hP c hc q
    · change (unused ∩ paths).card = paths.card - selected.card at hLeft
      rw [ite_eq_left hOdd,← hp]
      exact hLeft
  · have hp : paths.card = 0 := by simpa only [ite_eq_right hOdd] using hPaths
    have ht (i : Fin n) : t i = 0 := by
      have hn : t i ≠ 1 := fun hh =>
        notMem_empty i (card_eq_zero.mp hp ▸ (mem_filter.mpr ⟨mem_univ _,hh⟩ : i ∈ paths))
      have := (hSize i).2
      omega
    have hP0 (i : Fin n) (q : Q) :
        (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
          (U i) q).card % 2 = 0 := by rw [hParity,ht,ite_self]
    let selected := affected.disjSum (univ : Finset (Fin r))
    let unused := univ \ affected
    let extra := (∅ : Finset (Fin n)).disjSum (univ : Finset (Fin r))
    let F : Fin n ⊕ Fin r → Finset (Copies G) := Sum.elim U (fun _ => ∅)
    obtain ⟨hF,hM,hS,hP,hD,hA,hDU,hC,hTotal⟩ :=
      boundary_even_assemble_selected_colors P G U Z r (h - r₀) hSub hCover hMatch
        (fun i => (hSize i).1) hP0 hExceptional
    refine ⟨Fin n ⊕ Fin r,selected,extra,F,unused,disjSum_mono (empty_subset _) Subset.rfl,?_,
      hTotal,hF,hM,hS,?_,hD,hA,hDU,hC,?_⟩
    · simp [extra]
    · intro c _ q
      rw [hP,ite_eq_right hOdd,ite_self]
    · rw [card_eq_zero.mp hp,inter_empty,card_empty,ite_eq_right hOdd]

/-- A real copy of the distinguished quotient avoiding the
exceptional set joins the two original ordinary cores. -/
theorem distinguished_boundary_unused_between (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (p : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)) (e : Copies G)
    (he : e ∈ (distinguishedBoundaryQuotient A B p).real G)
    (h1 : (ends G e).1 ∈ A ∪ B) (h2 : (ends G e).2 ∈ A ∪ B) :
    ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨ ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B) := by
  let P := distinguishedBoundaryQuotient A B p
  have hn := (P.mem_real_iff G e).mp he
  rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
  · exact (hn ((distinguished_boundary_part_first A B p h1).trans
      (distinguished_boundary_part_first A B p h2).symm)).elim
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h2,h1⟩
  · exact (hn ((distinguished_boundary_part_second A B hAB p h1).trans
      (distinguished_boundary_part_second A B hAB p h2).symm)).elim

set_option maxHeartbeats 1500000 in
/-- The second deletion of Lemma 5.18, starting with the regular
residual of its first deletion and the explicit second-palette
inequalities. The crossing copies left over are exactly the unused
single-edge paths. -/
theorem exists_boundary_second_deletion (α δ κ ν τ σ₀ : ℝ) (s : ℕ)
    (hα : 0 < α) (hδ : 0 < δ) (hδOne : δ ≤ 1) (hκ : 0 < κ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ δ/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] (G : MultiGraph V) (A B : Finset V) (_hAB : Disjoint A B)
        (M : SimpleGraph V) (_hPerfect : ∀ v, ∃! w, M.Adj v w) (h a r₀ r : ℕ),
      let Z := (A ∪ B)ᶜ
      let p := boundaryPatternOfMatching M A B Z
      let P := distinguishedBoundaryQuotient A B p
      N ≤ Fintype.card V → δ * (Fintype.card V : ℝ) ≤ h → G.IsRegularOfDegree h → G.NoOddOverfull h →
      (a : ℝ) + 1 ≤ ε * Fintype.card V → Z.card ≤ s →
      p.internalPairs.card + (if B.Nonempty then 2 else 1) ≤ 4 →
      (∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card) →
      κ * (h : ℝ) ≤ r → 8 * a < r →
      Z.card * (h - r₀) + 8 * max a (h - r₀) + r < h →
      Z.card * (h - r₀) + r + (s + 16) * a ≤ r₀ →
      2 * (Z.card * (h - r₀) + r) ≤ h →
      (∀ d : Bool, let S := if d then B else A
        let R := G.supportGraph.induce (S : Set V)
        S.Nonempty → α * (Fintype.card V : ℝ) ≤ S.card ∧
          (∀ v : ↥S, h - a ≤ R.degree v) ∧ ExpandsInside R ν τ univ) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Finset (Copies G)) (left : Finset (Copies G)),
        2 * ℓ ≤ h ∧
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (∀ c d, c ≠ d → Disjoint (H c) (H d)) ∧
        (P.real G \ univ.biUnion H = left) ∧
        left.card = (if P.oddCase then h - ℓ else 0) ∧
        (∀ e ∈ left, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
          ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) ∧
        ∀ d : Bool, let S := if d then B else A
          S.Nonempty → ∃ (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V)),
            ExpandsInside R ν' σ₀ univ ∧
            ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_boundary_second_perfect_packing_regular.{u,0}
    α δ κ ν τ σ₀ s hα hδ hδOne hκ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ G A B hAB M hPerfect h a r₀ r Z p P hN hDense hReg hOdd hSmall hz hParts hRes
    hκr h8 hRoom hReserve hHalf hCores
  have hOutside (d : Bool) (v : V) (hv : v ∈ (if d then B else A)) :
      crossingIncidence G (if d then B else A) v ≤ a := by
    obtain ⟨_,hMin,_⟩ := hCores d ⟨v,hv⟩
    exact (boundary_core_support_degree_and_exterior G _ h a hReg _ le_rfl hMin ⟨v,hv⟩).2
  obtain ⟨_,hCore,hEx,n,U,t,hUMatch,hUSize,hUReal,hBound,hUCover,hPaths,hUParity,_,_⟩ :=
    distinguished_boundary_crossing_stage G h r₀ a hReg hOdd A B hAB p ⟨M,hPerfect,rfl⟩
      hParts hRes hOutside
  obtain ⟨C,selected,extra,F,unused,hExtra,hr,hSize,hFReal,hFMatch,hFSize,hFParity,hFDis,hAvoid,
    hDisBase,hCross,hLeft⟩ :=
    exists_boundary_second_selected_palette G P A B n h r₀ a r U t hUMatch hUSize hUReal
      hUCover hPaths (fun i q => by
        by_cases hq : q = (distinguishedBoundaryQuotient A B p).join.1 ∨
            q = (distinguishedBoundaryQuotient A B p).join.2
        · simpa only [P,ite_eq_left hq] using hUParity i q
        · simpa only [P,ite_eq_right hq] using hUParity i q)
      hCore hEx hRoom
  have hPaletteHalf : 2 * selected.card ≤ h :=
    (Nat.mul_le_mul_left 2 hSize).trans hHalf
  have hBudget : selected.card + (s + 16) * a ≤ r₀ :=
    (Nat.add_le_add_right hSize _).trans hReserve
  have hFPair (c : C) (hc : c ∈ selected) (j : ↥p.internalPairs) :
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (F c) (.inr j)).card % 2 = 0 := by
    have hn : ¬ ((Sum.inr j : BoundaryPartLabel B p) = P.join.1 ∨ (Sum.inr j : BoundaryPartLabel B p) = P.join.2) := by
      by_cases hB : B.Nonempty <;>
        simp [P,distinguishedBoundaryQuotient,hB,boundaryFirstPart,boundarySecondPart]
    exact (hFParity c hc (.inr j)).trans (ite_eq_right hn)
  obtain ⟨W,hWCross,hWMatch,hWDis,hWOut,hWSize,hWComplete⟩ :=
    exists_distinguished_boundary_exceptional_completion G h hReg A B hAB M hPerfect selected unused F U
      s a r₀ hz hFSize hOutside hBudget (by omega) hRes (fun c _ => hFReal c)
      (fun c _ => hFMatch c) hFPair hFDis hAvoid hCross
  have hUDis (i j : Fin n) (hne : i ≠ j) : Disjoint (U i) (U j) := by
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact hne (((hUCover e).mp (hUReal i hi)).unique hi hj)
  have hUW (i : Fin n) (hi : i ∈ unused) (c : C) (hc : c ∈ selected) : Disjoint (U i) (W c) := by
    apply Finset.disjoint_left.mpr
    intro e he heW
    apply Finset.disjoint_left.mp (hDisBase c hc i hi) _ he
    rw [← hWCross c hc]
    exact mem_inter.mpr ⟨heW,hUReal i he⟩
  let items := unused.filter (fun i => t i = 0 ∧ (U i).Nonempty)
  let paths := unused ∩ (univ.filter (fun i => t i = 1))
  have hShape (i : Fin n) (hi : i ∈ unused) :=
    boundary_unused_crossing_shape P G Z (U i) (t i)
      (distinguished_boundary_ordinary_labels A B hAB p) (hUReal i) (hAvoid i hi)
      (hBound i P.join.1) ((hUParity i P.join.1).trans (by
        split_ifs with hn
        · rfl
        · exact (hn (Or.inl rfl)).elim))
  have hBetween (i : Fin n) (hi : i ∈ unused) (e : Copies G) (he : e ∈ U i) :
      ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨ ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B) := by
    have hOrd (v : V) (hv : Incident (ends G) e v) : v ∈ A ∪ B := by
      by_contra hn
      exact hAvoid i hi v (mem_compl.mpr hn) ((mem_boundaryColorVertices G (U i) v).mpr
        ⟨e,mem_filter.mpr ⟨he,hv⟩⟩)
    exact distinguished_boundary_unused_between G A B hAB p e (hUReal i he)
      (hOrd _ (Or.inl rfl)) (hOrd _ (Or.inr rfl))
  have hTwo (i : Fin n) (hi : i ∈ items) : (U i).card = 2 := by
    obtain ⟨hi,ht,hn⟩ := mem_filter.mp hi
    exact ((hShape i hi).2.2.1 ht).resolve_left hn.ne_empty
  have hCountA := boundary_surplus_two_edge_count G A B hAB items U a hTwo
    (fun i hi => hBetween i (mem_filter.mp hi).1)
    (fun i hi j hj => hUDis i j) hOutside false
  have hCount : 2 * items.card ≤ Fintype.card V * a :=
    hCountA.trans (Nat.mul_le_mul_right a (card_le_univ A))
  obtain ⟨Y,hWY,hYMatch,hYDis,hYSize,hYEx,hYOut,hYParity,hYUnion⟩ :=
    exists_boundary_surplus_distribution P G A B hAB items selected extra U W a hExtra
      (by rwa [hr]) (fun i _ => hUMatch i) hWMatch
      (fun i hi => (hTwo i hi).le) (fun i _ => hUReal i)
      (fun i hi q => (hUParity i q).trans (by rw [(mem_filter.mp hi).2.1,ite_self]))
      (fun i hi => hBetween i (mem_filter.mp hi).1) hWOut
      (fun i _ j _ => hUDis i j) hWDis (fun i hi => hUW i (mem_filter.mp hi).1) hOutside
  let l := selected.card
  let idx : Fin l ≃ ↥selected := selected.equivFin.symm
  let Y' (i : Fin l) := Y (idx i).val
  let label (d : Bool) := if d then P.join.2 else P.join.1
  have hYSmall (i : Fin l) : (boundaryColorVertices G (Y' i)).card ≤
      16 + 2 * s + 4 * (2 * (items.card / r + 1)) := by
    have h := hYSize (idx i).val
    rw [hr] at h
    exact h.trans (Nat.add_le_add_right (hWSize (idx i).val (idx i).property) _)
  have hYP (i : Fin l) (d : Bool) :
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2))
        (Y' i ∩ P.real G) (label d)).card % 2 = (P.shore {label d}).card % 2 := by
    have hc := (idx i).property
    change (quotientIncidences _ (Y (idx i).val ∩ P.real G) (label d)).card % 2 = _
    rw [hYParity _ hc,hWCross _ hc,hFParity _ hc]
    have hq : label d = P.join.1 ∨ label d = P.join.2 := by cases d <;> simp [label]
    rw [ite_eq_left hq]
    exact (distinguished_boundary_core_shore_parity A B hAB M hPerfect d).symm
  obtain ⟨H,hYH,hHAdd,hHMatch,hHDis,hHRes⟩ := hPack P G A B hAB label Y' h a r items.card
    hN hDense hReg hκr hCount (by simpa [Fintype.card_fin,l] using hPaletteHalf) hSmall
    (fun i v hv => (congrArg Finset.card (hYEx _ (idx i).property v hv)).trans
      (hWComplete _ (idx i).property v hv))
    (fun i v => hYMatch _ (idx i).property v)
    (fun i j h => hYDis _ (idx i).property _ (idx j).property
      (fun hh => h (idx.injective (Subtype.ext hh)))) hYSmall
    (fun d i e he => hYOut _ (idx i).property e he d)
    (fun d => by
      intro S T R hd
      obtain ⟨hs,hm,he⟩ := hCores d hd
      obtain ⟨hST,hTZ⟩ := distinguished_boundary_core_shore A B hAB p d hd
      exact ⟨hST,hTZ,hs,hm,he,fun i => hYP i d⟩)
  refine ⟨l,H,paths.biUnion U,hPaletteHalf,hHMatch,hHDis,?_,?_,?_,hHRes⟩
  · ext e
    constructor
    · intro he
      obtain ⟨heR,heH⟩ := mem_sdiff.mp he
      have hW (heF : e ∈ selected.biUnion F) : e ∈ selected.biUnion W := by
        obtain ⟨c,hc,heF⟩ := mem_biUnion.mp heF
        have heW : e ∈ W c ∩ P.real G := by rwa [hWCross c hc]
        exact mem_biUnion.mpr ⟨c,hc,(mem_inter.mp heW).1⟩
      have hY (heY : e ∈ selected.biUnion Y) : False := by
        obtain ⟨c,hc,heY⟩ := mem_biUnion.mp heY
        let i := idx.symm ⟨c,hc⟩
        have heY' : e ∈ Y' i := by simpa only [Y',i,idx.apply_symm_apply] using heY
        exact heH (mem_biUnion.mpr ⟨i,mem_univ _,hYH i heY'⟩)
      have heCross : e ∈ selected.biUnion F ∪ unused.biUnion U := by rwa [hCross]
      rcases mem_union.mp heCross with heF | heU
      · apply (hY _).elim
        rw [hYUnion]
        exact mem_union_left _ (hW heF)
      · obtain ⟨i,hi,heU⟩ := mem_biUnion.mp heU
        by_cases ht : t i = 1
        · exact mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,ht⟩⟩,heU⟩
        · have ht0 : t i = 0 := by have := (hUSize i).2; omega
          have hiI : i ∈ items := mem_filter.mpr ⟨hi,ht0,⟨e,heU⟩⟩
          apply (hY _).elim
          rw [hYUnion]
          exact mem_union_right _ (mem_biUnion.mpr ⟨i,hiI,heU⟩)
    · intro he
      obtain ⟨i,hi,heU⟩ := mem_biUnion.mp he
      obtain ⟨hiUnused,hiPath⟩ := mem_inter.mp hi
      have hi1 : t i = 1 := (mem_filter.mp hiPath).2
      have heR := hUReal i heU
      refine mem_sdiff.mpr ⟨heR,?_⟩
      intro heH
      obtain ⟨j,_,heH⟩ := mem_biUnion.mp heH
      have heY' : e ∈ Y' j := by
        by_contra hn
        rcases hHAdd j e heH hn with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact (P.mem_real_iff G e).mp heR
            ((distinguished_boundary_part_first A B p ha).trans (distinguished_boundary_part_first A B p hb).symm)
        · exact (P.mem_real_iff G e).mp heR
            ((distinguished_boundary_part_second A B hAB p ha).trans
              (distinguished_boundary_part_second A B hAB p hb).symm)
      have heY : e ∈ selected.biUnion Y := mem_biUnion.mpr ⟨(idx j).val,(idx j).property,heY'⟩
      rw [hYUnion] at heY
      rcases mem_union.mp heY with heW | heI
      · obtain ⟨c,hc,heW⟩ := mem_biUnion.mp heW
        have heF : e ∈ F c := by rw [← hWCross c hc]; exact mem_inter.mpr ⟨heW,heR⟩
        exact Finset.disjoint_left.mp (hDisBase c hc i hiUnused) heF heU
      · obtain ⟨k,hk,heK⟩ := mem_biUnion.mp heI
        have hk0 := (mem_filter.mp hk).2.1
        have hne : i ≠ k := fun h => by rw [h,hk0] at hi1; contradiction
        exact Finset.disjoint_left.mp (hUDis i k hne) heU heK
  · have hd : (paths : Set (Fin n)).PairwiseDisjoint U := fun i _ j _ => hUDis i j
    rw [card_biUnion hd]
    have hs (i : Fin n) (hi : i ∈ paths) : (U i).card = 1 :=
      (hShape i (mem_inter.mp hi).1).2.1 (mem_filter.mp (mem_inter.mp hi).2).2
    rw [sum_congr rfl hs]
    simpa using hLeft
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact hBetween i (mem_inter.mp hi).1 e he

set_option maxHeartbeats 1000000 in
/-- Apply the second deletion directly to the first residual's
degree and reserve bound (5.19), with the extra palette prescribed
by the paper. -/
theorem exists_boundary_second_deletion_of_first_bounds (α c δ κ ν τ σ₀ : ℝ) (s : ℕ)
    (hα : 0 < α) (hc : 0 < c) (hδ : 0 < δ) (hδOne : δ ≤ 1) (hδc : δ ≤ c * α / 3)
    (hκ : 0 < κ) (hκsmall : κ ≤ 1 / 8)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ δ/8) (hσ₀ : 0 < σ₀) :
    ∃ (η ε ν' : ℝ) (N : ℕ), 0 < η ∧ η ≤ 1 ∧ 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] (G : MultiGraph V) (A B : Finset V) (_hAB : Disjoint A B)
        (M : SimpleGraph V) (_hPerfect : ∀ v, ∃! w, M.Adj v w) (k h a r₀ : ℕ),
      let Z := (A ∪ B)ᶜ
      let p := boundaryPatternOfMatching M A B Z
      let P := distinguishedBoundaryQuotient A B p
      N ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ k →
      G.IsRegularOfDegree h → G.NoOddOverfull h →
      (a : ℝ) + 1 ≤ ε * Fintype.card V → Z.card ≤ s →
      c * k / 3 ≤ (r₀ : ℝ) → r₀ ≤ h →
      (h : ℝ) ≤ r₀ + (η * k + boundaryPatternBound Z.card +
        (((2 * Z.card : ℕ) : ℝ) * (((s : ℝ) + 2) * a) + (2 : ℝ) ^ (Z.card + 2) * (2 * a)) / η) →
      p.internalPairs.card + (if B.Nonempty then 2 else 1) ≤ 4 →
      (∀ j, boundaryResourceUsed j p = true → r₀ ≤ (boundaryResourceCopies G A B j).card) →
      (∀ d : Bool, let S := if d then B else A
        let R := G.supportGraph.induce (S : Set V)
        S.Nonempty → α * (Fintype.card V : ℝ) ≤ S.card ∧
          (∀ v : ↥S, h - a ≤ R.degree v) ∧ ExpandsInside R ν τ univ) →
      ∃ (ℓ : ℕ) (H : Fin ℓ → Finset (Copies G)) (left : Finset (Copies G)),
        2 * ℓ ≤ h ∧ 8 * (h - r₀ + a) ≤ h ∧
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (∀ c d, c ≠ d → Disjoint (H c) (H d)) ∧
        (P.real G \ univ.biUnion H = left) ∧
        left.card = (if P.oddCase then h - ℓ else 0) ∧
        (∀ e ∈ left, ((ends G e).1 ∈ A ∧ (ends G e).2 ∈ B) ∨
          ((ends G e).2 ∈ A ∧ (ends G e).1 ∈ B)) ∧
        ∀ d : Bool, let S := if d then B else A
          S.Nonempty → ∃ (R : SimpleGraph ↥S) (hR : R ≤ G.supportGraph.induce (S : Set V)),
            ExpandsInside R ν' σ₀ univ ∧
            ∀ c, Disjoint (H c) (ordinaryCoreCopies G S R hR) := by
  obtain ⟨η,ε₁,N₁,hη,hηOne,hε₁,hNum⟩ :=
    exists_boundary_second_deletion_parameters α c κ s hα hc hκ hκsmall
  obtain ⟨ε₂,ν',N₂,hε₂,hν',hDel⟩ := exists_boundary_second_deletion.{u}
    α δ κ ν τ σ₀ s hα hδ hδOne hκ hν hντ hτ hσ₀
  refine ⟨η,min ε₁ ε₂,ν',max N₁ N₂,hη,hηOne,lt_min hε₁ hε₂,hν',?_⟩
  intro V _ G A B hAB M hPerfect k h a r₀ Z p P hN hk hReg hOdd hA hZ hMass hRh hUpper hPairs hRes hCore
  let r := ⌈κ * (h : ℝ)⌉₊
  have hN₁' := (le_max_left N₁ N₂).trans hN
  have hN₂' := (le_max_right N₁ N₂).trans hN
  have hA₁ : (a : ℝ) + 1 ≤ ε₁ * Fintype.card V :=
    hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hA₂ : (a : ℝ) + 1 ≤ ε₂ * Fintype.card V :=
    hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hD : δ * (Fintype.card V : ℝ) ≤ h := by
    have hh : (r₀ : ℝ) ≤ h := by exact_mod_cast hRh
    have hαk := mul_le_mul_of_nonneg_left hk hc.le
    have hδn := mul_le_mul_of_nonneg_right hδc (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    nlinarith only [hαk,hδn,hMass,hh]
  obtain ⟨h8,hRoom,hReserve,hHalf⟩ :=
    hNum (Fintype.card V) k h r₀ a Z.card hN₁' hk hMass hRh hZ hA₁ hUpper
  obtain ⟨ℓ,H,left,hℓ,hHP,hHD,hLeft,hCard,hBetween,hRetained⟩ :=
    hDel G A B hAB M hPerfect h a r₀ r hN₂' hD hReg hOdd hA₂ hZ hPairs hRes
      (Nat.le_ceil _) h8 hRoom hReserve.le hHalf hCore
  have hMax : h - r₀ ≤ max a (h - r₀) := le_max_right _ _
  exact ⟨ℓ,H,left,hℓ,by omega,hHP,hHD,hLeft,hCard,hBetween,hRetained⟩

end OverfullWork.ChenShan
