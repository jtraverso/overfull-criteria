module

public import OverfullWork.ChenShanProposition530FourOdd

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring KLOS
open scoped Classical

universe u l
variable {V : Type u} {Q : Type l} [Fintype V]

set_option maxHeartbeats 650000 in
/-- The odd-cut test for one ordinary core and at most three independent
contraction vertices. An odd localized shore of size three has at most
one core vertex, so all its internal copies meet that vertex. -/
theorem lemma530_three_independent_exceptions_odd_cuts
    (G : MultiGraph V) (S : Finset V) (k a : ℕ)
    (hReg : G.IsRegularOfDegree k) (hEven : Even (Fintype.card V)) (hExc : Sᶜ.card ≤ 3)
    (hInd : ∀ v ∉ S, ∀ w ∉ S, G.mult s(v,w) = 0)
    (hk : 0 < k) (ha : 10*a ≤ k)
    (K : SimpleGraph ↥S) (hK : K ≤ G.supportGraph.induce (S : Set V))
    (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : τ ≤ 1/2)
    (hMin : ∀ v, k-a ≤ K.degree v) (hExp : ExpandsInside K ν τ univ)
    (hRange : τ * S.card ≤ (k : ℝ)/10) (hScale : (k : ℝ) < (ν*S.card)^2) :
    ∀ X : Finset V, Odd X.card → k ≤ G.cutSize X := by
  intro X hOdd
  by_contra! hSmall
  have hNear := ordinary_core_cut_localization G ({()} : Finset Unit) (fun _ => S) (fun _ => K)
    (fun i _ j _ hn => (hn (Subsingleton.elim i j)).elim) (fun _ _ => hK)
    k a 0 hk ha (by simp) ν τ hν hτ (fun _ _ => hMin) (fun _ _ => hExp)
    (fun _ _ => hRange) (fun _ _ => by simpa using hScale) X (by simpa using hSmall.le)
  have hNear' : min (ordinaryCoreShore S X).card (ordinaryCoreShore S X)ᶜ.card ≤ 1 := by
    simpa only [sum_singleton] using hNear
  have hCompl : (ordinaryCoreShore S X)ᶜ = ordinaryCoreShore S Xᶜ := by
    ext v
    simp [ordinaryCoreShore]
  rw [hCompl,ordinary_core_shore_card,ordinary_core_shore_card] at hNear'
  have hGood (Y : Finset V) (hY : Odd Y.card) (hInt : (Y ∩ S).card ≤ 1) :
      k ≤ G.cutSize Y := by
    let Z := Y \ S
    have hDiff : Z.card ≤ 3 :=
      (card_le_card (fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2)).trans hExc
    have hSum := card_sdiff_add_card_inter Y S
    have hCard : Y.card = 1 ∨ Y.card = 3 := by
      have hh := Nat.odd_iff.mp hY
      change Z.card + (Y ∩ S).card = Y.card at hSum
      omega
    rcases hCard with hOne | hThree
    · obtain ⟨v,rfl⟩ := card_eq_one.mp hOne
      rw [CanonicalAdmissibility.cut_singleton,hReg]
    have hInternal : G.twiceInternal Z = 0 := by
      unfold MultiGraph.twiceInternal
      apply sum_eq_zero
      intro v hv
      apply sum_eq_zero
      intro w hw
      exact hInd v (mem_sdiff.mp hv).2 w (mem_sdiff.mp hw).2
    have hYInternal : G.twiceInternal Y ≤ 2*k := by
      by_cases he : (Y ∩ S).card = 0
      · have hZ : Z = Y := by
          have hi := card_eq_zero.mp he
          exact sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr hi)
        rw [← hZ,hInternal]
        omega
      · obtain ⟨v,hv⟩ := card_eq_one.mp (show (Y ∩ S).card = 1 by omega)
        have hvS : v ∈ S := (mem_inter.mp (hv.symm ▸ mem_singleton_self v)).2
        have hNot : v ∉ Z := fun hz => (mem_sdiff.mp hz).2 hvS
        have hY' : Y = insert v Z := by
          ext w
          by_cases hw : w ∈ S
          · have heq : w ∈ Y ↔ w = v := by
              rw [← mem_singleton,← hv]
              simp [hw]
            simp [Z,hw,heq]
          · have hne : w ≠ v := fun h => hw (h.symm ▸ hvS)
            simp [Z,hw,hne]
        have hd : (∑ w ∈ Z, G.mult s(v,w)) ≤ k := by
          rw [← hReg v,MultiGraph.degree_eq_sum_mult]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [hY',InducedEdgeExchange.twice_internal_insert G Z v hNot,hInternal]
        omega
    have hRec := G.regular_cut_identity hReg Y
    rw [hThree] at hRec
    omega
  rcases min_le_iff.mp hNear' with h | h
  · exact hSmall.not_ge (hGood X hOdd (by simpa only [inter_comm] using h))
  · have hh := hGood Xᶜ (MultiGraph.odd_card_compl hEven hOdd) (by simpa only [inter_comm] using h)
    rw [G.cutSize_compl] at hh
    exact hSmall.not_ge hh

omit [Fintype V] in
/-- The set of colors that are not stars at the chosen center can be
deleted together, leaving a palette consisting entirely of such stars. -/
theorem lemma530_select_off_center_forests
    (P : QuotientParts V Q) (G : MultiGraph V) (k : ℕ)
    (L : Fin k → Finset (Copies G)) (q : Q)
    (hShape : ∀ c, Lemma530ForestDegrees
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c))
    (hDom : 9*k < 10 * ((univ : Finset (Fin k)).filter (fun c =>
      (quotientIncidences (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) q).card = 3)).card) :
    let ep := fun e => (P.part (ends G e).1,P.part (ends G e).2)
    ∃ (r : ℕ) (off : Fin r ↪ Fin k) (star : Fin (k-r) ↪ Fin k),
      10*r < k ∧ (∀ c : Fin k, (∃ j, off j = c) ↔ (quotientIncidences ep (L c) q).card ≠ 3) ∧
      (∀ c : Fin k, (∃ j, star j = c) ↔ (quotientIncidences ep (L c) q).card = 3) ∧
      (∀ c i, (quotientIncidences ep (L (star c)) i).card = if i = q then 3 else 1) := by
  intro ep
  let d := fun c => (quotientIncidences ep (L c) q).card
  let A : Finset (Fin k) := univ.filter (fun c => d c ≠ 3)
  let B : Finset (Fin k) := univ.filter (fun c => d c = 3)
  let r := A.card
  have hTotal : B.card + A.card = k := by
    unfold A B
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have hr : 10*r < k := by
    change 9*k < 10*B.card at hDom
    omega
  have hB : B.card = k-r := by omega
  let eA := (A.equivFinOfCardEq (rfl : A.card = r)).symm
  let eB := (B.equivFinOfCardEq hB).symm
  let off := eA.toEmbedding.trans (Function.Embedding.subtype _)
  let star := eB.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨r,off,star,hr,?_,?_,?_⟩
  · intro c
    exact ⟨fun ⟨j,hj⟩ => hj ▸ (mem_filter.mp (eA j).property).2,fun hc =>
      ⟨eA.symm ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩,by simp [off]⟩⟩
  · intro c
    exact ⟨fun ⟨j,hj⟩ => hj ▸ (mem_filter.mp (eB j).property).2,fun hc =>
      ⟨eB.symm ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩,by simp [star]⟩⟩
  · intro c i
    have h₃ : d (star c) = 3 := (mem_filter.mp (eB c).property).2
    rcases hShape (star c) with h | ⟨j,h⟩
    · have hq := h q
      change d (star c) = 1 at hq
      omega
    · have he : q = j := by
        by_contra hn
        have hq := h q
        change d (star c) = _ at hq
        rw [ite_eq_right hn] at hq
        omega
      simpa only [he] using h i

noncomputable local instance (priority := high) dominantCopyDecEq (G : MultiGraph V) :
    DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 650000 in
/-- In the dominant-star case, complete and remove the colors that
are not stars at the chosen center. Preserve the remaining star
boundary and the expansion of each core. -/
theorem exists_lemma530_dominant_completed_palette (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} {Q : Type l} [Fintype V] [Fintype Q]
        (P : QuotientParts V Q) (G : MultiGraph V) (k a : ℕ)
        (L : Fin k → Finset (Copies G)) (q : Q),
      let S (i : Q) := P.shore {i}
      let ep := fun e => (P.part (ends G e).1,P.part (ends G e).2)
      G.IsRegularOfDegree k → Fintype.card Q = 4 → (∀ i, Odd (S i).card) →
      (∀ e, e ∈ P.real G ↔ e ∈ univ.biUnion L) →
      (Pairwise fun c d => Disjoint (L c) (L d)) →
      (∀ c v, (quotientIncidences (ends G) (L c) v).card ≤ 1) →
      (∀ c, Lemma530ForestDegrees ep (L c)) →
      9*k < 10 * ((univ : Finset (Fin k)).filter (fun c =>
        (quotientIncidences ep (L c) q).card = 3)).card →
      (∀ i v, v ∈ S i → crossingIncidence G (S i) v ≤ a) →
      (∀ i, N ≤ (S i).card) → (∀ i, α * (S i).card ≤ (k : ℝ)) →
      (∀ i, (k : ℝ)/10 ≤ k - γ * (S i).card) →
      (∀ i v, |((G.supportGraph.induce (S i : Set V)).degree v : ℝ) - k| ≤ ε * (S i).card) →
      (∀ i, ExpandsInside (G.supportGraph.induce (S i : Set V)) ν τ univ) →
      (∀ i, (8 : ℝ) ≤ ε * (S i).card ∧ (a : ℝ) ≤ ε * (S i).card) →
      ∃ (r : ℕ) (H : Fin r → Finset (Copies G)) (L' : Fin (k-r) → Finset (Copies G)),
        let left := univ \ univ.biUnion H
        let R := boundaryGraphOfCopies G left
        10*r < k ∧
        (∀ c v, (quotientIncidences (ends G) (H c) v).card = 1) ∧
        (Pairwise fun c d => Disjoint (H c) (H d)) ∧
        R.IsRegularOfDegree (k-r) ∧
        (∀ e, e ∈ left ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L') ∧
        (∀ i, ExpandsInside (R.supportGraph.induce (S i : Set V)) ν' σ₀ univ) ∧
        (Pairwise fun c d => Disjoint (L' c) (L' d)) ∧
        (∀ c v, (quotientIncidences (ends G) (L' c) v).card ≤ 1) ∧
        ∀ c i, (quotientIncidences ep (L' c) i).card = if i = q then 3 else 1 := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ := exists_lemma530_completed_boundary_palette.{u,l}
    α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V Q _ _ P G k a L q S ep hReg hOrder hOdd hCover hDis hMatch hShape hDom
    hExterior hSize hDensity hReserve hDegree hExp hBudget
  obtain ⟨r,off,star,hr,hOff,hStar,hStarDegree⟩ := lemma530_select_off_center_forests P G k L q hShape hDom
  let A (c : Fin r) := L (off c)
  let D (c : Fin (k-r)) := L (star c)
  have hReal (c : Fin k) : L c ⊆ P.real G := by
    intro e he
    exact (hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)
  have hAD : Pairwise fun c d => Disjoint (A c) (A d) :=
    fun _ _ hn => hDis (fun h => hn (off.injective h))
  have hLoad (v : V) : (univ.filter (fun c => v ∈ boundaryColorVertices G (A c))).card ≤ a := by
    let i := P.part v
    have hv : v ∈ S i := by simp [i,S,QuotientParts.shore]
    exact (boundary_matching_exterior_load G (S i) univ A v hv
      (fun c _ e he => lemma530_ends_in_shore P G i e (hReal (off c) he))
      (fun _ _ _ _ hn => hAD hn)).trans (hExterior i v hv)
  have hFoot (c : Fin r) : (boundaryColorVertices G (A c)).card ≤ 8 :=
    (boundaryColorVertices_card_le G (A c)).trans (by
      have h := lemma530_forest_copy_bound ep (A c) hOrder
        (fun e he => (P.mem_real_iff G e).mp (hReal (off c) he)) (hShape (off c))
      omega)
  have hParity (c : Fin r) (i : Q) :
      (quotientIncidences ep (A c) i).card % 2 = (S i).card % 2 := by
    rw [Nat.odd_iff.mp (hOdd i)]
    rcases hShape (off c) with h | ⟨j,h⟩
    · change (quotientIncidences ep (L (off c)) i).card % 2 = 1
      rw [h i]
    · change (quotientIncidences ep (L (off c)) i).card % 2 = 1
      rw [h i]
      split <;> decide
  have hrR : (r : ℝ) ≤ (k : ℝ)/10 := by
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by exact_mod_cast (by omega : r * 10 ≤ k))
  obtain ⟨H,hPerfect,hHDis,hR,hResidual,hExp'⟩ := hPack P G k a r 8 A hReg
    (fun c => hReal (off c)) (fun c => hMatch (off c)) hAD hParity hLoad hFoot hSize hDensity
    (fun i => hrR.trans (hReserve i)) hDegree hExp (fun i => (hBudget i).1) (fun i => (hBudget i).2)
  refine ⟨r,H,D,hr,hPerfect,hHDis,hR,?_,hExp',
    (fun _ _ hn => hDis (fun h => hn (star.injective h))),fun c => hMatch (star c),hStarDegree⟩
  intro e
  rw [hResidual]
  constructor
  · intro he
    obtain ⟨heR,heOff⟩ := mem_sdiff.mp he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp ((hCover e).mp heR)
    by_cases hd : (quotientIncidences ep (L c) q).card = 3
    · obtain ⟨i,rfl⟩ := (hStar c).mpr hd
      exact mem_biUnion.mpr ⟨i,mem_univ _,hc⟩
    · obtain ⟨i,rfl⟩ := (hOff c).mpr hd
      exact (heOff (mem_biUnion.mpr ⟨i,mem_univ _,hc⟩)).elim
  · intro he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    refine mem_sdiff.mpr ⟨hReal (star c) hc,?_⟩
    intro he
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp he
    have hn : off d ≠ star c := fun h =>
      ((hOff (off d)).mp ⟨d,rfl⟩) (h.symm ▸ ((hStar (star c)).mp ⟨c,rfl⟩))
    exact Finset.disjoint_left.mp (hDis hn) hd hc

omit [Fintype V] in
/-- Every joining copy in a retained star touches its center. In
particular the three outside labels are pairwise nonadjacent. -/
theorem lemma530_star_copies_touch_center {E : Type*} [Fintype Q]
    (ep : E → Q × Q) (A : Finset E) (q : Q) (hOrder : Fintype.card Q = 4)
    (hLoop : ∀ e ∈ A, (ep e).1 ≠ (ep e).2)
    (hStar : ∀ i, (quotientIncidences ep A i).card = if i = q then 3 else 1) :
    ∀ e ∈ A, Incident ep e q := by
  have hC := lemma530_forest_copy_bound ep A hOrder hLoop (Or.inr ⟨q,hStar⟩)
  have hc : (quotientIncidences ep A q).card = 3 := by rw [hStar,ite_eq_left rfl]
  have he : quotientIncidences ep A q = A :=
    eq_of_subset_of_card_le (filter_subset _ _) (hC.trans hc.ge)
  intro e heA
  have hx : e ∈ quotientIncidences ep A q := he.symm ▸ heA
  exact (mem_filter.mp hx).2

/-- Each outside leaf has a tight boundary after the second deletion. -/
theorem lemma530_dominant_leaf_boundary_card
    (P : QuotientParts V Q) (G : MultiGraph V) (F : Finset (Copies G))
    (k : ℕ) (L : Fin k → Finset (Copies G)) (q i : Q) (hi : i ≠ q)
    (hCover : ∀ e, e ∈ F ∧ e ∈ P.real G ↔ e ∈ univ.biUnion L)
    (hDis : Pairwise fun c d => Disjoint (L c) (L d))
    (hStar : ∀ c j, (quotientIncidences
      (fun e => (P.part (ends G e).1,P.part (ends G e).2)) (L c) j).card =
        if j = q then 3 else 1) :
    (crossingCopies (ends G) F (P.shore {i})).card = k := by
  let B (c : Fin k) := crossingCopies (ends G) (L c) (P.shore {i})
  have hReal (c : Fin k) : L c ⊆ P.real G := fun e he =>
    ((hCover e).mpr (mem_biUnion.mpr ⟨c,mem_univ _,he⟩)).2
  obtain ⟨hCut,_,_⟩ := lemma530_four_odd_boundary_profiles P G F k L hCover
    (fun c => Or.inr ⟨q,hStar c⟩)
  have hEach (c : Fin k) : (B c).card = 1 := by
    change (crossingCopies (ends G) (L c) (P.shore {i})).card = 1
    rw [lemma530_joining_boundary_eq P G (L c) (hReal c) i,hStar,ite_eq_right hi]
  change (crossingCopies (ends G) F (P.shore {i})).card = k
  rw [hCut i,card_biUnion]
  · change ∑ c, (B c).card = k
    simp [hEach]
  · exact fun c _ d _ hn => (hDis hn).mono (filter_subset _ _) (filter_subset _ _)

end OverfullWork.ChenShan
