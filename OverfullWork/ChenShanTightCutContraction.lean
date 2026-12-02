module

public import OverfullWork.ChenShanPerfectMatchingMarginals
public import OverfullWork.ChenShanTightCutCoupling
public import Mathlib.Algebra.BigOperators.Option

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The amount of a fractional matching crossing a vertex cut. -/
noncomputable def fractionalCutMass (x : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ Aᶜ, x s(u,v)

theorem fractionalCutMass_compl (x : Sym2 V → ℝ) (A : Finset V) :
    fractionalCutMass x Aᶜ = fractionalCutMass x A := by
  unfold fractionalCutMass
  rw [compl_compl,sum_comm]
  exact sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => congrArg x Sym2.eq_swap))

/-- Keep the vertices of `A` and contract its complement to `none`.
The new edge at each retained vertex carries its entire crossing row. -/
noncomputable def contractedMatchingVector (x : Sym2 V → ℝ) (A : Finset V) :
    Sym2 (Option ↥A) → ℝ :=
  Sym2.lift ⟨fun u v => match u,v with
    | some a,some b => x s(a.val,b.val)
    | some a,none | none,some a => ∑ b ∈ Aᶜ, x s(a.val,b)
    | none,none => 0,
    by intro u v; cases u <;> cases v <;> first | rfl | exact congrArg x Sym2.eq_swap⟩

@[simp] theorem contractedMatchingVector_some_some (x : Sym2 V → ℝ) (A : Finset V)
    (u v : ↥A) :
    contractedMatchingVector x A s(some u,some v) = x s(u.val,v.val) := rfl

@[simp] theorem contractedMatchingVector_some_none (x : Sym2 V → ℝ) (A : Finset V)
    (u : ↥A) :
    contractedMatchingVector x A s(some u,none) = ∑ v ∈ Aᶜ, x s(u.val,v) := rfl

@[simp] theorem contractedMatchingVector_none_some (x : Sym2 V → ℝ) (A : Finset V)
    (u : ↥A) :
    contractedMatchingVector x A s(none,some u) = ∑ v ∈ Aᶜ, x s(u.val,v) := rfl

@[simp] theorem contractedMatchingVector_none_none (x : Sym2 V → ℝ) (A : Finset V) :
    contractedMatchingVector x A s(none,none) = 0 := rfl

def retainedCutEmbedding (A : Finset V) : ↥A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

private theorem mapped_retained_complement (A : Finset V) (U : Finset ↥A) :
    (Uᶜ.map (retainedCutEmbedding A)) ∪ Aᶜ = (U.map (retainedCutEmbedding A))ᶜ := by
  ext v
  by_cases hv : v ∈ A
  · have hMap (T : Finset ↥A) : v ∈ T.map (retainedCutEmbedding A) ↔ (⟨v,hv⟩ : ↥A) ∈ T := by
      rw [mem_map]
      exact ⟨fun ⟨w,hw,he⟩ => (Subtype.ext he : w = ⟨v,hv⟩) ▸ hw,
        fun hw => ⟨⟨v,hv⟩,hw,rfl⟩⟩
    simp only [mem_union,mem_compl,hv,not_true_eq_false,or_false,hMap]
  · have hOff (T : Finset ↥A) : v ∉ T.map (retainedCutEmbedding A) := by
      rintro hm
      obtain ⟨w,_,rfl⟩ := mem_map.mp hm
      exact hv w.property
    simp [hv,hOff]

/-- The cut of a set of retained vertices has its original weight.
This identity is also valid before imposing the tight-cut equation. -/
theorem contractedMatchingVector_cut_map (x : Sym2 V → ℝ) (A : Finset V) (U : Finset ↥A) :
    fractionalCutMass (contractedMatchingVector x A) (U.map Function.Embedding.some) =
      fractionalCutMass x (U.map (retainedCutEmbedding A)) := by
  letI : DecidableEq (Option ↥A) := Classical.decEq _
  have hOption : (U.map Function.Embedding.some)ᶜ = insertNone Uᶜ := by
    ext o
    cases o <;> simp
  unfold fractionalCutMass
  rw [hOption,sum_map,sum_map]
  apply sum_congr rfl
  intro u _
  rw [Function.Embedding.some_apply,sum_insertNone]
  simp only [contractedMatchingVector_some_none,contractedMatchingVector_some_some]
  change (∑ v ∈ Aᶜ, x s(u.val,v)) + (∑ v ∈ Uᶜ, x s(u.val,v.val)) =
    ∑ v ∈ (U.map (retainedCutEmbedding A))ᶜ, x s(u.val,v)
  rw [← mapped_retained_complement A U]
  have hDis : Disjoint (Uᶜ.map (retainedCutEmbedding A)) Aᶜ := by
    apply Finset.disjoint_left.mpr
    rintro v hv hn
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact (mem_compl.mp hn) w.property
  rw [sum_union hDis,sum_map,add_comm]
  rfl

/-- Contracting the other side of a tight odd cut gives another
feasible perfect-matching vector. Odd cuts containing the contracted
vertex are checked by taking their complements. -/
theorem FractionalPerfectMatching.contract_tight_odd_cut {x : Sym2 V → ℝ}
    (h : FractionalPerfectMatching x) (A : Finset V)
    (hOdd : Odd A.card) (hTight : fractionalCutMass x A = 1) :
    FractionalPerfectMatching (contractedMatchingVector x A) := by
  let y := contractedMatchingVector x A
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    induction e using Sym2.inductionOn with
    | hf u v =>
      cases u <;> cases v <;> (simp only [contractedMatchingVector_some_some,
        contractedMatchingVector_some_none,contractedMatchingVector_none_some,
        contractedMatchingVector_none_none]; first | exact le_rfl | apply sum_nonneg; exact fun _ _ => h.nonneg _ | exact h.nonneg _)
  · intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u = v := (Sym2.mk_isDiag_iff).mp he
      subst v
      cases u with
      | none => rfl
      | some u => exact h.loopless _ (by simp)
  · intro u
    rw [univ_option,sum_insertNone]
    cases u with
    | none =>
      simp only [contractedMatchingVector_none_none,contractedMatchingVector_none_some,zero_add]
      rw [← sum_subtype A (fun _ => Iff.rfl) (fun u => ∑ v ∈ Aᶜ, x s(u,v))]
      exact hTight
    | some u =>
      simp only [contractedMatchingVector_some_none,contractedMatchingVector_some_some]
      rw [← sum_subtype A (fun _ => Iff.rfl) (fun v => x s(u.val,v)),add_comm,sum_add_sum_compl]
      exact h.degree _
  · have hEven : Even (Fintype.card (Option ↥A)) := by
      rw [Fintype.card_option,Fintype.card_coe]
      obtain ⟨n,hn⟩ := hOdd
      exact ⟨n+1,by omega⟩
    have hNoNone (S : Finset (Option ↥A)) (hs : Odd S.card) (hn : none ∉ S) :
        1 ≤ fractionalCutMass y S := by
      have hMap : S.eraseNone.map Function.Embedding.some = S := by
        rw [map_some_eraseNone,erase_eq_of_notMem hn]
      have hS : Odd (S.eraseNone.map (retainedCutEmbedding A)).card := by
        rw [card_map,card_eraseNone_of_not_mem hn]
        exact hs
      rw [← hMap,contractedMatchingVector_cut_map]
      exact h.odd_cut _ hS
    intro S hs
    change 1 ≤ fractionalCutMass y S
    by_cases hn : none ∈ S
    · rw [← fractionalCutMass_compl y S]
      have h := hNoNone Sᶜ (SimpleGraph.MultiGraph.odd_card_compl hEven hs) (by simpa using hn)
      convert h
    · exact hNoNone S hs hn

/-- Feasibility already forces the original vertex order to be even. -/
theorem FractionalPerfectMatching.even_order {x : Sym2 V → ℝ}
    (h : FractionalPerfectMatching x) : Even (Fintype.card V) := by
  apply Nat.not_odd_iff_even.mp
  intro hOdd
  have hCut := h.odd_cut univ (by simpa only [card_univ] using hOdd)
  simp at hCut
  linarith only [hCut]

/-- Both contractions are feasible and strictly smaller when neither
side of the tight odd cut is a singleton. -/
theorem FractionalPerfectMatching.contract_both_sides {x : Sym2 V → ℝ}
    (h : FractionalPerfectMatching x) (A : Finset V)
    (hOdd : Odd A.card) (hTight : fractionalCutMass x A = 1)
    (hA : 1 < A.card) (hB : 1 < Aᶜ.card) :
    FractionalPerfectMatching (contractedMatchingVector x A) ∧
      FractionalPerfectMatching (contractedMatchingVector x Aᶜ) ∧
      Fintype.card (Option ↥A) < Fintype.card V ∧
      Fintype.card (Option ↥(Aᶜ : Finset V)) < Fintype.card V := by
  have hOddB := SimpleGraph.MultiGraph.odd_card_compl h.even_order hOdd
  have hTightB := (fractionalCutMass_compl x A).trans hTight
  refine ⟨h.contract_tight_odd_cut A hOdd hTight,
    h.contract_tight_odd_cut Aᶜ hOddB hTightB,?_,?_⟩
  all_goals
    rw [Fintype.card_option,Fintype.card_coe]
    have hs := card_add_card_compl A
    omega

/-- Rejoin two contracted matching graphs along the chosen original
crossing edge. The adjacencies within each shore are retained. -/
def gluedCutMatching {A B : Type*}
    (L : SimpleGraph (Option A)) (R : SimpleGraph (Option B)) (a : A) (b : B) :
    SimpleGraph (A ⊕ B) where
  Adj u v := match u,v with
    | .inl x,.inl y => L.Adj (some x) (some y)
    | .inr x,.inr y => R.Adj (some x) (some y)
    | .inl x,.inr y => x = a ∧ y = b
    | .inr x,.inl y => y = a ∧ x = b
  symm := ⟨by rintro (u|u) (v|v) h; exacts [h.symm,h,h,h.symm]⟩
  loopless := ⟨by rintro (x|y) h; exacts [L.loopless.irrefl _ h,R.loopless.irrefl _ h]⟩

private theorem contracted_mate_inside {A : Type*} (L : SimpleGraph (Option A))
    (h : ∀ u, ∃! v, L.Adj u v) {a u : A} (ha : L.Adj none (some a)) (hu : u ≠ a) :
    ∃! v, L.Adj (some u) (some v) := by
  obtain ⟨v,hv,hvUniq⟩ := h (some u)
  cases v with
  | none =>
    obtain ⟨z,hz,hzUniq⟩ := h none
    exact (hu (Option.some.inj ((hzUniq _ hv.symm).trans (hzUniq _ ha).symm))).elim
  | some v =>
    exact ⟨v,hv,fun y hy => Option.some.inj (hvUniq _ hy)⟩

/-- The matching obtained by gluing covers every original vertex
exactly once, including the original endpoints of the shared label. -/
theorem gluedCutMatching_perfect {A B : Type*}
    (L : SimpleGraph (Option A)) (R : SimpleGraph (Option B)) (a : A) (b : B)
    (hL : ∀ u, ∃! v, L.Adj u v) (hR : ∀ u, ∃! v, R.Adj u v)
    (ha : L.Adj none (some a)) (hb : R.Adj none (some b)) :
    ∀ u, ∃! v, (gluedCutMatching L R a b).Adj u v := by
  rintro (u|v)
  · by_cases hu : u = a
    · subst u
      refine ⟨.inr b,⟨rfl,rfl⟩,?_⟩
      rintro (x|y) h
      · obtain ⟨w,_,hw⟩ := hL (some a)
        have hs : L.Adj (some a) (some x) := h
        exact (Option.some_ne_none _ ((hw _ hs).trans (hw _ ha.symm).symm)).elim
      · exact congrArg Sum.inr h.2
    · obtain ⟨w,hw,hwU⟩ := contracted_mate_inside L hL ha hu
      refine ⟨.inl w,hw,?_⟩
      rintro (x|y) h
      · exact congrArg Sum.inl (hwU x h)
      · exact (hu h.1).elim
  · by_cases hv : v = b
    · subst v
      refine ⟨.inl a,⟨rfl,rfl⟩,?_⟩
      rintro (x|y) h
      · exact congrArg Sum.inl h.1
      · obtain ⟨w,_,hw⟩ := hR (some b)
        have hs : R.Adj (some b) (some y) := h
        exact (Option.some_ne_none _ ((hw _ hs).trans (hw _ hb.symm).symm)).elim
    · obtain ⟨w,hw,hwU⟩ := contracted_mate_inside R hR hb hv
      refine ⟨.inr w,hw,?_⟩
      rintro (x|y) h
      · exact (hv h.2).elim
      · exact congrArg Sum.inr (hwU y h)

/-- Recompose two laws whose contracted crossing edges retain their
original labels. The glued law preserves all internal edges and gives
each original crossing edge its prescribed marginal. -/
theorem gluedCutMatching_marginals {A B I J : Type*} [Fintype I] [Fintype J]
    (L : I → SimpleGraph (Option A)) (R : J → SimpleGraph (Option B))
    (a : I → A × B) (b : J → A × B) (p : I → ℝ) (q : J → ℝ) (x : A × B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hLeft : ∀ e, (∑ i ∈ univ.filter (fun i => a i = e), p i) = x e)
    (hRight : ∀ e, (∑ j ∈ univ.filter (fun j => b j = e), q j) = x e)
    (hL : ∀ i u, ∃! v, (L i).Adj u v) (hR : ∀ j u, ∃! v, (R j).Adj u v)
    (ha : ∀ i, 0 < p i → (L i).Adj none (some (a i).1))
    (hb : ∀ j, 0 < q j → (R j).Adj none (some (b j).2))
    (yL : A → A → ℝ) (yR : B → B → ℝ)
    (hyL : ∀ u v, (∑ i, if (L i).Adj (some u) (some v) then p i else 0) = yL u v)
    (hyR : ∀ u v, (∑ j, if (R j).Adj (some u) (some v) then q j else 0) = yR u v) :
    let w := tightCutCoupledWeight a b p q x
    let M := fun i j => gluedCutMatching (L i) (R j) (a i).1 (a i).2
    (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, 0 < w i j → ∀ u, ∃! v, (M i j).Adj u v) ∧
      (∑ i, ∑ j, w i j) = ∑ i, p i ∧
      (∀ u v, (∑ i, ∑ j, if (M i j).Adj (.inl u) (.inl v) then w i j else 0) = yL u v) ∧
      (∀ u v, (∑ i, ∑ j, if (M i j).Adj (.inr u) (.inr v) then w i j else 0) = yR u v) ∧
      (∀ u v, (∑ i, ∑ j, if (M i j).Adj (.inl u) (.inr v) then w i j else 0) = x (u,v)) := by
  intro w M
  obtain ⟨hRow,hCol,hNonneg,hZero⟩ := tightCutCoupling_marginals a b p q x hp hq
    (by intro e; convert hLeft e) (by intro e; convert hRight e)
  have hRow' (i : I) : (∑ j, w i j) = p i := hRow i
  have hCol' (j : J) : (∑ i, w i j) = q j := hCol j
  refine ⟨hNonneg,?_,by simp only [hRow'],?_,?_,?_⟩
  · intro i j hij
    have hTag : a i = b j := by by_contra h; exact hij.ne' (hZero i j h)
    have hp' : 0 < p i := hij.trans_le
      ((single_le_sum (fun j _ => hNonneg i j) (mem_univ j)).trans_eq (hRow' i))
    have hq' : 0 < q j := hij.trans_le
      ((single_le_sum (fun i _ => hNonneg i j) (mem_univ i)).trans_eq (hCol' j))
    exact gluedCutMatching_perfect (L i) (R j) (a i).1 (a i).2
      (hL i) (hR j) (ha i hp') ((congrArg Prod.snd hTag).symm ▸ hb j hq')
  · intro u v
    rw [← hyL u v]
    apply sum_congr rfl
    intro i _
    change (∑ j, if (L i).Adj (some u) (some v) then w i j else 0) = _
    split_ifs with h
    · exact hRow' i
    · simp
  · intro u v
    rw [← hyR u v,sum_comm]
    apply sum_congr rfl
    intro j _
    change (∑ i, if (R j).Adj (some u) (some v) then w i j else 0) = _
    split_ifs with h
    · exact hCol' j
    · simp
  · intro u v
    rw [← hLeft (u,v),sum_filter]
    apply sum_congr rfl
    intro i _
    have hEq : (u = (a i).1 ∧ v = (a i).2) ↔ a i = (u,v) := by
      rw [Prod.ext_iff]
      simp only [eq_comm]
    have hAdj (j : J) : (M i j).Adj (.inl u) (.inr v) ↔ a i = (u,v) := hEq
    simp only [hAdj]
    split_ifs with h
    · exact hRow' i
    · simp

/-- Refine the edge at the contracted vertex into its original
crossing-edge labels. Each label gets its own marginal, and summing
over labels recovers the law on contracted matchings. -/
theorem refine_contracted_matching_cut_labels {A E I : Type*}
    [Fintype I] [Fintype E]
    (M : I → SimpleGraph (Option A)) (p : I → ℝ) (x : E → ℝ) (endpoint : E → A)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ e, 0 ≤ x e)
    (hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
    (hMass : ∀ u : A,
      (∑ i, if (M i).Adj none (some u) then p i else 0) =
        ∑ e ∈ univ.filter (fun e => endpoint e = u), x e) :
    ∃ w : I → E → ℝ,
      (∀ i e, 0 ≤ w i e) ∧
      (∀ i, (∑ e, w i e) = p i) ∧
      (∀ e, (∑ i, w i e) = x e) ∧
      (∀ i e, 0 < w i e → (M i).Adj none (some (endpoint e))) := by
  have hTag (i : I) : ∃ u : A, (M i).Adj none (some u) := by
    obtain ⟨v,hv,_⟩ := hPerfect i none
    cases v with
    | none => exact ((M i).loopless.irrefl _ hv).elim
    | some v => exact ⟨v,hv⟩
  choose tag hAdj using hTag
  have hAdjTag (i : I) (u : A) : (M i).Adj none (some u) ↔ tag i = u := by
    constructor
    · intro hu
      obtain ⟨v,_,hUniq⟩ := hPerfect i none
      exact Option.some.inj ((hUniq _ (hAdj i)).trans (hUniq _ hu).symm)
    · intro h
      exact h ▸ hAdj i
  let mass u := ∑ e ∈ univ.filter (fun e => endpoint e = u), x e
  have hRow (u : A) : (∑ i ∈ univ.filter (fun i => tag i = u), p i) = mass u := by
    rw [sum_filter]
    simpa only [hAdjTag] using hMass u
  obtain ⟨hI,hE,hW,hZero⟩ := tightCutCoupling_marginals tag endpoint p x mass hp hx hRow (fun _ => rfl)
  refine ⟨tightCutCoupledWeight tag endpoint p x mass,hW,hI,hE,?_⟩
  intro i e he
  apply (hAdjTag i (endpoint e)).mpr
  by_contra h
  exact he.ne' (hZero i e h)

end OverfullWork.ChenShan
