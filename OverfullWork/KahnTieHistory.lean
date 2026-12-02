module

public import OverfullWork.KahnSequentialCoupling
public import OverfullWork.KahnRevealHistory
public import OverfullWork.KahnRevealPerturbation
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Summing out all unobserved independent tie bits leaves the
product of the probabilities at the observed coordinates. -/
theorem bernoulli_prefix_mass (p : ι → ℝ) (S : Finset ι) (t : ι → Bool)
    [∀ y : ι → Bool, Decidable (∀ i ∈ S, y i = t i)] :
    (∑ y : ι → Bool, if ∀ i ∈ S, y i = t i then ∏ i, bernoulliMass (p i) (y i) else 0) =
      ∏ i ∈ S, bernoulliMass (p i) (t i) := by
  let a (i : ι) (b : Bool) := if i ∈ S → b = t i then bernoulliMass (p i) b else 0
  have hTerm (y : ι → Bool) : (if ∀ i ∈ S, y i = t i then ∏ i, bernoulliMass (p i) (y i) else 0) =
      ∏ i, a i (y i) := by
    by_cases hy : ∀ i ∈ S, y i = t i
    · rw [ite_eq_left hy]
      unfold a
      apply prod_congr rfl
      intro i _
      exact (ite_eq_left (hy i)).symm
    · rw [ite_eq_right hy]
      push Not at hy
      obtain ⟨i,hi,hi'⟩ := hy
      exact (prod_eq_zero (mem_univ i) (by simp [a,hi,hi'])).symm
  simp_rw [hTerm]
  rw [← Fintype.prod_sum a]
  have hOne (i : ι) : (∑ b, a i b) = if i ∈ S then bernoulliMass (p i) (t i) else 1 := by
    by_cases hi : i ∈ S
    · simp only [a,hi,true_implies,ite_true]
      rw [sum_eq_single (t i)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · simp only [a,hi,false_implies,ite_false,ite_true,Fintype.sum_bool,bernoulliMass]
      ring
  simp_rw [hOne]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one]

/-- The product law of the assignment bits after the competing
matchings are sampled. This records the assignment to one
distinguished color, or whether another color occupied the edge. -/
noncomputable def tieHistoryMass (w : Ω → ℝ) (θ : Ω → ι → ℝ) (x : Ω) (y : ι → Bool) : ℝ :=
  w x*∏ i, bernoulliMass (θ x i) (y i)

/-- Once the previously observed competing sets have fixed the
likelihood of the earlier tie bits, observing those bits leaves the
formula for the next conditional reveal chance unchanged. -/
theorem conditional_tieHistory_chance
    (w : Ω → ℝ) (θ : Ω → ι → ℝ) (P : Ω → Prop) [DecidablePred P]
    (S : Finset ι) (t : ι → Bool) [∀ y : ι → Bool, Decidable (∀ i ∈ S, y i = t i)]
    (j : ι) (hj : j ∉ S) (a : ℝ) (ha : a ≠ 0)
    (hOld : ∀ x, P x → (∏ i ∈ S, bernoulliMass (θ x i) (t i)) = a) :
    (∑ x, ∑ y : ι → Bool, if P x ∧ (∀ i ∈ S, y i = t i) ∧ y j = true
      then tieHistoryMass w θ x y else 0) /
    (∑ x, ∑ y : ι → Bool, if P x ∧ (∀ i ∈ S, y i = t i)
      then tieHistoryMass w θ x y else 0) =
    (∑ x, if P x then w x*θ x j else 0)/(∑ x, if P x then w x else 0) := by
  let t' (i : ι) := if i = j then true else t i
  have hAgree (y : ι → Bool) :
      (∀ i ∈ insert j S, y i = t' i) ↔ (∀ i ∈ S, y i = t i) ∧ y j = true := by
    constructor
    · intro h
      refine ⟨?_,by simpa [t'] using h j (mem_insert_self j S)⟩
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simpa [t',hij] using h i (mem_insert_of_mem hi)
    · rintro ⟨h,hj'⟩ i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [t'] using hj'
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simpa [t',hij] using h i hi
  have hNum (x : Ω) : (∑ y : ι → Bool, if P x ∧ (∀ i ∈ S, y i = t i) ∧ y j = true
      then tieHistoryMass w θ x y else 0) = if P x then a*(w x*θ x j) else 0 := by
    by_cases hx : P x
    · have hTerm (y : ι → Bool) :
        (if P x ∧ (∀ i ∈ S, y i = t i) ∧ y j = true then tieHistoryMass w θ x y else 0) =
          w x*(if ∀ i ∈ insert j S, y i = t' i then ∏ i, bernoulliMass (θ x i) (y i) else 0) := by
        by_cases hy : ∀ i ∈ insert j S, y i = t' i
        · rw [ite_eq_left ⟨hx,(hAgree y).mp hy⟩,ite_eq_left hy]
          rfl
        · have hNot : ¬(P x ∧ (∀ i ∈ S, y i = t i) ∧ y j = true) :=
            fun hh => hy ((hAgree y).mpr hh.2)
          rw [ite_eq_right hNot,ite_eq_right hy,mul_zero]
      simp_rw [hTerm]
      rw [← mul_sum,bernoulli_prefix_mass,prod_insert hj,ite_eq_left hx]
      have hRest : (∏ i ∈ S, bernoulliMass (θ x i) (t' i)) = a := by
        refine (prod_congr rfl (fun i hi => ?_)).trans (hOld x hx)
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [t',hij,ite_false]
      rw [hRest]
      simp only [t',ite_true,bernoulliMass]
      ring
    · simp [hx]
  have hDen (x : Ω) : (∑ y : ι → Bool, if P x ∧ (∀ i ∈ S, y i = t i)
      then tieHistoryMass w θ x y else 0) = if P x then a*w x else 0 := by
    by_cases hx : P x
    · simp only [hx,true_and,ite_true,tieHistoryMass]
      have hTerm (y : ι → Bool) :
          (if ∀ i ∈ S, y i = t i then w x*∏ i, bernoulliMass (θ x i) (y i) else 0) =
            w x*(if ∀ i ∈ S, y i = t i then ∏ i, bernoulliMass (θ x i) (y i) else 0) := by
        by_cases h : ∀ i ∈ S, y i = t i <;> simp [h]
      simp_rw [hTerm]
      rw [← mul_sum,bernoulli_prefix_mass,hOld x hx,mul_comm]
    · simp [hx]
  simp_rw [hNum,hDen]
  have hPull (f : Ω → ℝ) : (∑ x, if P x then a*f x else 0) = a*∑ x, if P x then f x else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : P x <;> simp [hx]
  rw [hPull (fun x => w x*θ x j),hPull w,mul_div_mul_left _ _ ha]


section Prefix

variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- Real prefix containing the competing sets and the outcome of
its assignment bits for every previously exposed edge. -/
noncomputable def tiePrefix (comp : Ω → Fin n → Finset C) (i : Fin n)
    (x : Ω × (Fin n → Bool)) : Fin n → Option (Finset C × Bool) :=
  fun j => if j < i then some (comp x.1 j,x.2 j) else none

omit [Fintype Ω] [Fintype C] [DecidableEq C] in
private theorem tiePrefix_eq_iff (comp : Ω → Fin n → Finset C) (i : Fin n)
    (x z : Ω × (Fin n → Bool)) :
    tiePrefix comp i x = tiePrefix comp i z ↔
      (∀ j < i, comp x.1 j = comp z.1 j) ∧ (∀ j < i, x.2 j = z.2 j) := by
  constructor
  · intro h
    have hAt (j : Fin n) (hj : j < i) :
        comp x.1 j = comp z.1 j ∧ x.2 j = z.2 j := by
      simpa only [tiePrefix,ite_eq_left hj,Option.some.injEq,Prod.mk.injEq] using congrFun h j
    exact ⟨fun j hj => (hAt j hj).1,fun j hj => (hAt j hj).2⟩
  · rintro ⟨hComp,hBits⟩
    funext j
    by_cases hj : j < i
    · simp only [tiePrefix,ite_eq_left hj,hComp j hj,hBits j hj]
    · simp only [tiePrefix,ite_eq_right hj]

omit [Fintype Ω] [Fintype C] [DecidableEq C] in
/-- The observations used for tie-breaking are causal. -/
theorem tiePrefix_causal (comp : Ω → Fin n → Finset C)
    (i j : Fin n) (hj : j < i) (x z : Ω × (Fin n → Bool))
    (h : tiePrefix comp i x = tiePrefix comp i z) :
    tiePrefix comp j x = tiePrefix comp j z ∧ x.2 j = z.2 j := by
  obtain ⟨hComp,hBits⟩ := (tiePrefix_eq_iff comp i x z).mp h
  exact ⟨(tiePrefix_eq_iff comp j x z).mpr
    ⟨fun k hk => hComp k (hk.trans hj),fun k hk => hBits k (hk.trans hj)⟩,hBits j hj⟩

omit [Fintype C] in
/-- The coin of the causal history agrees with the probability
computed using just the previous competing sets. -/
theorem tiePrefix_coin (w : Ω → ℝ) (comp : Ω → Fin n → Finset C)
    (selected : Fin n → Bool) (i : Fin n) (z : Ω × (Fin n → Bool))
    (hMass : tieHistoryMass w (fun x i => revealPayoff (selected i) (comp x i)) z.1 z.2 ≠ 0) :
    let θ := fun x i => revealPayoff (selected i) (comp x i)
    let P := fun x => ∀ j < i, comp x j = comp z.1 j
    historyCoin (fun x : Ω × (Fin n → Bool) => tieHistoryMass w θ x.1 x.2)
      (tiePrefix comp i) (fun x => x.2 i) (tiePrefix comp i z) =
      (∑ x, if P x then w x*θ x i else 0)/(∑ x, if P x then w x else 0) := by
  intro θ P
  let S := Finset.univ.filter (fun j : Fin n => j < i)
  have hNo : i ∉ S := by simp [S]
  let a := ∏ j ∈ S, bernoulliMass (θ z.1 j) (z.2 j)
  have ha : a ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _ hj
    apply hMass
    unfold tieHistoryMass
    change w z.1*(∏ j, bernoulliMass (θ z.1 j) (z.2 j)) = 0
    rw [prod_eq_zero (mem_univ j) hj,mul_zero]
  have hOld (x : Ω) (hx : P x) :
      (∏ j ∈ S, bernoulliMass (θ x j) (z.2 j)) = a := by
    apply prod_congr rfl
    intro j hj
    have h := hx j (mem_filter.mp hj).2
    simp only [θ,h]
  have hEq (x : Ω) (y : Fin n → Bool) :
      tiePrefix comp i (x,y) = tiePrefix comp i z ↔ P x ∧ ∀ j ∈ S, y j = z.2 j := by
    rw [tiePrefix_eq_iff]
    simp only [S,P,mem_filter,mem_univ,true_and]
  unfold historyCoin historyFiberMass
  simp only [sum_filter,Fintype.sum_prod_type]
  have hN : (∑ x, ∑ y : Fin n → Bool,
      if tiePrefix comp i (x,y) = tiePrefix comp i z ∧ y i = true then tieHistoryMass w θ x y else 0) =
       ∑ x, ∑ y : Fin n → Bool, if P x ∧ (∀ j ∈ S, y j = z.2 j) ∧ y i = true
          then tieHistoryMass w θ x y else 0 := by
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [hEq,and_assoc]
  have hD : (∑ x, ∑ y : Fin n → Bool,
      if tiePrefix comp i (x,y) = tiePrefix comp i z then tieHistoryMass w θ x y else 0) =
       ∑ x, ∑ y : Fin n → Bool, if P x ∧ (∀ j ∈ S, y j = z.2 j)
          then tieHistoryMass w θ x y else 0 := by
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [hEq]
  rw [hN,hD]
  exact conditional_tieHistory_chance w θ P S z.2 i hNo a ha hOld

end Prefix


omit [Fintype Ω] in
/-- Summing over the independent assignment bits leaves the original
law of the sampled competing matchings. -/
theorem tieHistoryMass_sample (w : Ω → ℝ) (θ : Ω → ι → ℝ) (x : Ω) :
    ∑ y : ι → Bool, tieHistoryMass w θ x y = w x := by
  unfold tieHistoryMass
  rw [← mul_sum,← Fintype.prod_sum (fun i => bernoulliMass (θ x i))]
  have h (i : ι) : (∑ b, bernoulliMass (θ x i) b) = 1 := by
    rw [Fintype.sum_bool]
    simp [bernoulliMass]
  simp only [h,prod_const_one,mul_one]

/-- A fixed competing sample and a tie vector with nonzero joint
weight give a genuine, positive-mass history. Summing over the tie
vector turns any prefix-coin deviation into the corresponding
deviation averaged over the competing samples alone. -/
theorem tiePrefix_expected_deviation {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (w : Ω → ℝ) (comp : Ω → Fin n → Finset C) (selected : Fin n → Bool)
    (i : Fin n) (q : ℝ) :
    let θ := fun x j => revealPayoff (selected j) (comp x j)
    let weight := fun x : Ω × (Fin n → Bool) => tieHistoryMass w θ x.1 x.2
    let P := fun x z => ∀ j < i, comp x j = comp z j
    let chance := fun z => (∑ x, if P x z then w x*θ x i else 0)/(∑ x, if P x z then w x else 0)
    (∑ z, weight z*|historyCoin weight (tiePrefix comp i) (fun x => x.2 i) (tiePrefix comp i z)-q|) =
      ∑ x, w x*|chance x-q| := by
  intro θ weight P chance
  have hTerm (z : Ω × (Fin n → Bool)) :
      weight z*|historyCoin weight (tiePrefix comp i) (fun x => x.2 i) (tiePrefix comp i z)-q| =
        weight z*|chance z.1-q| := by
    by_cases hZero : weight z = 0
    · simp [hZero]
    · have h := tiePrefix_coin w comp selected i z hZero
      exact congrArg (fun a : ℝ => weight z*|a-q|) h
  simp_rw [hTerm]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ y, tieHistoryMass w θ x y*|chance x-q|) = _
  rw [← sum_mul,tieHistoryMass_sample]


section OrderedEdges

variable {E : Type*} [DecidableEq E] {n : ℕ}

/-- Competing colors that sampled a given edge. -/
def orderedCompeting (conflict : E → E → Prop) (U : ι → Finset E) (edge : Fin n → E)
    (x : ∀ c, ↥(matchings conflict (U c))) (i : Fin n) : Finset ι :=
  Finset.univ.filter fun c => edge i ∈ (x c).val

/-- The disagreement mass at one coordinate of the joint law is the
hard-core history average for that edge. -/
theorem ordered_hard_core_coupling_disagreement_eq
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : ι → Finset E) (activity : ι → E → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → E) (hInject : Function.Injective edge) (selected : Fin n → Bool) (i : Fin n) :
    let ρ := fun c => historyMatchingMass conflict (activity c) (U c)
    let w := fun x : ∀ c, ↥(matchings conflict (U c)) => ∏ c, ρ c (x c)
    let comp := orderedCompeting conflict U edge
    let θ := fun x j => revealPayoff (selected j) (comp x j)
    let real := fun x : (∀ c, ↥(matchings conflict (U c))) × (Fin n → Bool) =>
      tieHistoryMass w θ x.1 x.2
    let q := 1-Real.exp (-1)
    let mask := (Finset.univ.filter (fun j : Fin n => j < i)).image edge
    (∑ x, ∑ y : Fin n → Bool, if y i ≠ x.2 i then
      sequentialRevealMass real (tiePrefix comp) (fun j z => z.2 j) q x y else 0) =
    ∑ x, w x*|revealChance (selected i) univ
      (fun c => historyMarginal conflict (activity c) (U c) mask (edge i) (x c))-q| := by
  intro ρ w comp θ real q mask
  have hρ (c : ι) (x : ↥(matchings conflict (U c))) : 0 ≤ ρ c x :=
    div_nonneg (prod_nonneg fun f _ => (hAct c f).le)
      (partition_pos _ _ _ (fun f => (hAct c f).le)).le
  have hθ (x : ∀ c, ↥(matchings conflict (U c))) (j : Fin n) :
      θ x j ∈ Set.Icc (0:ℝ) 1 := by
    dsimp [θ]
    unfold revealPayoff
    split
    · constructor
      · positivity
      · apply (div_le_one (show 0 < ((comp x j).card:ℝ)+1 by positivity)).mpr
        linarith only [show (0:ℝ) ≤ (comp x j).card by positivity]
    · split <;> norm_num
  have hReal (x : (∀ c, ↥(matchings conflict (U c))) × (Fin n → Bool)) : 0 ≤ real x := by
    apply mul_nonneg (prod_nonneg (fun c _ => hρ c (x.1 c)))
    apply prod_nonneg
    intro j _
    cases x.2 j
    · exact sub_nonneg.mpr (hθ x.1 j).2
    · exact (hθ x.1 j).1
  have hq : q ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)),sub_le_self _ (Real.exp_pos _).le⟩
  rw [sequentialRevealMass_disagreement real hReal (tiePrefix comp) (fun j z => z.2 j) q hq i]
  rw [tiePrefix_expected_deviation w comp selected i q]
  have he : edge i ∉ mask := by
    intro h
    obtain ⟨j,hj,heq⟩ := mem_image.mp h
    exact (lt_irrefl i) (hInject heq ▸ (mem_filter.mp hj).2)
  have hObs (x z : ∀ c, ↥(matchings conflict (U c))) :
      (∀ j < i, comp x j = comp z j) ↔ ∀ c, (x c).val ∩ mask = (z c).val ∩ mask := by
    constructor
    · intro h c
      ext f
      simp only [mem_inter]
      by_cases hf : f ∈ mask
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
        have hComp := Finset.ext_iff.mp (h j (mem_filter.mp hj).2) c
        simpa only [hf,and_true,comp,orderedCompeting,mem_filter,mem_univ,true_and] using hComp
      · simp [hf]
    · intro h j hj
      ext c
      have hjm : edge j ∈ mask := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
      have hMatch := Finset.ext_iff.mp (h c) (edge j)
      simpa only [comp,orderedCompeting,mem_filter,mem_univ,true_and,mem_inter,hjm,and_true] using hMatch
  have hChance (z : ∀ c, ↥(matchings conflict (U c))) :
      (∑ x, if ∀ j < i, comp x j = comp z j then w x*θ x i else 0) /
        (∑ x, if ∀ j < i, comp x j = comp z j then w x else 0) =
      revealChance (selected i) univ (fun c => historyMarginal conflict (activity c) (U c) mask (edge i) (z c)) := by
    simp_rw [hObs]
    exact hard_core_history_revealChance conflict hSymm U activity hAct mask (edge i) he z (selected i)
  change (∑ z, w z*|((∑ x, if ∀ j < i, comp x j = comp z j then w x*θ x i else 0) /
    (∑ x, if ∀ j < i, comp x j = comp z j then w x else 0))-q|) = _
  simp_rw [hChance]

/-- In the sequential coupling of the actual ordered hard-core
histories, the mismatch at a queried edge is paid by the uniform
history estimate. This is a joint law on all the reveal bits and
not a different coupling for each queried edge. -/
theorem ordered_hard_core_coupling_disagreement
    (conflict : E → E → Prop) (hSymm : Std.Symm conflict)
    (U : ι → Finset E) (activity : ι → E → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → E) (hInject : Function.Injective edge) (selected : Fin n → Bool) (i : Fin n)
    (B s l : ℝ) (hB : 0 < B) (hl : 0 ≤ l)
    (hSquares : ∑ c, (activity c (edge i))^2 ≤ B)
    (hCap : ∀ c, s*activity c (edge i) ≤ 1) (hRange : l ≤ s*(4*B)) :
    let ρ := fun c => historyMatchingMass conflict (activity c) (U c)
    let w := fun x : ∀ c, ↥(matchings conflict (U c)) => ∏ c, ρ c (x c)
    let comp := orderedCompeting conflict U edge
    let θ := fun x j => revealPayoff (selected j) (comp x j)
    let real := fun x : (∀ c, ↥(matchings conflict (U c))) × (Fin n → Bool) =>
      tieHistoryMass w θ x.1 x.2
    let q := 1-Real.exp (-1)
    let μ := fun c => marginal conflict (activity c) (U c) (edge i)
    (∑ x, ∑ y : Fin n → Bool, if y i ≠ x.2 i then
      sequentialRevealMass real (tiePrefix comp) (fun j z => z.2 j) q x y else 0) ≤
    |(∑ c, μ c)-1|+(∑ c, (μ c)^2)+l+2*Real.exp (-l^2/(8*B)) := by
  intro ρ w comp θ real q μ
  rw [ordered_hard_core_coupling_disagreement_eq conflict hSymm U activity hAct edge hInject selected i]
  let mask := (Finset.univ.filter (fun j : Fin n => j < i)).image edge
  have he : edge i ∉ mask := by
    intro h
    obtain ⟨j,hj,heq⟩ := mem_image.mp h
    exact (lt_irrefl i) (hInject heq ▸ (mem_filter.mp hj).2)
  exact hard_core_history_disagreement_le conflict hSymm U activity hAct mask (edge i) he (selected i)
    B s l hB hl hSquares hCap hRange

universe u v

omit [Fintype ι] [DecidableEq ι] [DecidableEq E] in
/-- The per-coordinate disagreement tolerance is uniform across all
ordered hard-core rounds with bounded competing activity and
competing marginal mass close to one. -/
theorem exists_ordered_hard_core_coupling_disagreement_margins
    (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ b > (0:ℝ),
    ∀ (E : Type u) (ι : Type v) [DecidableEq E] [Fintype ι] [DecidableEq ι] (n : ℕ)
      (conflict : E → E → Prop) (_hSymm : Std.Symm conflict)
      (U : ι → Finset E) (activity : ι → E → ℝ) (_hAct : ∀ c f, 0 < activity c f)
      (edge : Fin n → E) (_hInject : Function.Injective edge) (selected : Fin n → Bool) (i : Fin n),
      (∑ c, activity c (edge i)) ≤ L → (∀ c, activity c (edge i) ≤ b) →
      let μ := fun c => marginal conflict (activity c) (U c) (edge i)
      |(∑ c, μ c)-1| ≤ δ →
      let ρ := fun c => historyMatchingMass conflict (activity c) (U c)
      let w := fun x : ∀ c, ↥(matchings conflict (U c)) => ∏ c, ρ c (x c)
      let comp := orderedCompeting conflict U edge
      let θ := fun x j => revealPayoff (selected j) (comp x j)
      let real := fun x : (∀ c, ↥(matchings conflict (U c))) × (Fin n → Bool) =>
        tieHistoryMass w θ x.1 x.2
      let q := 1-Real.exp (-1)
      (∑ x, ∑ y : Fin n → Bool, if y i ≠ x.2 i then
        sequentialRevealMass real (tiePrefix comp) (fun j z => z.2 j) q x y else 0) ≤ ε := by
  obtain ⟨δ,hδ,b,hb,hUniform⟩ := exists_hard_core_history_disagreement_margins.{u,v} L ε hL hε
  refine ⟨δ,hδ,b,hb,?_⟩
  intro E ι _ _ _ n conflict hSymm U activity hAct edge hInject selected i hTotal hCap μ hμ ρ w comp θ real q
  rw [ordered_hard_core_coupling_disagreement_eq conflict hSymm U activity hAct edge hInject selected i]
  let mask := (Finset.univ.filter (fun j : Fin n => j < i)).image edge
  have he : edge i ∉ mask := by
    intro h
    obtain ⟨j,hj,heq⟩ := mem_image.mp h
    exact (lt_irrefl i) (hInject heq ▸ (mem_filter.mp hj).2)
  exact hUniform E ι conflict hSymm U activity hAct mask (edge i) he (selected i) hTotal hCap hμ

end OrderedEdges


/-- The reveal subset associated with a sequence of bits on an
ordered edge set. -/
def orderedRevealMask {E : Type*} [DecidableEq E] {n : ℕ}
    (edge : Fin n → E) (bits : Fin n → Bool) : Finset E :=
  (Finset.univ.filter fun i => bits i = true).image edge

/-- Under a one-to-one enumeration, disagreement of the two masks
at an edge is exactly disagreement of its two indexed bits. -/
theorem orderedRevealMask_membership_iff {E : Type*} [DecidableEq E] {n : ℕ}
    (edge : Fin n → E) (hInject : Function.Injective edge) (bits : Fin n → Bool) (i : Fin n) :
    edge i ∈ orderedRevealMask edge bits ↔ bits i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := mem_image.mp h
    exact hInject hji ▸ (mem_filter.mp hj).2
  · intro h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- The same sequential law supplies the hypothesis of the local
perturbation lemma for masks, with the explicit bound on each
coordinate from the competing histories. -/
theorem ordered_hard_core_mask_disagreement
    {V : Type*} [DecidableEq V] {n : ℕ} (G : SimpleGraph V)
    (U : ι → Finset G.edgeSet) (activity : ι → G.edgeSet → ℝ) (hAct : ∀ c f, 0 < activity c f)
    (edge : Fin n → G.edgeSet) (hInject : Function.Injective edge) (selected : Fin n → Bool) (i : Fin n)
    (B s l : ℝ) (hB : 0 < B) (hl : 0 ≤ l)
    (hSquares : ∑ c, (activity c (edge i))^2 ≤ B)
    (hCap : ∀ c, s*activity c (edge i) ≤ 1) (hRange : l ≤ s*(4*B)) :
    let ρ := fun c => historyMatchingMass (edgeConflict G) (activity c) (U c)
    let w := fun x : ∀ c, ↥(matchings (edgeConflict G) (U c)) => ∏ c, ρ c (x c)
    let comp := orderedCompeting (edgeConflict G) U edge
    let θ := fun x j => revealPayoff (selected j) (comp x j)
    let real := fun x : (∀ c, ↥(matchings (edgeConflict G) (U c))) × (Fin n → Bool) =>
      tieHistoryMass w θ x.1 x.2
    let q := 1-Real.exp (-1)
    let μ := fun c => marginal (edgeConflict G) (activity c) (U c) (edge i)
    (∑ x, ∑ y : Fin n → Bool, sequentialRevealMass real (tiePrefix comp) (fun j z => z.2 j) q x y *
      revealMismatch G (orderedRevealMask edge x.2) (orderedRevealMask edge y) (edge i)) ≤
    |(∑ c, μ c)-1|+(∑ c, (μ c)^2)+l+2*Real.exp (-l^2/(8*B)) := by
  intro ρ w comp θ real q μ
  have hSymm : Std.Symm (edgeConflict G) := ⟨fun _ _ h => h.imp fun _ t => t.symm⟩
  have hTerm (x : (∀ c, ↥(matchings (edgeConflict G) (U c))) × (Fin n → Bool)) (y : Fin n → Bool) :
      sequentialRevealMass real (tiePrefix comp) (fun j z => z.2 j) q x y *
        revealMismatch G (orderedRevealMask edge x.2) (orderedRevealMask edge y) (edge i) =
      if y i ≠ x.2 i then sequentialRevealMass real (tiePrefix comp) (fun j z => z.2 j) q x y else 0 := by
    unfold revealMismatch
    simp only [orderedRevealMask_membership_iff edge hInject]
    cases h₁ : x.2 i <;> cases h₂ : y i <;> simp
  simp_rw [hTerm]
  exact ordered_hard_core_coupling_disagreement (edgeConflict G) hSymm U activity hAct edge hInject
    selected i B s l hB hl hSquares hCap hRange

end OverfullWork.Kahn
