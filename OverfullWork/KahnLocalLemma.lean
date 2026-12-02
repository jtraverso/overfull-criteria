module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.Kahn

open Finset
open scoped Classical

variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

/-- Finite mass of an event under the weights of the sample points. -/
noncomputable def eventMass (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, if E x then w x else 0

private theorem eventMass_nonneg (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (E : Ω → Prop) :
    0 ≤ eventMass w E :=
  sum_nonneg fun x _ => by split <;> simp [hw x]

private theorem eventMass_mono (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) {E F : Ω → Prop}
    (h : ∀ x, E x → F x) : eventMass w E ≤ eventMass w F := by
  apply sum_le_sum
  intro x _
  by_cases hx : E x
  · simp [hx,h x hx]
  · simp only [ite_eq_right hx]
    split <;> simp [hw x]

/-- A conditional tail on a smaller event bounds the joint bad event
under the original conditioning. This includes zero-mass strata. -/
theorem eventMass_joint_le_of_conditional (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P survived fails : Ω → Prop) (p : ℝ) (hp : 0 ≤ p)
    (h : eventMass w (fun x => P x ∧ survived x ∧ fails x) /
      eventMass w (fun x => P x ∧ survived x) ≤ p) :
    eventMass w (fun x => P x ∧ survived x ∧ fails x) ≤ p * eventMass w P := by
  let good := eventMass w (fun x => P x ∧ survived x)
  let bad := eventMass w (fun x => P x ∧ survived x ∧ fails x)
  have hGood : good ≤ eventMass w P := eventMass_mono w hw (fun _ hx => hx.1)
  have hBad : bad ≤ good := eventMass_mono w hw (fun _ hx => ⟨hx.1,hx.2.1⟩)
  have h₀ : 0 ≤ good := eventMass_nonneg w hw _
  change bad / good ≤ p at h
  change bad ≤ _
  rcases h₀.lt_or_eq with hpos | hzero
  · exact ((div_le_iff₀ hpos).mp h).trans (mul_le_mul_of_nonneg_left hGood hp)
  · exact (hBad.trans_eq hzero.symm).trans (mul_nonneg hp (eventMass_nonneg w hw P))

/-- Mass of the outcomes avoiding every bad event indexed by `S`. -/
noncomputable def avoidingMass (w : Ω → ℝ) (bad : I → Ω → Prop) (S : Finset I) : ℝ :=
  eventMass w (fun x => ∀ i ∈ S, ¬bad i x)

private theorem avoidingMass_insert (w : Ω → ℝ) (bad : I → Ω → Prop) (S : Finset I)
    (i : I) :
    avoidingMass w bad (insert i S) =
      avoidingMass w bad S - eventMass w (fun x => bad i x ∧ ∀ j ∈ S, ¬bad j x) := by
  unfold avoidingMass eventMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have heq : (∀ j ∈ insert i S, ¬bad j x) ↔ (¬bad i x ∧ ∀ j ∈ S, ¬bad j x) :=
    forall_mem_insert i S (fun j => ¬bad j x)
  dsimp only
  by_cases h : ∀ j ∈ S, ¬bad j x
  · by_cases hi : bad i x
    · have hn : ¬ (∀ j ∈ insert i S, ¬bad j x) := fun hc => (heq.mp hc).1 hi
      rw [ite_eq_right hn,ite_eq_left h,ite_eq_left (And.intro hi h),sub_self]
    · rw [ite_eq_left (heq.mpr ⟨hi,h⟩),ite_eq_left h,
        ite_eq_right (fun hc => hi hc.1),sub_zero]
  · rw [ite_eq_right (fun hc => h (heq.mp hc).2),ite_eq_right h,
      ite_eq_right (fun hc => h hc.2),sub_zero]

/-- A finite weighted version of the symmetric lopsided local lemma. The
conditional bound is written without division, so zero-mass restrictions
are included. The family of neighborhoods need not be symmetric. -/
theorem finite_lopsided_local_lemma [Fintype I]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hTotal : 0 < ∑ x, w x)
    (bad : I → Ω → Prop) (near : I → Finset I) (d : ℕ)
    (p a : ℝ) (_hp : 0 ≤ p) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hSize : ∀ i, (near i).card ≤ d) (hThreshold : p ≤ a * (1-a)^d)
    (hBound : ∀ i (T : Finset I), i ∉ T → Disjoint T (near i) →
      eventMass w (fun x => bad i x ∧ ∀ j ∈ T, ¬bad j x) ≤
        p * avoidingMass w bad T) :
    ∃ x, 0 < w x ∧ ∀ i, ¬bad i x := by
  let q := 1-a
  let pass := avoidingMass w bad
  let fail (i : I) (S : Finset I) :=
    eventMass w (fun x => bad i x ∧ ∀ j ∈ S, ¬bad j x)
  have hq : 0 < q := by dsimp [q]; linarith
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  have hInsert (S : Finset I) (i : I) : pass (insert i S) = pass S - fail i S :=
    avoidingMass_insert w bad S i
  have hPass0 (S : Finset I) : 0 ≤ pass S := eventMass_nonneg w hw _
  have hAll (S : Finset I) :
      0 < pass S ∧
      (∀ T ⊆ S, q^(S.card-T.card) * pass T ≤ pass S) ∧
      (∀ i ∉ S, fail i S ≤ a * pass S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      have hStep (j : I) (hj : j ∈ S) : q * pass (S.erase j) ≤ pass S := by
        have hr := (ih _ (erase_ssubset hj)).2.2 j (notMem_erase j S)
        calc
          q * pass (S.erase j) ≤ pass (S.erase j) - fail j (S.erase j) := by dsimp [q]; linarith
          _ = pass S := by rw [← hInsert, insert_erase hj]
      have hPos : 0 < pass S := by
        by_cases hS : S.Nonempty
        · obtain ⟨j,hj⟩ := hS
          exact (mul_pos hq (ih _ (erase_ssubset hj)).1).trans_le (hStep j hj)
        · have hEmpty : S = ∅ := not_nonempty_iff_eq_empty.mp hS
          simpa [hEmpty,pass,avoidingMass,eventMass] using hTotal
      have hGrow (T : Finset I) (hTS : T ⊆ S) : q^(S.card-T.card)*pass T ≤ pass S := by
        by_cases heq : T = S
        · subst T
          simp
        · obtain ⟨j,hj,hjT⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hTS heq)
          have hTE : T ⊆ S.erase j :=
            fun k hk => mem_erase.mpr ⟨fun h => hjT (h ▸ hk),hTS hk⟩
          have hCard : S.card-T.card = (S.erase j).card-T.card+1 := by
            have hle := card_le_card hTE
            rw [card_erase_of_mem hj] at hle ⊢
            have := card_pos.mpr ⟨j,hj⟩
            omega
          calc
            _ = q * (q^((S.erase j).card-T.card)*pass T) := by rw [hCard,pow_succ']; ring
            _ ≤ q * pass (S.erase j) :=
              mul_le_mul_of_nonneg_left ((ih _ (erase_ssubset hj)).2.1 T hTE) hq.le
            _ ≤ _ := hStep j hj
      refine ⟨hPos,hGrow,?_⟩
      intro i hi
      let T := S \ near i
      have hTS : T ⊆ S := sdiff_subset
      have hTD : Disjoint T (near i) := sdiff_disjoint
      have hCard : S.card-T.card ≤ d := by
        have h := card_sdiff_add_card_inter S (near i)
        have hle := (card_le_card (inter_subset_right (s₁ := S) (s₂ := near i))).trans (hSize i)
        dsimp [T]
        omega
      calc
        fail i S ≤ fail i T := eventMass_mono w hw fun x hx =>
          ⟨hx.1,fun j hj => hx.2 j (hTS hj)⟩
        _ ≤ p * pass T := hBound i T (fun h => hi (hTS h)) hTD
        _ ≤ (a*q^d)*pass T := mul_le_mul_of_nonneg_right hThreshold (hPass0 T)
        _ ≤ (a*q^(S.card-T.card))*pass T := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq₁ hCard) ha) (hPass0 T)
        _ ≤ a*pass S := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hGrow T hTS) ha
  have hPos := (hAll (univ : Finset I)).1
  by_contra hNone
  have hz : pass (univ : Finset I) = 0 := by
    unfold pass avoidingMass eventMass
    apply sum_eq_zero
    intro x _
    by_cases h : ∀ i ∈ (univ : Finset I), ¬bad i x
    · have hx : w x = 0 := le_antisymm (not_lt.mp (fun hp => hNone ⟨x,hp,fun i => h i (mem_univ i)⟩)) (hw x)
      simp [h,hx]
    · exact ite_eq_right h
  rw [hz] at hPos
  exact (lt_irrefl 0) hPos

/-- The numerical criterion in Kahn's Lemma 6.1 implies the
standard symmetric local-lemma inequality. -/
theorem local_lemma_parameter (d : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (h : Real.exp 1 * p * ((d : ℝ)+1) ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ p ≤ a * (1-a)^d := by
  have hD : 0 < (d : ℝ)+1 := by positivity
  have hpe : p*((d : ℝ)+1) ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact (le_div_iff₀ (Real.exp_pos 1)).mpr (by convert h using 1; ring)
  by_cases hd : d = 0
  · subst d
    refine ⟨p,hp,?_,by simp⟩
    simp only [Nat.cast_zero,zero_add,mul_one] at hpe
    exact hpe.trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num))
  let a := 1/((d : ℝ)+1)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by dsimp [a]; rw [div_lt_iff₀ hD]; linarith
  have hs : 0 < 1 + 1/(d : ℝ) := by positivity
  have hPow : (1+1/(d : ℝ))^d ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp (1/(d : ℝ)))^d :=
        pow_le_pow_left₀ hs.le (by simpa only [add_comm] using Real.add_one_le_exp (1/(d : ℝ))) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hInv : (1-a)^d = ((1+1/(d : ℝ))^d)⁻¹ := by
    rw [← inv_pow]
    congr 1
    dsimp [a]
    field_simp; ring
  have hQ : Real.exp (-1) ≤ (1-a)^d := by
    rw [Real.exp_neg,hInv]
    exact inv_anti₀ (pow_pos hs _) hPow
  have hpa : p ≤ a*Real.exp (-1) := by
    dsimp [a]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ hD).mpr hpe
  exact ⟨a,ha,ha₁,hpa.trans (mul_le_mul_of_nonneg_left hQ ha)⟩

private theorem eventMass_sum_fibers {P : Type*} [Fintype P] (w : Ω → ℝ)
    (pattern : Ω → P) (good : Finset P) (E : Ω → Prop) :
    (∑ z ∈ good, eventMass w (fun x => pattern x = z ∧ E x)) =
      eventMass w (fun x => pattern x ∈ good ∧ E x) := by
  unfold eventMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp only [hx,and_true]
    simp only [sum_ite_eq]
  · simp [hx]

/-- A uniform bound on the conditional mass on every fiber also holds
on any union of the fibers. -/
theorem eventMass_le_of_remote_fibers {P : Type*} [Fintype P]
    (w : Ω → ℝ) (pattern : Ω → P) (bad safe : Ω → Prop) (p : ℝ)
    (hLocal : ∀ x y, pattern x = pattern y → (safe x ↔ safe y))
    (hBound : ∀ z, eventMass w (fun x => pattern x = z ∧ bad x) ≤
      p * eventMass w (fun x => pattern x = z)) :
    eventMass w (fun x => bad x ∧ safe x) ≤ p * eventMass w safe := by
  let good := univ.filter fun z : P => ∃ x, pattern x = z ∧ safe x
  have hGood (x : Ω) : pattern x ∈ good ↔ safe x := by
    simp only [good,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,hs⟩
      exact (hLocal y x hy).mp hs
    · exact fun h => ⟨x,rfl,h⟩
  have hLeft : (∑ z ∈ good, eventMass w (fun x => pattern x = z ∧ bad x)) =
      eventMass w (fun x => bad x ∧ safe x) := by
    simpa only [hGood,and_comm] using eventMass_sum_fibers w pattern good bad
  have hRight : (∑ z ∈ good, eventMass w (fun x => pattern x = z)) = eventMass w safe := by
    simpa only [and_true,hGood] using eventMass_sum_fibers w pattern good (fun _ => True)
  rw [← hLeft,← hRight,mul_sum]
  exact sum_le_sum fun z _ => hBound z

/-- Kahn's remote-pattern criterion for the local lemma. Different
bad events may use different finite types of remote specifications. -/
theorem finite_lopsided_local_lemma_of_remote_fibers [Fintype I]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hTotal : 0 < ∑ x, w x)
    (bad : I → Ω → Prop) (near : I → Finset I) (d : ℕ)
    (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hSize : ∀ i, (near i).card ≤ d) (hThreshold : p ≤ a * (1-a)^d)
    (P : I → Type*) [∀ i, Fintype (P i)] (pattern : (i : I) → Ω → P i)
    (hLocal : ∀ i j, j ≠ i → j ∉ near i → ∀ x y, pattern i x = pattern i y →
      (bad j x ↔ bad j y))
    (hBound : ∀ i z, eventMass w (fun x => pattern i x = z ∧ bad i x) ≤
      p * eventMass w (fun x => pattern i x = z)) :
    ∃ x, 0 < w x ∧ ∀ i, ¬bad i x := by
  apply finite_lopsided_local_lemma w hw hTotal bad near d p a hp ha ha₁ hSize hThreshold
  intro i T hi hDisj
  apply eventMass_le_of_remote_fibers w (pattern i) (bad i) (fun x => ∀ j ∈ T, ¬bad j x) p _ (hBound i)
  intro x y hEq
  apply forall_congr'
  intro j
  by_cases hj : j ∈ T
  · have hji : j ≠ i := fun e => hi (e ▸ hj)
    have hjn : j ∉ near i := fun h => (disjoint_left.mp hDisj hj) h
    simp [hj,hLocal i j hji hjn x y hEq]
  · simp [hj]

/-- The finite weighted form of Lemma 6.1, with the hypotheses on
remote restrictions needed in the proof of Kahn's Lemma 3.1. -/
theorem kahn_local_lemma_of_remote_fibers [Fintype I]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hTotal : 0 < ∑ x, w x)
    (bad : I → Ω → Prop) (near : I → Finset I) (d : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hSize : ∀ i, (near i).card ≤ d) (hThreshold : Real.exp 1*p*((d : ℝ)+1) ≤ 1)
    (P : I → Type*) [∀ i, Fintype (P i)] (pattern : (i : I) → Ω → P i)
    (hLocal : ∀ i j, j ≠ i → j ∉ near i → ∀ x y, pattern i x = pattern i y →
      (bad j x ↔ bad j y))
    (hBound : ∀ i z, eventMass w (fun x => pattern i x = z ∧ bad i x) ≤
      p * eventMass w (fun x => pattern i x = z)) :
    ∃ x, 0 < w x ∧ ∀ i, ¬bad i x := by
  obtain ⟨a,ha,ha₁,hp'⟩ := local_lemma_parameter d p hp hThreshold
  exact finite_lopsided_local_lemma_of_remote_fibers w hw hTotal bad near d p a hp ha ha₁
    hSize hp' P pattern hLocal hBound

open Filter Topology in
/-- Fixed polynomial growth in the neighborhood size is dominated by
an exponentially small conditional bad-event bound. -/
theorem local_lemma_threshold_of_exponential_tail
    (A M b : ℝ) (hb : 0 < b) (s : ℕ) :
    ∃ D₀ > (0:ℝ), ∀ D > D₀, ∀ d : ℕ,
      (d : ℝ)+1 ≤ M*D^s → 0 ≤ A →
      Real.exp 1*(A*Real.exp (-b*D))*((d : ℝ)+1) ≤ 1 := by
  have hScale : Tendsto (fun D : ℝ => b*D) atTop atTop :=
    tendsto_id.const_mul_atTop hb
  have hLimit : Tendsto (fun D : ℝ => Real.exp 1*(A*Real.exp (-b*D))*(M*D^s)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := Real.exp 1*A*M/(b^s)) |>.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero s).comp hScale)
    rw [mul_zero] at h
    apply h.congr
    intro D
    dsimp only [Function.comp_apply]
    rw [mul_pow]
    field_simp [pow_ne_zero s hb.ne']
  obtain ⟨c,hc⟩ := eventually_atTop.mp (hLimit.eventually_lt_const (show (0:ℝ) < 1 by norm_num))
  refine ⟨max 1 c,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro D hD d hd hA
  apply (mul_le_mul_of_nonneg_left hd (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg hA (Real.exp_pos _).le))).trans
  exact (hc D ((le_max_right 1 c).trans hD.le)).le

end OverfullWork.Kahn
