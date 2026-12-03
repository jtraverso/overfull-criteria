module

public import OverfullWork.ChenShanExceptionalStarReduction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

variable {V : Type*}

/-- The exceptional vertices with exterior degree in one half-open band. -/
noncomputable def exceptionalDegreeBand (E : Finset V) (degree : V → ℕ) (ρ : ℕ → ℝ)
    (h i : ℕ) : Finset V :=
  E.filter (fun v => ρ (i+1) * h ≤ degree v ∧ (degree v : ℝ) < ρ i * h)

/-- The band selected in Proposition 5.26 has at most one eighth
of the current degree in exterior incidences. -/
theorem exists_light_exceptional_degree_band (E : Finset V) (degree : V → ℕ) (ρ : ℕ → ℝ)
    (c h l : ℕ) (hρ : Antitone ρ) (hh : 0 < h) (hl : 8 * c < l)
    (hTotal : ∑ v ∈ E, degree v ≤ c * h) :
    ∃ i < l, 8 * (∑ v ∈ exceptionalDegreeBand E degree ρ h i, degree v) ≤ h := by
  let B i := exceptionalDegreeBand E degree ρ h i
  have hDis : ∀ i ∈ range l, ∀ j ∈ range l, i ≠ j → Disjoint (B i) (B j) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro v hvi hvj
    have hi := (mem_filter.mp hvi).2
    have hj := (mem_filter.mp hvj).2
    rcases lt_or_gt_of_ne hij with hij' | hji
    · have he := mul_le_mul_of_nonneg_right (hρ (Nat.succ_le_of_lt hij')) (Nat.cast_nonneg h)
      exact (not_lt_of_ge (hi.1.trans' he)) hj.2
    · have he := mul_le_mul_of_nonneg_right (hρ (Nat.succ_le_of_lt hji)) (Nat.cast_nonneg h)
      exact (not_lt_of_ge (hj.1.trans' he)) hi.2
  have hSum : ∑ i ∈ range l, ∑ v ∈ B i, degree v ≤ c * h := by
    rw [← sum_biUnion hDis]
    exact (sum_le_sum_of_subset_of_nonneg
      (by intro x hx; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx; exact (mem_filter.mp hi).1)
      (fun _ _ _ => Nat.zero_le _)).trans hTotal
  by_contra! hn
  have hLarge : l * h ≤ 8 * (∑ i ∈ range l, ∑ v ∈ B i, degree v) := by
    rw [mul_sum]
    calc
      _ = ∑ _i ∈ range l, h := by simp
      _ ≤ _ := sum_le_sum (fun i hi => (hn i (mem_range.mp hi)).le)
  have hStrict : 8 * c * h < l * h := Nat.mul_lt_mul_of_pos_right hl hh
  exact (not_lt_of_ge (hLarge.trans ((Nat.mul_le_mul_left 8 hSum).trans_eq (mul_assoc 8 c h).symm))) hStrict

/-- The vertices at or above a degree threshold have bounded count
once the sum of the exterior degrees is linear in the regular degree. -/
theorem exceptional_degree_high_card (E : Finset V) (degree : V → ℕ) (ρ : ℝ)
    (c h : ℕ) (hρ : 0 < ρ) (hh : 0 < h)
    (hTotal : ∑ v ∈ E, degree v ≤ c * h) :
    ((E.filter (fun v => ρ * h ≤ degree v)).card : ℝ) ≤ (c : ℝ) / ρ := by
  let A := E.filter (fun v => ρ * h ≤ degree v)
  have hLow : (A.card : ℝ) * (ρ * h) ≤ ∑ v ∈ A, (degree v : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun v hv => (mem_filter.mp hv).2)
  have hUpper : (∑ v ∈ A, (degree v : ℝ)) ≤ (c : ℝ) * h := by
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hTotal
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  apply (le_div_iff₀ hρ).mpr
  apply (le_of_mul_le_mul_right _ hh')
  rw [mul_assoc]
  exact hLow.trans hUpper

/-- Choose the successive cutoffs before seeing the graph.
The next cutoff meets a prescribed tolerance depending on the
exception bound at the current cutoff. -/
theorem exists_exceptional_degree_thresholds (c : ℕ) (margin : ℕ → ℝ)
    (hMargin : ∀ k, 0 < margin k) :
    ∃ ρ : ℕ → ℝ, StrictAnti ρ ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧
      ∀ i, ρ (i+1) < margin ⌈(c : ℝ) / ρ i⌉₊ := by
  let ρ : ℕ → ℝ := Nat.rec (1/2) (fun _ r => min (r/2) (margin ⌈(c : ℝ) / r⌉₊ / 2))
  have hPos (i : ℕ) : 0 < ρ i := by
    induction i with
    | zero => norm_num [ρ]
    | succ i ih =>
      change 0 < min (ρ i/2) (margin ⌈(c : ℝ) / ρ i⌉₊ / 2)
      exact lt_min (by positivity) (div_pos (hMargin _) (by norm_num))
  have hAnti : StrictAnti ρ := strictAnti_nat_of_succ_lt (fun i => by
    change min (ρ i/2) (margin ⌈(c : ℝ) / ρ i⌉₊ / 2) < ρ i
    exact (min_le_left _ _).trans_lt (by linarith only [hPos i]))
  refine ⟨ρ,hAnti,fun i => ⟨hPos i,?_⟩,fun i => ?_⟩
  · exact (hAnti.antitone (Nat.zero_le i)).trans_lt (by norm_num [ρ])
  · change min (ρ i/2) (margin ⌈(c : ℝ) / ρ i⌉₊ / 2) < margin ⌈(c : ℝ) / ρ i⌉₊
    exact (min_le_right _ _).trans_lt (by linarith only [hMargin ⌈(c : ℝ) / ρ i⌉₊])

end OverfullWork.ChenShan
