module

public import OverfullWork.ChenShanRecutPermutationSeeds

@[expose] public section

namespace OverfullWork.ChenShan

open Finset UniformSubsetSampling
open scoped Classical

/-- The palette sampler requires a positive denominator in every part. -/
abbrev RecutPalettePart {V I : Type*} (base : I → Finset V) (E : Bool → Finset V) :=
  {i : I ⊕ Bool // (recutPart base E i).Nonempty}

/-- Extend a sample over nonempty parts by the unique permutations on
the empty exceptional pools. -/
noncomputable def extendRecutPermutations {V I : Type*}
    {base : I → Finset V} {E : Bool → Finset V}
    (π : ∀ i : RecutPalettePart base E, Equiv.Perm (recutPart base E i.1))
    (i : I ⊕ Bool) : Equiv.Perm (recutPart base E i) :=
  if hi : (recutPart base E i).Nonempty then π ⟨i,hi⟩ else Equiv.refl _

@[simp] theorem extendRecutPermutations_apply {V I : Type*}
    {base : I → Finset V} {E : Bool → Finset V}
    (π : ∀ i : RecutPalettePart base E, Equiv.Perm (recutPart base E i.1))
    (i : RecutPalettePart base E) :
    extendRecutPermutations π i.1 = π i := by
  simp only [extendRecutPermutations, dite_eq_left i.2]

/-- The size of one fine block within a physical piece. -/
def recutFineQuota {I J : Type*} [Fintype J] (q c e : ℕ) (i : I ⊕ Bool) : ℕ :=
  Sum.elim (fun _ => Fintype.card J*c) (fun _ => e/q) i

/-- The coarse block takes one fine quota for each constituent label. -/
noncomputable def recutPaletteQuota {I J G : Type*} [Fintype J] {q : ℕ}
    (group : Fin q → G) (c e : ℕ) (b : Fin q ⊕ G) (i : I ⊕ Bool) : ℕ :=
  let u := recutFineQuota (J := J) q c e i
  Sum.elim (fun _ => u) (fun g => (univ.filter (fun l => group l = g)).card*u) b

/-- The common proportion of a fine block or coarse union in every piece. -/
noncomputable def recutPaletteProportion {G : Type*} {q : ℕ}
    (group : Fin q → G) (b : Fin q ⊕ G) : ℝ :=
  Sum.elim (fun _ => 1/(q:ℝ))
    (fun g => ((univ.filter (fun l => group l = g)).card:ℝ)/q) b

theorem recut_palette_proportion_bounds {G : Type*} {q : ℕ}
    (group : Fin q → G) (hq : 0 < q)
    (hGroup : ∀ g, (univ.filter (fun l => group l = g)).Nonempty)
    (b : Fin q ⊕ G) :
    1/(q:ℝ) ≤ recutPaletteProportion group b ∧ recutPaletteProportion group b ≤ 1 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  cases b with
  | inl l =>
    have hOne : (1:ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq)
    exact ⟨le_rfl,(div_le_iff₀ hqR).2 (by simpa only [one_mul] using hOne)⟩
  | inr g =>
    let B := univ.filter (fun l => group l = g)
    have hOne : (1:ℝ) ≤ B.card := by exact_mod_cast (hGroup g).card_pos
    have hCard : (B.card:ℝ) ≤ q := by
      exact_mod_cast (show B.card ≤ q by simpa only [Fintype.card_fin] using card_le_univ B)
    exact ⟨div_le_div_of_nonneg_right hOne hqR.le,(div_le_iff₀ hqR).2 (by simpa using hCard)⟩

/-- Each nonempty physical part has the correct fine and coarse sample
sizes. The exceptional rounding alternative supplies the lower bound
of two for the fine sample, even when the exceptional pool is small. -/
theorem recut_palette_part_quotas {V I J G : Type*} [Fintype J]
    (base : I → Finset V) (E : Bool → Finset V)
    (q c e : ℕ) (group : Fin q → G) (hq : 0 < q)
    (hc : 2 ≤ Fintype.card J*c)
    (hBase : ∀ i, (base i).card = q*Fintype.card J*c)
    (hE : ∀ b, (E b).card = e) (hDiv : q ∣ e) (hESize : e = 0 ∨ 2*q ≤ e)
    (hGroup : ∀ g, (univ.filter (fun l => group l = g)).Nonempty) :
    let s (b : Fin q ⊕ G) (i : RecutPalettePart base E) :=
      recutPaletteQuota (J := J) group c e b i.1
    let p := recutPaletteProportion group
    (∀ g i, (∑ l ∈ univ.filter (fun l => group l = g), s (.inl l) i) = s (.inr g) i) ∧
    (∀ b i, 2 ≤ s b i) ∧
    ∀ b i, (s b i:ℝ)/Fintype.card (recutPart base E i.1) = p b := by
  intro s p
  let u := recutFineQuota (I := I) (J := J) q c e
  have hCard (i : I ⊕ Bool) : (recutPart base E i).card = q*u i := by
    cases i with
    | inl i => simpa only [recutPart,u,recutFineQuota,Sum.elim_inl,mul_assoc] using hBase i
    | inr i =>
      change (E i).card = q*(e/q)
      rw [hE, mul_comm, Nat.div_mul_cancel hDiv]
  have hTwo (i : RecutPalettePart base E) : 2 ≤ u i.1 := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | inl i => exact hc
    | inr i =>
      change 2 ≤ e/q
      rcases hESize with he | he
      · have h := hi.card_pos
        change 0 < (E i).card at h
        rw [hE,he] at h
        exact (Nat.lt_irrefl _ h).elim
      · exact (Nat.le_div_iff_mul_le hq).2 he
  refine ⟨?_,?_,?_⟩
  · intro g i
    simp [s,recutPaletteQuota]
  · intro b i
    cases b with
    | inl l => exact hTwo i
    | inr g =>
      change 2 ≤ (univ.filter (fun l => group l = g)).card*u i.1
      exact (hTwo i).trans (Nat.le_mul_of_pos_left _ (hGroup g).card_pos)
  · intro b i
    have hu : (u i.1:ℝ) ≠ 0 := by exact_mod_cast (show u i.1 ≠ 0 by have := hTwo i; omega)
    have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Fintype.card_coe,hCard,Nat.cast_mul]
    cases b with
    | inl l =>
      change (u i.1:ℝ)/((q:ℝ)*u i.1) = 1/(q:ℝ)
      field_simp
    | inr g =>
      let n := (univ.filter (fun l => group l = g)).card
      change ((n*u i.1:ℕ):ℝ)/((q:ℝ)*u i.1) = (n:ℝ)/q
      push_cast
      field_simp

/-- The profile tests fit in the extra quarter of the palette budget even
when the permutation law only includes the nonempty recut pieces. -/
theorem exists_recut_palette_profile_threshold
    (testRate cellRate ε : ℝ) (hRate : 0 ≤ testRate) (hCellRate : 0 < cellRate)
    (hε : 0 < ε) (hεOne : ε ≤ 1) :
    ∃ N : ℕ, ∀ {V I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
      {base : I → Finset V} {E : Bool → Finset V} {q : ℕ}
      (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
      (profile : X → Finset V) (k c e : ℕ),
      N ≤ k → (Fintype.card (I × (Fin q × J) × X):ℝ) ≤ testRate*k →
      cellRate*k ≤ (c:ℝ) → (∀ i, (base i).Nonempty) →
      (∀ z i, (seed z i).card = recutSlotSize q c e z i) →
      blockMean (partProductMass (fun _ => uniformPermutationMass))
        (fun (π : ∀ i : RecutPalettePart base E, Equiv.Perm (recutPart base E i.1)) =>
          eventIndicator (recutProfileFailure seed profile ε (extendRecutPermutations π))) ≤ 1/4 := by
  obtain ⟨N,hN⟩ := exists_joint_profile_risk_threshold testRate cellRate (ε^2)
    hRate hCellRate (by positivity)
  refine ⟨N,?_⟩
  intro V I J X _ _ _ base E q seed profile k c e hk hCount hCell hBase hSize
  let T := I × (Fin q × J) × X
  let part (t : T) : RecutPalettePart base E := ⟨.inl t.1,hBase t.1⟩
  let S (t : T) : Finset (recutPart base E (part t).1) := seed (t.2.1.1,some t.2.1.2) (part t).1
  let P (t : T) : Finset (recutPart base E (part t).1) :=
    univ.filter (fun v => v.val ∈ profile t.2.2)
  have hη : ε^2 ≤ 2 := by nlinarith only [hεOne,mul_nonneg hε.le (sub_nonneg.mpr hεOne)]
  have hRisk := joint_profile_tests_risk (V := fun i : RecutPalettePart base E => ↥(recutPart base E i.1))
    part S P (ε^2) (sq_nonneg ε) hη
  have hBudget := hN k hk (fun t : T => (S t).card) hCount
    (fun t => (show (S t).card = c from hSize _ _).symm ▸ hCell)
  have hBound := hRisk.trans hBudget
  have hEvents (π : ∀ i : RecutPalettePart base E, Equiv.Perm (recutPart base E i.1)) :
      recutProfileFailure seed profile ε (extendRecutPermutations π) =
        jointProfileFailure part S P (ε^2) π := by
    apply propext
    unfold recutProfileFailure jointProfileFailure
    apply exists_congr
    intro t
    have hp := extendRecutPermutations_apply π (part t)
    change extendRecutPermutations π (.inl t.1) = π (part t) at hp
    rw [hp]
  simp_rw [hEvents]
  exact blockMean_le_of_fintype hBound

end OverfullWork.ChenShan
