module

public import OverfullWork.SuccessorSwitchOrbits
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset Function DirectedRobustExpansion DirectedPrefactor
open scoped Classical

namespace BiUniversalWalkSplice

variable {E I : Type*}

/-- Occurrences in the original walk and in the first and second added traversals. -/
abbrev Occurrence (E I : Type*) := E ⊕ (I ⊕ I)

def source (src : E → I) : Occurrence E I → I :=
  Sum.elim src (Sum.elim id id)

def target (dst : E → I) (s : Equiv.Perm I) : Occurrence E I → I :=
  Sum.elim dst (Sum.elim s s)

def part (p : E → Bool) : Occurrence E I → Bool :=
  Sum.elim p (Sum.elim (fun _ => false) (fun _ => true))

/-- The occurrence whose source is the designated visit to a given cluster. -/
noncomputable def designated (x₀ : I) (x : I) : Occurrence E I :=
  Sum.inr (if x = x₀ then Sum.inr x else Sum.inl x)

theorem source_designated (src : E → I) (x₀ x : I) :
    source src (designated x₀ x) = x := by
  by_cases h : x = x₀ <;> simp [designated, h, source]

theorem target_designated (dst : E → I) (s : Equiv.Perm I) (x₀ x : I) :
    target dst s (designated x₀ x) = s x := by
  by_cases h : x = x₀ <;> simp [designated, h, target]

variable [Fintype E] [Fintype I]

/-- Join the two copies of the Hamilton cycle immediately before the old
occurrence at its root. Existing occurrences retain their ordered endpoints. -/
theorem exists_splice (src dst : E → I) (s : Equiv.Perm I) (σ : Equiv.Perm E) (e₀ : E)
    (hσ : ∀ e, src (σ e) = dst e)
    (hOld : ∀ e, σ.SameCycle e₀ e)
    (hCycle : ∀ x, s.SameCycle (src e₀) x) :
    ∃ ρ : Equiv.Perm (Occurrence E I),
      (∀ e, ρ.SameCycle (Sum.inl e₀) e) ∧
      (∀ e, source src (ρ e) = target dst s e) ∧
      (∀ x, ∃ y, ρ (Sum.inr y) = designated (src e₀) x) := by
  let Ω := Occurrence E I
  let : DecidableEq Ω := Classical.decEq Ω
  let x₀ := src e₀
  let a : Ω := Sum.inl e₀
  let b : Ω := Sum.inr (Sum.inl x₀)
  let c : Ω := Sum.inr (Sum.inr x₀)
  let π : Equiv.Perm Ω := Equiv.sumCongr σ (Equiv.sumCongr s s)
  let π₁ : Equiv.Perm Ω := Equiv.swap a b * π
  let ρ : Equiv.Perm Ω := Equiv.swap a c * π₁
  have hOldIter (n : ℕ) (e : E) :
      (π : Ω → Ω)^[n] (Sum.inl e) = Sum.inl ((σ : E → E)^[n] e) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl
  have hFirstIter (n : ℕ) (x : I) :
      (π : Ω → Ω)^[n] (Sum.inr (Sum.inl x)) = Sum.inr (Sum.inl ((s : I → I)^[n] x)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl
  have hSecondIter (n : ℕ) (x : I) :
      (π : Ω → Ω)^[n] (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr ((s : I → I)^[n] x)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl
  have hab : ¬ π.SameCycle a b := by
    intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, hOldIter] at hn
    simp [b] at hn
  have hca : ¬ π.SameCycle c a := by
    intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, hSecondIter] at hn
    simp [a] at hn
  have hcb : ¬ π.SameCycle c b := by
    intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, hSecondIter] at hn
    change (Sum.inr (Sum.inr ((s : I → I)^[n] x₀)) : Ω) = Sum.inr (Sum.inl x₀) at hn
    cases (Sum.inr.inj hn)
  have hac : ¬ π₁.SameCycle a c := by
    intro h
    have hc := (orbit_mem_iff π₁ a c).mpr h
    have hUnion : orbit π₁ a = orbit π a ∪ orbit π b := orbit_union_of_left_swap π a b hab
    rw [hUnion, mem_union, orbit_mem_iff, orbit_mem_iff] at hc
    exact hc.elim (fun ha => hca ha.symm) (fun hb => hcb hb.symm)
  obtain ⟨hJoin₁, hKeep₁⟩ := sameCycle_merge_of_left_swap π a b hab
  obtain ⟨hJoin₂, hKeep₂⟩ := sameCycle_merge_of_left_swap π₁ a c hac
  have hAb : π₁.SameCycle a b := hJoin₁
  have hAc : ρ.SameCycle a c := hJoin₂
  have hPreserve₁ : ∀ {v w}, π.SameCycle v w → π₁.SameCycle v w := fun h => hKeep₁ _ _ h
  have hPreserve₂ : ∀ {v w}, π₁.SameCycle v w → ρ.SameCycle v w := fun h => hKeep₂ _ _ h
  have hSwap (v w : Ω) (h : source src v = source src w) (j : Ω) :
      source src (Equiv.swap v w j) = source src j := by
    by_cases hv : j = v
    · subst j
      rw [Equiv.swap_apply_left, h]
    by_cases hw : j = w
    · subst j
      rw [Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne hv hw]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro (e | x | x)
    · obtain ⟨n, hn⟩ := (hOld e).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      apply hPreserve₂ ∘ hPreserve₁
      simpa only [a, hOldIter, hn] using successor_sameCycle_iterate π a n
    · obtain ⟨n, hn⟩ := (hCycle x).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      apply fun h => hPreserve₂ (hAb.trans (hPreserve₁ h))
      change (s : I → I)^[n] x₀ = x at hn
      simpa only [b, hFirstIter, hn] using successor_sameCycle_iterate π b n
    · obtain ⟨n, hn⟩ := (hCycle x).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      apply fun h => hAc.trans (hPreserve₂ (hPreserve₁ h))
      change (s : I → I)^[n] x₀ = x at hn
      simpa only [c, hSecondIter, hn] using successor_sameCycle_iterate π c n
  · intro e
    change source src (Equiv.swap a c (Equiv.swap a b (π e))) = target dst s e
    rw [hSwap a c rfl, hSwap a b rfl]
    rcases e with e | (x | x)
    · exact hσ e
    · rfl
    · rfl
  · intro x
    refine ⟨Sum.inl (s.symm x), ?_⟩
    change Equiv.swap a c (Equiv.swap a b (Sum.inr (Sum.inl (s (s.symm x))))) = _
    rw [s.apply_symm_apply]
    by_cases hx : x = x₀
    · subst x
      change Equiv.swap a c (Equiv.swap a b b) = designated x₀ x₀
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      simp [c, designated]
    · let y : Ω := Sum.inr (Sum.inl x)
      change Equiv.swap a c (Equiv.swap a b y) = designated x₀ x
      have hya : y ≠ a := by simp [y, a]
      have hyb : y ≠ b := fun h => hx (Sum.inl.inj (Sum.inr.inj h))
      have hyc : y ≠ c := by
        intro h
        change (Sum.inr (Sum.inl x) : Ω) = Sum.inr (Sum.inr x₀) at h
        cases (Sum.inr.inj h)
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne hya hyc]
      simp [designated, hx, y]

private theorem card_part_fiber (old : E → I) (f : Equiv.Perm I)
    (p : E → Bool) (b : Bool) (x : I) :
    ((univ : Finset (Occurrence E I)).filter
      (fun e => part p e = b ∧ Sum.elim old (Sum.elim f f) e = x)).card =
    ((univ : Finset E).filter (fun e => p e = b ∧ old e = x)).card + 1 := by
  rw [card_filter, card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ i : E, if p i = b ∧ old i = x then 1 else 0) +
    ((∑ i : I, if false = b ∧ f i = x then 1 else 0) +
      (∑ i : I, if true = b ∧ f i = x then 1 else 0)) = _
  have h (b' : Bool) :
      (∑ i : I, if b' = b ∧ f i = x then 1 else 0 : ℕ) = if b' = b then 1 else 0 := by
    by_cases hb : b' = b
    · simp [hb, ← f.eq_symm_apply, -Finset.sum_boole]
    · simp [hb]
  rw [h false, h true]
  cases b <;> simp

/-- Each traversal adds one outgoing occurrence at each cluster to its own part. -/
theorem out_count (src : E → I) (p : E → Bool) (b : Bool) (x : I) :
    ((univ : Finset (Occurrence E I)).filter
      (fun e => part p e = b ∧ source src e = x)).card =
    ((univ : Finset E).filter (fun e => p e = b ∧ src e = x)).card + 1 :=
  card_part_fiber src (Equiv.refl I) p b x

/-- Each traversal adds one incoming occurrence at each cluster to its own part. -/
theorem in_count (dst : E → I) (s : Equiv.Perm I) (p : E → Bool) (b : Bool) (x : I) :
    ((univ : Finset (Occurrence E I)).filter
      (fun e => part p e = b ∧ target dst s e = x)).card =
    ((univ : Finset E).filter (fun e => p e = b ∧ dst e = x)).card + 1 :=
  card_part_fiber dst s p b x

omit [Fintype E] [Fintype I] in
/-- Carry the distinguished chord occurrences over to the new walk. Their
endpoints and part labels are unchanged, and every other arc lies on the cycle. -/
theorem chords_after_splice {J : Type*} (chord : J ↪ E) (src dst : E → I)
    (s : Equiv.Perm I) (p : E → Bool) (hRest : ∀ e, (¬ ∃ j, chord j = e) → dst e = s (src e)) :
    ∃ lift : J ↪ Occurrence E I,
      (∀ j, source src (lift j) = src (chord j) ∧
        target dst s (lift j) = dst (chord j) ∧ part p (lift j) = p (chord j)) ∧
      ∀ e, (¬ ∃ j, lift j = e) → target dst s e = s (source src e) := by
  let lift := chord.trans (Function.Embedding.inl : E ↪ Occurrence E I)
  refine ⟨lift, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro e he
  rcases e with e | (x | x)
  · exact hRest e (fun ⟨j, hj⟩ => he ⟨j, congrArg Sum.inl hj⟩)
  · rfl
  · rfl

omit [Fintype E] [Fintype I] in
/-- The two walk edges incident to the designated visit lie on the cycle.
Consequently a walk edge off the cycle touches no designated visit. -/
theorem off_cycle_avoids_designated (src dst : E → I) (s : Equiv.Perm I)
    (ρ : Equiv.Perm (Occurrence E I)) (x₀ : I)
    (hPrev : ∀ x, ∃ y, ρ (Sum.inr y) = designated x₀ x)
    (e : Occurrence E I) (he : target dst s e ≠ s (source src e)) (x : I) :
    e ≠ designated x₀ x ∧ ρ e ≠ designated x₀ x := by
  constructor
  · rintro rfl
    exact he (by rw [target_designated, source_designated])
  · intro h
    obtain ⟨y, hy⟩ := hPrev x
    have hEq := ρ.injective (h.trans hy.symm)
    rw [hEq] at he
    cases y <;> exact he rfl

end BiUniversalWalkSplice
end OverfullWork.ChenShan
