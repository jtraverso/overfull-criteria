module

public import OverfullWork.ChenShanMarkedCycleReplacement
public import OverfullWork.MergeReservePacking

@[expose] public section

namespace OverfullWork.ChenShan

open DirectedRobustExpansion

/-- Split a directed bipartite cycle by the shore of the tail. Every
vertex is incident with exactly one labelled occurrence in each
direction. The statement retains occurrence indices for the subsequent
replacement of auxiliary arcs. -/
theorem occurrence_hamilton_cycle_splits_crossing_matchings {V E : Type*}
    (ends : E → V × V) (side : V → Bool) (hCycle : IsOccurrenceHamiltonCycle ends)
    (hCross : ∀ e, side (ends e).2 = !side (ends e).1) :
    ∀ b : Bool, ∀ v : V,
      ∃! e, side (ends e).1 = b ∧ ((ends e).1 = v ∨ (ends e).2 = v) := by
  classical
  obtain ⟨P,hP,_⟩ := exists_spanning_successor hCycle.spanning
  let atTail (v : V) : E := (hP v).choose
  have hTail (v : V) : ends (atTail v) = (v,P v) := (hP v).choose_spec
  have hHead (e : E) : P (ends e).1 = (ends e).2 :=
    hCycle.out_unique (hP _) ⟨e,Prod.ext rfl rfl⟩
  have hAt (e : E) : atTail (ends e).1 = e :=
    hCycle.injective ((hTail _).trans (Prod.ext rfl (hHead e)))
  have hAtHead (e : E) : atTail (P.symm (ends e).2) = e := by
    rw [← hHead e,P.symm_apply_apply]
    exact hAt e
  have hPcross (v : V) : side (P v) = !side v := by
    have h := hCross (atTail v)
    rwa [hTail] at h
  intro b v
  by_cases hb : side v = b
  · refine ⟨atTail v,?_,?_⟩
    · change side (ends (atTail v)).1 = b ∧ _
      rw [hTail]
      exact ⟨hb,Or.inl rfl⟩
    rintro e ⟨he,hv | hv⟩
    · simpa only [hv] using (hAt e).symm
    · have hFlip := hCross e
      rw [hv,he,hb] at hFlip
      cases b <;> simp at hFlip
  · have hOpp : side (P.symm v) = b := by
      have hFlip := hPcross (P.symm v)
      rw [P.apply_symm_apply] at hFlip
      cases b <;> cases hSide : side (P.symm v) <;> simp_all
    refine ⟨atTail (P.symm v),?_,?_⟩
    · change side (ends (atTail (P.symm v))).1 = b ∧ _
      rw [hTail,P.apply_symm_apply]
      exact ⟨hOpp,Or.inr rfl⟩
    rintro e ⟨he,hv | hv⟩
    · exact (hb (hv ▸ he)).elim
    · simpa only [hv] using (hAtHead e).symm

/-- Replace the auxiliary occurrences of one matching by the actual
augmented exceptional matching. Its core vertices are exactly those
covered by auxiliary occurrences, and it covers each exterior vertex
once. The original real occurrences keep their indices. -/
theorem replace_auxiliary_matching_occurrences {V W E A B : Type*}
    (core : V ↪ W) (ordinary : E → V × V) (auxiliary : A → V × V)
    (replacement : B → W × W)
    (hOld : ∀ v, ∃! i : E ⊕ A,
      (Sum.elim ordinary auxiliary i).1 = v ∨ (Sum.elim ordinary auxiliary i).2 = v)
    (hReplace : ∀ v, (∃ a, (auxiliary a).1 = v ∨ (auxiliary a).2 = v) ↔
      (∃ b, (replacement b).1 = core v ∨ (replacement b).2 = core v))
    (hUnique : ∀ w b b', ((replacement b).1 = w ∨ (replacement b).2 = w) →
      ((replacement b').1 = w ∨ (replacement b').2 = w) → b = b')
    (hOutside : ∀ w, (∀ v, core v ≠ w) →
      ∃ b, (replacement b).1 = w ∨ (replacement b).2 = w) :
    ∀ w, ∃! i : E ⊕ B,
      (Sum.elim (fun e => Prod.map core core (ordinary e)) replacement i).1 = w ∨
      (Sum.elim (fun e => Prod.map core core (ordinary e)) replacement i).2 = w := by
  classical
  intro w
  by_cases hw : ∃ v, core v = w
  · obtain ⟨v,rfl⟩ := hw
    have hReal (e : E) :
        (Prod.map core core (ordinary e)).1 = core v ∨
        (Prod.map core core (ordinary e)).2 = core v ↔ (ordinary e).1 = v ∨ (ordinary e).2 = v :=
      or_congr core.injective.eq_iff core.injective.eq_iff
    obtain ⟨i,hi,hOnly⟩ := hOld v
    cases i with
    | inl e =>
      refine ⟨.inl e,(hReal e).mpr hi,?_⟩
      rintro (e' | b) hh
      · exact congrArg Sum.inl (Sum.inl.inj (hOnly (.inl e') ((hReal e').mp hh)))
      · obtain ⟨a,ha⟩ := (hReplace v).mpr ⟨b,hh⟩
        have h := hOnly (.inr a) ha
        cases h
    | inr a =>
      obtain ⟨b,hb⟩ := (hReplace v).mp ⟨a,hi⟩
      refine ⟨.inr b,hb,?_⟩
      rintro (e | b') hh
      · have h := hOnly (.inl e) ((hReal e).mp hh)
        cases h
      · exact congrArg Sum.inr (hUnique _ b' b hh hb)
  · have hNot (x : V) : core x ≠ w := fun h => hw ⟨x,h⟩
    obtain ⟨b,hb⟩ := hOutside w hNot
    refine ⟨.inr b,hb,?_⟩
    rintro (e | b') hh
    · rcases hh with h | h
      · exact (hNot _ h).elim
      · exact (hNot _ h).elim
    · exact congrArg Sum.inr (hUnique _ b' b hh hb)

end OverfullWork.ChenShan
