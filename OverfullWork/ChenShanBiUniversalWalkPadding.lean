module

public import OverfullWork.KuhnOsthusUniversalWalkOrdering
import Mathlib.Tactic

@[expose] public section

/-! Granet, Lemma 7.2. Pad the two families of chord occurrences
independently along the Hamilton cycle, and order the result as a walk. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset Function DirectedRobustExpansion
open scoped Classical

variable {I C : Type*} [Fintype I] [Fintype C]

noncomputable def partDegree {E : Type*} [Fintype E]
    (endpt : E → I) (part : E → Bool) (b : Bool) (x : I) : ℕ :=
  ((univ : Finset E).filter (fun e => part e = b ∧ endpt e = x)).card

private theorem exists_align {E K : Type*} [Fintype E] (a b : E → K)
    (h : ∀ k, ((univ : Finset E).filter (fun e => a e = k)).card =
      ((univ : Finset E).filter (fun e => b e = k)).card) :
    ∃ σ : Equiv.Perm E, ∀ e, a (σ e) = b e := by
  classical
  have hCard (f : E → K) (k : K) :
      Fintype.card {e // f e = k} = ((univ : Finset E).filter (fun e => f e = k)).card := by
    let ev : {e // f e = k} ≃ ↥((univ : Finset E).filter (fun e => f e = k)) :=
      Equiv.subtypeEquivRight (by intro e; simp)
    rw [Fintype.card_congr ev, Fintype.card_coe]
  let φ (k : K) : {e // b e = k} ≃ {e // a e = k} :=
    Fintype.equivOfCardEq (by rw [hCard, hCard, h k])
  let σ := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv a))
  exact ⟨σ, fun e => (φ (b e) ⟨e,rfl⟩).property⟩

omit [Fintype I] in
private theorem card_label_pair {E : Type*} [Fintype E] (k : E → I) (p : E → Bool)
    (b : Bool) (x : I) :
    ((univ : Finset E).filter (fun e => (p e,k e) = (b,x))).card = partDegree k p b x := by
  unfold partDegree
  congr 1

abbrev Padding (gap : Bool → I → ℕ) := Σ b, Σ x, Fin (gap b x)

private theorem residual_degree {gap : Bool → I → ℕ} (src : C → I) (p : C → Bool)
    (f : Equiv.Perm I) (b : Bool) (x : I) :
    partDegree (Sum.elim src (fun k : Padding gap => f k.2.1))
        (Sum.elim p (fun k : Padding gap => k.1)) b x =
      partDegree src p b x + gap b (f.symm x) := by
  unfold partDegree
  rw [card_filter, card_filter, Fintype.sum_sum_type]
  change (∑ e : C, if p e = b ∧ src e = x then 1 else 0) +
    (∑ k : Padding gap, if k.1 = b ∧ f k.2.1 = x then 1 else 0) = _
  congr 1
  rw [Fintype.sum_sigma]
  trans (∑ c : Bool, if c = b then gap c (f.symm x) else 0)
  · apply sum_congr rfl
    intro c _
    rw [Fintype.sum_sigma]
    by_cases hc : c = b
    · subst c
      simp [← f.eq_symm_apply, -Finset.sum_boole]
    · simp [hc]
  · simp

private theorem full_degree {E : Type*} [Fintype E] (src : E → I) (p : E → Bool)
    (f : Equiv.Perm I) (b : Bool) (x : I) :
    partDegree (Sum.elim (fun u : Bool × I => f u.2) src)
        (Sum.elim Prod.fst p) b x = partDegree src p b x + 1 := by
  unfold partDegree
  rw [card_filter, card_filter, Fintype.sum_sum_type]
  change (∑ u : Bool × I, if u.1 = b ∧ f u.2 = x then 1 else 0) +
    (∑ e : E, if p e = b ∧ src e = x then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  have h (c : Bool) :
      (∑ y : I, if c = b ∧ f y = x then 1 else 0 : ℕ) = if c = b then 1 else 0 := by
    by_cases hc : c = b
    · simp [hc, ← f.eq_symm_apply, -Finset.sum_boole]
    · simp [hc]
  have hOne : (∑ c : Bool, if c = b then (1 : ℕ) else 0) = 1 := by simp
  rw [show (∑ c : Bool, ∑ y : I, if c = b ∧ f y = x then (1 : ℕ) else 0) = 1 from
    (sum_congr rfl (fun c _ => h c)).trans hOne, Nat.add_comm]

/-- Pad each family to degree L. The balance hypothesis compares outgoing
chords at a cluster with incoming chords at its successor. The strict
bound leaves a full copy of the Hamilton cycle in each part. -/
theorem exists_walk_of_shifted_chord_balance
    (R : Digraph I) (s : Equiv.Perm I) (root : I) (L : ℕ)
    (src dst : C → I) (part : C → Bool)
    (hs : ∀ x, R.Adj x (s x)) (hCycle : ∀ x, s.SameCycle root x)
    (hChord : ∀ e, R.Adj (src e) (dst e))
    (hBal : ∀ b x, partDegree src part b x = partDegree dst part b (s x))
    (hCap : ∀ b x, partDegree src part b x < L) :
    ∃ (n : Bool → I → ℕ),
      let E := (Bool × I) ⊕ (C ⊕ Padding n)
      ∃ (a b : E → I) (p : E → Bool) (ρ : Equiv.Perm E),
        (∀ e, ρ.SameCycle (Sum.inl (false,root)) e) ∧
        (∀ e, a (ρ e) = b e ∧ R.Adj (a e) (b e)) ∧
        (∀ e : C, a (Sum.inr (Sum.inl e)) = src e ∧
          b (Sum.inr (Sum.inl e)) = dst e ∧ p (Sum.inr (Sum.inl e)) = part e) ∧
        (∀ e, (¬ ∃ c : C, Sum.inr (Sum.inl c) = e) → b e = s (a e)) ∧
        ∀ bit x, partDegree a p bit x = L ∧ partDegree b p bit x = L := by
  classical
  let gap (b : Bool) (x : I) := L - 1 - partDegree src part b x
  let E₀ := C ⊕ Padding gap
  let a₀ : E₀ → I := Sum.elim src (fun k => k.2.1)
  let b₀ : E₀ → I := Sum.elim dst (fun k => s k.2.1)
  let p₀ : E₀ → Bool := Sum.elim part (fun k => k.1)
  have hOut (b : Bool) (x : I) : partDegree a₀ p₀ b x = L-1 := by
    rw [show partDegree a₀ p₀ b x = partDegree src part b x + gap b x from
      residual_degree src part (Equiv.refl I) b x]
    have h := hCap b x
    dsimp only [gap]
    omega
  have hIn (b : Bool) (x : I) : partDegree b₀ p₀ b x = L-1 := by
    change partDegree (Sum.elim dst (fun k : Padding gap => s k.2.1)) p₀ b x = _
    rw [show partDegree b₀ p₀ b x = partDegree dst part b x + gap b (s.symm x) from
      residual_degree dst part s b x]
    have h := hBal b (s.symm x)
    rw [s.apply_symm_apply] at h
    rw [←h]
    have hCap' := hCap b (s.symm x)
    dsimp only [gap]
    omega
  obtain ⟨σ,hσ⟩ := exists_align (fun e => (p₀ e,a₀ e)) (fun e => (p₀ e,b₀ e)) (by
    rintro ⟨bit,x⟩
    convert (card_label_pair a₀ p₀ bit x).trans
      ((hOut bit x).trans ((hIn bit x).symm.trans (card_label_pair b₀ p₀ bit x).symm)) using 1 <;> congr 1 <;> ext e <;> simp)
  let E := (Bool × I) ⊕ E₀
  let a : E → I := Sum.elim Prod.snd a₀
  let b : E → I := Sum.elim (fun u => s u.2) b₀
  let p : E → Bool := Sum.elim Prod.fst p₀
  let π : Equiv.Perm E := Equiv.sumCongr ((Equiv.refl Bool).prodCongr s) σ
  let e₀ : E := Sum.inl (false,root)
  have hAlign (e : E) : a (π e) = b e := by
    cases e with
    | inl u => rfl
    | inr u => exact congrArg Prod.snd (hσ u)
  have hOrbit (x : I) : π.SameCycle e₀ (Sum.inl (false,x)) := by
    obtain ⟨k,hk⟩ := (hCycle x).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    have hIter (j : ℕ) :
        (π : E → E)^[j] e₀ = Sum.inl (false,(s : I → I)^[j] root) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl
    have h := successor_sameCycle_iterate π e₀ k
    rwa [hIter,hk] at h
  obtain ⟨ρ,hρ,hConn⟩ := exists_single_orbit_arc_alignment a b e₀ π hAlign
    (fun e => ⟨Sum.inl (false,a e),hOrbit (a e),rfl⟩)
  have hL : 0 < L := Nat.zero_lt_of_lt (hCap false root)
  refine ⟨gap,a,b,p,ρ,hConn,?_,fun _ => ⟨rfl,rfl,rfl⟩,?_,?_⟩
  · intro e
    refine ⟨hρ e,?_⟩
    rcases e with u | (c | k)
    · exact hs u.2
    · exact hChord c
    · exact hs k.2.1
  · rintro (u | (c | k)) h
    · rfl
    · exact (h ⟨c,rfl⟩).elim
    · rfl
  · intro bit x
    have ho : partDegree a p bit x = partDegree a₀ p₀ bit x + 1 :=
      full_degree a₀ p₀ (Equiv.refl I) bit x
    have hi : partDegree b p bit x = partDegree b₀ p₀ bit x + 1 :=
      full_degree b₀ p₀ s bit x
    rw [ho,hi,hOut,hIn]
    omega

end OverfullWork.ChenShan.BiUniversalWalkPadding
