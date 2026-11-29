module

public import OverfullWork.ChenShanBiUniversalExpansion
public import OverfullWork.OsthusStadenShadowExpansion
import Mathlib.Tactic

@[expose] public section

/-! Finite, directional version of the uniform blow-up in Chen–Shan
Lemma 5.4(2). The cutoff and surplus are measured in one side. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset DirectedRobustExpansion
open scoped Classical

variable {U W : Type*} [Fintype U] [Fintype W]

private theorem side_card_filter (p : U → Bool) (b : Bool) :
    ((univ : Finset U).filter (fun u => p u = b)).card = Fintype.card (Side p b) := by
  let e : ↥((univ : Finset U).filter (fun u => p u = b)) ≃ Side p b :=
    Equiv.subtypeEquivRight (by intro u; simp)
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- A uniform blow-up multiplies each side order by the fibre size. -/
theorem fibrePullback_side_card (p : U → Bool) (f : W → U) (m : ℕ)
    (hf : ∀ u, fibreWeight f univ u = m) (b : Bool) :
    Fintype.card (Side (p ∘ f) b) = Fintype.card (Side p b)*m := by
  rw [← side_card_filter, ← side_card_filter p b]
  simpa only [mem_filter,mem_univ,true_and,Function.comp_apply] using
    card_preimage_of_uniform_fibres f m hf ((univ : Finset U).filter (fun u => p u = b))

/-- Take the base clusters with at least `q` source vertices in the
given set. At most `n*(q-1)` vertices lie in the other fibres. The
product `q*r` controls the new neighbourhood threshold, and the
remaining part of the lifted surplus controls the growth. -/
theorem fibrePullback_bipartiteExpandsAt (R : Digraph U) (p : U → Bool)
    (f : W → U) (m n r t q r' t' : ℕ)
    (hf : ∀ u, fibreWeight f univ u = m) (hSize : ∀ b, Fintype.card (Side p b) = n)
    (hm : 0 < m) (hq : 0 < q) (hWidth : 2*t ≤ n)
    (hCut : m*t+n*(q-1) ≤ t')
    (hGrowth : n*(q-1)+r' ≤ m*r) (hNbr : r' ≤ q*r)
    (hExp : BipartiteExpandsAt R p r t) :
    BipartiteExpandsAt (fibrePullback R f f) (p ∘ f) r' t' := by
  classical
  intro b S hSide hLo hHi
  rw [fibrePullback_side_card p f m hf, hSize] at hHi
  let B : Finset U := univ.filter (fun u => p u = b)
  let J := B.filter (fun u => q ≤ fibreWeight f S u)
  have hB : B.card = n := (side_card_filter p b).trans (hSize b)
  have hWt : (∑ u ∈ B, fibreWeight f S u) = S.card := by
    have h := sum_card_fiberwise_eq_card_filter S B f
    have hAll : S.filter (fun x => f x ∈ B) = S := filter_true_of_mem (by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,hSide x hx⟩)
    rw [hAll] at h
    exact h
  have hMax (u : U) : fibreWeight f S u ≤ m :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans_eq (hf u)
  have hSmall (u : U) (hu : u ∈ B \ J) : fibreWeight f S u ≤ q-1 := by
    have h := mem_sdiff.mp hu
    have hn : ¬ q ≤ fibreWeight f S u := fun hh => h.2 (mem_filter.mpr ⟨h.1,hh⟩)
    omega
  have hLost : S.card ≤ J.card*m+n*(q-1) := by
    have hSub : J ⊆ B := filter_subset _ _
    rw [←hWt, ←sum_sdiff hSub]
    have h₁ := sum_le_sum (s := B \ J) (fun u hu => hSmall u hu)
    have h₂ := sum_le_sum (s := J) (fun u _ => hMax u)
    simp only [sum_const,Nat.nsmul_eq_mul] at h₁ h₂
    have h₃ := card_le_card (sdiff_subset (s := B) (t := J))
    rw [hB] at h₃
    have h₄ := Nat.mul_le_mul_right (q-1) h₃
    omega
  have hJlo : t ≤ J.card := by
    by_contra! h
    have hLt := Nat.mul_lt_mul_of_pos_right h hm
    rw [Nat.mul_comm m t] at hCut
    omega
  obtain ⟨A,hAJ,hALo,hAHi,hPay⟩ :
      ∃ A ⊆ J, t ≤ A.card ∧ A.card+t ≤ n ∧ S.card ≤ A.card*m+n*(q-1) := by
    by_cases hFit : J.card+t ≤ n
    · exact ⟨J,subset_refl _,hJlo,hFit,hLost⟩
    · obtain ⟨A,hA,hCard⟩ := exists_subset_card_eq (s := J) (n := n-t) (by omega)
      have hUpper : S.card ≤ (n-t)*m := by
        have hMul := Nat.mul_add m (n-t) t
        rw [show n-t+t=n by omega] at hMul
        nlinarith only [hHi,hCut,hMul]
      refine ⟨A,hA,by omega,by omega,?_⟩
      rw [hCard]
      omega
  have hAB : ∀ u ∈ A, p u = b := fun u hu => (mem_filter.mp (mem_filter.mp (hAJ hu)).1).2
  let N := neighbourhood R r A
  have hGrow : A.card+r ≤ N.card := hExp b A hAB hALo (by simpa only [hSize] using hAHi)
  have hLift : ((univ : Finset W).filter (fun x => f x ∈ N)) ⊆
      neighbourhood (fibrePullback R f f) r' S := by
    intro x hx
    have hX := (mem_filter.mp (show f x ∈ N from (mem_filter.mp hx).2)).2
    let P := A.filter (fun u => R.Adj u (f x))
    change r ≤ P.card at hX
    have hMass : P.card*q ≤ ∑ u ∈ P, fibreWeight f S u := by
      simpa only [sum_const,Nat.nsmul_eq_mul] using
        sum_le_sum (s := P) (fun u hu => (mem_filter.mp (hAJ (mem_filter.mp hu).1)).2)
    have hCard : (∑ u ∈ P, fibreWeight f S u) ≤ inNeighbours (fibrePullback R f f) S x := by
      rw [show (∑ u ∈ P, fibreWeight f S u) = (S.filter (fun y => f y ∈ P)).card from
        sum_card_fiberwise_eq_card_filter S P f]
      exact card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
        (mem_filter.mp (mem_filter.mp hy).2).2⟩)
    exact mem_filter.mpr ⟨mem_univ _,hNbr.trans
      ((by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right q hX :
        q*r ≤ P.card*q).trans (hMass.trans hCard))⟩
  have hCount := (card_preimage_of_uniform_fibres f m hf N).symm.trans_le (card_le_card hLift)
  have hScaled := Nat.mul_le_mul_right m hGrow
  rw [Nat.add_mul] at hScaled
  calc
    S.card+r' ≤ A.card*m+r*m := by
      have hGrowth' : n*(q-1)+r' ≤ r*m := by simpa only [Nat.mul_comm] using hGrowth
      omega
    _ ≤ N.card*m := hScaled
    _ ≤ _ := hCount

/-- Choose the fibre threshold and expansion radius using only integer
operations. The new normalized radius is at least half the square of
the base normalized radius. -/
theorem blowup_expansion_parameters (n m r t : ℕ)
    (hm : 0 < m) (hr : 0 < r) (hrt : r ≤ t) (ht : 2*t ≤ n) :
    let q := m*r/(2*n)+1
    let R := min (q*r) (m*r-n*(q-1))
    0 < q ∧ 0 < R ∧ m*t+n*(q-1) ≤ 2*m*t ∧ n*(q-1)+R ≤ m*r ∧
      R ≤ q*r ∧ m*r*r ≤ 2*n*R := by
  dsimp only
  let q := m*r/(2*n)+1
  let R := min (q*r) (m*r-n*(q-1))
  change 0 < q ∧ 0 < R ∧ m*t+n*(q-1) ≤ 2*m*t ∧ n*(q-1)+R ≤ m*r ∧
    R ≤ q*r ∧ m*r*r ≤ 2*n*R
  have hn : 0 < n := by omega
  have hFloor : (q-1)*(2*n) ≤ m*r := by
    simpa [q] using Nat.div_mul_le_self (m*r) (2*n)
  have hCeil : m*r < 2*n*q := by
    simpa [q] using Nat.lt_mul_div_succ (m*r) (by omega : 0 < 2*n)
  have hLost : 2*(n*(q-1)) ≤ m*r := by nlinarith only [hFloor]
  have hPay : n*(q-1) ≤ m*r := by omega
  have hGrowth : n*(q-1)+R ≤ m*r := by
    have hh : R ≤ m*r-n*(q-1) := min_le_right _ _
    omega
  have hRadius : m*r*r ≤ 2*n*R := by
    have h₁ := Nat.mul_le_mul_right r hCeil.le
    have h₂ : m*r ≤ 2*(m*r-n*(q-1)) := by omega
    have h₃ := Nat.mul_le_mul_left n h₂
    have h₄ := Nat.mul_le_mul_left (m*r) (show r ≤ n by omega)
    rcases min_choice (q*r) (m*r-n*(q-1)) with h | h
    · change R = q*r at h
      rw [h]
      nlinarith only [h₁]
    · change R = m*r-n*(q-1) at h
      rw [h]
      nlinarith only [h₃,h₄]
  have hCut := Nat.mul_le_mul_left m hrt
  have hPos : 0 < R := by
    by_contra! h
    have hZero : R = 0 := by omega
    rw [hZero,Nat.mul_zero] at hRadius
    exact (not_le_of_gt (Nat.mul_pos (Nat.mul_pos hm hr) hr)) hRadius
  have hCut' : m*t+n*(q-1) ≤ 2*m*t := by
    rw [show 2*m*t=2*(m*t) by ring]
    omega
  exact ⟨by simp [q],hPos,hCut',hGrowth,min_le_left _ _,hRadius⟩

end OverfullWork.ChenShan.BiUniversalWalkPadding
