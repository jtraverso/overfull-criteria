module

public import OverfullWork.ChenShanOrdinaryPacking

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- When the omitted sets are prescribed in advance, every saved
prefix uses the prescribed sets at its own indices. -/
theorem OrdinaryAdaptiveRun.fixed_omitted {V : Type*} {G : SimpleGraph V}
    {sets : ℕ → Finset V} {s : ℕ} {H : OrdinaryMatchingHistory G s}
    (run : OrdinaryAdaptiveRun G (fun i _ => sets i) H) (i : Fin s) :
    H.omitted i = sets i.val := by
  induction run with
  | start => exact Fin.elim0 i
  | @step s J K _ hPreserved hLast ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hLast
    · exact (hPreserved j).2.trans (ih j)

/-- Matching the parity of a core's order makes the unoccupied part
even, as required by Lemma 3.22. -/
theorem even_uncovered_of_covered_parity {V : Type*} [Fintype V] (covered : Finset V)
    (hParity : covered.card % 2 = Fintype.card V % 2) :
    Even (Fintype.card ↥((covered : Set V)ᶜ)) := by
  have hCard : Fintype.card ↥((covered : Set V)ᶜ) = Fintype.card V - covered.card := by
    have h := Fintype.card_subtype_compl (fun v : V => v ∈ covered)
    rw [Fintype.card_coe] at h
    convert h using 2 <;> congr!
  rw [hCard,Nat.even_iff]
  have hSize := card_le_univ covered
  omega

/-- Apply Lemma 3.22 to the covered sets of all prepared colors at once
inside one ordinary core. The per-color size and parity and the total
load at each vertex suffice for the adaptive prefix conditions. -/
theorem exists_ordinary_completion_of_fixed_covered_sets (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (Δ : ℝ) (q : ℕ)
        (covered : Fin q → Finset V),
      N ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ Δ →
      (q : ℝ) ≤ Δ - γ * Fintype.card V →
      (∀ v, |(G.degree v : ℝ) - Δ| ≤ ε * Fintype.card V) →
      ExpandsInside G ν τ univ →
      (∀ i, ((covered i).card : ℝ) ≤ ε * Fintype.card V) →
      (∀ i, Even (Fintype.card ↥((covered i : Set V)ᶜ))) →
      (∀ v, (((univ.filter fun i => v ∈ covered i).card : ℕ) : ℝ) ≤
        ε * Fintype.card V) →
      ∃ (H : OrdinaryMatchingHistory G q) (R : SimpleGraph V),
        (∀ i, H.omitted i = covered i) ∧ R ≤ sdiff G H.used ∧ ExpandsInside R ν' σ₀ univ := by
  obtain ⟨ε,ν',N,hε,hν',hPack⟩ :=
    exists_ordinary_adaptive_matching_packing.{u} α γ ν τ σ₀
      hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ G Δ q covered hN hDensity hReserve hDegree hExpansion hSize hParity hLoad
  let sets (i : ℕ) := if hi : i < q then covered ⟨i,hi⟩ else ∅
  have hSet (i : Fin q) : sets i.val = covered i := dite_eq_left i.isLt
  let request (s : ℕ) (_ : OrdinaryMatchingHistory G s) := sets s
  have hRequests (s : ℕ) (hs : s < q) (H : OrdinaryMatchingHistory G s)
      (hRun : OrdinaryAdaptiveRun G request H) :
      let S := request s H
      (S.card : ℝ) ≤ ε * Fintype.card V ∧ Even (Fintype.card ↥((S : Set V)ᶜ)) ∧
        ∀ v, (((univ.filter fun i => v ∈ H.omitted i).card : ℕ) : ℝ) +
          (if v ∈ S then 1 else 0) ≤ ε * Fintype.card V := by
    change ((sets s).card : ℝ) ≤ ε * Fintype.card V ∧
      Even (Fintype.card ↥((sets s : Set V)ᶜ)) ∧ _
    rw [show sets s = covered ⟨s,hs⟩ from hSet ⟨s,hs⟩]
    refine ⟨hSize _,hParity _,?_⟩
    intro v
    let past := (univ : Finset (Fin s)).filter (fun i => v ∈ H.omitted i)
    let all := (univ : Finset (Fin q)).filter (fun i => v ∈ covered i)
    let emb := Fin.castLEEmb (Nat.le_of_lt hs)
    have hPast : past.map emb ⊆ all := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      have hv := (mem_filter.mp hi).2
      rw [hRun.fixed_omitted i] at hv
      exact mem_filter.mpr ⟨mem_univ _,(hSet (emb i)) ▸ hv⟩
    have hFresh : (⟨s,hs⟩ : Fin q) ∉ past.map emb := by
      intro h
      obtain ⟨i,_,he⟩ := mem_map.mp h
      have hv : i.val = s := congrArg Fin.val he
      exact i.isLt.ne hv
    have hPastBound : past.card + (if v ∈ covered ⟨s,hs⟩ then 1 else 0) ≤ all.card := by
      by_cases hv : v ∈ covered ⟨s,hs⟩
      · have hAdd : insert (⟨s,hs⟩ : Fin q) (past.map emb) ⊆ all :=
          insert_subset (mem_filter.mpr ⟨mem_univ _,hv⟩) hPast
        simpa [card_insert_of_notMem hFresh,hv] using card_le_card hAdd
      · simpa [card_map,hv] using card_le_card hPast
    have hReal : (past.card : ℝ) + (if v ∈ covered ⟨s,hs⟩ then 1 else 0) ≤ all.card := by
      exact_mod_cast hPastBound
    simp only [request, show sets s = covered ⟨s,hs⟩ from hSet ⟨s,hs⟩]
    exact hReal.trans (hLoad v)

  obtain ⟨H,R,hRun,hUnused,hRobust,_⟩ :=
    hPack G Δ q request hN hDensity hReserve hDegree hExpansion hRequests
  exact ⟨H,R,fun i => (hRun.fixed_omitted i).trans (hSet i),hUnused,hRobust⟩

end OverfullWork.ChenShan
