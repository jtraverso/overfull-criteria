module

public import OverfullWork.ChenShanRoutedDestinationTests
public import OverfullWork.ChenShanWalkCleaningBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion
open scoped Classical

/-- A base profile dispersed across equal pre-cleaning cells gives a
degree margin in each cleaned cell. Charge every deleted vertex to
the neighbor count, with no divisibility assumption on cleaned sizes. -/
theorem insertion_profile_after_cleaning {V X : Type*}
    (profiles : X → Finset V) (x : X) (P A B : Finset V) (parts : ℕ)
    (θ ε trim μ : ℝ) (hParts : 0 < parts)
    (hεOne : ε ≤ 1) (hThreshold : ε ≤ θ) (hμ : 0 ≤ μ)
    (hRatio : P.card = parts*A.card)
    (hUniform : UniformProfileCell profiles P A parts ε)
    (hLarge : θ*(P.card:ℝ) ≤ profileCount P (profiles x))
    (hSub : B ⊆ A) (hTrim : ((A \ B).card:ℝ) ≤ trim*A.card)
    (hMargin : μ+trim ≤ (1-ε)*θ) :
    μ*B.card ≤ profileCount B (profiles x) := by
  have hThreshold' := (mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg (α := ℝ) P.card)).trans hLarge
  have hAbs := (abs_le.mp (hUniform x hThreshold')).1
  have hPartsR : 0 < (parts:ℝ) := by exact_mod_cast hParts
  have hRatioR : (P.card:ℝ) = parts*A.card := by exact_mod_cast hRatio
  have hLargePart : θ*(A.card:ℝ) ≤ profileCount P (profiles x)/(parts:ℝ) := by
    apply (le_div_iff₀ hPartsR).mpr
    rw [hRatioR] at hLarge
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hLarge
  have hLower : (1-ε)*θ*A.card ≤ profileCount A (profiles x) := by
    have hScaled := mul_le_mul_of_nonneg_left hLargePart (sub_nonneg.mpr hεOne)
    nlinarith only [hAbs,hScaled]
  have hSize : μ*(B.card:ℝ) ≤ μ*A.card := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hSub) hμ
  have hGood : μ*(B.card:ℝ)+((A \ B).card:ℝ) ≤ profileCount A (profiles x) := by
    have hMargin' := mul_le_mul_of_nonneg_right hMargin (Nat.cast_nonneg (α := ℝ) A.card)
    linarith only [hLower,hSize,hTrim,hMargin']
  simpa only [sdiff_empty] using
    walk_added_profile_capacity_of_losses A B ∅ (profiles x) (s := ((A \ B).card:ℝ)) (by simp) hGood

/-- Realize one insertion batch in the numbering used by the
transfer network. Only slot zero can receive extra vertices, and
the protected base receives none. The surplus is counted exactly. -/
theorem exists_tested_insertion_batch
    {V I W K L Q : Type*} [Fintype V] [Fintype K]
    (G : SimpleGraph V) (s : I ≃ I) (r : W ≃ W) (start : I) (w : W) (base : K ↪ I)
    (old : K × Fin 3 → Finset V) (hDis : Pairwise (fun i j => Disjoint (old i) (old j)))
    (m : ℕ) (hSize : ∀ i, (old i).card = m)
    (extra : Finset V) (hExtra : ∀ i, Disjoint (old i) extra)
    (P : K → Finset V) (hPDis : Pairwise (fun a b => Disjoint (P a) (P b)))
    (n : ℕ) (hn : 0 < n) (hPSize : ∀ a, (P a).card = n)
    (avoid : K) (θ δ : ℝ) (hθ : 0 ≤ θ)
    (hg : 2 ≤ (δ-θ)*(Fintype.card K:ℝ))
    (hTotal : ∀ x ∈ extra, δ*(Fintype.card K:ℝ)*n ≤
      profileCount (univ.biUnion P) (outProfile (retainedDigraph G) x))
    (O : L → Copy W I × Q → Finset V) (size : L → ℕ) (loss : L → Copy W I × Q → ℕ)
    (d μ : ℝ) (hd : 0 ≤ d) (hHalf : d ≤ μ/4)
    (hLower : ∀ a x, θ*n ≤ profileCount (P a) (outProfile (retainedDigraph G) x) →
      ∀ l b q, b.2.1 = s (base a) →
        μ*(O l (b,q)).card ≤ profileCount (O l (b,q)) (outProfile (retainedDigraph G) x))
    (hCosts : ∀ l b q, size l ≤ 2*(O l (b,q)).card ∧ (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card) :
    let copy := transferCopyEmbedding w base
    ∃ (B : K × Fin 3 → Finset V) (added : K → ℕ),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      univ.biUnion B = (univ.biUnion old) ∪ extra ∧
      (∀ i, old i ⊆ B i) ∧
      (∀ i k, (B (i,k)).card = m+(if k = 0 then added i else 0)) ∧
      (∑ i, added i) = extra.card ∧
      (∀ i, added i ≤ ⌈4*(extra.card:ℝ)/((δ-θ)*(Fintype.card K:ℝ))⌉₊ + 1) ∧
      (∀ i, i.1 = avoid ∨ i.2 ≠ 0 → B i = old i) ∧
      ∀ i x, x ∈ B i \ old i → ∀ b q, required s r start (copy i) b → ∀ l,
        ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card := by
  intro copy
  let tested (x : V) (a : K) : Prop :=
    ∀ b q, required s r start (copy (a,0)) b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card
  have hTest (x : V) (_ : x ∈ extra) (a : K)
      (hx : θ*n ≤ profileCount (P a) (outProfile (retainedDigraph G) x)) : tested x a := by
    intro b q hReq l
    have hBase := required_base s r start (copy (a,0)) b hReq
    change (match ofTransferIndex 0 with
      | .forward => b.2.1 = s (base a) ∨ b.2.1 = s.symm (base a)
      | .betweenPredecessors => b.2.1 = s.symm (base a)
      | .betweenSuccessors => b.2.1 = s (base a)) at hBase
    simp only [ofTransferIndex] at hBase
    have hDegree := hLower a x hx l b q hBase
    have hCount : profileCount (O l (b,q)) (outProfile (retainedDigraph G) x) =
        ((O l (b,q)).filter (G.Adj x)).card := by
      unfold profileCount outProfile
      congr 2
      ext y
      change y ∈ O l (b,q) ∩ (univ.filter (G.Adj x)) ↔ y ∈ (O l (b,q)).filter (G.Adj x)
      simp
    rw [hCount] at hDegree
    have hBudget : d*size l+loss l (b,q)+1 ≤ μ*(O l (b,q)).card := by
      simpa only [sub_zero,one_mul] using rounded_destination_margin_of_relative_sizes
        (ε := 0) (ρ := μ) hd hHalf (hCosts l b q).1 (hCosts l b q).2
        (by simp)
    apply Nat.ceil_le.mpr
    linarith only [hDegree,hBudget]
  obtain ⟨B,hBD,hCover,hSub,hCap,hGood,hFixed⟩ :=
    exists_tested_insertions_from_large_profiles old hDis extra hExtra
      (fun a => (a,0)) Prod.fst (fun _ => rfl) P hPDis n hn hPSize
      (outProfile (retainedDigraph G)) avoid θ δ hθ hg hTotal tested hTest
  let added (i : K) := (B (i,0) \ old (i,0)).card
  have hFixed' (i : K × Fin 3) (hi : i.1 = avoid ∨ i.2 ≠ 0) : B i = old i := by
    apply hFixed
    rintro ⟨a,ha,he⟩
    exact hi.elim (fun h => ha ((congrArg Prod.fst he).trans h))
      (fun h => h (congrArg Prod.snd he).symm)
  have hCard (i : K) (k : Fin 3) :
      (B (i,k)).card = m+(if k = 0 then added i else 0) := by
    by_cases hk : k = 0
    · subst k
      rw [ite_eq_left rfl,← hSize (i,0),add_comm]
      exact (card_sdiff_add_card_eq_card (hSub (i,0))).symm
    · rw [ite_eq_right hk,add_zero,hFixed' (i,k) (Or.inr hk),hSize]
  have hDisExtra : Disjoint (univ.biUnion old) extra :=
    disjoint_biUnion_left _ _ _ |>.mpr (fun i _ => hExtra i)
  have hSum := congrArg Finset.card hCover
  rw [card_union_of_disjoint hDisExtra,
    card_biUnion (fun _ _ _ _ h => hBD h),card_biUnion (fun _ _ _ _ h => hDis h)] at hSum
  have hSumB : (∑ p : K × Fin 3, (B p).card) = ∑ i : K, (3*m+added i) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [hCard,Fin.sum_univ_three]
    norm_num
    omega
  have hSumO : (∑ p : K × Fin 3, (old p).card) = ∑ _ : K, 3*m := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [hSize,Fin.sum_univ_three]
    omega
  rw [hSumB,hSumO,sum_add_distrib] at hSum
  refine ⟨B,added,hBD,hCover,hSub,hCard,by omega,fun i => hCap (i,0),hFixed',?_⟩
  rintro ⟨a,k⟩ x hx b q hr l
  have hk : k = 0 := by
    by_contra hk
    exact (mem_sdiff.mp hx).2 (hFixed' (a,k) (Or.inr hk) ▸ (mem_sdiff.mp hx).1)
  subst k
  exact hGood (a,0) x hx b q hr l

end OverfullWork.ChenShan.ExpandedCycleVisit
