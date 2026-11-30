module

public import OverfullWork.ChenShanBalancedCoreDeletion
public import OverfullWork.ChenShanCriticalCore
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open SimpleGraph Finset KLOS
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extend the exterior coloring for the particular balanced deletion
chosen by the regularity recut. The deletion sets are inputs, so the
coloring and the trimmed cluster partition use the same core. -/
theorem colourable_exterior_after_balanced_recut
    (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B D E : Finset V) (hAB : Disjoint A B) (hD : D ⊆ A) (hE : E ⊆ B)
    (hSupport : ∀ x y, H.Adj x y → x ∈ A ∪ B ∧ y ∈ A ∪ B)
    (k a b : ℕ) (hCard : (D ∪ E).card < 2*b)
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hSmall : ∀ v ∈ A ∪ B, M.degree v ≤ a) (hColour : Nonempty (M.EdgeColoring k))
    (hSlack : 3*(a+2*b) ≤ k) :
    let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H (D ∪ E)))
    Nonempty (N.EdgeColoring k) ∧
      ∀ v ∈ (A \ D) ∪ (B \ E), N.degree v ≤ a+(D ∪ E).card := by
  have hY : D ∪ E ⊆ A ∪ B := union_subset (hD.trans subset_union_left) (hE.trans subset_union_right)
  have hSlack' : 3*(a+(D ∪ E).card) < k := by omega
  obtain ⟨hC,hDegree⟩ := colourable_exterior_after_core_deletion M H (A ∪ B) (D ∪ E)
    hY hSupport k a hRegular hSmall hColour hSlack'
  refine ⟨hC,?_⟩
  intro v hv
  have hv' : v ∈ (A ∪ B) \ (D ∪ E) := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨ha,hd⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨mem_union_left _ ha,fun hy =>
        (mem_union.mp hy).elim hd (fun he => (Finset.disjoint_left.mp hAB ha) (hE he))⟩
    · obtain ⟨hb',he⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨mem_union_right _ hb',fun hy =>
        (mem_union.mp hy).elim (fun hd => (Finset.disjoint_left.mp hAB (hD hd)) hb') he⟩
  exact hDegree v hv'

/-- Exterior data needed to prepare the palettes after recutting a
bipartite core in an ambient graph. The original shores need
only cover the simple core. -/
theorem exterior_palette_data_after_core_deletion
    (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B Y : Finset V) (hAB : Disjoint A B) (hY : Y ⊆ A ∪ B)
    (hCross : ∀ x y, H.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (k a : ℕ) (hSize : (A \ Y).card = (B \ Y).card)
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hSmall : ∀ v ∈ A ∪ B, M.degree v ≤ a) (hColour : Nonempty (M.EdgeColoring k))
    (hSlack : 3*(a+Y.card) < k) :
    let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
    let A' := A \ Y
    let B' := B \ Y
    let U := A' ∪ B'
    Nonempty (N.EdgeColoring k) ∧ (Even (Fintype.card V) → Even Uᶜ.card) ∧
      (∀ v ∈ Uᶜ, N.degree v = k) ∧
      (∑ v ∈ A', N.degree v) = (∑ v ∈ B', N.degree v) ∧
      (∀ v ∈ U, N.degree v ≤ a+Y.card) := by
  intro N A' B' U
  have hSupport (x y : V) (h : H.Adj x y) : x ∈ A ∪ B ∧ y ∈ A ∪ B :=
    (hCross x y h).elim (fun p => ⟨mem_union_left _ p.1,mem_union_right _ p.2⟩)
      (fun p => ⟨mem_union_right _ p.1,mem_union_left _ p.2⟩)
  have hUnion : U = (A ∪ B) \ Y := by
    ext v
    simp only [U,A',B',mem_union,mem_sdiff]
    tauto
  have hDis : Disjoint A' B' := hAB.mono sdiff_subset sdiff_subset
  have hCard : U.card = 2*A'.card := by
    change (A' ∪ B').card = _
    change A'.card = B'.card at hSize
    rw [card_union_of_disjoint hDis,←hSize]
    omega
  have hParity (hEven : Even (Fintype.card V)) : Even Uᶜ.card := by
    obtain ⟨j,hj⟩ := hEven
    have ht := card_compl_add_card U
    rw [hCard,hj] at ht
    exact ⟨j-A'.card,by omega⟩
  obtain ⟨hC,hCap⟩ := colourable_exterior_after_core_deletion M H (A ∪ B) Y
    hY hSupport k a hRegular hSmall hColour hSlack
  let live (v w : V) := if H.Adj v w ∧ v ∉ Y ∧ w ∉ Y then (1:ℕ) else 0
  let deficit (v : V) := ∑ w, live v w
  have hPoint (v : V) : N.degree v+deficit v = k := by
    rw [← hRegular v]
    simp only [N,MultiGraph.degree_addCopies]
    rw [Nat.add_assoc]
    congr 1
    simp only [MultiGraph.degree_eq_sum_mult,deficit,← sum_add_distrib,
      MultiGraph.ofSimpleGraph,SimpleGraph.mem_edgeSet]
    apply sum_congr rfl
    intro w _
    dsimp only [live,restoredCoreEdges]
    by_cases h : H.Adj v w <;> by_cases hv : v ∈ Y <;> by_cases hw : w ∈ Y <;>
      simp [h,hv,hw]
  have hLive (v w : V) (hv : v ∈ A') (hw : w ∉ B') : live v w = 0 := by
    apply ite_eq_right
    intro he
    rcases hCross v w he.1 with h | h
    · exact hw (mem_sdiff.mpr ⟨h.2,he.2.2⟩)
    · exact Finset.disjoint_left.mp hAB (mem_sdiff.mp hv).1 h.1
  have hSym (v w : V) : live v w = live w v := by simp [live,H.adj_comm,and_comm]
  have hDeficit : (∑ v ∈ A', deficit v) = ∑ w ∈ B', deficit w := by
    calc
      _ = ∑ v ∈ A', ∑ w ∈ B', live v w := by
        apply sum_congr rfl
        intro v hv
        exact (sum_subset (subset_univ B') (fun w _ hw => hLive v w hv hw)).symm
      _ = ∑ w ∈ B', ∑ v ∈ A', live v w := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro w hw
        change ∑ v ∈ A', live v w = ∑ v, live w v
        rw [← sum_subset (subset_univ A') (f := fun v => live w v) (fun v _ hv => by
          apply ite_eq_right
          intro he
          rcases hCross w v he.1 with h | h
          · exact Finset.disjoint_left.mp hAB h.1 (mem_sdiff.mp hw).1
          · exact hv (mem_sdiff.mpr ⟨h.2,he.2.2⟩))]
        exact sum_congr rfl (fun v _ => hSym v w)
  have hSum (S : Finset V) :
      (∑ v ∈ S, N.degree v)+(∑ v ∈ S, deficit v) = S.card*k := by
    rw [← sum_add_distrib]
    simp only [hPoint,sum_const,Nat.nsmul_eq_mul]
  refine ⟨hC,hParity,?_,?_,fun v hv => hCap v (hUnion ▸ hv)⟩
  · intro v hv
    have hz : deficit v = 0 := by
      apply sum_eq_zero
      intro w _
      apply ite_eq_right
      intro he
      exact (mem_compl.mp hv) (hUnion ▸ mem_sdiff.mpr ⟨(hSupport v w he.1).1,he.2.1⟩)
    simpa only [hz,add_zero] using hPoint v
  · exact Nat.add_right_cancel (hDeficit ▸ (hSum A').trans
      ((congrArg (· * k) hSize).trans (hSum B').symm))

/-- The divisible recut in §5.1.1, with a proper coloring of the
enlarged exterior from Lemma 3.7. -/
theorem exists_divisible_colourable_core_trimming
    (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) (hAB : Disjoint A B) (hSize : A.card = B.card)
    (hSupport : ∀ x y, H.Adj x y → x ∈ A ∪ B ∧ y ∈ A ∪ B)
    (k a b : ℕ) (hb : 0 < b)
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hSmall : ∀ v ∈ A ∪ B, M.degree v ≤ a) (hColour : Nonempty (M.EdgeColoring k))
    (hSlack : 3*(a+2*b) ≤ k)
    {ν τ : ℝ} (hν : 0 ≤ ν) (hντ : ν ≤ τ) (hτ : τ < 1/4)
    (hRoom : ((b-1 : ℕ):ℝ) ≤ ν*A.card)
    (hExp : ExpandsAcross H ν τ A B) :
    ∃ D E : Finset V, D ⊆ A ∧ E ⊆ B ∧ (D ∪ E).card < 2*b ∧
      (A \ D).card = (B \ E).card ∧ b ∣ (A \ D).card ∧
      ExpandsAcross H (ν/2) (2*τ) (A \ D) (B \ E) ∧
      let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H (D ∪ E)))
      Nonempty (N.EdgeColoring k) ∧
      ∀ v ∈ (A \ D) ∪ (B \ E), N.degree v ≤ a+(D ∪ E).card := by
  obtain ⟨D,E,hD,hE,hCard,hEq,hDiv,hRob,_,_⟩ :=
    exists_divisible_robust_core_trimming H A B hAB hSize b hb hν hντ hτ hRoom hExp
  obtain ⟨hC,hDegree⟩ := colourable_exterior_after_balanced_recut M H A B D E
    hAB hD hE hSupport k a b hCard hRegular hSmall hColour hSlack
  exact ⟨D,E,hD,hE,hCard,hEq,hDiv,hRob,hC,hDegree⟩

end OverfullWork.ChenShan
