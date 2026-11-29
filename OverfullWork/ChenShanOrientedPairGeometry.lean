module

public import OverfullWork.ChenShanCompletedPairGeometry
public import OverfullWork.ChenShanAdjustedPairRegularity
public import OverfullWork.ChenShanSpecialReserveGeometry
public import OverfullWork.ChenShanWalkCleaningBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

universe u

/-- The same labeling supplies all required coarse and refined-walk pairs
in the five reserves. Label zero is oriented, as required for BST3 and BST7.
Regularity of adjusted pairs comes from the original coarse pairs.
All tests are imposed jointly, so the reserves use disjoint physical edges. -/
theorem exists_oriented_reserve_pair_geometry {K : Type*} {J T : Type u}
    [Fintype K] [Fintype J] [Fintype T] [Nonempty J] [Nonempty T] {l : ℕ}
    (τ θ δ ε₀ ε β α γ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε)
    (η ζ εClean εProduct : ℝ) (hζ : 0 ≤ ζ) (hε₀Pos : 0 < ε₀) (hε₀One : ε₀ ≤ 1)
    (hAdjustmentBudget : 2*(η+2*ζ/ε₀) ≤ ε₀) (hCenterBudget : η+2*ζ/ε₀ ≤ β)
    (εFinal δReserve d₀ : ℝ) (hFinalOne : εFinal ≤ 1)
    (hFinalOrder : ε ≤ εFinal) (hδReserve : 0 < δReserve)
    (hFinalError : ∀ i, 2*δReserve+specialReserveRate i*ε ≤ εFinal) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (U : Finset V)
        (Pinitial P : K → Finset V) (B : K × J → Finset V)
        (Cinitial : K → J × T → Finset V)
        (m : ℕ) (F : ∀ a, ProductRefinement (J := J) (K := T) (P a) m)
        (owner : V → K) (required : K → K → Prop)
        (visit : Fin l → K × J) (ρ : K → K → ℝ) (d : ℝ),
      let A := fun (i : K × J) => (F i.1).row i.2
      let S : K ⊕ (K × J) → Finset V := Sum.elim P A
      let parent : K ⊕ (K × J) → K := Sum.elim id Prod.fst
      let C := fun a q => (F a).cells q
      let edits := fun a q => max (Cinitial a q \ (C a q \ U)).card
        ((C a q \ U) \ Cinitial a q).card
      let resize := fun a q => |((Cinitial a q).card:ℝ)-(C a q).card|
      (∀ a b, required a b ↔ required b a) → (∀ a, ¬required a a) →
      (∀ a x, x ∈ P a → owner x = a) →
      τ*Fintype.card V ≤ (m:ℝ) →
      (∀ a b, ρ a b = ρ b a) → (∀ a b, 0 < ρ a b) →
      0 ≤ d → d ≤ 1 → d₀ ≤ d/10 → (∀ a b, d ≤ ρ a b) →
      (∀ w, (visit w).1 ≠ (visit (finRotate l w)).1) →
      (∀ w, (A (visit w) ∩ U).Nonempty →
        required (visit ((finRotate l).symm w)).1 (visit w).1 ∧
        required (visit w).1 (visit (finRotate l w)).1) →
      (∀ i, (((S i) \ Pinitial (parent i)).card:ℝ) ≤ ζ*(S i).card) →
      (∀ i, ((Pinitial (parent i)).card:ℝ)*η+ζ*(S i).card ≤ ε₀*(S i).card) →
      (∀ a b, required a b →
        IsUniform (retainedDigraph G) η (Pinitial a) (Pinitial b) ∧
        density (retainedDigraph G) (Pinitial a) (Pinitial b) = ρ a b) →
      (∀ w, let a := (visit w).1; let b := (visit (finRotate l w)).1
        IsUniform (retainedDigraph G) η (Pinitial a) (Pinitial b) ∧
        density (retainedDigraph G) (Pinitial a) (Pinitial b) = ρ a b) →
      (∀ a b, ρ a b ≤ 1) →
      (∀ a q, (edits a q:ℝ)+resize a q ≤ γ*(C a q).card) →
      (∀ a q, εProduct*(Cinitial a q).card+edits a q+resize a q ≤ α*(C a q).card) →
      (∀ x ∈ U, ∀ b q, required (owner x) b →
        d*(C b q).card+edits b q ≤ (((Cinitial b q).filter (G.Adj x)).card:ℝ)) →
      (∀ x ∉ U, ∀ b q, required (owner x) b →
        |(((Cinitial b q).filter (G.Adj x)).card:ℝ) -
          ρ (owner x) b*(Cinitial b q).card| ≤ εProduct*(Cinitial b q).card) →
      (∀ i, εClean*(B i).card +
        (max (B i \ A i).card (A i \ B i).card:ℕ) + |((B i).card:ℝ)-(A i).card| ≤
          ε₀*(A i).card) →
      (∀ w, let i := visit w; let j := visit (finRotate l w)
        ¬required i.1 j.1 →
        (∀ x ∈ A i, x ∉ U →
          |(((B j).filter (G.Adj x)).card:ℝ)-ρ i.1 j.1*(B j).card| ≤ εClean*(B j).card) ∧
        (∀ y ∈ A j, y ∉ U →
          |(((B i).filter (G.Adj y)).card:ℝ)-ρ i.1 j.1*(B i).card| ≤ εClean*(B i).card)) →
      ∀ order : LinearOrder V,
      ∃ (M : SimpleGraph V) (w : Sym2 V → Fin 5 × Bool), M ≤ G ∧
        let reserve := @sampledSpecialReserves V order M w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i a b, required a b → IsLowerSuperregularPair (reserve i) εFinal d₀ (P a) (P b)) ∧
        (∀ i w, IsLowerSuperregularPair (reserve i) εFinal d₀
          (A (visit w)) (A (visit (finRotate l w)))) := by
  obtain ⟨N,hN⟩ := exists_completed_pair_geometry (K := K) (J := J) (T := T) (l := l)
    τ θ δ ε₀ ε β α γ hτ hθ hδ hε hεOne hεOrder hα hγ hDegreeBudget hCleanBudget hRequiredBudget
  obtain ⟨N',hN'⟩ := exists_sampledSpecialReserves_cell_discrepancies (I := K ⊕ (K × J))
    τ εFinal δReserve hτ (hε.trans_le hFinalOrder) hδReserve
  refine ⟨max N N',?_⟩
  intro V _ hn G U Pinitial P B Cinitial m F owner required visit ρ d A S parent C edits resize
    hSym hIrrefl hOwner hm
    hSymρ hρ hd hdOne hdFloor hdρ hDistinct hAdded hLoss hScale hInitialCoarse hInitialWalk
    hρOne hAddedBudget hOriginalBudget hOldCapacity hOldOriginal hCleanBudgetOld hCleanOld
  have hTransport (i j : K ⊕ (K × J))
      (hReg : IsUniform (retainedDigraph G) η (Pinitial (parent i)) (Pinitial (parent j)))
      (hDensity : density (retainedDigraph G) (Pinitial (parent i)) (Pinitial (parent j)) =
        ρ (parent i) (parent j)) :
      IsUniform (retainedDigraph G) ε₀ (S i) (S j) ∧
        |density (retainedDigraph G) (S i) (S j)-ρ (parent i) (parent j)| ≤ β := by
    obtain ⟨hRegular,hNear⟩ := uniform_and_density_after_cell_changes (retainedDigraph G)
      (Pinitial (parent i)) (Pinitial (parent j)) (S i) (S j) hζ hε₀Pos hε₀One hReg
      (hLoss i) (hLoss j) (hScale i) (hScale j) hAdjustmentBudget
    rw [hDensity] at hNear
    exact ⟨hRegular,hNear.le.trans hCenterBudget⟩
  have hCoarse (a b : K) (hr : required a b) :
      IsUniform (retainedDigraph G) ε₀ (P a) (P b) ∧
        |density (retainedDigraph G) (P a) (P b)-ρ a b| ≤ β :=
    hTransport (.inl a) (.inl b) (hInitialCoarse a b hr).1 (hInitialCoarse a b hr).2
  have hWalk (w : Fin l) :
      let i := visit w; let j := visit (finRotate l w)
      IsUniform (retainedDigraph G) ε₀ (A i) (A j) ∧
        |density (retainedDigraph G) (A i) (A j)-ρ i.1 j.1| ≤ β :=
    hTransport (.inr (visit w)) (.inr (visit (finRotate l w)))
      (hInitialWalk w).1 (hInitialWalk w).2
  have hProfile (C : Finset V) (x : V) :
      profileCount C (outProfile (retainedDigraph G) x) = (C.filter (G.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ C ∩ (univ.filter (G.Adj x)) ↔ y ∈ C.filter (G.Adj x)
    simp
  have hAddedSize (a : K) (q : J × T) :
      (((C a q) ∩ U).card:ℝ) ≤ γ*(C a q).card := by
    have hParts : (((C a q) \ U).card:ℝ)+(((C a q) ∩ U).card:ℝ) = (C a q).card := by
      exact_mod_cast card_sdiff_add_card_inter (C a q) U
    have hOldSize : ((Cinitial a q).card:ℝ) ≤
        ((Cinitial a q \ (C a q \ U)).card:ℝ)+((C a q \ U).card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card : (Cinitial a q).card ≤ _)
    have hEdits : ((Cinitial a q \ (C a q \ U)).card:ℝ) ≤ edits a q := by
      exact_mod_cast (le_max_left _ _ :
        (Cinitial a q \ (C a q \ U)).card ≤ edits a q)
    have hResize : ((C a q).card:ℝ)-(Cinitial a q).card ≤ resize a q := by
      dsimp [resize]
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith only [hParts,hOldSize,hEdits,hResize,hAddedBudget a q]
  have hCapacity (x : V) (hx : x ∈ U) (b : K) (q : J × T) (hr : required (owner x) b) :
      d*(C b q).card ≤ (((C b q \ U).filter (G.Adj x)).card:ℝ) := by
    rw [← hProfile]
    apply walk_added_profile_capacity (Cinitial b q) (C b q) U _ (s := edits b q) le_rfl
    rw [hProfile]
    exact hOldCapacity x hx b q hr
  have hOriginal (x : V) (hx : x ∉ U) (b : K) (q : J × T) (hr : required (owner x) b) :
      |(((C b q \ U).filter (G.Adj x)).card:ℝ)-ρ (owner x) b*(C b q).card| ≤ α*(C b q).card := by
    rw [← hProfile]
    refine (cleaned_profile_after_walk_adjustment (Cinitial b q) (C b q) U
      (outProfile (retainedDigraph G) x) (hρ _ _).le (hρOne _ _)
      (by simpa only [hProfile] using hOldOriginal x hx b q hr)
      (s := edits b q) le_rfl (t := resize b q) le_rfl).trans (hOriginalBudget b q)
  have hCleanOne (i : K × J) (x : V) {c : ℝ} (hc : 0 ≤ c) (hcOne : c ≤ 1)
      (h : |(((B i).filter (G.Adj x)).card:ℝ)-c*(B i).card| ≤ εClean*(B i).card) :
      |(((A i).filter (G.Adj x)).card:ℝ)-c*(A i).card| ≤ ε₀*(A i).card := by
    have hEstimate := cleaned_profile_after_walk_adjustment (B i) (A i) ∅
      (outProfile (retainedDigraph G) x) hc hcOne (by simpa only [hProfile] using h)
      (s := (max (B i \ A i).card (A i \ B i).card:ℕ)) (by simp) (t := |((B i).card:ℝ)-(A i).card|) le_rfl
    simpa only [sdiff_empty,hProfile] using hEstimate.trans (hCleanBudgetOld i)
  have hClean (w : Fin l) :
      let i := visit w; let j := visit (finRotate l w)
      ¬required i.1 j.1 →
      (∀ x ∈ A i, x ∉ U →
        |(((A j).filter (G.Adj x)).card:ℝ)-ρ i.1 j.1*(A j).card| ≤ ε₀*(A j).card) ∧
      (∀ y ∈ A j, y ∉ U →
        |(((A i).filter (G.Adj y)).card:ℝ)-ρ i.1 j.1*(A i).card| ≤ ε₀*(A i).card) := by
    intro i j hr
    exact ⟨fun x hx hU => hCleanOne j x (hρ i.1 j.1).le (hρOne _ _) ((hCleanOld w hr).1 x hx hU),
      fun y hy hU => hCleanOne i y (hρ i.1 j.1).le (hρOne _ _) ((hCleanOld w hr).2 y hy hU)⟩
  obtain ⟨M,hMG,_,_,hMCoarse,hMWalk⟩ :=
    hN ((le_max_left N N').trans hn) G U P m F owner required visit ρ d
      hSym hIrrefl hOwner hm hSymρ hρ hd hdρ hDistinct hAdded hCoarse hWalk hAddedSize
      hCapacity hOriginal hClean
  have hRows (i : K × J) : A i ⊆ P i.1 := by
    intro x hx
    rw [← (F i.1).rows_cover]
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hSizes (a : K ⊕ (K × J)) : τ*Fintype.card V ≤ ((S a).card:ℝ) := by
    have hT : 1 ≤ Fintype.card T := Fintype.card_pos
    apply hm.trans
    rcases a with a | ⟨a,j⟩
    · change (m:ℝ) ≤ ((P a).card:ℝ)
      rw [(F a).parent_card]
      have hJ : 0 < Fintype.card J := Fintype.card_pos
      have hJT : 1 ≤ Fintype.card J*Fintype.card T := Nat.mul_pos hJ Fintype.card_pos
      exact_mod_cast (by simpa only [one_mul] using Nat.mul_le_mul_right m hJT :
        m ≤ Fintype.card J*Fintype.card T*m)
    · change (m:ℝ) ≤ (((F a).row j).card:ℝ)
      rw [(F a).row_card]
      exact_mod_cast (by simpa only [one_mul] using Nat.mul_le_mul_right m hT :
        m ≤ Fintype.card T*m)
  intro order
  obtain ⟨w,hOut,hIn,hCuts⟩ := hN' ((le_max_right N N').trans hn) M S hSizes
  have hDis (a b : K) (hab : a ≠ b) : Disjoint (P a) (P b) :=
    disjoint_left.mpr fun x ha hb => hab ((hOwner a x ha).symm.trans (hOwner b x hb))
  have hRate (i : Fin 5) : d₀ ≤ specialReserveRate i*d ∧ specialReserveRate i*d ≤ 1 := by
    by_cases hi : i = 0
    · norm_num [specialReserveRate,hi]
      constructor <;> linarith only [hdFloor,hdOne]
    · norm_num [specialReserveRate,hi]
      constructor <;> linarith only [hdFloor,hdOne,hd]
  have hReserve (i : Fin 5) (a b : K ⊕ (K × J)) (hDis : Disjoint (S a) (S b))
      (hSuper : IsSuperregularPair (retainedDigraph M) ε d (S a) (S b)) :
      IsLowerSuperregularPair (sampledSpecialReserves M w i) εFinal d₀ (S a) (S b) := by
    have hPos : 0 < specialReserveRate i := by
      unfold specialReserveRate
      split_ifs <;> norm_num
    exact lowerSuperregularPair_of_scaled_discrepancies _ _ _ _ _ _ _ _ _ _
      hPos hδReserve.le hFinalOrder hFinalOne (hFinalError i) (hRate i).1 (hRate i).2
      hSuper (hCuts i a b hDis) (fun v _ => hOut i b v) (fun v _ => hIn i a v)
  obtain ⟨hZero,_,hDisj,hHost⟩ := specialReservesFromLabels_properties M G hMG
    (fun e => (w e).1) (orientedSpecialAbsorber M w) (fun _ _ h => ⟨h.1,h.2.1⟩)
  refine ⟨M,w,hMG,hDisj,hHost,?_,?_,?_⟩
  · intro x y hxy hLabel
    change Xor ((specialReservesFromLabels M _ _ 0).Adj x y)
      ((specialReservesFromLabels M _ _ 0).Adj y x)
    rw [hZero]
    exact orientedSpecialAbsorber_exactly_one M w hxy hLabel
  · intro i a b hr
    exact hReserve i (.inl a) (.inl b) (hDis a b (fun e => hIrrefl a (e.symm ▸ hr)))
      (hMCoarse a b hr)
  · intro i t
    let a := visit t
    let b := visit (finRotate l t)
    exact hReserve i (.inr a) (.inr b) ((hDis a.1 b.1 (hDistinct t)).mono (hRows a) (hRows b))
      (hMWalk t)

end OverfullWork.ChenShan
