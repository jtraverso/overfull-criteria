module

public import OverfullWork.ChenShanCompletedPairGeometry
public import OverfullWork.ChenShanAdjustedPairRegularity
public import OverfullWork.ChenShanAdjustedRefinementUniformity
public import OverfullWork.ChenShanSpecialReserveGeometry
public import OverfullWork.ChenShanWalkCleaningBounds
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

universe u

/-- Host order for normalization and sampling all five reserves. -/
noncomputable def biSetupReserveSamplingOrder (clusters visits blocks : ℕ)
    (τ θ ε δ εFinal δReserve : ℝ) : ℕ :=
  max (completedPairSamplingOrder clusters visits blocks τ θ ε δ)
    (specialSamplingOrder (clusters*(1+(visits+blocks))) τ εFinal δReserve)

/-- One labeling supplies regular reduced pairs, superregular cycle and walk
pairs, and both uniform refinements. Label zero is oriented.
Regularity of adjusted pairs comes from the original coarse pairs.
All tests are imposed jointly, so the reserves use disjoint physical edges. -/
theorem exists_oriented_reserve_setup_geometry {K : Type*} {J T : Type u}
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
    (hFinalError : ∀ i, 2*δReserve+specialReserveRate i*ε ≤ εFinal)
    (clusterBound : ℕ := Fintype.card K) (hCluster : Fintype.card K ≤ clusterBound := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], biSetupReserveSamplingOrder clusterBound (Fintype.card J) (Fintype.card T) τ θ ε δ εFinal δReserve ≤ Fintype.card V →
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
      let lost := fun a q => (Cinitial a q \ (C a q \ U)).card
      let edits := fun a q => max (lost a q)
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
        d*(C b q).card+lost b q ≤ (((Cinitial b q).filter (G.Adj x)).card:ℝ)) →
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
          (A (visit w)) (A (visit (finRotate l w)))) ∧
        (∀ reduced : K → K → Prop, 0 < d →
          (∀ a b, reduced a b → a ≠ b ∧
            IsUniform (retainedDigraph G) η (Pinitial a) (Pinitial b) ∧
            density (retainedDigraph G) (Pinitial a) (Pinitial b) = ρ a b) →
          (∀ i, d₀+δReserve ≤ specialReserveRate i*(d-ε)) →
          ∀ i a b, reduced a b → IsUniform (reserve i) εFinal (P a) (P b) ∧
            d₀ ≤ density (reserve i) (P a) (P b)) ∧
        (∀ εProfile : ℝ, 0 < d → 2*ε ≤ εProfile^2 →
          ε₀+δ ≤ εProfile → εProfile ≤ εFinal →
          (2+ε₀)*δ ≤ (εProfile-ε₀)*εProfile →
          (∀ i, specialReserveRate i*εProfile+δReserve ≤ εFinal) →
          (2+εProfile)*δReserve ≤ (εFinal-εProfile)*εFinal →
          (∀ x y, owner x = owner y → ¬G.Adj x y) →
          (∀ a j, UniformProfileCell (outProfile (retainedDigraph G))
            (P a) ((F a).row j) (Fintype.card J) ε₀) →
          (∀ a k, UniformProfileCell (outProfile (retainedDigraph G))
            (P a) ((F a).column k) (Fintype.card T) ε₀) →
          (∀ i a j, UniformProfileCell (outProfile (reserve i))
              (P a) ((F a).row j) (Fintype.card J) εFinal ∧
            UniformProfileCell (inProfile (reserve i))
              (P a) ((F a).row j) (Fintype.card J) εFinal) ∧
          (∀ i a k, UniformProfileCell (outProfile (reserve i))
              (P a) ((F a).column k) (Fintype.card T) εFinal ∧
            UniformProfileCell (inProfile (reserve i))
              (P a) ((F a).column k) (Fintype.card T) εFinal)) := by
  let cellBound := clusterBound*(1+(Fintype.card J+Fintype.card T))
  have hCard : Fintype.card (K × Option (J ⊕ T)) ≤ cellBound := by
    simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Nat.add_comm _ 1]
    exact Nat.mul_le_mul_right _ hCluster
  let N := completedPairSamplingOrder clusterBound (Fintype.card J) (Fintype.card T) τ θ ε δ
  let N' := specialSamplingOrder cellBound τ εFinal δReserve
  intro V _ hn G U Pinitial P B Cinitial m F owner required visit ρ d A S parent C lost edits resize
    hSym hIrrefl hOwner hm
    hSymρ hρ hd hdOne hdFloor hdρ hDistinct hAdded hLoss hScale hInitialCoarse hInitialWalk
    hρOne hAddedBudget hOriginalBudget hOldCapacity hOldOriginal hCleanBudgetOld hCleanOld
  have hN := exists_completed_pair_geometry_with_sampling_tests (K := K) (J := J) (T := T) (l := l)
    τ θ δ ε₀ ε β α γ hτ hθ hδ hε hεOne hεOrder hα hγ hDegreeBudget hCleanBudget
    hRequiredBudget clusterBound hCluster (V := V)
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
  have hProfile (H : SimpleGraph V) (C : Finset V) (x : V) :
      profileCount C (outProfile (retainedDigraph H) x) = (C.filter (H.Adj x)).card := by
    unfold profileCount outProfile
    congr 2
    ext y
    change y ∈ C ∩ (univ.filter (H.Adj x)) ↔ y ∈ C.filter (H.Adj x)
    simp
  have hAddedSize (a : K) (q : J × T) :
      (((C a q) ∩ U).card:ℝ) ≤ γ*(C a q).card :=
    (added_card_le_product_cell_changes (Cinitial a q) (C a q) U).trans (hAddedBudget a q)
  have hCapacity (x : V) (hx : x ∈ U) (b : K) (q : J × T) (hr : required (owner x) b) :
      d*(C b q).card ≤ (((C b q \ U).filter (G.Adj x)).card:ℝ) := by
    rw [← hProfile]
    apply walk_added_profile_capacity_of_losses (Cinitial b q) (C b q) U _ le_rfl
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
  obtain ⟨M,hMG,_,hMDegree,hMCoarse,hMWalk,hOrdDegree,hOrdCuts⟩ :=
    hN ((le_max_left N N').trans hn) G U P m F owner required visit ρ d
      hSym hIrrefl hOwner hm hSymρ hρ hd hdρ hDistinct hAdded hCoarse hWalk hAddedSize
      hCapacity hOriginal hClean
  have hRows (i : K × J) : A i ⊆ P i.1 := by
    intro x hx
    rw [← (F i.1).rows_cover]
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  let cells (i : K × Option (J ⊕ T)) := (F i.1).scaleCell i.2
  have hSizes (i : K × Option (J ⊕ T)) : τ*Fintype.card V ≤ ((cells i).card:ℝ) :=
    hm.trans (by exact_mod_cast (F i.1).size_le_scaleCell i.2)
  have hCellOwner (i : K × Option (J ⊕ T)) (x : V) (hx : x ∈ cells i) : owner x = i.1 := by
    apply hOwner
    rcases i with ⟨a,_ | j | k⟩
    · exact hx
    · exact hRows (a,j) hx
    · rw [← (F a).columns_cover]
      exact mem_biUnion.mpr ⟨k,mem_univ _,hx⟩
  intro order
  let _ := order
  have hN' := exists_sampledSpecialReserves_cell_discrepancies (I := K × Option (J ⊕ T))
    τ εFinal δReserve hτ (hε.trans_le hFinalOrder) hδReserve cellBound hCard (V := V)
  obtain ⟨w,hOut,hIn,hCuts⟩ := hN' ((le_max_right N N').trans hn) M cells hSizes
  have hDis (a b : K) (hab : a ≠ b) : Disjoint (P a) (P b) :=
    disjoint_left.mpr fun x ha hb => hab ((hOwner a x ha).symm.trans (hOwner b x hb))
  have hRate (i : Fin 5) : d₀ ≤ specialReserveRate i*d ∧ specialReserveRate i*d ≤ 1 := by
    by_cases hi : i = 0
    · norm_num [specialReserveRate,hi]
      constructor <;> linarith only [hdFloor,hdOne]
    · norm_num [specialReserveRate,hi]
      constructor <;> linarith only [hdFloor,hdOne,hd]
  have hReserve (i : Fin 5) (a b : K × Option (J ⊕ T)) (hDis : Disjoint (cells a) (cells b))
      (hSuper : IsSuperregularPair (retainedDigraph M) ε d (cells a) (cells b)) :
      IsLowerSuperregularPair (sampledSpecialReserves M w i) εFinal d₀ (cells a) (cells b) := by
    have hPos : 0 < specialReserveRate i := by
      unfold specialReserveRate
      split_ifs <;> norm_num
    exact lowerSuperregularPair_of_scaled_discrepancies _ _ _ _ _ _ _ _ _ _
      hPos hδReserve.le hFinalOrder hFinalOne (hFinalError i) (hRate i).1 (hRate i).2
      hSuper (hCuts i a b hDis) (fun v _ => hOut i b v) (fun v _ => hIn i a v)
  obtain ⟨hZero,_,hDisj,hHost⟩ := specialReservesFromLabels_properties M G hMG
    (fun e => (w e).1) (orientedSpecialAbsorber M w) (fun _ _ h => ⟨h.1,h.2.1⟩)
  refine ⟨M,w,hMG,hDisj,hHost,?_,?_,?_,?_,?_⟩
  · intro x y hxy hLabel
    change Xor ((specialReservesFromLabels M _ _ 0).Adj x y)
      ((specialReservesFromLabels M _ _ 0).Adj y x)
    rw [hZero]
    exact orientedSpecialAbsorber_exactly_one M w hxy hLabel
  · intro i a b hr
    exact hReserve i (a,none) (b,none) (hDis a b (fun e => hIrrefl a (e.symm ▸ hr)))
      (hMCoarse a b hr)
  · intro i t
    let a := visit t
    let b := visit (finRotate l t)
    exact hReserve i (a.1,some (.inl a.2)) (b.1,some (.inl b.2)) ((hDis a.1 b.1 (hDistinct t)).mono (hRows a) (hRows b))
      (hMWalk t)

  · intro reduced hdPos hReduced hFloor i a b hab
    obtain ⟨hne,hInit,hCenter⟩ := hReduced a b hab
    obtain ⟨hReg,hDensity⟩ := hTransport (.inl a) (.inl b) hInit hCenter
    change |density (retainedDigraph G) (P a) (P b)-ρ a b| ≤ β at hDensity
    have hβ : 0 ≤ β := (abs_nonneg _).trans hDensity
    have hβδ : β+δ ≤ ε := by
      have hExtra : 0 ≤ 2*γ/θ+2*θ/ε := by positivity
      linarith only [hExtra,hε₀Pos,hRequiredBudget,hβ,hδ]
    have hRet : IsUniform (retainedDigraph M) ε (P a) (P b) ∧
        d-ε ≤ density (retainedDigraph M) (P a) (P b) := by
      by_cases hr : required a b
      · exact ⟨(hMCoarse a b hr).1,by
          linarith only [(abs_le.mp (hMCoarse a b hr).2.1).1]⟩
      · let r := d/ρ a b
        have hr₀ : 0 < r := div_pos hdPos (hρ a b)
        have hr₁ : r ≤ 1 := (div_le_one (hρ a b)).mpr (hdρ a b)
        have hTol : 2*δ+r*ε₀ ≤ ε := by
          have hExtra : 0 ≤ 2*γ/θ+2*θ/ε := by positivity
          linarith only [hExtra,hε₀Pos,hRequiredBudget,hβ,
            mul_le_of_le_one_left hε₀Pos.le hr₁]
        have hScale : r*ρ a b = d := div_mul_cancel₀ _ (hρ a b).ne'
        have hFloorM : d-ε+δ ≤ r*(ρ a b-β) := by
          rw [mul_sub,hScale]
          linarith only [hβδ,mul_le_of_le_one_left hβ hr₁]
        exact uniform_and_density_of_scaled_discrepancies _ _ _ _
          hr₀ hεOrder hεOne hTol hFloorM hReg (by linarith only [(abs_le.mp hDensity).1])
          (fun X hX Y hY hx hy => hOrdCuts (inferInstance : Nonempty J) (a,none) (b,none) (hDis a b hne) hr
            X hX Y hY (by rwa [mul_comm]) (by rwa [mul_comm]))
    have hPos : 0 < specialReserveRate i := by
      unfold specialReserveRate
      split_ifs <;> norm_num
    exact uniform_and_density_of_scaled_discrepancies _ _ _ _ hPos hFinalOrder
      hFinalOne (hFinalError i) (hFloor i) hRet.1 hRet.2 (hCuts i (a,none) (b,none) (hDis a b hne))
  · intro εProfile hdPos hCentred hProfileOrder hProfileFinal hOrdError hReserveThreshold
      hReserveError hWithin hBaseRows hBaseCols
    have hDegree (x : V) (i : K × Option (J ⊕ T)) (hr : ¬required (owner x) i.1) :
        |profileCount (cells i) (outProfile (retainedDigraph M) x) -
          (d/ρ (owner x) i.1)*profileCount (cells i) (outProfile (retainedDigraph G) x)| ≤
            δ*(cells i).card := by
      rw [hProfile,hProfile]
      by_cases hx : x ∈ cells i
      · have hg : (cells i).filter (G.Adj x) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun y hy =>
            hWithin x y ((hCellOwner i x hx).trans (hCellOwner i y (mem_filter.mp hy).1).symm)
              (mem_filter.mp hy).2
        have hm' : (cells i).filter (M.Adj x) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun y hy => by
            have hy' : y ∈ (cells i).filter (G.Adj x) :=
              mem_filter.mpr ⟨(mem_filter.mp hy).1,hMG (mem_filter.mp hy).2⟩
            simp only [hg,notMem_empty] at hy'
        rw [hg,hm',card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
        positivity
      · exact hOrdDegree (inferInstance : Nonempty J) x i hx hr
    have hRetProfiles (a : K) :
        (∀ j, UniformProfileCell (outProfile (retainedDigraph M)) (P a) ((F a).row j)
          (Fintype.card J) εProfile) ∧
        (∀ k, UniformProfileCell (outProfile (retainedDigraph M)) (P a) ((F a).column k)
          (Fintype.card T) εProfile) := by
      apply (F a).uniform_marginals_after_pairwise_thinning
        (outProfile (retainedDigraph G)) (outProfile (retainedDigraph M))
        (fun x => required (owner x) a) (fun _ => d) (fun x => d/ρ (owner x) a)
        hε₀Pos.le (by linarith only [hProfileOrder,hδ]) hCentred hOrdError
      · intro x hr q
        rw [hProfile]
        exact hMDegree x a q hr
      · intro x _
        refine ⟨div_pos hdPos (hρ _ _),?_⟩
        have hp := (div_le_one (hρ (owner x) a)).mpr (hdρ (owner x) a)
        linarith only [mul_le_of_le_one_left hε₀Pos.le hp,hProfileOrder]
      · exact fun x hr => hDegree x (a,none) hr
      · exact hBaseRows a
      · exact hBaseCols a
      · exact fun x hr j => hDegree x (a,some (.inl j)) hr
      · exact fun x hr k => hDegree x (a,some (.inr k)) hr
    have hSame : inProfile (retainedDigraph M) = outProfile (retainedDigraph M) := by
      funext x
      ext y
      change y ∈ univ.filter (fun z => M.Adj z x) ↔ y ∈ univ.filter (M.Adj x)
      simp only [mem_filter,mem_univ,true_and]
      exact M.adj_comm y x
    have hBoth (i : Fin 5) (a : K) (t : Option (J ⊕ T)) (q : ℕ)
        (hq : 0 < q) (hSize : (P a).card = q*(cells (a,t)).card)
        (hUniform : UniformProfileCell (outProfile (retainedDigraph M))
          (P a) (cells (a,t)) q εProfile) :
        UniformProfileCell (outProfile (sampledSpecialReserves M w i))
          (P a) (cells (a,t)) q εFinal ∧
        UniformProfileCell (inProfile (sampledSpecialReserves M w i))
          (P a) (cells (a,t)) q εFinal := by
      have hPos : 0 < specialReserveRate i := by
        unfold specialReserveRate
        split_ifs <;> norm_num
      have hProfile₀ : 0 ≤ εProfile := by linarith only [hε₀Pos,hδ,hProfileOrder]
      exact ⟨uniformProfileCell_of_scaled_discrepancies _ _ _ _ hq hSize hPos hProfile₀
        hProfileFinal (hReserveThreshold i) hReserveError hUniform (hOut i (a,none)) (hOut i (a,t)),
        uniformProfileCell_of_scaled_discrepancies _ _ _ _ hq hSize hPos hProfile₀
          hProfileFinal (hReserveThreshold i) hReserveError (by rwa [hSame])
          (hIn i (a,none)) (hIn i (a,t))⟩
    exact ⟨fun i a j => hBoth i a (some (.inl j)) _ Fintype.card_pos
      ((F a).row_card_relation j) ((hRetProfiles a).1 j),
      fun i a k => hBoth i a (some (.inr k)) _ Fintype.card_pos
        ((F a).column_card_relation k) ((hRetProfiles a).2 k)⟩


/-- The cycle and walk conclusions without the additional reduced-pair
and refinement certificates. -/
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
      let lost := fun a q => (Cinitial a q \ (C a q \ U)).card
      let edits := fun a q => max (lost a q)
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
  refine ⟨biSetupReserveSamplingOrder (Fintype.card K) (Fintype.card J) (Fintype.card T)
    τ θ ε δ εFinal δReserve,?_⟩
  intro V _ hn G U Pinitial P B Cinitial m F owner required visit ρ d A S parent C lost edits resize
    hSym hIrrefl hOwner hm hSymρ hρ hd hdOne hdFloor hdρ hDistinct hAdded hLoss hScale
    hInitialCoarse hInitialWalk hρOne hAddedBudget hOriginalBudget hOldCapacity
    hOldOriginal hCleanBudgetOld hCleanOld order
  have hN := exists_oriented_reserve_setup_geometry (K := K) (J := J) (T := T) (l := l)
    τ θ δ ε₀ ε β α γ hτ hθ hδ hε hεOne hεOrder hα hγ hDegreeBudget hCleanBudget
    hRequiredBudget η ζ εClean εProduct hζ hε₀Pos hε₀One hAdjustmentBudget hCenterBudget
    εFinal δReserve d₀ hFinalOne hFinalOrder hδReserve hFinalError (Fintype.card K) le_rfl (V := V)
  obtain ⟨M,w,hSub,hDis,hHost,hOrientation,hCoarse,hWalk,_,_⟩ :=
    hN hn G U Pinitial P B Cinitial m F owner required visit ρ d hSym hIrrefl hOwner hm
      hSymρ hρ hd hdOne hdFloor hdρ hDistinct hAdded hLoss hScale hInitialCoarse
      hInitialWalk hρOne hAddedBudget hOriginalBudget
      (fun x hx b q hr =>
        have hLost : (lost b q:ℝ) ≤ edits b q := by
          exact_mod_cast (le_max_left (lost b q) _ : lost b q ≤ edits b q)
        (add_le_add_right hLost _).trans (hOldCapacity x hx b q hr))
      hOldOriginal hCleanBudgetOld hCleanOld order
  exact ⟨M,w,hSub,hDis,hHost,hOrientation,hCoarse,hWalk⟩

end OverfullWork.ChenShan
