module

public import OverfullWork.ChenShanOrdinaryWalkSampling
public import OverfullWork.ChenShanRefinedReserveSampling
public import OverfullWork.ChenShanProjectedSuperregularity
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

universe u

/-- Host order for ordinary-pair sampling, product-cell normalization
and their common rounding margin, using an upper bound on the number of clusters. -/
noncomputable def completedPairSamplingOrder (clusters visits blocks : ℕ) (τ θ ε δ : ℝ) : ℕ :=
  max (max (coarseSamplingOrder (clusters*(1+(visits+blocks))) τ ε δ)
    (coarseSamplingOrder (clusters*(visits*blocks)) τ θ δ)) ⌈1/(ε*τ)⌉₊

/-- Normalize the required coarse pairs and sample the remaining pairs.
The same graph has superregular required coarse pairs (including the
Hamilton cycle) and superregular pairs at every step of the refined walk.
The host hypotheses refer to the final cluster and visit sets after
placement and cleaning. -/
theorem exists_completed_pair_geometry_with_sampling_tests {K : Type*} {J T : Type u}
    [Fintype K] [Fintype J] [Fintype T] [Nonempty T] {l : ℕ}
    (τ θ δ ε₀ ε β α γ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε)
    (clusterBound : ℕ := Fintype.card K) (hCluster : Fintype.card K ≤ clusterBound := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], completedPairSamplingOrder clusterBound (Fintype.card J) (Fintype.card T) τ θ ε δ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (U : Finset V)
        (P : K → Finset V) (m : ℕ) (F : ∀ a, ProductRefinement (J := J) (K := T) (P a) m)
        (owner : V → K) (required : K → K → Prop)
        (visit : Fin l → K × J) (ρ : K → K → ℝ) (d : ℝ),
      let A := fun (i : K × J) => (F i.1).row i.2
      let cells (i : K × Option (J ⊕ T)) := (F i.1).scaleCell i.2
      (∀ a b, required a b ↔ required b a) → (∀ a, ¬required a a) →
      (∀ a x, x ∈ P a → owner x = a) →
      τ*Fintype.card V ≤ (m:ℝ) →
      (∀ a b, ρ a b = ρ b a) → (∀ a b, 0 < ρ a b) →
      0 ≤ d → (∀ a b, d ≤ ρ a b) →
      (∀ w, (visit w).1 ≠ (visit (finRotate l w)).1) →
      (∀ w, (A (visit w) ∩ U).Nonempty →
        required (visit ((finRotate l).symm w)).1 (visit w).1 ∧
        required (visit w).1 (visit (finRotate l w)).1) →
      (∀ a b, required a b →
        IsUniform (retainedDigraph G) ε₀ (P a) (P b) ∧
        |density (retainedDigraph G) (P a) (P b)-ρ a b| ≤ β) →
      (∀ w, let i := visit w; let j := visit (finRotate l w)
        IsUniform (retainedDigraph G) ε₀ (A i) (A j) ∧
        |density (retainedDigraph G) (A i) (A j)-ρ i.1 j.1| ≤ β) →
      (∀ a q, ((((F a).cells q) ∩ U).card:ℝ) ≤ γ*((F a).cells q).card) →
      (∀ x ∈ U, ∀ b q, required (owner x) b →
        d*((F b).cells q).card ≤ (((((F b).cells q) \ U).filter (G.Adj x)).card:ℝ)) →
      (∀ x ∉ U, ∀ b q, required (owner x) b →
        |(((((F b).cells q) \ U).filter (G.Adj x)).card:ℝ) -
          ρ (owner x) b*((F b).cells q).card| ≤ α*((F b).cells q).card) →
      (∀ w, let i := visit w; let j := visit (finRotate l w)
        ¬required i.1 j.1 →
        (∀ x ∈ A i, x ∉ U →
          |(((A j).filter (G.Adj x)).card:ℝ)-ρ i.1 j.1*(A j).card| ≤ ε₀*(A j).card) ∧
        (∀ y ∈ A j, y ∉ U →
          |(((A i).filter (G.Adj y)).card:ℝ)-ρ i.1 j.1*(A i).card| ≤ ε₀*(A i).card)) →
      ∃ M : SimpleGraph V, M ≤ G ∧
        (∀ x ∈ U, ∀ b q, required (owner x) b →
          (((F b).cells q).filter (M.Adj x)).card = ⌊d*((F b).cells q).card⌋₊) ∧
        (∀ x b q, required (owner x) b →
          |((((F b).cells q).filter (M.Adj x)).card:ℝ)-d*((F b).cells q).card| ≤
            ε*((F b).cells q).card) ∧
        (∀ a b, required a b → IsSuperregularPair (retainedDigraph M) ε d (P a) (P b)) ∧
        (∀ w, IsSuperregularPair (retainedDigraph M) ε d
          (A (visit w)) (A (visit (finRotate l w)))) ∧
        (∀ (_ : Nonempty J) x i, x ∉ cells i → ¬required (owner x) i.1 →
          |(((cells i).filter (M.Adj x)).card:ℝ) -
            (d/ρ (owner x) i.1)*((cells i).filter (G.Adj x)).card| ≤ δ*(cells i).card) ∧
        (∀ (_ : Nonempty J) i j, Disjoint (cells i) (cells j) → ¬required i.1 j.1 →
          ∀ X ⊆ cells i, ∀ Y ⊆ cells j,
          ε*((cells i).card:ℝ) ≤ X.card → ε*((cells j).card:ℝ) ≤ Y.card →
          |density (retainedDigraph M) X Y-(d/ρ i.1 j.1)*density (retainedDigraph G) X Y| ≤ δ) := by
  -- If the visit type is empty, there are no nonempty test cells to sample.
  let Test := { i : K × Option (J ⊕ T) // Nonempty J }
  let ordinaryCells := clusterBound*(1+(Fintype.card J+Fintype.card T))
  let productCells := clusterBound*(Fintype.card J*Fintype.card T)
  have hOrdCard : Fintype.card Test ≤ ordinaryCells := by
    have hSub : Fintype.card Test ≤ Fintype.card (K × Option (J ⊕ T)) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Nat.add_comm _ 1] at hSub
    exact hSub.trans (Nat.mul_le_mul_right _ hCluster)
  have hProdCard : Fintype.card (K × (J × T)) ≤ productCells := by
    simp only [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ hCluster
  let N := coarseSamplingOrder ordinaryCells τ ε δ
  let N' := coarseSamplingOrder productCells τ θ δ
  let Nround := ⌈1/(ε*τ)⌉₊
  have hNround : 1/(ε*τ) ≤ (Nround:ℝ) := Nat.le_ceil _
  intro V _ hn G U P m F owner required visit ρ d A cells hSym hIrrefl hOwner hm
    hSymρ hρ hd hdρ hDistinct hAdded hCoarse hWalk hAddedSize hCapacity hOriginal hClean
  have hN' := exists_retained_normalization (I := K × (J × T)) (K := K)
    τ θ δ hτ hθ hδ productCells hProdCard (V := V)
  have hN := exists_completed_coarse_pair_sampling (I := Test) (K := K)
    τ ε δ hτ hε hδ ordinaryCells hOrdCard (V := V)
  have hSamplingSize := (le_max_left (max N N') Nround).trans hn
  have hRound : 1 ≤ ε*m := by
    have hSize : 1/(ε*τ) ≤ (Fintype.card V:ℝ) :=
      hNround.trans (by exact_mod_cast (le_max_right (max N N') Nround).trans hn)
    calc
      1 ≤ (Fintype.card V:ℝ)*(ε*τ) := (div_le_iff₀ (mul_pos hε hτ)).mp hSize
      _ = ε*(τ*Fintype.card V) := by ring
      _ ≤ ε*m := mul_le_mul_of_nonneg_left hm hε.le
  let C (i : K × (J × T)) := (F i.1).cells i.2
  have hCellOwner (i : K × (J × T)) (x : V) (hx : x ∈ C i) : owner x = i.1 := by
    apply hOwner
    rw [← (F i.1).cover]
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hCellDis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    rintro ⟨a,p⟩ ⟨b,q⟩ h
    by_cases hab : a = b
    · subst b
      exact (F a).disjoint (fun hpq => h (congrArg (Prod.mk a) hpq))
    · exact disjoint_left.mpr (fun x hx hy =>
        hab ((hCellOwner (a,p) x hx).symm.trans (hCellOwner (b,q) x hy)))
  have hCellSize (i : K × (J × T)) : τ*Fintype.card V ≤ ((C i).card:ℝ) := by
    change τ*Fintype.card V ≤ (((F i.1).cells i.2).card:ℝ)
    rwa [(F i.1).size]
  obtain ⟨R,hRG,_,hQuota,hRetDegree,hRetCut⟩ :=
    hN' ((le_max_right N N').trans hSamplingSize) G U C owner Prod.fst
      (fun x i => required (owner x) i.1) ρ d α γ hCellDis hCellOwner
      (fun x i hr hx => hIrrefl i.1 (by simpa only [hCellOwner i x hx] using hr))
      hCellSize (fun i => hAddedSize i.1 i.2) hSymρ hρ hd hdρ hα hγ
      (fun x hx i => hCapacity x hx i.1 i.2) (fun x hx i => hOriginal x hx i.1 i.2)
  have hRowOwner (i : K × J) (x : V) (hx : x ∈ A i) : owner x = i.1 := by
    apply hOwner
    rw [← (F i.1).rows_cover]
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hTestOwner (i : K × Option (J ⊕ T)) (x : V) (hx : x ∈ cells i) : owner x = i.1 := by
    apply hOwner
    rcases i with ⟨a,_ | j | k⟩
    · exact hx
    · rw [← (F a).rows_cover]
      exact mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
    · rw [← (F a).columns_cover]
      exact mem_biUnion.mpr ⟨k,mem_univ _,hx⟩
  have hTestSize (i : K × Option (J ⊕ T)) (hJ : Nonempty J) :
      τ*Fintype.card V ≤ ((cells i).card:ℝ) := by
    let _ : Nonempty J := hJ
    exact hm.trans (by exact_mod_cast (F i.1).size_le_scaleCell i.2)
  obtain ⟨M,hMG,hAgree,hSampleDegree,hSampleCut⟩ :=
    hN ((le_max_left N N').trans hSamplingSize) G R (fun i : Test => cells i.val) owner
      (fun i => i.val.1) required (fun a b => d/ρ a b)
      hRG hSym (fun i => hTestOwner i.val) (fun i => hTestSize i.val i.property) (fun a b => by rw [hSymρ a b])
      (fun a b => div_nonneg hd (hρ a b).le)
      (fun a b => (div_le_one (hρ a b)).mpr (hdρ a b))
  have hD (x : V) (c : K) (r : J × T) (hx : required (owner x) c) :
      |((((F c).cells r).filter (R.Adj x)).card:ℝ)-d*((F c).cells r).card| ≤
        ε*((F c).cells r).card := by
    apply (hRetDegree x (c,r) hx).trans
    apply max_le
    · rwa [(F c).size r]
    · exact mul_le_mul_of_nonneg_right hDegreeBudget (Nat.cast_nonneg _)
  have hCellFilter (x : V) (c : K) (r : J × T) (hx : required (owner x) c) :
      ((F c).cells r).filter (M.Adj x) = ((F c).cells r).filter (R.Adj x) := by
    ext y
    simp only [mem_filter]
    exact and_congr_right (fun hy => hAgree x y (by rwa [hCellOwner (c,r) y hy]))
  have hProject {I I' : Type u} [Fintype I] [Fintype I'] (a b : K)
      (p : I → J × T) (q : I' → J × T)
      (hp : Function.Injective p) (hq : Function.Injective q) (hr : required a b)
      (X Y : Finset V)
      (hX : univ.biUnion (fun i => (F a).cells (p i)) = X)
      (hY : univ.biUnion (fun j => (F b).cells (q j)) = Y)
      (hXOwner : ∀ x ∈ X, owner x = a) (hYOwner : ∀ y ∈ Y, owner y = b)
      (hReg : IsUniform (retainedDigraph G) ε₀ X Y)
      (hDensity : |density (retainedDigraph G) X Y-ρ a b| ≤ β) :
      IsSuperregularPair (retainedDigraph M) ε d X Y := by
    have hSuper : IsSuperregularPair (retainedDigraph R) ε d X Y := by
      rw [← hX,← hY]
      apply projected_pair_superregular_of_product_cell_bounds G R _ _
        (fun i j hij => (F a).disjoint (fun h => hij (hp h)))
        (fun i j hij => (F b).disjoint (fun h => hij (hq h)))
        hε hεOne hεOrder (hρ a b) hd (hdρ a b)
        (by positivity : 0 ≤ δ+2*γ/θ) hθ.le le_rfl hRequiredBudget
      · simpa only [hX,hY] using hReg
      · simpa only [hX,hY] using hDensity
      · intro i j
        apply hRetCut (a,p i) (b,q j)
        intro h
        have hab : a = b := congrArg Prod.fst h
        exact hIrrefl a (hab.symm ▸ hr)
      · intro x hx j
        rw [hX] at hx
        exact hD x b (q j) (by rwa [hXOwner x hx])
      · intro y hy i
        rw [hY] at hy
        exact hD y a (p i) (by rw [hYOwner y hy]; exact (hSym a b).mp hr)
    exact hSuper.congr_on (fun x hx y hy =>
      (hAgree x y (by rwa [hXOwner x hx,hYOwner y hy])).symm)
  refine ⟨M,hMG,?_,?_,?_,?_,fun t x i => hSampleDegree x ⟨i,t⟩,
    fun t i j => hSampleCut ⟨i,t⟩ ⟨j,t⟩⟩
  · intro x hx b q hReq
    rw [hCellFilter x b q hReq]
    exact hQuota x hx (b,q) hReq
  · intro x b q hReq
    rw [hCellFilter x b q hReq]
    exact hD x b q hReq
  · intro a b hab
    exact hProject (I := J × T) (I' := J × T) a b id id Function.injective_id Function.injective_id hab (P a) (P b)
      (F a).cover (F b).cover (hOwner a) (hOwner b) (hCoarse a b hab).1 (hCoarse a b hab).2
  · intro w
    let i := visit w
    let j := visit (finRotate l w)
    change IsSuperregularPair (retainedDigraph M) ε d (A i) (A j)
    by_cases hij : required i.1 j.1
    · exact hProject (I := T) (I' := T) i.1 j.1 (fun t => (i.2,t)) (fun t => (j.2,t))
        (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h) hij (A i) (A j)
        rfl rfl (hRowOwner i) (hRowOwner j) (hWalk w).1 (hWalk w).2
    · have hDis : Disjoint (A i) (A j) := disjoint_left.mpr (fun x hx hy =>
        hDistinct w ((hRowOwner i x hx).symm.trans (hRowOwner j x hy)))
      have hOrig : Disjoint (A i) U ∧ Disjoint (A j) U :=
        ordinary_cells_of_unrequired_cyclic_step (A ∘ visit) U (Prod.fst ∘ visit)
          required hAdded hij
      have hOrdBudget : 2*(δ+ε₀+β) < ε := by
        have hExtra : 0 ≤ 2*γ/θ+2*θ/ε := by positivity
        linarith only [hExtra,hRequiredBudget]
      apply ordinary_walk_pair_superregular G M (A i) (A j) U hOrig.1 hOrig.2
        hε hεOne hεOrder (hρ i.1 j.1) hd (hdρ i.1 j.1) hOrdBudget hCleanBudget
        (hWalk w).1 (hWalk w).2 (hSampleCut ⟨(i.1,some (.inl i.2)),⟨i.2⟩⟩ ⟨(j.1,some (.inl j.2)),⟨j.2⟩⟩ hDis hij) (hClean w hij).1 (hClean w hij).2
      · intro x hx
        have h := hSampleDegree x ⟨(j.1,some (.inl j.2)),⟨j.2⟩⟩ (fun hy => disjoint_left.mp hDis hx hy)
          (by rwa [hRowOwner i x hx])
        rwa [hRowOwner i x hx] at h
      · intro y hy
        have h := hSampleDegree y ⟨(i.1,some (.inl i.2)),⟨i.2⟩⟩ (fun hx => disjoint_left.mp hDis hx hy)
          (by rw [hRowOwner j y hy]; exact fun h => hij ((hSym i.1 j.1).mpr h))
        rwa [hRowOwner j y hy,hSymρ j.1 i.1] at h


/-- The retained coarse and walk superregularity without the extra
sampling estimates. -/
theorem exists_completed_pair_geometry {K : Type*} {J T : Type u}
    [Fintype K] [Fintype J] [Fintype T] [Nonempty T] {l : ℕ}
    (τ θ δ ε₀ ε β α γ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (U : Finset V)
        (P : K → Finset V) (m : ℕ) (F : ∀ a, ProductRefinement (J := J) (K := T) (P a) m)
        (owner : V → K) (required : K → K → Prop)
        (visit : Fin l → K × J) (ρ : K → K → ℝ) (d : ℝ),
      let A := fun (i : K × J) => (F i.1).row i.2
      (∀ a b, required a b ↔ required b a) → (∀ a, ¬required a a) →
      (∀ a x, x ∈ P a → owner x = a) →
      τ*Fintype.card V ≤ (m:ℝ) →
      (∀ a b, ρ a b = ρ b a) → (∀ a b, 0 < ρ a b) →
      0 ≤ d → (∀ a b, d ≤ ρ a b) →
      (∀ w, (visit w).1 ≠ (visit (finRotate l w)).1) →
      (∀ w, (A (visit w) ∩ U).Nonempty →
        required (visit ((finRotate l).symm w)).1 (visit w).1 ∧
        required (visit w).1 (visit (finRotate l w)).1) →
      (∀ a b, required a b →
        IsUniform (retainedDigraph G) ε₀ (P a) (P b) ∧
        |density (retainedDigraph G) (P a) (P b)-ρ a b| ≤ β) →
      (∀ w, let i := visit w; let j := visit (finRotate l w)
        IsUniform (retainedDigraph G) ε₀ (A i) (A j) ∧
        |density (retainedDigraph G) (A i) (A j)-ρ i.1 j.1| ≤ β) →
      (∀ a q, ((((F a).cells q) ∩ U).card:ℝ) ≤ γ*((F a).cells q).card) →
      (∀ x ∈ U, ∀ b q, required (owner x) b →
        d*((F b).cells q).card ≤ (((((F b).cells q) \ U).filter (G.Adj x)).card:ℝ)) →
      (∀ x ∉ U, ∀ b q, required (owner x) b →
        |(((((F b).cells q) \ U).filter (G.Adj x)).card:ℝ) -
          ρ (owner x) b*((F b).cells q).card| ≤ α*((F b).cells q).card) →
      (∀ w, let i := visit w; let j := visit (finRotate l w)
        ¬required i.1 j.1 →
        (∀ x ∈ A i, x ∉ U →
          |(((A j).filter (G.Adj x)).card:ℝ)-ρ i.1 j.1*(A j).card| ≤ ε₀*(A j).card) ∧
        (∀ y ∈ A j, y ∉ U →
          |(((A i).filter (G.Adj y)).card:ℝ)-ρ i.1 j.1*(A i).card| ≤ ε₀*(A i).card)) →
      ∃ M : SimpleGraph V, M ≤ G ∧
        (∀ x ∈ U, ∀ b q, required (owner x) b →
          (((F b).cells q).filter (M.Adj x)).card = ⌊d*((F b).cells q).card⌋₊) ∧
        (∀ x b q, required (owner x) b →
          |((((F b).cells q).filter (M.Adj x)).card:ℝ)-d*((F b).cells q).card| ≤
            ε*((F b).cells q).card) ∧
        (∀ a b, required a b → IsSuperregularPair (retainedDigraph M) ε d (P a) (P b)) ∧
        (∀ w, IsSuperregularPair (retainedDigraph M) ε d
          (A (visit w)) (A (visit (finRotate l w)))) := by
  refine ⟨completedPairSamplingOrder (Fintype.card K) (Fintype.card J) (Fintype.card T) τ θ ε δ,?_⟩
  intro V _ hn G U P m F owner required visit ρ d A hSym hIrrefl hOwner hm
    hSymρ hρ hd hdρ hDistinct hAdded hCoarse hWalk hAddedSize hCapacity hOriginal hClean
  have hN := exists_completed_pair_geometry_with_sampling_tests
    (K := K) (J := J) (T := T) (l := l)
    τ θ δ ε₀ ε β α γ hτ hθ hδ hε hεOne hεOrder hα hγ
    hDegreeBudget hCleanBudget hRequiredBudget (Fintype.card K) le_rfl (V := V)
  obtain ⟨M,hSub,hQuota,hDegree,hCoarse',hWalk',_,_⟩ := hN hn G U P m F owner required visit ρ d
    hSym hIrrefl hOwner hm hSymρ hρ hd hdρ hDistinct hAdded hCoarse hWalk hAddedSize
    hCapacity hOriginal hClean
  exact ⟨M,hSub,hQuota,hDegree,hCoarse',hWalk'⟩

end OverfullWork.ChenShan
