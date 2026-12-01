module

public import OverfullWork.ChenShanCleanedWalkPairs
public import OverfullWork.ChenShanOrientedRefinementGeometry
public import OverfullWork.ChenShanSpanningBiSetup
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

set_option maxHeartbeats 2000000

/-- Sample the five reserves on the adjusted spanning partition. The
coarse density centers, the ownership map and the placement rule are
derived from the original pairs and the marked refined walk. The
normalization tests refer to the same product cells as the profiles. -/
theorem exists_spanning_walk_reserves
    {I J : Type*} {T : Type} [Fintype I] [Fintype T] [Nonempty T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (walk : RefinedBiUniversalWalk R g L src dst part)
    (s : Equiv.Perm I) (start : I) (hL : 0 < L)
    (hg : ∀ a, g a = next s (finRotate f) start a)
    (hNoLoop : ∀ a, ¬R.Adj a a)
    (hReq : ∀ a b, required s (finRotate f) start a b → R.Adj a b)
    (τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hηProfile : 0 ≤ ηProfile)
    (hd : 0 < d) (hdOne : d ≤ 1) (hdFloor : d₀ ≤ d/10)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε)
    (hAdjustmentBudget : 2*(η+2*γ/ε₀) ≤ ε₀) (hCenterBudget : η+2*γ/ε₀ ≤ β)
    (hWalkBudget : κ+ηProfile+γ ≤ ε₀) (hWalkDensity : ηProfile+κ ≤ d)
    (hFinalOne : εFinal ≤ 1) (hFinalOrder : ε ≤ εFinal) (hδReserve : 0 < δReserve)
    (hFinalError : ∀ i, 2*δReserve+specialReserveRate i*ε ≤ εFinal)
    (hReducedError : ∀ i, d₀+δReserve ≤ specialReserveRate i*(d-ε))
    (εProfile : ℝ) (hCentered : 2*ε ≤ εProfile^2)
    (hProfileOrder : ε₀+δ ≤ εProfile) (hProfileFinal : εProfile ≤ εFinal)
    (hOrdError : (2+ε₀)*δ ≤ (εProfile-ε₀)*εProfile)
    (hReserveThreshold : ∀ i, specialReserveRate i*εProfile+δReserve ≤ εFinal)
    (hReserveError : (2+εProfile)*δReserve ≤ (εFinal-εProfile)*εFinal)
    (hInitialOrder : ηProfile+2*γ ≤ ε₀)
    (hEditError : (2+ηProfile)*(2*γ) ≤ (ε₀-ηProfile)*ε₀)
    (clusterBound : ℕ := Fintype.card (Copy (Fin f) I))
    (hCluster : Fintype.card (Copy (Fin f) I) ≤ clusterBound := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], biSetupReserveSamplingOrder clusterBound (2*L) (Fintype.card T) τ θ ε δ εFinal δReserve ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (initial clean P : Copy (Fin f) I → Finset V) (a m : ℕ)
        (F₀ : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (clean k) a)
        (F : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (P k) m),
      let requiredPair := required s (finRotate f) start
      let A (i : Copy (Fin f) I × Fin (2*L)) := (F i.1).row i.2
      let U := coarseAdded clean P
      let ρ b c := density (retainedDigraph G) (initial b) (initial c)
      let B k q := (F₀ k).cells q
      let C k q := (F k).cells q
      let edits k q := max (B k q \ (C k q \ U)).card ((C k q \ U) \ B k q).card
      let resize k q := |((B k q).card:ℝ)-(C k q).card|
      (∀ k, clean k ⊆ initial k) →
      Pairwise (fun b c => Disjoint (P b) (P c)) → univ.biUnion P = univ →
      (∀ k j, j ≠ walk.mark k → (F k).row j ⊆ clean k) →
      (∀ k x y, x ∈ P k → y ∈ P k → ¬G.Adj x y) →
      a ≤ m → τ*Fintype.card V ≤ (m:ℝ) →
      (∀ k, ((initial k).card:ℝ)*η ≤ (ε₀-γ)*m) →
      (∀ b c, R.Adj b c → IsUniform (retainedDigraph G) η (initial b) (initial c) ∧ d ≤ ρ b c) →
      (∀ b c, (requiredPair b c ∨ (walkPairs walk).Adj b c) →
        IsSuperregularPair (retainedDigraph G) κ (ρ b c) (clean b) (clean c)) →
      (∀ k q, (edits k q:ℝ)+resize k q ≤ γ*(C k q).card) →
      (∀ k q, εProduct*(B k q).card+edits k q+resize k q ≤ α*(C k q).card) →
      (∀ x ∈ U, ∀ b c q, x ∈ P b → requiredPair b c →
        ⌈d*(C c q).card+((B c q \ (C c q \ U)).card:ℝ)⌉₊ ≤
          ((B c q).filter (G.Adj x)).card) →
      (∀ x ∉ U, ∀ b c q, x ∈ P b → requiredPair b c →
        |(((B c q).filter (G.Adj x)).card:ℝ)-ρ b c*(B c q).card| ≤ εProduct*(B c q).card) →
      (∀ k q, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
        (B k q) (Fintype.card (Fin (2*L) × T)) ηProfile) →
      ∀ order : LinearOrder V,
      ∃ (M : SimpleGraph V) (w : Sym2 V → Fin 5 × Bool), M ≤ G ∧
        let reserve := @sampledSpecialReserves V order M w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i b c, requiredPair b c → IsLowerSuperregularPair (reserve i) εFinal d₀ (P b) (P c)) ∧
        (∀ i k, IsLowerSuperregularPair (reserve i) εFinal d₀
          (A (walk.visits k)) (A (walk.visits (finRotate walk.length k)))) ∧
        (∀ i b c, R.Adj b c → IsUniform (reserve i) εFinal (P b) (P c) ∧
          d₀ ≤ density (reserve i) (P b) (P c)) ∧
        (∀ i k j, UniformProfileCell (outProfile (reserve i)) (P k)
            ((F k).row j) (2*L) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P k) ((F k).row j) (2*L) εFinal) ∧
        (∀ i k t, UniformProfileCell (outProfile (reserve i)) (P k)
            ((F k).column t) (Fintype.card T) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P k) ((F k).column t) (Fintype.card T) εFinal) := by
  let : Nonempty (Fin (2*L)) := ⟨⟨0,by omega⟩⟩
  intro V _ hn G initial clean P a m F₀ F requiredPair A U ρ B C edits resize
    hSub hDis hCover hMarked hWithin hGrow hm hScale hReg hClean hEdit hOriginalBudget
    hOldCapacity hOldOriginal hInitial
  have hN := exists_oriented_reserve_setup_geometry_from_initial_profiles
    (K := Copy (Fin f) I) (J := Fin (2*L)) (T := T) (l := walk.length)
    τ θ δ ε₀ ε β α γ hτ hθ hδ hε hεOne hεOrder hα hγ hDegreeBudget hCleanBudget
    hRequiredBudget η γ ε₀ εProduct hγ hε₀ (hεOrder.trans hεOne) hAdjustmentBudget
    hCenterBudget εFinal δReserve d₀ hFinalOne hFinalOrder hδReserve hFinalError
    clusterBound hCluster (V := V)
  have hPart (x : V) : ∃ k, x ∈ P k := by
    have hx : x ∈ univ.biUnion P := by rw [hCover]; exact mem_univ x
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
    exact ⟨k,hk⟩
  let owner (x : V) := (hPart x).choose
  have hOwn (x : V) : x ∈ P (owner x) := (hPart x).choose_spec
  have hOwner (k) (x : V) (hx : x ∈ P k) : owner x = k := by
    by_contra h
    exact disjoint_left.mp (hDis h) (hOwn x) hx
  obtain ⟨center,hSym,hCenter,hAgrees⟩ := exists_sampling_density_centers G initial d hd hdOne
  have hCenterR (b c) (h : R.Adj b c) : center b c = ρ b c :=
    hAgrees b c (hReg b c h).2
  have hInitialR (b c) (h : R.Adj b c) :
      IsUniform (retainedDigraph G) η (initial b) (initial c) ∧ ρ b c = center b c :=
    ⟨(hReg b c h).1,(hCenterR b c h).symm⟩
  have hDistinct (i : Fin walk.length) :
      (walk.visits i).1 ≠ (walk.visits (finRotate walk.length i)).1 :=
    fun h => hNoLoop _ (by simpa only [← h] using walk.arc i)
  have hAdded (k q) : (((C k q) ∩ U).card:ℝ) ≤ γ*(C k q).card :=
    (added_card_le_product_cell_changes (B k q) (C k q) U).trans (hEdit k q)
  have hOutside (k) := coarse_and_row_outside_bounds clean initial P k m (F k)
    (hSub k) hDis γ (hAdded k)
  let S : Copy (Fin f) I ⊕ (Copy (Fin f) I × Fin (2*L)) → Finset V := Sum.elim P A
  let parent : Copy (Fin f) I ⊕ (Copy (Fin f) I × Fin (2*L)) → Copy (Fin f) I :=
    Sum.elim id Prod.fst
  have hRowSize (k) (j : Fin (2*L)) : m ≤ ((F k).row j).card := by
    rw [(F k).row_card]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hScaleAll (i) : ((initial (parent i)).card:ℝ)*η+γ*(S i).card ≤ ε₀*(S i).card := by
    have ht : m ≤ (S i).card := by
      rcases i with k | ⟨k,j⟩
      · let j : Fin (2*L) := ⟨0,by omega⟩
        exact (hRowSize k j).trans (card_le_card
          ((subset_biUnion_of_mem (F k).row (mem_univ j)).trans_eq (F k).rows_cover))
      · exact hRowSize k j
    have hPay := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ (S i).card by exact_mod_cast ht)
      (sub_nonneg.mpr (show γ ≤ ε₀ by linarith))
    linarith only [hScale (parent i),hPay]
  have hInitialUnion (k q) : UniformProfileCell (outProfile (retainedDigraph G))
      (univ.biUnion (B k)) (B k q) (Fintype.card (Fin (2*L) × T)) ηProfile := by
    change UniformProfileCell _ (univ.biUnion (F₀ k).cells) _ _ _
    rw [(F₀ k).cover]
    exact hInitial k q
  have hRows (k) := (uniform_projections_of_product_cells (B k)
    (outProfile (retainedDigraph G)) (F₀ k).disjoint (hInitialUnion k)).1
  have hOut (k j) : UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
      ((F₀ k).row j) (2*L) ηProfile := by
    have h := hRows k j
    change UniformProfileCell _ (univ.biUnion (F₀ k).cells) ((F₀ k).row j) _ _ at h
    simpa only [(F₀ k).cover,Fintype.card_fin] using h
  have hIn (k j) : UniformProfileCell (inProfile (retainedDigraph G)) (clean k)
      ((F₀ k).row j) (2*L) ηProfile := by
    have hEq : inProfile (retainedDigraph G) = outProfile (retainedDigraph G) := by
      funext x
      ext y
      change y ∈ univ.filter (fun z => G.Adj z x) ↔ y ∈ univ.filter (G.Adj x)
      simp only [mem_filter,mem_univ,true_and]
      exact G.adj_comm y x
    rw [hEq]
    exact hOut k j
  have hOrd (i : Fin walk.length) :
      let b := walk.visits i; let c := walk.visits (finRotate walk.length i)
      ¬requiredPair b.1 c.1 →
      (∀ x ∈ A b, x ∉ U →
        |(((A c).filter (G.Adj x)).card:ℝ)-center b.1 c.1*(A c).card| ≤ ε₀*(A c).card) ∧
      (∀ x ∈ A c, x ∉ U →
        |(((A b).filter (G.Adj x)).card:ℝ)-center b.1 c.1*(A b).card| ≤ ε₀*(A b).card) := by
    intro b c h
    have harc : R.Adj b.1 c.1 := walk.arc i
    have hStep : (walkPairs walk).Adj b.1 c.1 := ⟨i,rfl,rfl⟩
    have hOff : c.1 ≠ g b.1 := fun e => h (Or.inl (e.trans (hg _)))
    rw [hCenterR _ _ harc]
    obtain ⟨hLeft,hRight⟩ := ordinary_walk_step_final_degrees walk G clean P a m F₀ F
      hDis hMarked hGrow ηProfile κ (ρ b.1 c.1) γ ε₀ hηProfile
      (by linarith only [hWalkDensity,(hReg b.1 c.1 harc).2]) (add_nonneg hκ hηProfile)
      hWalkBudget hOut hIn hEdit (hd.le.trans (hReg b.1 c.1 harc).2)
      (DirectedPairEnergy.density_le_one _ _ _) i hOff (hClean _ _ (Or.inr hStep))
    exact ⟨fun x hx _ => hLeft x hx,fun x hx _ => hRight x hx⟩
  have hWithin' (x y : V) (h : owner x = owner y) : ¬G.Adj x y :=
    hWithin _ x y (hOwn x) (h.symm ▸ hOwn y)
  have hProfileSize (k) : ηProfile*(((univ.biUnion (B k)).card):ℝ)+
      (2*γ)*(P k).card ≤ ε₀*(P k).card := by
    change ηProfile*((univ.biUnion (F₀ k).cells).card:ℝ)+
      (2*γ)*(P k).card ≤ ε₀*(P k).card
    rw [(F₀ k).cover]
    have hLe : ((clean k).card:ℝ) ≤ (P k).card := by
      rw [(F₀ k).parent_card,(F k).parent_card]
      exact_mod_cast Nat.mul_le_mul_left _ hGrow
    linarith only [mul_le_mul_of_nonneg_left hLe hηProfile,
      mul_le_mul_of_nonneg_right hInitialOrder (Nat.cast_nonneg (α := ℝ) (P k).card)]
  intro order
  obtain ⟨M,w,hMG,hSep,hHost,hOrientation,hCoarse,hWalk,hReduced,hProfiles⟩ :=
    hN (by simpa only [Fintype.card_fin] using hn) G U initial P A B m F owner requiredPair walk.visits center d
      (required_symm s (finRotate f) start) (fun k hk => hNoLoop k (hReq k k hk))
      hOwner hm hSym (fun b c => (hCenter b c).1) hd.le hdOne hdFloor
      (fun b c => (hCenter b c).2.1) hDistinct
      (added_rows_use_required_pairs walk s (finRotate f) start hg clean P hDis m F hMarked)
      (fun i => Sum.rec (fun k => (hOutside k).1) (fun k => (hOutside k.1).2 k.2) i)
      hScaleAll (fun b c h => hInitialR b c (hReq b c h))
      (fun i => hInitialR _ _ (walk.arc i)) (fun b c => (hCenter b c).2.2)
      hEdit hOriginalBudget (fun x hx c q hr => hOldCapacity x hx (owner x) c q (hOwn x) hr)
      (fun x hx c q hr => by rw [hCenterR _ _ (hReq _ _ hr)]; exact hOldOriginal x hx _ c q (hOwn x) hr)
      (fun i => by simp [A]) hOrd order
  obtain ⟨hRows',hCols'⟩ := hProfiles εProfile hd hCentered hProfileOrder hProfileFinal
    hOrdError hReserveThreshold hReserveError hWithin' ηProfile hηProfile
    (by linarith) hEditError (fun k => (F₀ k).disjoint) hProfileSize
    hInitialUnion
  refine ⟨M,w,hMG,hSep,hHost,hOrientation,hCoarse,hWalk,?_,?_,hCols'⟩
  · exact hReduced R.Adj hd (fun b c h => ⟨fun e => hNoLoop b (by simpa only [← e] using h),hInitialR b c h⟩) hReducedError
  · simpa only [Fintype.card_fin] using hRows'

/-- Apply the sampler using labelled transfer witnesses. The local
degree tests for incoming vertices pay the rounded global quota, and
the same cell edits control the original degrees and both profiles. -/
theorem exists_spanning_walk_reserves_of_labelled_transfers
    {I J Q : Type*} {T : Type} [Fintype I] [Fintype Q] [Fintype T] [Nonempty T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (walk : RefinedBiUniversalWalk R g L src dst part)
    (s : Equiv.Perm I) (start : I) (hL : 0 < L)
    (hg : ∀ a, g a = next s (finRotate f) start a)
    (hNoLoop : ∀ a, ¬R.Adj a a)
    (hReq : ∀ a b, required s (finRotate f) start a b → R.Adj a b)
    (τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀ : ℝ)
    (hτ : 0 < τ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hηProfile : 0 ≤ ηProfile)
    (hd : 0 < d) (hdOne : d ≤ 1) (hdFloor : d₀ ≤ d/10)
    (hDegreeBudget : α+δ+γ ≤ ε) (hCleanBudget : ε₀+δ ≤ ε)
    (hRequiredBudget : 2*(δ+2*γ/θ+2*θ/ε+ε₀+β) < ε)
    (hAdjustmentBudget : 2*(η+2*γ/ε₀) ≤ ε₀) (hCenterBudget : η+2*γ/ε₀ ≤ β)
    (hWalkBudget : κ+ηProfile+γ ≤ ε₀) (hWalkDensity : ηProfile+κ ≤ d)
    (hFinalOne : εFinal ≤ 1) (hFinalOrder : ε ≤ εFinal) (hδReserve : 0 < δReserve)
    (hFinalError : ∀ i, 2*δReserve+specialReserveRate i*ε ≤ εFinal)
    (hReducedError : ∀ i, d₀+δReserve ≤ specialReserveRate i*(d-ε))
    (εProfile : ℝ) (hCentered : 2*ε ≤ εProfile^2)
    (hProfileOrder : ε₀+δ ≤ εProfile) (hProfileFinal : εProfile ≤ εFinal)
    (hOrdError : (2+ε₀)*δ ≤ (εProfile-ε₀)*εProfile)
    (hReserveThreshold : ∀ i, specialReserveRate i*εProfile+δReserve ≤ εFinal)
    (hReserveError : (2+εProfile)*δReserve ≤ (εFinal-εProfile)*εFinal)
    (hInitialOrder : ηProfile+2*γ ≤ ε₀)
    (hEditError : (2+ηProfile)*(2*γ) ≤ (ε₀-ηProfile)*ε₀)
    (hProduct : 0 ≤ εProduct) (hCombined : εProduct+γ ≤ α)
    (hProductBudget : ηProfile*(1+κ)+κ ≤ εProduct)
    (clusterBound : ℕ := Fintype.card (Copy (Fin f) I))
    (hCluster : Fintype.card (Copy (Fin f) I) ≤ clusterBound := by exact le_rfl) :
    ∀ {V : Type*} [Fintype V], biSetupReserveSamplingOrder clusterBound (2*L) (Fintype.card T) τ θ ε δ εFinal δReserve ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (initial P : Copy (Fin f) I → Finset V)
        (labels : Q → Finset V)
        (O C : Q → Copy (Fin f) I × (Fin (2*L) × T) → Finset V)
        (m u : Q → ℕ) (cap : Q → T → ℕ)
        (F : ∀ k, ProductRefinement (J := Fin (2*L)) (K := T) (P k) (∑ l, (m l+u l))),
      let requiredPair := required s (finRotate f) start
      let A (i : Copy (Fin f) I × Fin (2*L)) := (F i.1).row i.2
      let old k q := labelledCell O (k,q)
      let clean k := univ.biUnion (old k)
      let U := coarseAdded clean P
      let ρ b c := density (retainedDigraph G) (initial b) (initial c)
      Pairwise (fun l l' => Disjoint (labels l) (labels l')) →
      (∀ l i, O l i ⊆ labels l) → (∀ l i, C l i ⊆ labels l) →
      (∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j))) →
      (∀ l i, (O l i).card = m l) →
      (∀ k q, (F k).cells q = labelledCell C (k,q)) →
      (∀ l k j t, (O l (k,(j,t)) \ C l (k,(j,t))).card ≤
        cap l t + if j = walk.mark k then Fintype.card (Fin (2*L))*u l+cap l t else 0) →
      (∀ l t, ((Fintype.card (Fin (2*L))+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l)) →
      (∀ k, clean k ⊆ initial k) →
      Pairwise (fun b c => Disjoint (P b) (P c)) → univ.biUnion P = univ →
      (∀ k j, j ≠ walk.mark k → (F k).row j ⊆ clean k) →
      (∀ k x y, x ∈ P k → y ∈ P k → ¬G.Adj x y) →
      τ*Fintype.card V ≤ ((∑ l, (m l+u l) : ℕ):ℝ) →
      (∀ k, ((initial k).card:ℝ)*η ≤ (ε₀-γ)*(∑ l, (m l+u l):ℕ)) →
      (∀ b c, R.Adj b c → IsUniform (retainedDigraph G) η (initial b) (initial c) ∧ d ≤ ρ b c) →
      (∀ b c, (requiredPair b c ∨ (walkPairs walk).Adj b c) →
        IsSuperregularPair (retainedDigraph G) κ (ρ b c) (clean b) (clean c)) →
      (∀ x ∈ U, ∀ b c j t, x ∈ P b → requiredPair b c → ∀ l,
        ⌈d*(m l+u l)+(cap l t +
          (if j = walk.mark c then Fintype.card (Fin (2*L))*u l+cap l t else 0) : ℕ)⌉₊ ≤
            ((O l (c,(j,t))).filter (G.Adj x)).card) →
      (∀ k q, UniformProfileCell (outProfile (retainedDigraph G)) (clean k)
        (old k q) (Fintype.card (Fin (2*L) × T)) ηProfile) →
      ∀ order : LinearOrder V,
      ∃ (M : SimpleGraph V) (w : Sym2 V → Fin 5 × Bool), M ≤ G ∧
        let reserve := @sampledSpecialReserves V order M w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i b c, requiredPair b c → IsLowerSuperregularPair (reserve i) εFinal d₀ (P b) (P c)) ∧
        (∀ i k, IsLowerSuperregularPair (reserve i) εFinal d₀
          (A (walk.visits k)) (A (walk.visits (finRotate walk.length k)))) ∧
        (∀ i b c, R.Adj b c → IsUniform (reserve i) εFinal (P b) (P c) ∧
          d₀ ≤ density (reserve i) (P b) (P c)) ∧
        (∀ i k j, UniformProfileCell (outProfile (reserve i)) (P k)
            ((F k).row j) (2*L) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P k) ((F k).row j) (2*L) εFinal) ∧
        (∀ i k t, UniformProfileCell (outProfile (reserve i)) (P k)
            ((F k).column t) (Fintype.card T) εFinal ∧
          UniformProfileCell (inProfile (reserve i)) (P k) ((F k).column t) (Fintype.card T) εFinal) := by
  let : Nonempty (Fin (2*L)) := ⟨⟨0,by omega⟩⟩
  intro V _ hn G initial P labels O C m u cap F requiredPair A old clean U ρ
    hLabels hO hC hOldDis hOldSize hCells hLoss hLocalEdit
    hSub hDis hCover hMarked hWithin hm hScale hReg hClean hTests hInitial
  have hN := exists_spanning_walk_reserves (T := T) walk s start hL hg hNoLoop hReq
    τ θ δ ε₀ ε β α γ η κ ηProfile εProduct εFinal δReserve d d₀
    hτ hθ hδ hε₀ hε hεOne hεOrder hα hγ hκ hηProfile hd hdOne hdFloor
    hDegreeBudget hCleanBudget hRequiredBudget hAdjustmentBudget hCenterBudget
    hWalkBudget hWalkDensity hFinalOne hFinalOrder hδReserve hFinalError hReducedError
    εProfile hCentered hProfileOrder hProfileFinal hOrdError hReserveThreshold hReserveError
    hInitialOrder hEditError
    clusterBound hCluster (V := V)
  let F₀ := labelledProductRefinement labels hLabels O hO hOldDis clean m hOldSize
    (fun _ => rfl)
  have hPart (x : V) : ∃ k, x ∈ P k := by
    have hx : x ∈ univ.biUnion P := by rw [hCover]; exact mem_univ x
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
    exact ⟨k,hk⟩
  let owner (x : V) := (hPart x).choose
  have hOwn (x : V) : x ∈ P (owner x) := (hPart x).choose_spec
  have hOwner (k) (x : V) (hx : x ∈ P k) : owner x = k := by
    by_contra h
    exact disjoint_left.mp (hDis h) (hOwn x) hx
  have hMargin (b c) (h : requiredPair b c) : ηProfile+κ ≤ ρ b c :=
    hWalkDensity.trans (hReg b c (hReq b c h)).2
  have hBudget (b c) : ηProfile*(ρ b c+κ)+κ ≤ εProduct := by
    refine le_trans ?_ hProductBudget
    have hDensity : ρ b c ≤ 1 := DirectedPairEnergy.density_le_one _ _ _
    gcongr
  obtain ⟨hEdit,hOriginalBudget,hQuota,hOriginal⟩ :=
    normalization_inputs_of_labelled_transfer_cells G labels hLabels O C hO hC hOldDis
      P hDis m u hOldSize F hCells walk.mark cap
      (fun l k j t => by
        by_cases h : j = walk.mark k
        · simpa only [ite_eq_left h] using hLoss l k j t
        · simpa only [ite_eq_right h] using hLoss l k j t)
      owner hOwn requiredPair ρ
      d ηProfile κ εProduct γ α hηProfile hProduct hCombined hMargin
      (fun b c _ => hBudget b c) hLocalEdit hInitial
      (fun b c h => hClean b c (Or.inl h))
      (fun x hx b q h l => by
        rcases q with ⟨j,t⟩
        by_cases he : j = walk.mark b
        · simpa only [ite_eq_left he] using hTests x hx (owner x) b j t (hOwn x) h l
        · simpa only [ite_eq_right he] using hTests x hx (owner x) b j t (hOwn x) h l)
  have hGrow : (∑ l, m l) ≤ ∑ l, (m l+u l) :=
    sum_le_sum (fun l _ => Nat.le_add_right _ _)
  exact hN hn G initial clean P _ _ F₀ F hSub hDis hCover hMarked hWithin hGrow hm hScale
    hReg hClean (by simpa only [Nat.cast_max,F₀,labelledProductRefinement] using hEdit)
    (by simpa only [Nat.cast_max,F₀,labelledProductRefinement] using hOriginalBudget)
    (fun x hx b c q hb h => hQuota x hx c q (by simpa only [hOwner b x hb] using h))
    (fun x hx b c q hb h => by rw [← hOwner b x hb]; exact hOriginal x hx c q (by simpa only [hOwner b x hb] using h))
    hInitial

end OverfullWork.ChenShan.ExpandedCycleVisit
