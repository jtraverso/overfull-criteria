module

public import OverfullWork.ChenShanUniformAssembledRecut
public import OverfullWork.ChenShanRetainedRefinement
public import OverfullWork.ChenShanSpanningReserveSampling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs DirectedClusterQuotient BiUniversalWalkPadding
open scoped Classical

/-- Geometry of the pre-transfer cells used for the reserve tests. -/
def RecutSamplerGeometry
    {V I Q T X : Type*} [Fintype V] [Fintype I] [Fintype Q] [Fintype T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f
      (Fintype.card (Q × Fin f × T)) L cellMin bOther m₀)
    (profiles : X → Finset V)
    (A C : Copy (Fin f) I → Q × (Fin (2*(L+1)) × T) → Finset V)
    (lost : ℕ) (ηProfile : ℝ) : Prop :=
    let J := Fin (2*(L+1))
    let Z := Q × (J × T)
    let initial (b : Copy (Fin f) I) := univ.biUnion (A b)
    let clean (b : Copy (Fin f) I) := univ.biUnion (C b)
    (∀ b, (initial b).card = Fintype.card Z*R.cell ∧ clean b ⊆ initial b ∧
      initial b ⊆ R.shore false ∪ R.shore true) ∧
    (∀ b c, (quotient R.pure R.retained).Adj b.2.1 c.2.1 →
      IsUniform D ε (initial b) (initial c) ∧ d+ε ≤ density D (initial b) (initial c)) ∧
    ∃ F₀ : ∀ b, ProductRefinement (J := J) (K := T) (clean b) (Fintype.card Q*(R.cell-lost)),
      (∀ b z, (F₀ b).cells z = labelledCell (fun l p => C p.1 (l,p.2)) (b,z)) ∧
      (∀ b z, UniformProfileCell profiles (clean b) ((F₀ b).cells z)
        (Fintype.card (J × T)) ηProfile) ∧
      (∀ b j, UniformProfileCell profiles (clean b) ((F₀ b).row j) (Fintype.card J) ηProfile) ∧
      (∀ b t, UniformProfileCell profiles (clean b) ((F₀ b).column t) (Fintype.card T) ηProfile)

set_option maxHeartbeats 1000000 in
/-- Recover the old and cleaned copy geometry from the actual sampled
cells. The product refinement groups the same cleaned cells by visit
and block, and the old pairs keep their actual density centers. -/
theorem FixedDensityRecut.cleaned_sampler_inputs
    {V I Q T X : Type*} [Fintype V] [Fintype I] [Fintype Q] [Fintype T]
    [Nonempty Q] [Nonempty T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f
      (Fintype.card (Q × Fin f × T)) L cellMin bOther m₀)
    (profiles : X → Finset V)
    (A C : Copy (Fin f) I → Q × (Fin (2*(L+1)) × T) → Finset V) (lost : ℕ)
    (profileError cleanTol ηProfile : ℝ)
    (hε : ε ≤ 1) (hf : 0 < f)
    (hProfile : 0 ≤ profileError) (hCleanTol : cleanTol ≤ 1/2) (hη : 0 ≤ ηProfile)
    (hLost : lost ≤ R.cell) (hLoss : (lost:ℝ) ≤ cleanTol*R.cell)
    (hThreshold : 2*profileError*(3*(f:ℝ)) ≤ ηProfile)
    (hPay : 4*(profileError+cleanTol) ≤ ηProfile^2)
    (hDisA : Pairwise (fun x y : Copy (Fin f) I × (Q × (Fin (2*(L+1)) × T)) =>
      Disjoint (A x.1 x.2) (A y.1 y.2)))
    (hDisC : Pairwise (fun x y : Copy (Fin f) I × (Q × (Fin (2*(L+1)) × T)) =>
      Disjoint (C x.1 x.2) (C y.1 y.2)))
    (hA : ∀ b z, (A b z).card = R.cell ∧ A b z ⊆ cluster R.retained b.2.1 ∧
      UniformProfileCell profiles (cluster R.retained b.2.1) (A b z)
        (Fintype.card (Q × Fin f × T)*(3*(2*(L+1)))) profileError)
    (hC : ∀ b z, C b z ⊆ A b z ∧ (C b z).card = R.cell-lost ∧
      (A b z \ C b z).card = lost)
    (labels : Q → Finset V) (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    (hLabel : ∀ b l z, C b (l,z) ⊆ labels l) :
    RecutSamplerGeometry R profiles A C lost ηProfile := by
  unfold RecutSamplerGeometry
  intro J Z initial clean
  let _ : Nonempty J := ⟨⟨0,by omega⟩⟩
  let slots := Fintype.card (Q × Fin f × T)*(3*(2*(L+1)))
  have hSlots : slots = (3*f)*Fintype.card Z := by
    dsimp [slots,Z,J]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  have hSlotsPos : 0 < slots := by
    let _ : Nonempty (Fin f) := ⟨⟨0,hf⟩⟩
    have hsize : 0 < Fintype.card (Q × Fin f × T) := Fintype.card_pos
    exact Nat.mul_pos hsize (by omega)
  have hCopy (b : Copy (Fin f) I) :
      initial b ⊆ cluster R.retained b.2.1 ∧ (initial b).card = Fintype.card Z*R.cell := by
    constructor
    · intro x hx
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
      exact (hA b z).2.1 hz
    · change (univ.biUnion (A b)).card = _
      rw [card_biUnion (fun z _ z' _ hz => hDisA (show (b,z) ≠ (b,z') from fun he => hz (congrArg Prod.snd he)))]
      simp only [fun z => (hA b z).1,sum_const,card_univ,Nat.nsmul_eq_mul]
      rfl
  have hBaseSize (b : I) : (cluster R.retained b).card = 3*f*(Fintype.card Z*R.cell) := by
    rw [R.recut_size,show Fintype.card (Q × Fin f × T)*(3*(2*(L+1))) = slots from rfl,hSlots]
    ring
  have hSubset (b : Copy (Fin f) I) : clean b ⊆ initial b := by
    intro x hx
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨z,mem_univ _,(hC b z).1 hz⟩
  have hUniform (b : Copy (Fin f) I) := marked_walk_profiles_after_cleaning profiles
    (cluster R.retained b.2.1) (A b) (C b) slots R.cell lost profileError cleanTol ηProfile
    hProfile hCleanTol hη hSlotsPos (R.recut_size _) hLost hLoss
    (by rw [hSlots,Nat.cast_mul]; push_cast; nlinarith only
      [mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg (α := ℝ) (Fintype.card Z))])
    hPay (fun z => (hA b z).2.1) (hC b)
    (fun z z' hn => hDisC (show (b,z) ≠ (b,z') from fun he => hn (congrArg Prod.snd he))) (fun z => (hA b z).2.2)
  have hRetained (i : I) : cluster R.retained i ⊆ R.shore (R.side i) := by
    intro x hx
    have hCover := (R.label_parts (R.side i)).2.2.1
    rw [← hCover]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩)
  refine ⟨fun b => ⟨(hCopy b).2,hSubset b,?_⟩,?_,?_⟩
  · refine (hCopy b).1.trans ((hRetained b.2.1).trans ?_)
    cases R.side b.2.1
    · exact subset_union_left
    · exact subset_union_right
  · exact expanded_initial_pairs_of_base D (quotient R.pure R.retained)
      (fibrePullback (quotient R.pure R.retained) (fun b : Copy (Fin f) I => b.2.1)
        (fun b => b.2.1)) (cluster R.retained) initial (Fintype.card Z*R.cell)
      R.reg ε R.densityFloor d hε R.reg_scale R.reg_double R.density_room hBaseSize hCopy
      (fun _ _ h => h) R.pairs
  · exact cleaned_marked_walk_product_profiles profiles labels C (R.cell-lost) ηProfile
      hLabels hLabel hDisC (fun b z => (hC b z).2.1) hUniform

set_option maxHeartbeats 1200000 in
/-- Attach the reserve input geometry to the very cells in the anchored
assembly, preserving both the walk and the weighted boundary witness. -/
theorem FixedDensityRecut.enrich_anchored_recut_for_sampling
    {V I Q T X : Type*} [Fintype V] [Fintype I] [Fintype Q] [Fintype T]
    [Nonempty Q] [Nonempty T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τ α d ε θMax kMin K f
      (Fintype.card (Q × Fin f × T)) L cellMin bOther m₀)
    (start : I) (profiles : X → Finset V)
    (O : I → Fin (Fintype.card (Q × Fin f × T)) ×
      (ExpandedCycleVisit × Fin (2*(L+1))) → Finset V)
    (El labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (κ cleanTol profileError ηProfile θ γ weightError dTest : ℝ)
    (ω : V → ℝ) (mass share : ℝ)
    (hε : ε ≤ 1) (hf : 0 < f) (hProfile : 0 ≤ profileError)
    (hCleanTol : cleanTol ≤ 1/2) (hη : 0 ≤ ηProfile)
    (hThreshold : 2*profileError*(3*(f:ℝ)) ≤ ηProfile)
    (hPay : 4*(profileError+cleanTol) ≤ ηProfile^2) :
    let ready mark C lost :=
      RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*Fintype.card (Q × Fin f × T))) labels C lost ∧
      RecutAssembly G R start labels C mark lost θ γ weightError dTest ω mass share
    AnchoredRecutWithLabels (Label := Q) (Block := T) (quotient R.pure R.retained) R.side R.order start (retainedDigraph G)
      R.shore (cluster R.retained) profiles O El labels R.cell R.extra R.h κ cleanTol profileError
      (atMark := ready) →
    AnchoredRecutWithLabels (Label := Q) (Block := T) (quotient R.pure R.retained) R.side R.order start (retainedDigraph G)
      R.shore (cluster R.retained) profiles O El labels R.cell R.extra R.h κ cleanTol profileError
      (atMark := fun mark C lost => ready mark C lost ∧
        RecutSamplerGeometry R profiles (recutWalkCell O) C lost ηProfile) := by
  intro ready h
  obtain ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,C,lost,
    hA,hDisA,hIn,hCover,hDisL,hExc,hSize,hLost,hPos,hLoss,hC,hDisC,hSuper,hAssembly⟩ := h
  have hParts := hAssembly.2
  unfold RecutAssembly at hParts
  obtain ⟨growth,hGrowth,hEdit,P,hWeight,hTests,hDis,hSpan,hSides,hLabels,hLabel,adjusted,hAdjusted⟩ := hParts
  have hGeom := R.cleaned_sampler_inputs profiles (recutWalkCell O) C lost profileError cleanTol ηProfile
    hε hf hProfile hCleanTol hη hLost hLoss hThreshold hPay hDisA hDisC hA hC
    (packedRecutLabels labels) hLabels (fun b l z => hLabel l (b,z))
  exact ⟨g,tail,w,hCycle,hSide,hBip,hLoop,hSame,hNext,hReq,hRoute,C,lost,
    hA,hDisA,hIn,hCover,hDisL,hExc,hSize,hLost,hPos,hLoss,hC,hDisC,hSuper,hAssembly,hGeom⟩

/-- A sampler tolerance can be budgeted using the number of visits and
blocks. After cleaning and transfer, the product cell still has at
least half the original size per label. -/
theorem recut_initial_cell_scale (labels parts cell lost growth : ℕ)
    (η ε₀ γ : ℝ) (hLost : lost ≤ cell) (hHalf : (lost:ℝ) ≤ (cell:ℝ)/2)
    (hη : 0 ≤ η) (hScale : 2*(parts:ℝ)*η ≤ ε₀-γ) :
    ((labels*parts*cell:ℕ):ℝ)*η ≤ (ε₀-γ)*((labels*((cell-lost)+growth):ℕ):ℝ) := by
  have hSize : (cell:ℝ) ≤ 2*((cell-lost:ℕ):ℝ) := by
    rw [Nat.cast_sub hLost]
    linarith only [hHalf]
  have hSize' : (cell:ℝ) ≤ 2*(((cell-lost:ℕ):ℝ)+growth) :=
    hSize.trans (by linarith only [Nat.cast_nonneg (α := ℝ) growth])
  push_cast
  calc
    (labels:ℝ)*parts*cell*η ≤ (labels:ℝ)*parts*(2*((cell-lost:ℕ)+growth))*η := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSize' (by positivity)) hη
    _ = 2*(parts:ℝ)*η*((labels:ℝ)*((cell-lost:ℕ)+growth)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right hScale (by positivity)

/-- The three copies per interval have a common cardinal bound before
the reduced quotient is known. -/
theorem FixedDensityRecut.expanded_cluster_card_le
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀) :
    Fintype.card (Copy (Fin f) I) ≤ 3*f*K := by
  simp only [Copy,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card ExpandedCycleVisit = 3 by decide]
  calc
    f*(Fintype.card I*3) ≤ f*(K*3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ R.cluster_upper)
    _ = 3*f*K := by ring

/-- The two retained shores have the prescribed equal size, and the
recut threshold leaves at least one original shore's worth of vertices. -/
theorem FixedDensityRecut.retained_sampler_order
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hSides : ∀ b, Fintype.card (Side a b) = m₀)
    (hCut : 2*(bOther*(12*K*q*(2*(L+1)))) ≤ m₀) :
    Fintype.card (R.shore false ∪ R.shore true : Finset V) = 2*R.m ∧ m₀ ≤ 2*R.m := by
  have hCard : Fintype.card (R.shore false ∪ R.shore true : Finset V) = 2*R.m := by
    rw [Fintype.card_coe,card_union_of_disjoint R.shore_disjoint]
    rw [FixedDensityRecut.shore,R.shore_card false,FixedDensityRecut.shore,R.shore_card true]
    omega
  refine ⟨hCard,?_⟩
  have hK : R.h ≤ K := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    have hi := R.cluster_upper
    omega
  have hDel : (R.del false).card ≤ bOther*(12*K*q*(2*(L+1))) :=
    (R.deleted false).2.le.trans (by gcongr)
  have hSide : ((univ : Finset V).filter (fun x => a x = false)).card = m₀ := by
    rw [← hSides false]
    exact (Fintype.card_subtype _).symm
  have hRetain := R.shore_card false
  rw [card_sdiff_of_subset (R.deleted false).1,hSide] at hRetain
  omega

/-- A uniform lower bound on the fraction of retained vertices in each
product cell, using the upper bound from the regularity partition. -/
noncomputable def recutReserveFraction (K f L blocks : ℕ) : ℝ :=
  1/(1+((3*f*K*(2*(L+1))*blocks:ℕ):ℝ))

/-- The common reserve threshold applies to the retained type of any
recut under the fixed bound on the original reduced order. -/
theorem FixedDensityRecut.retained_reserve_sampling_scales
    {V I T : Type*} [Fintype V] [Fintype I] [Fintype T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hSides : ∀ b, Fintype.card (Side a b) = m₀)
    (hα : α ≤ 1)
    (θ μ σ η εTest γ cleanTol profileError weightError θSample εSample δ εFinal δReserve : ℝ)
    (hMargins : SampledRecutTransferMargins R θ μ σ η εTest γ cleanTol profileError weightError) :
    let support := R.shore false ∪ R.shore true
    let fraction := recutReserveFraction K f L (Fintype.card T)
    let cutoff := biSetupReserveSamplingOrder (3*f*K) (2*(L+1)) (Fintype.card T)
      fraction θSample εSample δ εFinal δReserve
    cutoff ≤ m₀ →
    0 < fraction ∧ cutoff ≤ Fintype.card support ∧
    ∀ (P : Copy (Fin f) I → Finset support) (m : ℕ)
      (_ : ∀ b, ProductRefinement (J := Fin (2*(L+1))) (K := T) (P b) m),
      Pairwise (fun b c => Disjoint (P b) (P c)) → univ.biUnion P = univ →
      fraction*(Fintype.card support:ℝ) ≤ m := by
  intro support fraction cutoff hCutoff
  let deletedBound := bOther*(12*K*q*(2*(L+1)))
  have hK : 1 ≤ K := (Nat.succ_le_of_lt R.h_pos).trans (by
    have hc := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hc
    have hi := R.cluster_upper
    omega)
  have hBudget : ((K*(deletedBound+6*q*(2*(L+1))):ℕ):ℝ) ≤ α*m₀/4 := by
    exact hMargins.2.2.2.2.2.1
  have hBound : deletedBound ≤ K*(deletedBound+6*q*(2*(L+1))) := by
    calc
      _ ≤ deletedBound+6*q*(2*(L+1)) := Nat.le_add_right _ _
      _ = 1*(deletedBound+6*q*(2*(L+1))) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  have hCut : 2*deletedBound ≤ m₀ := by
    have hh : (deletedBound:ℝ) ≤ α*m₀/4 := (Nat.cast_le.mpr hBound).trans hBudget
    have hhα := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) m₀)
    have hh' : (2:ℝ)*deletedBound ≤ m₀ := by
      linarith only [hh,hhα,Nat.cast_nonneg (α := ℝ) m₀]
    exact_mod_cast hh'
  obtain ⟨hCard,hOrder⟩ := R.retained_sampler_order hSides hCut
  have hFraction : 0 < fraction := by
    dsimp only [fraction,recutReserveFraction]
    positivity
  refine ⟨hFraction,hCutoff.trans ?_,?_⟩
  · change m₀ ≤ Fintype.card (R.shore false ∪ R.shore true : Finset V)
    rw [hCard]
    exact hOrder
  · intro P m F hDis hSpan
    have hMember (x : support) : ∃ b, x ∈ P b := by
      have hx := hSpan.symm ▸ (mem_univ x : x ∈ (univ : Finset support))
      obtain ⟨b,_,hxb⟩ := mem_biUnion.mp hx
      exact ⟨b,hxb⟩
    let _ : DecidableEq support := Classical.decEq _
    have hCover : univ.biUnion P = univ := by
      ext x
      obtain ⟨b,hxb⟩ := hMember x
      exact ⟨fun _ => mem_univ _,fun _ => mem_biUnion.mpr ⟨b,mem_univ _,hxb⟩⟩
    apply spanning_product_cell_scale P m F hDis hCover
    simp only [Fintype.card_fin]
    have hCells : Fintype.card (Copy (Fin f) I)*(2*(L+1))*Fintype.card T ≤
        3*f*K*(2*(L+1))*Fintype.card T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ R.expanded_cluster_card_le)
    dsimp only [fraction,recutReserveFraction]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr
      ((Nat.cast_le.mpr hCells).trans (le_add_of_nonneg_left zero_le_one))

/-- Choose the two errors in the cleaned profile estimates before sampling any cell. -/
theorem exists_recut_profile_error_caps (f : ℕ) (ηProfile : ℝ) (hf : 0 < f) (hη : 0 < ηProfile) :
    ∃ profileMax cleanMax : ℝ, 0 < profileMax ∧ 0 < cleanMax ∧
      ∀ profileError cleanTol : ℝ, profileError ≤ profileMax → cleanTol ≤ cleanMax →
        cleanTol ≤ 1/2 ∧ 2*profileError*(3*(f:ℝ)) ≤ ηProfile ∧
        4*(profileError+cleanTol) ≤ ηProfile^2 := by
  have hfR : (0:ℝ) < f := by exact_mod_cast hf
  let profileMax := min (ηProfile/(6*f)) (ηProfile^2/8)
  let cleanMax := min (1/2:ℝ) (ηProfile^2/8)
  refine ⟨profileMax,cleanMax,lt_min (by positivity) (by positivity),
    lt_min (by norm_num) (by positivity),?_⟩
  intro profileError cleanTol hProfile hClean
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 6*f)).mp
    (hProfile.trans (min_le_left (ηProfile/(6*f)) _))
  have h₂ := hProfile.trans (min_le_right (ηProfile/(6*f)) (ηProfile^2/8))
  have h₃ := hClean.trans (min_le_right (1/2:ℝ) (ηProfile^2/8))
  exact ⟨hClean.trans (min_le_left _ _),by nlinarith only [h₁],by linarith only [h₂,h₃]⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
