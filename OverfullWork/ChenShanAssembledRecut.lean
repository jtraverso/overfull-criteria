module

public import OverfullWork.ChenShanUniformSampledRecut
public import OverfullWork.ChenShanTransferBatchAssembly
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedClusterQuotient DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u

private theorem profileCount_retained_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (x : V) :
    profileCount S (outProfile (retainedDigraph G) x) = ((S.filter (G.Adj x)).card:ℝ) := by
  unfold profileCount
  congr 2
  ext y
  constructor
  · intro hy
    exact mem_filter.mpr ⟨(mem_inter.mp hy).1,(mem_filter.mp (mem_inter.mp hy).2).2⟩
  · intro hy
    exact mem_inter.mpr ⟨(mem_filter.mp hy).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩⟩

/-- Collect the fine labels belonging to one label of the spanning
refinement, over both shores and all intervals and blocks. -/
noncomputable def packedRecutLabels {V Labels T : Type*} [Fintype Labels] [Fintype T] {f : ℕ}
    (labels : Bool → Fin (Fintype.card (Labels × Fin f × T)) → Finset V) (l : Labels) : Finset V :=
  (univ : Finset (T × (Fin f × Bool))).biUnion
    (fun j => labels j.2.2 (recutLabelIndex Labels T f (l,j.2.1,j.1)))

/-- The cells of a fine label still cover that label, with each piece
recorded at its final cluster and visit. -/
theorem recut_fine_label_cover
    {V I Q J T : Type*} [Fintype I] [Fintype Q] [Fintype J] [Fintype T] {f : ℕ}
    (side : I → Bool)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (C : Q → Copy (Fin f) I × (J × T) → Finset V) (support : Finset V)
    (hLabels : Pairwise (fun i j : Bool × Fin (Fintype.card (Q × Fin f × T)) =>
      Disjoint (labels i.1 i.2) (labels j.1 j.2)))
    (hSupport : ∀ bit i, labels bit i ⊆ support)
    (hSub : ∀ l b j t, C l (b,(j,t)) ⊆
      labels (side b.2.1) (recutLabelIndex Q T f (l,b.1,t)))
    (hSpan : (univ : Finset (Copy (Fin f) I)).biUnion (fun b =>
      (univ : Finset (J × T)).biUnion (fun z => labelledCell C (b,z))) = support)
    (bit : Bool) (l : Q) (w : Fin f) (t : T) :
    (univ.filter (fun b : Copy (Fin f) I => b.1 = w ∧ side b.2.1 = bit)).biUnion
        (fun b => univ.biUnion fun j => C l (b,(j,t))) =
      labels bit (recutLabelIndex Q T f (l,w,t)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    obtain ⟨hw,hbit⟩ := (mem_filter.mp hb).2
    simpa only [hw,hbit] using hSub l b j t hj
  · intro hx
    have hs := hSupport bit _ hx
    rw [← hSpan] at hs
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hs
    obtain ⟨⟨j,t'⟩,_,hz⟩ := mem_biUnion.mp hb
    obtain ⟨l',_,hC⟩ := mem_biUnion.mp hz
    have he : (side b.2.1,recutLabelIndex Q T f (l',b.1,t')) =
        (bit,recutLabelIndex Q T f (l,w,t)) := by
      by_contra hne
      exact disjoint_left.mp (hLabels hne) (hSub l' b j t' hC) hx
    have hbit := congrArg Prod.fst he
    have htag := (recutLabelIndex Q T f).injective (congrArg Prod.snd he)
    obtain ⟨rfl,hrest⟩ := Prod.mk.inj htag
    obtain ⟨hw,rfl⟩ := Prod.mk.inj hrest
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hw,hbit⟩,
      mem_biUnion.mpr ⟨j,mem_univ _,hC⟩⟩

/-- The final cells decompose into pieces which recover each original
fine label by reuniting the pieces within its shore and interval. -/
def RecutPaletteCells
    {V I Q J T : Type*} [Fintype I] [Fintype Q] [Fintype J] [Fintype T] {f : ℕ}
    (side : I → Bool)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (cells : Copy (Fin f) I → J × T → Finset V) : Prop :=
  ∃ C : Q → Copy (Fin f) I × (J × T) → Finset V,
    (∀ b z, cells b z = labelledCell C (b,z)) ∧
    ∀ bit l w t,
      (univ.filter (fun b : Copy (Fin f) I => b.1 = w ∧ side b.2.1 = bit)).biUnion
          (fun b => univ.biUnion fun j => C l (b,(j,t))) =
        labels bit (recutLabelIndex Q T f (l,w,t))

/-- The final weighted partition with its degree tests, labelled
cells, and common refinement of visits and blocks. -/
def RecutAssembly
    {V I Labels T : Type*} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (start : I) (labels : Bool → Fin (Fintype.card (Labels × Fin f × T)) → Finset V)
    (C : Copy (Fin f) I → Labels × (Fin (2*(L+1)) × T) → Finset V)
    (mark : Copy (Fin f) I → Fin (2*(L+1))) (lost : ℕ)
    (θ γ weightError dTest : ℝ) (ω : V → ℝ) (mass share : ℝ) : Prop :=
  let q := Fintype.card (Labels × Fin f × T)
  let visits := 2*(L+1)
  let congestion := ⌈3/(ν/4)⌉₊
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let support := R.shore false ∪ R.shore true
  ∃ growth : ℕ, R.m/(3*R.h*q) = visits*((R.cell-lost)+growth) ∧
  let startCap := ⌈4*((3*R.h*(visits*growth):ℕ):ℝ)/((α/2-θ)*R.h)⌉₊+1
  let cap := 3*congestion*(congestion+3)*(visits*growth)+1+startCap+2*(visits*growth)
  let O (l : Labels) (p : Copy (Fin f) I × (Fin visits × T)) := C p.1 (l,p.2.1,p.2.2)
  let loss (b : Copy (Fin f) I) (z : Fin visits × T) :=
    cap + if z.1 = mark b then visits*growth+cap else 0
  ((visits+2:ℕ):ℝ)*growth+2*cap ≤ γ*(((R.cell-lost:ℕ):ℝ)+growth) ∧
  ∃ P : Labels → Copy (Fin f) I × T → Finset V,
    let final j := univ.biUnion (fun t => labelledCell P (j,t))
    let clean j := univ.biUnion (fun p : Fin visits × T => labelledCell O (j,p))
    let boundary := (univ : Finset (Fin f)).biUnion (fun w => final (w,start,.forward))
    (∑ x ∈ boundary, ω x) ≤ share+weightError*mass ∧
    (∀ x ∈ coarseAdded clean final, ∀ b c z, x ∈ final b → required s (finRotate f) start b c →
      ∀ l, ⌈dTest*((R.cell-lost)+growth)+loss c z⌉₊ ≤ ((O l (c,z)).filter (G.Adj x)).card) ∧
    Pairwise (fun b c => Disjoint (final b) (final c)) ∧ univ.biUnion final = support ∧
    (∀ b x, x ∈ final b → a x = R.side b.2.1) ∧
    Pairwise (fun l l' => Disjoint (packedRecutLabels labels l) (packedRecutLabels labels l')) ∧
    (∀ l i, O l i ⊆ packedRecutLabels labels l) ∧
    ∃ adjusted : Labels → Copy (Fin f) I × (Fin visits × T) → Finset V,
      (∀ bit l w t,
        (univ.filter (fun b : Copy (Fin f) I => b.1 = w ∧ R.side b.2.1 = bit)).biUnion
            (fun b => univ.biUnion fun j => adjusted l (b,(j,t))) =
          labels bit (recutLabelIndex Labels T f (l,w,t))) ∧
      (∀ l b z, adjusted l (b,z) ⊆ packedRecutLabels labels l) ∧
      (∀ l b z, (O l (b,z) \ adjusted l (b,z)).card ≤ loss b z) ∧
    ∃ F : ∀ b, ProductRefinement (J := Fin visits) (K := T) (final b)
        (∑ _ : Labels, ((R.cell-lost)+growth)),
      (∀ b z, (F b).cells z = labelledCell adjusted (b,z)) ∧
      (∀ b j, j ≠ mark b → (F b).row j ⊆ clean b)

set_option maxHeartbeats 1400000 in
/-- Assemble the physical batches of the cleaned recut on its retained
support. The departure weights are charged to disjoint sets of original
vertices, so the final forward boundary obeys one global weight bound. -/
theorem FixedDensityRecut.assemble_cleaned_batches
    {V Labels T : Type*} {I : Type u} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (start : I) (hν : 0 < ν) (lost : ℕ)
    (θ μ σ η εTest γ cleanTol profileError weightError ηMax γMax tol dTest : ℝ) (Nnum : ℕ)
    (hMargins : SampledRecutTransferMargins R θ μ σ η εTest γ cleanTol profileError weightError)
    (hdTest : 0 ≤ dTest) (hdTestUpper : dTest ≤ μ/4) (hWeight : 0 ≤ weightError)
    (hLost : lost ≤ R.cell) (hLoss : (lost:ℝ) ≤ cleanTol*R.cell) :
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    let congestion := ⌈3/(ν/4)⌉₊
    let s := R.order.permCongr (finRotate (Fintype.card I))
    let support := R.shore false ∪ R.shore true
    RoutedTransferScales (Fintype.card Labels) f (Fintype.card (Fin visits × T))
      congestion (congestion+3) visits 1 (α/2-θ) μ σ ηMax γMax weightError η εTest γ tol Nnum →
    ∀ (labels : Bool → Fin q → Finset V)
      (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
      (mark : Copy (Fin f) I → Fin visits) (ω : V → ℝ) (mass share : ℝ),
      (∀ x, 0 ≤ ω x) → (∑ x ∈ support, ω x) ≤ mass →
      (∑ x ∈ cluster R.retained start, ω x) ≤ share →
      (∀ bit, univ.biUnion (labels bit) = R.shore bit) →
      Pairwise (fun i j : Bool × Fin q => Disjoint (labels i.1 i.2) (labels j.1 j.2)) →
      Pairwise (fun x y : Copy (Fin f) I × (Labels × (Fin visits × T)) =>
        Disjoint (C x.1 x.2) (C y.1 y.2)) →
      (∀ b z, C b z ⊆ cluster R.retained b.2.1) →
      (∀ b z, (C b z).card = R.cell-lost) →
      RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*q)) labels C lost →
      RecutInsertionPlacements (retainedDigraph G) R.side s labels C θ μ (α/2) R.h →
      RecutAssembly G R start labels C mark lost θ γ weightError dTest ω mass share := by
  intro q visits congestion s support hScales labels C mark ω mass share hω hMass hShare
    hLabelCover hLabelDis hDis hSub hSize hPools hPlacement
  obtain ⟨hr,_,_,_,_,_,hReg,hDensity,hMargins⟩ := hMargins
  obtain ⟨_,_,hε,hεσ,hεOne,hErr,hSlice,hMargin,hBudget,hγ,_,hγOne,hγSmall,_,_,_,_⟩ := hScales
  obtain ⟨growth,hTarget,hBatches⟩ :=
    R.physical_routed_batches hν hr θ μ lost labels C hPools hPlacement hDis hSize
  obtain ⟨hCosts,hSlices⟩ := hMargins lost growth hLost hLoss hTarget
  let m := R.cell-lost
  let startCap := ⌈4*((3*R.h*(visits*growth):ℕ):ℝ)/((α/2-θ)*R.h)⌉₊+1
  let cap := 3*congestion*(congestion+3)*(visits*growth)+1+startCap+2*(visits*growth)
  obtain ⟨hm,hEnough,hRatio,hEdit,hRound,_,hGrow,hQuota⟩ := hCosts
  have hNonempty (bit : Bool) : Nonempty (Side R.side bit) :=
    Fintype.card_pos_iff.mp (by rw [R.side_card]; exact R.h_pos)
  let avoid (bit : Bool) := Classical.choice (hNonempty bit)
  let base : (Σ bit, Side R.side bit) ≃ I := {
    toFun i := i.2.val
    invFun j := ⟨R.side j,⟨j,rfl⟩⟩
    left_inv := by rintro ⟨bit,j,hj⟩; subst bit; rfl
    right_inv := fun _ => rfl }
  let X (e : Fin f × Bool) := Side R.side e.2 × Fin 3
  let index : (Σ e, X e) ≃ Copy (Fin f) I := transferBatchesEquiv base
  let coarseLabel (l : Labels) (t : T) (e : Fin f × Bool) :=
    labels e.2 (recutLabelIndex Labels T f (l,e.1,t))
  let old (l : Labels) (t : T) (e : Fin f × Bool) : X e → Finset V :=
    cleanBatchCells (p := R.side) (bit := e.2) C l e.1 t
  let O (l : Labels) (p : Copy (Fin f) I × (Fin visits × T)) := C p.1 (l,p.2.1,p.2.2)
  let loss (b : Copy (Fin f) I) (z : Fin visits × T) :=
    cap + if z.1 = mark b then visits*growth+cap else 0
  have hIndex (e : Fin f × Bool) (i : X e) :
      index ⟨e,i⟩ = (e.1,i.1.val,ofTransferIndex i.2) := rfl
  have hOld (l t e i) : old l t e i = univ.biUnion (fun j => O l (index ⟨e,i⟩,(j,t))) := rfl
  have hLocal (l : Labels) (t : T) (e : Fin f × Bool) :
      ∃ B : X e → Finset V,
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧ univ.biUnion B = coarseLabel l t e ∧
        (∀ i, old l t e i ⊆ B i) ∧
        (∀ i, i.2 ≠ 0 → B i = old l t e i) ∧
        (∀ i x, x ∈ B i \ old l t e i →
          ∀ b z, required s (finRotate f) start (index ⟨e,i⟩) b →
            ∀ l', ⌈dTest*(m+growth)+loss b z⌉₊ ≤ ((O l' (b,z)).filter (G.Adj x)).card) ∧
        Nonempty (CertifiedTransferBatch.{u} G B (fun i => index ⟨e,i⟩)
          (fun p : Labels × (Copy (Fin f) I × (Fin visits × T)) => O p.1 p.2)
          (fun b p => required s (finRotate f) start b p.2.1)
          (fun p => ⌈dTest*(m+growth)+loss p.2.1 p.2.2⌉₊)
          (visits*(m+growth)) cap (univ.biUnion (fun i => old l t e (i,0))) ω (4*(cap:ℝ)/(visits*m))) := by
    have hBatch := hBatches e.2 l e.1 t (avoid e.2)
    obtain ⟨hPool,hBatch⟩ := hBatch
    dsimp only at hBatch
    rw [hPool] at hBatch
    obtain ⟨B,added,hDisB,hCoverB,hBefore,hCard,_,_,hRoutes,hTest⟩ := hBatch
    refine ⟨B,hDisB,hCoverB,hBefore,?_,?_,?_⟩
    · intro i hi
      apply subset_antisymm _ (hBefore i)
      intro x hx
      by_contra hn
      exact hi (hTest i x (mem_sdiff.mpr ⟨hx,hn⟩)).1
    · intro i x hx b z hReq l'
      obtain ⟨hZero,hTest⟩ := hTest i x hx
      have hParent := required_base s (finRotate f) start (index ⟨e,i⟩) b hReq
      rw [hIndex] at hParent
      change (match ofTransferIndex i.2 with
        | .forward => _ | .betweenPredecessors => _ | .betweenSuccessors => _) at hParent
      rw [hZero] at hParent
      have hLow := hTest b (l',z.1,z.2) hParent
      rw [profileCount_retained_eq G] at hLow
      have hZ : loss b z ≤ visits*growth+2*cap := by dsimp [loss]; split_ifs <;> omega
      change (((visits*growth+2*cap:ℕ):ℝ)+1) ≤ (μ/2)*m at hQuota
      have hLoss₀ : (loss b z:ℝ)+1 ≤ (μ/2)*m := by
        exact (add_le_add (Nat.cast_le.mpr hZ) le_rfl).trans hQuota
      have hM : (m+growth:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hGrow
      have hPay := mul_le_mul_of_nonneg_left hM hdTest
      have hPay' := mul_le_mul_of_nonneg_right hdTestUpper (show 0 ≤ (2:ℝ)*m by positivity)
      rw [hSize] at hLow
      change μ*(m:ℝ) ≤ (((O l' (b,z)).filter (G.Adj x)).card:ℝ) at hLow
      apply Nat.ceil_le.mpr
      show dTest*(m+growth)+(loss b z:ℝ) ≤ _
      linarith only [hLow,hPay,hPay',hLoss₀]
    · exact R.certify_cleaned_physical_routes G e.2 start e.1 l t m growth startCap cap added
        dTest η εTest μ σ γ hdTest hε hεOne (by
          exact hε.le.trans hεσ)
        hErr hSlice hdTestUpper hMargin hReg hDensity hm hγ.le hγOne hγSmall hRound hBudget
        C mark B ω hω hSub hSize hDis (fun i => (hSlices i).1) (fun i => (hSlices i).2)
        hEdit hEnough hRoutes le_rfl hDisB hBefore hCard
  let batch (l : Labels) (t : T) (e : Fin f × Bool) := (hLocal l t e).choose
  have hBatch (l : Labels) (t : T) (e : Fin f × Bool) := (hLocal l t e).choose_spec
  let packed := packedRecutLabels labels
  let B (l : Labels) (p : Copy (Fin f) I × T) := batch l p.2 (index.symm p.1).1 (index.symm p.1).2
  let sources (l : Labels) (t : T) (e : Fin f × Bool) :=
    (univ : Finset (Side R.side e.2)).biUnion (fun i => old l t e (i,0))
  have hBAt (l t e i) : B l (index ⟨e,i⟩,t) = batch l t e i := by
    exact congrArg (fun p : Σ e, X e => batch l t p.1 p.2) (index.symm_apply_apply ⟨e,i⟩)
  have hFineDis {l l' : Labels} {t t' : T} {e e' : Fin f × Bool}
      (hne : (l,t,e) ≠ (l',t',e')) : Disjoint (coarseLabel l t e) (coarseLabel l' t' e') := by
    apply hLabelDis (i := (e.2,recutLabelIndex Labels T f (l,e.1,t)))
      (j := (e'.2,recutLabelIndex Labels T f (l',e'.1,t')))
    intro he
    have hb := congrArg Prod.fst he
    have hlwt := (recutLabelIndex Labels T f).injective (congrArg Prod.snd he)
    exact hne (Prod.ext (congrArg (fun x : Labels × Fin f × T => x.1) hlwt)
      (Prod.ext (congrArg (fun x : Labels × Fin f × T => x.2.2) hlwt)
        (Prod.ext (congrArg (fun x : Labels × Fin f × T => x.2.1) hlwt) hb)))
  have hPacked : Pairwise (fun l l' => Disjoint (packed l) (packed l')) := by
    intro l l' hl
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨t,e⟩,_,ht⟩ := mem_biUnion.mp hx
    obtain ⟨⟨t',e'⟩,_,ht'⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hFineDis (fun h => hl (congrArg Prod.fst h))) ht ht'
  have hSupport : univ.biUnion packed = support := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hx
      obtain ⟨⟨t,w,bit⟩,_,ht⟩ := mem_biUnion.mp hl
      have hb : x ∈ R.shore bit := by
        rw [← hLabelCover]
        exact mem_biUnion.mpr ⟨_,mem_univ _,ht⟩
      cases bit
      · exact mem_union_left _ hb
      · exact mem_union_right _ hb
    · intro hx
      obtain ⟨bit,hb⟩ : ∃ bit, x ∈ R.shore bit :=
        (mem_union.mp hx).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      rw [← hLabelCover] at hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      obtain ⟨⟨l,w,t⟩,rfl⟩ := (recutLabelIndex Labels T f).surjective j
      exact mem_biUnion.mpr ⟨l,mem_univ _,mem_biUnion.mpr ⟨(t,w,bit),mem_univ _,hj⟩⟩
  have hLocalSub (l t e i) : batch l t e i ⊆ coarseLabel l t e :=
    (subset_biUnion_of_mem _ (mem_univ i)).trans_eq (hBatch l t e).2.1
  have hBDis (l : Labels) : Pairwise (fun i j => Disjoint (B l i) (B l j)) := by
    rintro ⟨b,t⟩ ⟨b',t'⟩ hne
    obtain ⟨⟨e,i⟩,rfl⟩ := index.surjective b
    obtain ⟨⟨e',i'⟩,rfl⟩ := index.surjective b'
    rw [hBAt,hBAt]
    by_cases ht : t = t'
    · subst t'
      by_cases he : e = e'
      · subst e'
        apply (hBatch l t e).1
        intro hh
        cases hh
        exact hne rfl
      · exact (hFineDis (fun h => he (congrArg (fun j : Labels × T × (Fin f × Bool) => j.2.2) h))).mono
          (hLocalSub l t e i) (hLocalSub l t e' i')
    · exact (hFineDis (fun h => ht (congrArg (fun j : Labels × T × (Fin f × Bool) => j.2.1) h))).mono
        (hLocalSub l t e i) (hLocalSub l t' e' i')
  have hBCover (l : Labels) : univ.biUnion (B l) = packed l := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨b,t⟩,_,hb⟩ := mem_biUnion.mp hx
      obtain ⟨⟨e,i⟩,rfl⟩ := index.surjective b
      rw [hBAt] at hb
      exact mem_biUnion.mpr ⟨(t,e),mem_univ _,hLocalSub l t e i hb⟩
    · intro hx
      obtain ⟨⟨t,e⟩,_,hb⟩ := mem_biUnion.mp hx
      change x ∈ coarseLabel l t e at hb
      rw [← (hBatch l t e).2.1] at hb
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨(index ⟨e,i⟩,t),mem_univ _,(hBAt l t e i).symm ▸ hi⟩
  have hSourceSub (l t e) : sources l t e ⊆ coarseLabel l t e := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hLocalSub l t e (i,0) ((hBatch l t e).2.2.1 (i,0) hi)
  have hSources (l : Labels) (t : T) : Pairwise (fun e e' => Disjoint (sources l t e) (sources l t e')) := by
    intro e e' he
    exact (hFineDis (fun h => he (congrArg (fun j : Labels × T × (Fin f × Bool) => j.2.2) h))).mono
      (hSourceSub l t e) (hSourceSub l t e')
  have hCertified (l : Labels) (t : T) (e : Fin f × Bool) :
      Nonempty (CertifiedTransferBatch.{u} G (fun i => B l (index ⟨e,i⟩,t)) (fun i => index ⟨e,i⟩)
        (fun p : Labels × (Copy (Fin f) I × (Fin visits × T)) => O p.1 p.2)
        (fun b p => required s (finRotate f) start b p.2.1)
        (fun p => ⌈dTest*(m+growth)+loss p.2.1 p.2.2⌉₊)
        (visits*(m+growth)) cap (sources l t e) ω (4*(cap:ℝ)/(visits*m))) := by
    simpa only [hBAt] using (hBatch l t e).2.2.2.2.2
  have hInitial (l : Labels) (b : Copy (Fin f) I) (t : T) :
      univ.biUnion (fun j => O l (b,(j,t))) ⊆ B l (b,t) := by
    obtain ⟨⟨e,i⟩,rfl⟩ := index.surjective b
    rw [hBAt,← hOld]
    exact (hBatch l t e).2.2.1 i
  have hODis (l : Labels) : Pairwise (fun i j => Disjoint (O l i) (O l j)) := by
    intro i j hn
    exact hDis (i := (i.1,(l,i.2.1,i.2.2))) (j := (j.1,(l,j.2.1,j.2.2))) (fun he => hn
      (congrArg (fun p : Copy (Fin f) I × (Labels × (Fin visits × T)) => (p.1,p.2.2)) he))
  obtain ⟨P,hLocalFinal,hBoundary,hTestFinal,hFinalDis,hFinalCover,adjusted,hAdjCover,hAdjSub,hAdjLoss,F,hCells,hRows⟩ :=
    exists_spanning_refinement_of_certified_batches G packed hPacked hSupport O B mark
      (fun _ => m) (fun _ => growth) (fun _ _ => cap)
      hODis (fun l i => hSize _ _)
      hBCover hInitial hBDis γ μ dTest hγ.le hγOne hγSmall (fun _ => hRound)
      (fun _ _ => by simpa only [Fintype.card_fin] using hEdit)
      (required s (finRotate f) start) index sources ω hSources
      (fun l t e => by simpa only [Fintype.card_fin] using hCertified l t e)
      (fun l b t x hx c z hr j => by
        obtain ⟨⟨e,i⟩,rfl⟩ := index.surjective b
        change x ∈ B l (index ⟨e,i⟩,t) \
          univ.biUnion (fun j => O l (index ⟨e,i⟩,(j,t))) at hx
        rw [hBAt,← hOld] at hx
        simpa only [Fintype.card_fin] using (hBatch l t e).2.2.2.2.1 i x hx c z hr j)
  let final (b : Copy (Fin f) I) := univ.biUnion (fun t => labelledCell P (b,t))
  let bound := (univ : Finset (Fin f)).image (fun w => (w,start,ExpandedCycleVisit.forward))
  have hBdryOld (l b t) (hb : b ∈ bound) : B l (b,t) ⊆ cluster R.retained start := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    let e : Fin f × Bool := (w,R.side start)
    let i : X e := (⟨start,rfl⟩,2)
    have hEq : index ⟨e,i⟩ = (w,start,.forward) := rfl
    have hi : i.2 ≠ 0 := by change (2:Fin 3) ≠ 0; decide
    have hOldB : batch l t e i = old l t e i := (hBatch l t e).2.2.2.1 i hi
    rw [← hEq,hBAt,hOldB]
    intro x hx
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact hSub _ _ hv
  have hSrcAll (l t) : univ.biUnion (sources l t) ⊆ support := by
    intro x hx
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hx
    rw [← hSupport]
    exact mem_biUnion.mpr ⟨l,mem_univ _,mem_biUnion.mpr ⟨(t,e),mem_univ _,hSourceSub l t e he⟩⟩
  have hSepSources : Pairwise (fun p p' : Labels × T =>
      Disjoint (univ.biUnion (sources p.1 p.2)) (univ.biUnion (sources p'.1 p'.2))) := by
    intro p p' hp
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hx
    obtain ⟨e',_,he'⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hFineDis (fun h => hp
      (congrArg (fun j : Labels × T × (Fin f × Bool) => (j.1,j.2.1)) h)))
      (hSourceSub p.1 p.2 e he) (hSourceSub p'.1 p'.2 e' he')
  have hWeightFinal := hBoundary bound (cluster R.retained start) support mass share weightError
    hω hWeight hBdryOld hSrcAll hSepSources hMass hShare
    (fun _ _ => by simpa only [Fintype.card_fin] using hRatio)
  have hBoundaryEq : bound.biUnion final =
      (univ : Finset (Fin f)).biUnion (fun w => final (w,start,.forward)) := by
    ext x
    simp only [bound,mem_biUnion,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨_,⟨w,rfl⟩,hw⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨_,⟨w,rfl⟩,hw⟩⟩
  change (∑ x ∈ bound.biUnion final, ω x) ≤ _ at hWeightFinal
  rw [hBoundaryEq] at hWeightFinal
  have hOSub (l : Labels) (i : Copy (Fin f) I × (Fin visits × T)) : O l i ⊆ packed l := by
    intro x hx
    rw [← hBCover]
    exact mem_biUnion.mpr ⟨(i.1,i.2.2),mem_univ _,
      hInitial l i.1 i.2.2 (mem_biUnion.mpr ⟨i.2.1,mem_univ _,hx⟩)⟩
  have hFineSub (l : Labels) (b : Copy (Fin f) I) (t : T) :
      P l (b,t) ⊆ labels (R.side b.2.1) (recutLabelIndex Labels T f (l,b.1,t)) := by
    intro x hx
    obtain ⟨⟨e,i⟩,rfl⟩ := index.surjective b
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hLocalFinal l t e i hx)
    rw [hBAt] at hj
    rw [hIndex]
    change x ∈ labels (R.side i.1.val) (recutLabelIndex Labels T f (l,e.1,t))
    rw [i.1.property]
    exact hLocalSub l t e j hj
  refine ⟨growth,hTarget,hEdit,P,hWeightFinal,?_,hFinalDis,hFinalCover,?_,hPacked,hOSub,
    adjusted,?_,fun l b z => hAdjSub l (b,z),?_,F,hCells,hRows⟩
  · simpa only [Fintype.card_fin,m,Nat.cast_sub hLost] using hTestFinal
  · intro b x hx
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
    have hx' : x ∈ R.shore (R.side b.2.1) := by
      rw [← hLabelCover]
      exact mem_biUnion.mpr ⟨_,mem_univ _,hFineSub l b t hl⟩
    exact (mem_filter.mp (mem_sdiff.mp hx').1).2
  · apply recut_fine_label_cover R.side labels adjusted support hLabelDis
    · intro bit i x hx
      have hx' : x ∈ R.shore bit := hLabelCover bit ▸ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
      cases bit
      · exact mem_union_left _ hx'
      · exact mem_union_right _ hx'
    · intro l b j t
      exact (subset_biUnion_of_mem _ (mem_univ j)).trans
        ((hAdjCover l b t).le.trans (hFineSub l b t))
    · simpa only [← hCells,(F _).cover] using hFinalCover
  · simpa only [Fintype.card_fin] using hAdjLoss

end OverfullWork.ChenShan.ExpandedCycleVisit
