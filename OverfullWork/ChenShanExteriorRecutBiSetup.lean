module

public import OverfullWork.ChenShanRecutBiSetup
public import OverfullWork.ChenShanBiSetupPaletteInputs
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedClusterQuotient
  DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

universe u v

/-- Group physical fine labels by consecutive intervals of the
expanded cycle. Each coarse group has the same number of labels. -/
theorem exists_canonical_recut_palette_groups
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (f : ℕ) (hf : 0 < f) (hSeven : 7 ∣ f) :
    let q := Fintype.card (Labels × Fin f × T)
    ∃ group : Fin q → Fin 7, Function.Surjective group ∧
      (∀ g, recutPaletteProportion group (.inr g) = 1/7) ∧
      ∀ l w t, (group (recutLabelIndex Labels T f (l,w,t))).val = w.val/(f/7) := by
  intro q
  have hWidth : 7*(f/7) = f := Nat.mul_div_cancel' hSeven
  have hPos : 0 < f/7 := by omega
  let _ : Nonempty (Fin (f/7)) := ⟨⟨0,hPos⟩⟩
  let index : Fin f ≃ Fin 7 × Fin (f/7) := (finCongr hWidth.symm).trans finProdFinEquiv.symm
  let reorder : (Labels × Fin f × T) ≃ Fin 7 × (Labels × Fin (f/7) × T) :=
    ⟨fun x => ((index x.2.1).1,x.1,(index x.2.1).2,x.2.2),
     fun x => (x.2.1,index.symm (x.1,x.2.2.1),x.2.2.2),
     by rintro ⟨l,w,t⟩; simp, by rintro ⟨i,l,w,t⟩; simp⟩
  let e := (recutLabelIndex Labels T f).symm.trans reorder
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  obtain ⟨hSurj,_,hProp⟩ := recut_palette_groups_of_equiv hq e
  refine ⟨fun l => (e l).1,hSurj,hProp,?_⟩
  intro l w t
  change ((reorder ((recutLabelIndex Labels T f).symm
    (recutLabelIndex Labels T f (l,w,t)))).1).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Recover the sampled fine and coarse blocks from the final cells
of the bi-setup, with the same grouping as in the palette sampler. -/
theorem RecutPaletteCells.sampled_blocks
    {W V I Q J T G : Type*} [Fintype I] [Fintype Q] [Fintype J] [Fintype T] {f : ℕ}
    {side : I → Bool} {labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset W}
    {cells : Copy (Fin f) I → J × T → Finset W}
    (hCells : RecutPaletteCells side labels cells)
    (emb : W ↪ V) (hostLabels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (group : Fin (Fintype.card (Q × Fin f × T)) → G)
    (blocks : Fin (Fintype.card (Q × Fin f × T)) ⊕ G → Finset V)
    (hMap : ∀ bit l, (labels bit l).map emb = hostLabels bit l)
    (hBlocks : ∀ b, blocks b = match b with
      | .inl l => hostLabels false l ∪ hostLabels true l
      | .inr g => (univ.filter (fun l => group l = g)).biUnion
          (fun l => hostLabels false l ∪ hostLabels true l)) :
    ∃ C : Q → Copy (Fin f) I × (J × T) → Finset W,
      (∀ b z, cells b z = labelledCell C (b,z)) ∧
      let shoreBlock (bit : Bool) (l : Fin (Fintype.card (Q × Fin f × T))) :=
        let tag := (recutLabelIndex Q T f).symm l
        ((univ.filter (fun b : Copy (Fin f) I => b.1 = tag.2.1 ∧ side b.2.1 = bit)).biUnion
          (fun b => univ.biUnion fun j => C tag.1 (b,(j,tag.2.2)))).map emb
      ∀ b, blocks b = match b with
        | .inl l => shoreBlock false l ∪ shoreBlock true l
        | .inr g => (univ.filter (fun l => group l = g)).biUnion
            (fun l => shoreBlock false l ∪ shoreBlock true l) := by
  obtain ⟨C,hRefinement,hCover⟩ := hCells
  refine ⟨C,hRefinement,?_⟩
  intro shoreBlock b
  have hShore (bit : Bool) (l : Fin (Fintype.card (Q × Fin f × T))) :
      shoreBlock bit l = hostLabels bit l := by
    obtain ⟨⟨q,w,t⟩,rfl⟩ := (recutLabelIndex Q T f).surjective l
    simp only [shoreBlock,Equiv.symm_apply_apply,hCover,hMap]
  simpa only [hShore] using hBlocks b

/-- The BST conclusion using exactly the large families and the active
special rows charged in the sampled exterior weight. -/
def ExteriorRecutBiSetup
    {W V I Q : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype Q] [Fintype T]
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    {H : SimpleGraph V} {emb : W ↪ V}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Q × Fin f × T)) L cellMin bOther m₀)
    (N : MultiGraph V) (special low : Finset V) (start : I)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset W)
    (θ θmin β εFinal d₀ : ℝ) (k : ℕ)
    (ready : Finset V → Prop := fun _ => True) : Prop :=
  let q := Fintype.card (Q × Fin f × T)
  let shore b := (R.shore b).map emb
  let role := exteriorPaletteRole (shore false) (shore true) low (rextPreferredSide N shore)
  let cutoff := ⌈θ*k/2^16⌉₊
  let E (b : Bool) := if b then palettePlusCopies (ends N) role univ
    else paletteMinusCopies (ends N) role univ
  let large (b : Bool) := if cutoff ≤ (E b).card then E b else ∅
  let endsInCore (e : Copies N) :=
    ({(ends N e).1,(ends N e).2} : Finset V).filter (fun v => (role v).isCore)
  let active := special.filter (fun v => role v = .prefersA ∨ role v = .prefersB)
  let rep (e : Copies N) := if (role (ends N e).1).isCore then (ends N e).1 else (ends N e).2
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let R₀ := quotient R.pure R.retained
  let proj (b : Copy (Fin f) I) := b.2.1
  let R₁ := fibrePullback R₀ proj proj
  ∃ (g : Equiv.Perm (Copy (Fin f) I)) (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R₁ g (L+1) (chordSource g tail) (chordTarget tail)
      (fun j => R.side (proj j.1))),
    R.side start = false ∧
    (∀ b, g b = next s (finRotate f) start b) ∧
    RecutBiSetupCertificate (T := T) (Q := Q) s start R.side tail walk (H.comap emb) side
      (R.shore false ∪ R.shore true) emb labels large endsInCore active
      (paletteCoreRow (ends N) role univ) rep εFinal d₀ β (1/(q:ℝ)) (1/7) θmin k R.m ready

/-- Keep the palettes and their prepared labelling with BST on the very
same anchored partition. -/
def SampledRecutBiSetup
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (profile : W → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (profileError β θmin θ₀ δ εFinal d₀ : ℝ)
    (paletteSizes : ℕ → ℕ → Prop := fun _ _ => True) : Prop :=
  let q := Fintype.card (Labels × Fin f × T)
  let J := ExpandedCycleVisit × Fin (2*(L+1))
  let shore (b : Bool) := (R.shore b).map emb
  let E (b : Bool) := (R.pool b).map emb
  let base (i : I) := (cluster R.retained i).map emb
  let Y := (R.del false ∪ R.del true).map emb
  let M' := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
  ExteriorMatchingDegrees M' (shore false) (shore true) k θmin δ ∧
  ∃ (θ : ℝ) (low : Finset V) (balanced : M'.EdgeColoring k)
    (colour : Copies M' → Fin k) (k₁ k₂ : ℕ) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
    paletteSizes k₁ k₂ ∧
    ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ M'
      (shore false) (shore true) θ low balanced colour k₁ k₂ P ∧
    let role := exteriorPaletteRole (shore false) (shore true) low (rextPreferredSide M' shore)
    let ω (x : W) := exteriorSpecialPaletteBoundaryWeight M' role special ⌈θ*k/2^16⌉₊ (emb x)
    (∀ x, 0 ≤ ω x) ∧ (∑ x, ω x) ≤ 4+(z:ℝ) ∧
    PreparedRecutLabellingWith (J := J) M' shore E base R.side q special low P θ (β/2)
      profileError profile z R.cell R.extra R.h group (fun start O El labels =>
      (∑ x ∈ cluster R.retained start, ω x) ≤ (4+(z:ℝ))/R.h ∧
      ∃ (O₀ : I → Fin q × J → Finset W) (El₀ labels₀ : Bool → Fin q → Finset W),
        (∀ i t, (O₀ i t).map emb = O i t) ∧
        (∀ b l, (El₀ b l).map emb = El b l) ∧
        (∀ b l, (labels₀ b l).map emb = labels b l) ∧
        ExteriorRecutBiSetup (T := T) (Q := Labels) R M' special low start labels₀ θ θmin (β/2) εFinal d₀ k)


set_option maxHeartbeats 1900000 in
/-- The actual exterior palettes and the five reserves yield a single
certificate with BST and the three boundary exclusions. -/
theorem FixedDensityRecut.finalize_sampled_biSetup
    {W V I Labels : Type*} {T : Type}
    [Fintype W] [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    [Nonempty Labels] [Nonempty T]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (profile : W → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (p : RecutReserveTolerances)
    (cleanTol profileError β θmin θ₀ δ θMove μ σ ηMove εTest γ weightError dTest εFinal d₀ : ℝ)
    (hp : p.Valid f (2*(L+1)*Fintype.card T) dTest d₀ εFinal)
    (hf : 0 < f) (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 ≤ γ) (hγMax : γ ≤ p.γMax)
    (hSides : ∀ b, Fintype.card (Side side b) = m₀)
    (hCross : ∀ x y, H.Adj (emb x) (emb y) → side y = !side x)
    (hDegree : α*(m₀:ℝ) ≤ k)
    (hη : ε ≤ p.η) (hDensity : dTest ≤ d+ε)
    (hProfile : 0 ≤ profileError) (hProfMax : profileError ≤ p.profileMax)
    (hCleanMax : cleanTol ≤ p.cleanMax)
    (hProfiles : ∀ x, ((univ : Finset W).filter (fun y => emb y ∈ profile x)) =
      outProfile (retainedDigraph (H.comap emb)) x)
    (hMargins : SampledRecutTransferMargins R θMove μ σ ηMove εTest γ cleanTol profileError weightError)
    (paletteSizes : ℕ → ℕ → Prop := fun _ _ => True) :
    let q := Fintype.card (Labels × Fin f × T)
    let p₁ := 1/(q:ℝ)
    let p₂ : ℝ := 1/7
    biSetupReserveSamplingOrder (3*f*K) (2*(L+1)) (Fintype.card T)
      (recutReserveFraction K f L (Fintype.card T)) p.θ p.ε p.δ εFinal p.δReserve ≤ m₀ →
    (4+(z:ℝ))/R.h+weightError*(4+(z:ℝ)) ≤ min (min (p₁^2/512) (p₂^2/1024)) (p₁/12) →
    32 ≤ (3*R.h:ℝ)*α*(β/2)*p₁*θmin →
    SampledRecutAssembly (Labels := Labels) (T := T) emb H M special R profile group
      p.κ cleanTol profileError β θmin θ₀ δ θMove γ weightError dTest (k := k) (z := z) (paletteSizes := paletteSizes) →
    SampledRecutBiSetup (Labels := Labels) (T := T) emb H M special R profile group
      profileError β θmin θ₀ δ εFinal d₀ (k := k) (z := z) (paletteSizes := paletteSizes) := by
  intro q p₁ p₂ hN hBudget hOrder hSample
  have hProfileEq : (fun x => (univ : Finset W).filter (fun y => emb y ∈ profile x)) =
      outProfile (retainedDigraph (H.comap emb)) := funext hProfiles
  have hBase : Fintype.card I = 2*R.h := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    omega
  have hAmbient : Fintype.card (R.shore false ∪ R.shore true : Finset W) = 2*R.m := by
    rw [Fintype.card_coe,card_union_of_disjoint R.shore_disjoint]
    rw [FixedDensityRecut.shore,R.shore_card false,FixedDensityRecut.shore,R.shore_card true]
    omega
  have hm : R.m ≤ m₀ := by
    let S := (univ : Finset W).filter (fun x => side x = false)
    calc
      R.m = (S \ R.del false).card := (R.shore_card false).symm
      _ ≤ S.card := card_le_card sdiff_subset
      _ = Fintype.card (Side side false) := (Fintype.card_subtype _).symm
      _ = m₀ := hSides false
  have hDegree' : α*(R.m:ℝ) ≤ k :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hα.le).trans hDegree
  obtain ⟨hDegrees,palTheta,low,balanced,colour,k₁,k₂,P,hSizes,hPalette,hNonneg,hMass,
    start,core,seed,π,blocks,labels,hLeast,hAvg,hCore,hSpan,hFine,hCoarse,hOrd,hSpecial,hCap,hBlocks,hLabels,
    hShare,O₀,El₀,labels₀,hO,hEl,hLabelMap,hAnchored⟩ := hSample
  refine ⟨hDegrees,palTheta,low,balanced,colour,k₁,k₂,P,hSizes,hPalette,hNonneg,hMass,
    start,core,seed,π,blocks,labels,hLeast,hAvg,hCore,hSpan,hFine,hCoarse,hOrd,hSpecial,hCap,hBlocks,hLabels,
    hShare,O₀,El₀,labels₀,hO,hEl,hLabelMap,?_⟩
  let M' := M.addCopies (MultiGraph.ofSimpleGraph
    (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
  let shore (b : Bool) := (R.shore b).map emb
  let role := exteriorPaletteRole (shore false) (shore true) low (rextPreferredSide M' shore)
  let ω (x : W) := exteriorSpecialPaletteBoundaryWeight M' role special ⌈palTheta*k/2^16⌉₊ (emb x)
  rw [hProfileEq] at hAnchored
  obtain ⟨g,tail,walk,hCycle,hSide,hBip,hSame,hNext,hReq,hRoute,hReserves⟩ :=
    R.sample_anchored_recut_with_schedule (H.comap emb) start O₀ El₀ labels₀ ω
      (4+(z:ℝ)) ((4+(z:ℝ))/R.h) p γ εFinal dTest d₀
      θMove μ σ ηMove εTest cleanTol profileError weightError hp hf hγ hγMax hαOne
      hSides hCross hMargins hη hDensity hProfile hProfMax hCleanMax hN hAnchored
  unfold ExteriorRecutBiSetup
  intro q₀ shore₀ role₀ cutoff E large endsInCore active rep s R₀ proj R₁
  refine ⟨g,tail,walk,start.property,hNext,?_⟩
  exact hReserves.to_biSetup s start R.side tail walk (H.comap emb) side
    (R.shore false ∪ R.shore true) emb labels₀ ω (4+(z:ℝ)) ((4+(z:ℝ))/R.h) weightError εFinal d₀
    hSide hBip hSame hNext hReq hRoute hCross large endsInCore active
    (paletteCoreRow (ends M') role univ) rep α (β/2) p₁ p₂ θmin hα R.h k R.m R.h_pos
    hBase hAmbient hDegree' hOrder (fun _ => rfl) hBudget


set_option maxHeartbeats 2000000 in
/-- The uniform bi-setup on the retained core and its sampled exterior
palettes. The forward boundary satisfies all three palette exclusions. -/
theorem exists_sampled_recut_biSetup
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z : ℕ)
    (Labels : Type*) (T : Type) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (β θ₀ C degreeRate ηMax d₀ εFinal : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax)
    (hFinal : 0 < εFinal) (hFinalOne : εFinal ≤ 1)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ Hmin : ℕ, 0 < Hmin ∧
      let lower := max (max kMin (2*Hmin)) (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
      ∃ cleanTol profileError θMax ε δ cap : ℝ,
        0 < ε ∧ 0 < δ ∧ 0 < cap ∧ 0 < profileError ∧ 0 < cleanTol ∧
        ∃ N K Nk : ℕ,
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V)
          (group : Fin q → Fin 7),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          let profile (x : W) := (univ : Finset V).filter (H.Adj (emb x))
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k → Function.Surjective group →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ (I : Type u) (hI : Fintype I), letI := hI
            ∃ minCell ≥ cellMin,
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              lower K f q L minCell bOther m₀,
            SampledRecutBiSetup (Labels := Labels) (T := T) emb H M special R profile group
              profileError β θmin θ₀ δ εFinal d₀ (k := k) (z := z) := by
  intro L q θmin
  let θ := α/4
  let μ := min (densityCut/4) (θ/4)
  let dTest := μ/4
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  have hθmin : 0 < θmin := by dsimp only [θmin]; positivity
  have hp₁ : 0 < 1/(q:ℝ) := by positivity
  obtain ⟨Hmin,hHmin,weightError,hWeight,hBoundary⟩ :=
    exists_common_boundary_scales z α (β/2) (1/(q:ℝ)) (1/7) θmin hα (by positivity)
      hp₁ (by norm_num) hθmin
  let startMin := max kMin (2*Hmin)
  have hCtor := exists_uniform_assembled_recut_with_reserve_schedule.{u,v}
    ν τ α densityCut startMin f cellMin bClean bOther z Labels T
    β θ₀ C degreeRate ηMax weightError d₀ εFinal
    hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther hβ hβOne hθ hθβ hC hDegreeRate hηMax
    hWeight hFinal hFinalOne hFloor
  obtain ⟨p,hp,hTestDensity,σ,η,εTest,γ,tol,cleanTol,profileError,θMax,ε,δ,cap,
    hε,hεMax,hδ,hCap,hProf,hProfMax,hClean,hCleanMax,hγ,hγMax,N,K,Nk,Nnum,hScales,hCutoff,hHost⟩ := hCtor
  refine ⟨Hmin,hHmin,cleanTol,profileError,θMax,ε,δ,cap,hε,hδ,hCap,hProf,hClean,N,K,Nk,?_⟩
  intro W V hW hV emb H hAdj M side m₀ k a special group D A profile
    hN hNk ha hSides hCross hExp hMin hDegree hOrder hGroup hEven hReg hCore hColour hRows hSpecial
  obtain ⟨I,hI,minCell,hCell,R,hCert,hProfiles,hMargins⟩ := hHost
    emb H M side m₀ k a special group hN hNk ha hSides hCross hExp hMin
      hDegree hOrder hGroup hEven hReg hCore hColour hRows hSpecial
  let _ := hI
  have hSideOf {x : W} {b : Bool} (hx : emb x ∈ A b) : side x = b := by
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    simpa only [emb.injective he] using (mem_filter.mp hy).2
  have hCross' x y (hxy : H.Adj (emb x) (emb y)) : side y = !side x := by
    rcases hCross _ _ hxy with h | h
    · simp [hSideOf h.1,hSideOf h.2]
    · simp [hSideOf h.1,hSideOf h.2]
  have hH : Hmin ≤ R.h := by
    have hCard := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hCard
    have hLower := R.cluster_lower
    have hs : 2*Hmin ≤ startMin := le_max_right _ _
    have ht : startMin ≤ Fintype.card I := (le_max_left _ _).trans hLower
    omega
  obtain ⟨hBudget,hBoundaryOrder⟩ := hBoundary R.h z hH le_rfl
  have hDeg : α*(m₀:ℝ) ≤ k := by
    cases isEmpty_or_nonempty W with
    | inl hEmpty =>
      let _ := hEmpty
      have hZero : Fintype.card (Side side false) = 0 := Fintype.card_eq_zero
      rw [hSides false] at hZero
      simp [hZero]
    | inr hNonempty =>
      obtain ⟨x⟩ := hNonempty
      have hIn : inDegree D x ≤ H.degree (emb x) := by
        rw [←H.card_neighborFinset_eq_degree]
        unfold inDegree inNeighbours
        rw [← card_map emb]
        apply card_le_card
        intro v hv
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
        simp only [mem_filter,mem_univ,true_and] at hy
        exact (H.mem_neighborFinset _ _).mpr (show H.Adj (emb y) (emb x) from hy).symm
      have hk : H.degree (emb x) ≤ k := by
        have hh := hReg (emb x)
        rw [MultiGraph.degree_addCopies, MultiGraph.degree_ofSimpleGraph] at hh
        omega
      exact (hMin x).trans (by exact_mod_cast hIn.trans hk)
  refine ⟨I,hI,minCell,hCell,R,?_⟩
  exact R.finalize_sampled_biSetup emb H M special profile group p cleanTol profileError
    β θmin θ₀ δ θ μ σ η εTest γ weightError dTest εFinal d₀
    hp hf hα hαOne hγ hγMax hSides hCross' hDeg hεMax
    (hTestDensity.trans (le_add_of_nonneg_right hε.le))
    hProf.le hProfMax hCleanMax hProfiles hMargins (paletteSizes := fun _ _ => True) (hCutoff.trans hN) hBudget hBoundaryOrder hCert

noncomputable local instance (priority := high) {V : Type*} {N : MultiGraph V} :
    DecidableEq (Copies N) := Classical.decEq _

/-- Equal fine labels on each shore give the exact shore size of
every fine and coarse block. The product formulation avoids rounding. -/
theorem recut_palette_block_shore_card {V : Type*} {q : ℕ} (hq : 0 < q)
    (A B : Finset V) (labels : Bool → Fin q → Finset V) (group : Fin q → Fin 7)
    (hAB : Disjoint A B)
    (hCover : ∀ b, univ.biUnion (labels b) = if b then B else A)
    (hDis : Pairwise (fun x y : Bool × Fin q => Disjoint (labels x.1 x.2) (labels y.1 y.2)))
    (size : ℕ) (hSize : ∀ b l, (labels b l).card = size)
    (hGroup : ∀ g, recutPaletteProportion group (.inr g) = 1/7) :
    let fine l := labels false l ∪ labels true l
    let block := Sum.elim fine (fun g => (univ.filter (fun l => group l = g)).biUnion fine)
    ∀ i, (A ∩ block i).card * Sum.elim (fun _ => q) (fun _ => 7) i = A.card := by
  intro fine block i
  have hDisA : Pairwise fun l j => Disjoint (labels false l) (labels false j) :=
    fun l j h => @hDis (false,l) (false,j) (fun he => h (congrArg Prod.snd he))
  have hFine (l : Fin q) : A ∩ fine l = labels false l := by
    have hLeft : labels false l ⊆ A := (subset_biUnion_of_mem (labels false) (mem_univ l)).trans_eq
      (by simpa only [Bool.false_eq_true,ite_false] using hCover false)
    have hRight : labels true l ⊆ B := (subset_biUnion_of_mem (labels true) (mem_univ l)).trans_eq
      (by simpa only [ite_true] using hCover true)
    ext x
    constructor
    · intro hx
      obtain ⟨hxA,hxF⟩ := mem_inter.mp hx
      exact (mem_union.mp hxF).elim id (fun hxB => (disjoint_left.mp hAB hxA (hRight hxB)).elim)
    · intro hx
      exact mem_inter.mpr ⟨hLeft hx,mem_union_left _ hx⟩
  have hACard : A.card = q*size := by
    have hA : univ.biUnion (labels false) = A := by simpa only [Bool.false_eq_true,ite_false] using hCover false
    rw [← hA,card_biUnion (fun _ _ _ _ h => hDisA h)]
    simp only [hSize,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  cases i with
  | inl l =>
    change (A ∩ fine l).card*q = A.card
    rw [hFine,hSize,hACard,Nat.mul_comm size q]
  | inr g =>
    let Q := univ.filter (fun l => group l = g)
    have hInter : A ∩ Q.biUnion fine = Q.biUnion (labels false) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hA,hU⟩ := mem_inter.mp hx
        obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hU
        exact mem_biUnion.mpr ⟨l,hl,hFine l ▸ mem_inter.mpr ⟨hA,hm⟩⟩
      · intro hx
        obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hx
        obtain ⟨hA,hU⟩ := mem_inter.mp ((hFine l).symm ▸ hm)
        exact mem_inter.mpr ⟨hA,mem_biUnion.mpr ⟨l,hl,hU⟩⟩
    have hQ : Q.card*7 = q := by
      let Q' : Finset (Fin q) :=
        @Finset.filter (Fin q) (fun l => group l = g) (fun _ => Classical.propDecidable _) univ
      have hSame : Q' = Q := by
        ext l
        simp only [Q',Q,mem_filter]
      have h : (Q'.card:ℝ)/(q:ℝ) = 1/7 := hGroup g
      rw [hSame] at h
      have hqR : (0:ℝ) < q := by exact_mod_cast hq
      have hr : (Q.card:ℝ)*7 = q := by
        have hEq := (div_eq_iff hqR.ne').mp h
        linarith
      exact_mod_cast hr
    change (A ∩ Q.biUnion fine).card*7 = A.card
    rw [hInter,card_biUnion (fun _ _ _ _ h => hDisA h)]
    simp only [hSize,sum_const,Nat.nsmul_eq_mul]
    rw [hACard]
    calc
      Q.card*size*7 = (Q.card*7)*size := by ring
      _ = q*size := congrArg (fun n => n*size) hQ

/-- The two selected matching families and the remainder, with their
support measured on the very partition and boundary used by the reserves. -/
def SampledRecutMatchingFamilies
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (β θmin εFinal d₀ : ℝ)
    (paletteSizes : ℕ → ℕ → Prop := fun _ _ => True) : Prop :=
  let q := Fintype.card (Labels × Fin f × T)
  let A := (R.shore false).map emb
  let B := (R.shore true).map emb
  let N := M.addCopies (MultiGraph.ofSimpleGraph
    (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
    ∃ (P : Fin q ⊕ Fin 7 → Finset (Fin k)) (block : Fin q ⊕ Fin 7 → Finset V)
      (start : I) (labels : Bool → Fin q → Finset W) (low : Finset V) (θ : ℝ) (cap : ℕ),
      cap = (A ∪ B).sup N.degree ∧
      (∃ k₁ k₂, paletteSizes k₁ k₂ ∧
        ∀ i, (P i).card = Sum.elim (fun _ => k₁) (fun _ => k₂) i) ∧
      (∀ i, block i = match i with
        | .inl l => (labels false l).map emb ∪ (labels true l).map emb
        | .inr g => (univ.filter (fun l => group l = g)).biUnion
            (fun l => (labels false l).map emb ∪ (labels true l).map emb)) ∧
      (∀ i, (A ∩ block i).card * Sum.elim (fun _ => q) (fun _ => 7) i = R.m) ∧
      ExteriorRecutBiSetup (T := T) (Q := Labels) R N special low start labels
        θ θmin (β/2) εFinal d₀ k (ready := fun boundary =>
          ∃ S : Fin q ⊕ Fin 7 → Finset (Copies N),
            Pairwise (fun i j => Disjoint (S i) (S j)) ∧
            (∀ i, ∃ D : (paletteCopySubgraph N (S i)).EdgeColoring (P i).card,
              PaletteMatchingBounds D A B ((A ∩ block i).card*cap) ∧
              ∀ v ∈ A ∪ B, v ∉ block i \ boundary → ∀ j, (D.colourGraph j).degree v = 0) ∧
            ∃ D : (paletteCopySubgraph N (univ \ univ.biUnion S)).EdgeColoring
                (k - ∑ i, (P i).card),
              PaletteMatchingBounds D A B (A.card*cap))

set_option maxHeartbeats 480000 in
/-- Apply §5.1.4 to the blocks and boundary of the sampled bi-setup.
The degree and boundary bounds come from that same bi-setup. -/
theorem SampledRecutBiSetup.exists_matching_families
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (profile : W → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (profileError β θmin θ₀ δ εFinal d₀ : ℝ)
    {paletteSizes : ℕ → ℕ → Prop}
    (hSetup : SampledRecutBiSetup (Labels := Labels) (T := T) emb H M special R profile group
      profileError β θmin θ₀ δ εFinal d₀ (k := k) (z := z) (paletteSizes := paletteSizes))
    (hβ : 0 ≤ β) (hβOne : β ≤ 1) (hθmin : 0 < θmin) (hθ₀ : θ₀ ≤ 1) (hδ : 0 < δ) :
    7 ≤ Fintype.card (Labels × Fin f × T) →
    (∀ g, recutPaletteProportion group (.inr g) = 1/7) →
    SampledRecutMatchingFamilies (T := T) (Labels := Labels) emb H M special R group
      β θmin εFinal d₀ (k := k) (paletteSizes := paletteSizes) := by
  intro hq hGroup
  unfold SampledRecutMatchingFamilies
  intro q A B N
  obtain ⟨hDegrees,θ,low,balanced,colour,k₁,k₂,P,hSizes,hPalette,_,_,
    start,core,seed,π,blocks,labels,_,_,_,hSpan,_,_,hOrd,hSpecial,hCapacity,hBlocks,hLabels,
    _,O₀,El₀,labels₀,_,_,hLabelMap,hExterior⟩ := hSetup
  have hDegrees' : ExteriorMatchingDegrees N A B k θmin δ := hDegrees
  obtain ⟨hk,hEven,hSat,hBalance,oldCap,hOldCap,hOldCore⟩ := hDegrees'
  let cap := (A ∪ B).sup N.degree
  have hCap : (cap:ℝ) ≤ δ*θmin*k/4 := by
    have h : cap ≤ oldCap := Finset.sup_le hOldCore
    exact (by exact_mod_cast h : (cap:ℝ) ≤ oldCap).trans hOldCap
  have hCore (v : V) (hv : v ∈ A ∪ B) : N.degree v ≤ cap := Finset.le_sup hv
  let shore (b : Bool) := if b then B else A
  have hShore (b : Bool) : (R.shore b).map emb = shore b := by cases b <;> rfl
  have hShoreFn : (fun b => (R.shore b).map emb) = shore := funext hShore
  let pref := rextPreferredSide N shore
  let role := exteriorPaletteRole A B low pref
  have hPalette' : ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ N A B
      θ low balanced colour k₁ k₂ P := hPalette
  obtain ⟨g,tail,walk,hStartSide,hNext,parts,m,F,hPartsDisjoint,hPartsCover,hPartsSide,hPartsSize,hCells,_,hReserves⟩ := hExterior
  let coreOrder := Fintype.equivFin (R.shore false ∪ R.shore true : Finset W)
  let order : LinearOrder (R.shore false ∪ R.shore true : Finset W) :=
    LinearOrder.lift' coreOrder coreOrder.injective
  obtain ⟨M₀,w,_,_,_,_,_,_,hBST⟩ := hReserves order
  let e := (Function.Embedding.subtype (· ∈ R.shore false ∪ R.shore true)).trans emb
  let _ : DecidableEq (R.shore false ∪ R.shore true : Finset W) := Classical.decEq _
  let boundary := ((univ : Finset (Fin f)).biUnion (fun i => parts (i,start,.forward))).map e
  have hInside (v : (R.shore false ∪ R.shore true : Finset W)) : e v ∈ A ∪ B := by
    rw [← map_union]
    exact mem_map.mpr ⟨v.val,v.property,rfl⟩
  have hBoundary : boundary ⊆ A ∪ B := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact hInside x
  have hAB : Disjoint A B := (disjoint_map emb).mpr R.shore_disjoint
  have hParity : Even ((A ∪ B)ᶜ.card) := by
    rw [card_compl,card_union_of_disjoint hAB]
    have hA : A.card = R.m := by
      dsimp only [A]
      exact (card_map emb).trans (R.shore_card false)
    have hB : B.card = R.m := by
      dsimp only [B]
      exact (card_map emb).trans (R.shore_card true)
    rw [hA,hB]
    rw [Nat.even_iff] at hEven ⊢
    omega
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let D₀ := @sampledSpecialReserves _ order M₀ w 0
  obtain ⟨hBoundaryCorrection,hBoundarySpecial,hBoundarySize⟩ :=
    SpanningBiSetupBoundaryCertificate.palette_selection_boundary s start R.side tail walk
      parts m F D₀ εFinal d₀ e hPalette' special (1/(q:ℝ)) (1/7) R.m hInside hBST
  let base (i : I) := (cluster R.retained i).map emb
  let outside (b : Bool) := ((R.pool b).map emb)
  let quota (i : Fin q ⊕ Fin 7) (j : RecutPalettePart base outside) :=
    recutPaletteQuota (J := ExpandedCycleVisit × Fin (2*(L+1))) group R.cell R.extra i j.1
  let X (i : Fin q ⊕ Fin 7) := blockPartsSelected (quota i) (blocks i)
  let block (i : Fin q ⊕ Fin 7) := (X i).map core
  let p (i : Fin q ⊕ Fin 7) : ℝ := Sum.elim (fun _ => 1/(q:ℝ)) (fun _ => 1/7) i
  let c (v : V) : ℝ := N.degreeInto (A ∪ B) v
  have hp (i : Fin q ⊕ Fin 7) : recutPaletteProportion group i = p i := by
    cases i with
    | inl _ => rfl
    | inr j => exact hGroup j
  have hBlock (i : Fin q ⊕ Fin 7) : block i = match i with
      | .inl l => labels false l ∪ labels true l
      | .inr j => (univ.filter (fun l => group l = j)).biUnion
          (fun l => labels false l ∪ labels true l) := hBlocks i
  obtain ⟨hFine,_⟩ := recut_palette_blocks_disjoint labels group hLabels.2.2.2.2.2.2.1
  have hf : Pairwise (fun i j : Fin q => Disjoint (block (.inl i)) (block (.inl j))) := by
    intro i j hij
    rw [hBlock,hBlock]
    exact hFine hij
  have hc : Pairwise (fun i j : Fin 7 => Disjoint (block (.inr i)) (block (.inr j))) := by
    intro i j hij
    rw [hBlock,hBlock]
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨l,hl,hxl⟩ := mem_biUnion.mp hv
    obtain ⟨l',hl',hxl'⟩ := mem_biUnion.mp hv'
    refine Finset.disjoint_left.mp (hFine (i := l) (j := l') ?_) hxl hxl'
    rintro rfl
    exact hij ((mem_filter.mp hl).2.symm.trans (mem_filter.mp hl').2)
  obtain ⟨hSmall,hRem⟩ := ExteriorPaletteCertificate.matching_degree_margins hPalette' hk hθmin hδ hCap
  have hCard : ∀ i, (P i).card = Sum.elim (fun _ => k₁) (fun _ => k₂) i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hSizes',_⟩ := hPalette
    exact fun i => (hSizes' i).2
  have hBlockCard (i : Fin q ⊕ Fin 7) :
      (A ∩ block i).card * Sum.elim (fun _ => q) (fun _ => 7) i = R.m := by
    have hCover b : univ.biUnion (labels b) = if b then B else A :=
      (hLabels.2.2.2.2.2.1 b).trans (hShore b)
    have hLabelsDis := hLabels.2.2.2.2.2.2.1
    have hLabelSize := hLabels.2.2.2.2.2.2.2
    have h := recut_palette_block_shore_card (by omega : 0 < q) A B labels group hAB hCover hLabelsDis _
      hLabelSize hGroup i
    have hA : A.card = R.m := (card_map emb).trans (R.shore_card false)
    rw [hA] at h
    cases i with
    | inl l => simpa only [hBlock (.inl l),Sum.elim_inl] using h
    | inr g => simpa only [hBlock (.inr g),Sum.elim_inr] using h
  refine ⟨P,block,start,labels₀,low,θ,cap,rfl,⟨k₁,k₂,hSizes,hCard⟩,?_,hBlockCard,g,tail,walk,hStartSide,hNext,parts,m,F,
    hPartsDisjoint,hPartsCover,hPartsSide,hPartsSize,hCells,?_,hReserves⟩
  · intro i
    simpa only [hLabelMap] using hBlock i
  change ∃ S : Fin q ⊕ Fin 7 → Finset (Copies N),
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    (∀ i, ∃ D : (paletteCopySubgraph N (S i)).EdgeColoring (P i).card,
      PaletteMatchingBounds D A B ((A ∩ block i).card*cap) ∧
      ∀ v ∈ A ∪ B, v ∉ block i \ boundary → ∀ j, (D.colourGraph j).degree v = 0) ∧
    ∃ D : (paletteCopySubgraph N (univ \ univ.biUnion S)).EdgeColoring
        (k - ∑ i, (P i).card),
      PaletteMatchingBounds D A B (A.card*cap)
  refine ExteriorPaletteCertificate.assemble_matching_families hPalette' block special boundary
    (fun i => (A ∩ block i).card) hk hq hAB hParity hSat hBalance hCore
    (by positivity) (by linarith) hθmin.le hθ₀ hf hc (fun i => le_rfl) hSmall hRem
    ?_ ?_ ?_
  · exact hBoundaryCorrection
  · intro i b hb
    apply ExteriorPaletteCertificate.sampled_correction_copy_bound hPalette' core hSpan hAB i (X i) (p i) c _ b hb
    intro j hj
    rw [hShoreFn] at hCapacity
    have h := hCapacity i ⟨j,hj⟩
    rw [hp] at h
    exact h
  · intro i v hv
    have hActive (u : V) : (role u).preferredSign ≠ 0 ↔ u ∈ (A ∪ B)ᶜ \ low := by
      by_cases ha : u ∈ A <;> by_cases hb : u ∈ B <;> by_cases hl : u ∈ low <;>
        cases hp : pref u <;> simp [role,exteriorPaletteRole,ha,hb,hl,hp,PaletteVertexRole.preferredSign]
    have hv' := (hActive v).mp hv
    have hOut : v ∈ (A ∪ B)ᶜ := (mem_sdiff.mp hv').1
    have hAct := hPalette'.2.2.2.2.2.1 v hv'
    have hShore' : Disjoint (shore false) (shore true) := hAB
    refine sampled_preferred_copy_bounds N shore low special boundary core (quota i) (blocks i)
      (β/2) (p i) (1/(q:ℝ)) θ k v hSpan hShore' hBoundary
      (by positivity) (by positivity) hv' hAct ?_ ?_ ?_ ?_
    · exact hBoundarySize.trans (by
        have hθ := hPalette.1
        have hCoeff : 0 ≤ (β/2)*(1/(q:ℝ))*k/32 := by positivity
        linarith only [mul_le_mul_of_nonneg_left hθ hCoeff])
    · intro hvS
      have hvRole : role v = .prefersA ∨ role v = .prefersB := by
        change (role v).preferredSign ≠ 0 at hv
        cases he : role v <;> simp [he,PaletteVertexRole.preferredSign] at hv ⊢
      have h := hBoundarySpecial v (mem_filter.mpr ⟨hvS,hvRole⟩)
      have hr : (paletteCoreRow (ends N) role univ v).card = N.degreeInto (A ∪ B) v :=
        exterior_palette_core_row_card N role (A ∪ B) v (exteriorPaletteRole_core A B low _)
      rw [hr] at h
      have hNum : (1/(q:ℝ))/12 * (N.degreeInto (A ∪ B) v:ℝ) =
          (1/(q:ℝ))*(N.degreeInto (shore false ∪ shore true) v:ℝ)/12 := by
        change (1/(q:ℝ))/12 * (N.degreeInto (A ∪ B) v:ℝ) =
          (1/(q:ℝ))*(N.degreeInto (A ∪ B) v:ℝ)/12
        ring
      rw [hNum] at h
      convert h using 3
      ext d
      simp only [mem_filter]
      rfl
    · intro hn
      have h := hOrd i v (mem_sdiff.mpr ⟨hOut,hn⟩)
      rw [hp,hShoreFn] at h
      exact h
    · intro hvS
      have h := hSpecial i v (mem_inter.mpr ⟨hv',hvS⟩)
      rw [hp,hShoreFn] at h
      exact h

/-- Carry the selected palette sizes from the anchored sample into the
matching families and the five reserves on its final recut. -/
theorem FixedDensityRecut.complete_anchored_matching_families
    {W V I Labels : Type*} {T : Type}
    [Fintype W] [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    [Nonempty Labels] [Nonempty T]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ k z : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (profile : W → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (p : RecutReserveTolerances)
    (cleanTol profileError β θmin θ₀ δ θMove μ σ ηMove εTest γ weightError dTest εFinal d₀ : ℝ)
    (hp : p.Valid f (2*(L+1)*Fintype.card T) dTest d₀ εFinal)
    (hf : 0 < f) (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 ≤ γ) (hγMax : γ ≤ p.γMax)
    (hSides : ∀ b, Fintype.card (Side side b) = m₀)
    (hCross : ∀ x y, H.Adj (emb x) (emb y) → side y = !side x)
    (hDegree : α*(m₀:ℝ) ≤ k)
    (hη : ε ≤ p.η) (hDensity : dTest ≤ d+ε)
    (hProfile : 0 ≤ profileError) (hProfMax : profileError ≤ p.profileMax)
    (hCleanMax : cleanTol ≤ p.cleanMax)
    (hProfiles : ∀ x, ((univ : Finset W).filter (fun y => emb y ∈ profile x)) =
      outProfile (retainedDigraph (H.comap emb)) x)
    (hMargins : SampledRecutTransferMargins R θMove μ σ ηMove εTest γ cleanTol profileError weightError)
    (hν : 0 < ν) (hMove : 0 ≤ θMove) (hdTest : 0 ≤ dTest) (hdTestUpper : dTest ≤ μ/4)
    (hWeight : 0 ≤ weightError) (hβ : 0 ≤ β) (hβOne : β ≤ 1) (hθmin : 0 < θmin)
    (hθ₀ : θ₀ ≤ 1) (hδ : 0 < δ)
    (ηMax γMax tol : ℝ) (Nnum : ℕ)
    (hMin : ∀ x, α*(m₀:ℝ) ≤ (inDegree (retainedDigraph (H.comap emb)) x:ℝ))
    {paletteSizes : ℕ → ℕ → Prop} :
    let q := Fintype.card (Labels × Fin f × T)
    let p₁ := 1/(q:ℝ)
    let p₂ : ℝ := 1/7
    biSetupReserveSamplingOrder (3*f*K) (2*(L+1)) (Fintype.card T)
      (recutReserveFraction K f L (Fintype.card T)) p.θ p.ε p.δ εFinal p.δReserve ≤ m₀ →
    (4+(z:ℝ))/R.h+weightError*(4+(z:ℝ)) ≤ min (min (p₁^2/512) (p₂^2/1024)) (p₁/12) →
    32 ≤ (3*R.h:ℝ)*α*(β/2)*p₁*θmin →
    7 ≤ q → (∀ g, recutPaletteProportion group (.inr g) = 1/7) →
    RoutedTransferScales (Fintype.card Labels) f (Fintype.card (Fin (2*(L+1)) × T))
      ⌈3/(ν/4)⌉₊ (⌈3/(ν/4)⌉₊+3) (2*(L+1)) 1
      (α/2-θMove) μ σ ηMax γMax weightError ηMove εTest γ tol Nnum →
    SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
      p.κ cleanTol profileError β θmin θ₀ δ (k := k) (z := z) (paletteSizes := paletteSizes) →
    SampledRecutMatchingFamilies (Labels := Labels) (T := T) emb H M special R group
      β θmin εFinal d₀ (k := k) (paletteSizes := paletteSizes) := by
  intro q p₁ p₂ hOrder hBudget hBoundary hq hGroup hScales hSample
  have hAssembled := R.assemble_sampled_anchored_recut emb H M special profile group
    p.κ cleanTol profileError β θmin θ₀ δ θMove μ σ ηMove εTest γ weightError
    ηMax γMax tol dTest Nnum hν hα.le hMove hdTest hdTestUpper hWeight
    hSides hCross hMin hProfiles hMargins (paletteSizes := paletteSizes)
    (by omega : 0 < q) hScales hSample
  have hSetup := R.finalize_sampled_biSetup emb H M special profile group p
    cleanTol profileError β θmin θ₀ δ θMove μ σ ηMove εTest γ weightError dTest εFinal d₀
    hp hf hα hαOne hγ hγMax hSides hCross hDegree hη hDensity hProfile hProfMax hCleanMax
    hProfiles hMargins (paletteSizes := paletteSizes) hOrder hBudget hBoundary hAssembled
  exact SampledRecutBiSetup.exists_matching_families emb H M special R profile group
    profileError β θmin θ₀ δ εFinal d₀ hSetup hβ hβOne hθmin hθ₀ hδ hq hGroup

set_option maxHeartbeats 750000 in
/-- Choose equal coarse groups and construct the two matching families
uniformly from the original regular graph and its simple bipartite core. -/
theorem exists_sampled_recut_matching_families
    (ν τ α densityCut : ℝ) (kMin f cellMin bClean bOther z : ℕ)
    (Labels : Type*) (T : Type) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (β θ₀ C degreeRate ηMax d₀ εFinal : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate)
    (hηMax : 0 < ηMax)
    (hFinal : 0 < εFinal) (hFinalOne : εFinal ≤ 1)
    (hSeven : 7 ∣ Fintype.card (Labels × Fin f × T))
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ Hmin : ℕ, 0 < Hmin ∧
      let lower := max (max kMin (2*Hmin)) (max ⌈16/α⌉₊ ⌈16/ν⌉₊)
      ∃ cleanTol profileError θMax ε δ cap : ℝ,
        0 < ε ∧ 0 < δ ∧ 0 < cap ∧ 0 < profileError ∧ 0 < cleanTol ∧
        ∃ (N K Nk : ℕ) (group : Fin q → Fin 7),
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ (I : Type u) (hI : Fintype I), letI := hI
            ∃ minCell ≥ cellMin,
            ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
              lower K f q L minCell bOther m₀,
            SampledRecutMatchingFamilies (Labels := Labels) (T := T) emb H M special R group
              β θmin εFinal d₀ (k := k) := by
  intro L q θmin
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  obtain ⟨group,hSurj,_,hGroups⟩ := exists_equal_recut_palette_groups q hq hSeven
  have hθmin : 0 < θmin := by dsimp only [θmin]; positivity
  obtain ⟨Hmin,hHmin,cleanTol,profileError,θMax,ε,δ,cap,hε,hδ,hCap,hProf,hClean,N,K,Nk,hHost⟩ :=
    exists_sampled_recut_biSetup.{u,v} ν τ α densityCut kMin f cellMin bClean bOther z Labels T
      β θ₀ C degreeRate ηMax d₀ εFinal
      hν hα hαOne hντ hτα hd hdν hdα hf hbClean hbOther hβ hβOne hθ hθβ hC
      hDegreeRate hηMax hFinal hFinalOne hFloor
  refine ⟨Hmin,hHmin,cleanTol,profileError,θMax,ε,δ,cap,hε,hδ,hCap,hProf,hClean,N,K,Nk,group,?_⟩
  intro W V hW hV emb H hAdj M side m₀ k a special D A
    hN hNk ha hSides hCross hExp hMin hDegree hOrder hEven hReg hCore hColour hRows hSpecial
  obtain ⟨I,hI,minCell,hCell,R,hSetup⟩ :=
    hHost emb H M side m₀ k a special group hN hNk ha hSides hCross hExp hMin
      hDegree hOrder hSurj hEven hReg hCore hColour hRows hSpecial
  let _ := hI
  exact ⟨I,hI,minCell,hCell,R,
    SampledRecutBiSetup.exists_matching_families emb H M special R
      (fun x => (univ : Finset V).filter (H.Adj (emb x))) group
      profileError β θmin θ₀ δ εFinal d₀ hSetup hβ.le hβOne hθmin
      (by linarith) hδ (Nat.le_of_dvd hq hSeven) hGroups⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
