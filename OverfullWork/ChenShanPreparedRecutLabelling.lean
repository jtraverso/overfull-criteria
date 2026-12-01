module

public import OverfullWork.ChenShanPreparedCorrectionFamilies

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies UniformSubsetSampling BiUniversalWalkPadding
open scoped Classical

/-- Identify the host vertices of a sampled fine block with its two shore labels. -/
theorem recut_sampled_fine_block
    {V I J : Type*} [Fintype I] [Fintype J] {q c e : ℕ}
    {base : I → Finset V} {E : Bool → Finset V}
    (p : I → Bool)
    (core : (Σ i : RecutPalettePart base E, ↥(recutPart base E i.1)) ↪ V)
    (hCore : ∀ w, core w = w.2.val)
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (π : ∀ i : RecutPalettePart base E, Equiv.Perm (recutPart base E i.1))
    (s : RecutPalettePart base E → ℕ)
    (Y : BlockParts (V := fun i => ↥(recutPart base E i.1)) s)
    (labels : Bool → Fin q → Finset V) (l : Fin q)
    (hFine : ∀ i, (Y i).val =
      permutationImage (univ.biUnion (fun j : Option J => seed (l,j) i.1)) (π i))
    (hSeedSize : ∀ z i, (seed z i).card = recutSlotSize q c e z i)
    (hLabels : ∀ bit, labels bit l =
      recutPermutedCell seed (extendRecutPermutations π) (l,none) (.inr bit) ∪
      (univ.filter (fun i => p i = bit)).biUnion
        (fun i => univ.biUnion (fun j : J =>
          recutPermutedCell seed (extendRecutPermutations π) (l,some j) (.inl i)))) :
    (blockPartsSelected s Y).map core = labels false l ∪ labels true l := by
  let cell := recutPermutedCell seed (extendRecutPermutations π)
  have hSlot (v : V) :
      v ∈ (blockPartsSelected s Y).map core ↔
        ∃ i : I ⊕ Bool, ∃ j : Option J, v ∈ cell (l,j) i := by
    have hImage (i : RecutPalettePart base E) :
        (Y i).val.map (Function.Embedding.subtype (· ∈ recutPart base E i.1)) =
          univ.biUnion (fun j : Option J => cell (l,j) i.1) := by
      rw [hFine i, ← extendRecutPermutations_apply π i]
      exact recut_fine_seed_image seed _ l i.1
    constructor
    · intro hv
      obtain ⟨⟨i,x⟩,hx,hv⟩ := mem_map.mp hv
      have hx' : x ∈ (Y i).val := (mem_filter.mp hx).2
      have hu : v ∈ (Y i).val.map (Function.Embedding.subtype (· ∈ recutPart base E i.1)) :=
        mem_map.mpr ⟨x,hx',(hCore ⟨i,x⟩).symm.trans hv⟩
      rw [hImage i] at hu
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      exact ⟨i.1,j,hj⟩
    · rintro ⟨i,j,hv⟩
      obtain ⟨x,_,_⟩ := mem_map.mp hv
      let b : RecutPalettePart base E := ⟨i,⟨x.val,x.property⟩⟩
      have hu : v ∈ univ.biUnion (fun j : Option J => cell (l,j) b.1) :=
        mem_biUnion.mpr ⟨j,mem_univ _,hv⟩
      rw [← hImage b] at hu
      obtain ⟨y,hy,he⟩ := mem_map.mp hu
      exact mem_map.mpr ⟨⟨b,y⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,(hCore _).trans he⟩
  have hEmpty (i : I ⊕ Bool) (j : Option J) (hz : recutSlotSize q c e (l,j) i = 0) :
      cell (l,j) i = ∅ := by
    apply card_eq_zero.mp
    simpa only [cell,recutPermutedCell,card_map,hSeedSize] using hz
  ext v
  rw [hSlot]
  simp only [mem_union,hLabels,mem_biUnion,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,j,hv⟩
    cases i with
    | inl i =>
      cases j with
      | none => simp [hEmpty (.inl i) none rfl] at hv
      | some j =>
        cases hb : p i
        · exact Or.inl (Or.inr ⟨i,hb,j,hv⟩)
        · exact Or.inr (Or.inr ⟨i,hb,j,hv⟩)
    | inr bit =>
      cases j with
      | none =>
        cases bit
        · exact Or.inl (Or.inl hv)
        · exact Or.inr (Or.inl hv)
      | some j => simp [hEmpty (.inr bit) (some j) rfl] at hv
  · rintro ((hv | ⟨i,_,j,hv⟩) | (hv | ⟨i,_,j,hv⟩))
    · exact ⟨.inr false,none,hv⟩
    · exact ⟨.inl i,some j,hv⟩
    · exact ⟨.inr true,none,hv⟩
    · exact ⟨.inl i,some j,hv⟩

/-- Grouping the sampled parts commutes with taking their images in the host graph. -/
theorem sampled_coarse_block_eq_union
    {V I F C : Type*} [Fintype I] [Fintype F] {W : I → Type*} [∀ i, Fintype (W i)]
    (core : (Σ i, W i) ↪ V) (group : F → C) (s : F ⊕ C → I → ℕ)
    (Y : ∀ b, BlockParts (V := W) (s b))
    (hCoarse : ∀ g i, (Y (.inr g) i).val =
      (univ.filter (fun l => group l = g)).biUnion (fun l => (Y (.inl l) i).val))
    (g : C) :
    (blockPartsSelected (s (.inr g)) (Y (.inr g))).map core =
      (univ.filter (fun l => group l = g)).biUnion
        (fun l => (blockPartsSelected (s (.inl l)) (Y (.inl l))).map core) := by
  ext v
  constructor
  · intro hv
    obtain ⟨⟨i,x⟩,hx,he⟩ := mem_map.mp hv
    have h : x ∈ (Y (.inr g) i).val := (mem_filter.mp hx).2
    rw [hCoarse] at h
    obtain ⟨l,hl,hy⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨l,hl,mem_map.mpr ⟨⟨i,x⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,he⟩⟩
  · intro hv
    obtain ⟨l,hl,hv⟩ := mem_biUnion.mp hv
    obtain ⟨⟨i,x⟩,hx,he⟩ := mem_map.mp hv
    refine mem_map.mpr ⟨⟨i,x⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    change x ∈ (Y (.inr g) i).val
    rw [hCoarse]
    exact mem_biUnion.mpr ⟨l,hl,(mem_filter.mp hx).2⟩

/-- One boundary and one labelling satisfying all the tests for the
previously chosen palettes. -/
def PreparedRecutLabellingWith {V I J X : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype X]
    {k : ℕ} (M : MultiGraph V) (shore E : Bool → Finset V) (base : I → Finset V)
    (p : I → Bool) (q : ℕ) (special low : Finset V) (palette : Fin q ⊕ Fin 7 → Finset (Fin k))
    (θ β ε : ℝ) (profile : X → Finset V) (z c e h : ℕ) (group : Fin q → Fin 7)
    (ready : Side p false → (I → Fin q × J → Finset V) →
      (Bool → Fin q → Finset V) → (Bool → Fin q → Finset V) → Prop) : Prop :=
  let U := shore false ∪ shore true
  let d (x : V) := M.degreeInto U x
  let pref := rextPreferredSide M shore
  let role := exteriorPaletteRole (shore false) (shore true) low pref
  let active := Uᶜ \ low
  let ordinary := Uᶜ \ special
  let specialActive := active ∩ special
  let family (b : Bool) := if b then palettePlusCopies (ends M) role univ
    else paletteMinusCopies (ends M) role univ
  let large := {b : Bool // θ*k/2^16 ≤ ((family b).card:ℝ)}
  let P := RecutPalettePart base E
  let W (i : P) := ↥(recutPart base E i.1)
  let s (b : Fin q ⊕ Fin 7) (i : P) := recutPaletteQuota (J := J) group c e b i.1
  let prop := recutPaletteProportion group
  let fraction (b : Fin q ⊕ Fin 7) := ((palette b).card:ℝ)/k
  let weight := ExpandedCycleVisit.exteriorSpecialPaletteBoundaryWeight M role special ⌈θ*k/2^16⌉₊
  ∃ (start : Side p false) (core : (Σ i : P, W i) ↪ V)
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (π : ∀ i : P, Equiv.Perm (W i))
    (Y : (b : Fin q ⊕ Fin 7) → BlockParts (V := W) (s b))
    (labels : Bool → Fin q → Finset V),
    (∀ j : Side p false, (∑ v ∈ base start, weight v) ≤ ∑ v ∈ base j, weight v) ∧
    (∑ v ∈ base start, weight v) ≤ (4+(z:ℝ))/Fintype.card (Side p false) ∧
    (∀ w, core w = w.2.val) ∧ univ.map core = U ∧
    (∀ l i, (Y (.inl l) i).val =
      permutationImage (univ.biUnion (fun j : Option J => seed (l,j) i.1)) (π i)) ∧
    (∀ g i, (Y (.inr g) i).val =
      (univ.filter (fun l => group l = g)).biUnion (fun l => (Y (.inl l) i).val)) ∧
    (∀ b x, x ∈ ordinary → β*prop b*d x/8 ≤ ordinaryBlockPreferred (s b)
      (rextPreferredEnds core (M.neighboursInto (shore (pref x)) x)) (Y b)) ∧
    (∀ b x, x ∈ specialActive → prop b*d x/3 ≤ specialBlockPreferred (s b)
      (rextPreferredWeight M core (rextSamplerShore core shore (pref x)) x) (Y b)) ∧
    (∀ b (l : large),
      let A := rextPaletteCapacityInput M core (rextSamplerShore core shore l.1)
        (active.filter (fun x => pref x = !l.1))
      (13/8:ℝ)*fraction b*(family l.1).card ≤ A.statistic (prop b) (fraction b)
        (fun x => (d x:ℝ)) (blockPartsSelected (s b) (Y b))) ∧
    (∀ b, (blockPartsSelected (s b) (Y b)).map core = match b with
      | .inl l => labels false l ∪ labels true l
      | .inr g => (univ.filter (fun l => group l = g)).biUnion
          (fun l => labels false l ∪ labels true l)) ∧
    let O (i : I) (t : Fin q × J) :=
      recutPermutedCell seed (extendRecutPermutations π) (t.1,some t.2) (.inl i)
    let El (b : Bool) (l : Fin q) :=
      recutPermutedCell seed (extendRecutPermutations π) (l,none) (.inr b)
    RecutLabelledCore profile shore E base p q c e h ε O El labels ∧ ready start O El labels

/-- The jointly sampled palette bounds and labelled cells. -/
abbrev PreparedRecutLabelling {V I J X : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype X]
    {k : ℕ} (M : MultiGraph V) (shore E : Bool → Finset V) (base : I → Finset V)
    (p : I → Bool) (q : ℕ) (special low : Finset V) (palette : Fin q ⊕ Fin 7 → Finset (Fin k))
    (θ β ε : ℝ) (profile : X → Finset V) (z c e h : ℕ) (group : Fin q → Fin 7) : Prop :=
  PreparedRecutLabellingWith (J := J) M shore E base p q special low palette θ β ε
    profile z c e h group (fun _ _ _ _ => True)

/-- Attach a conclusion to the original sampled witness, preserving
the boundary, both palette levels and all incidence inequalities. -/
theorem PreparedRecutLabelling.with_conclusion
    {V I J X : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype X]
    {k q z c e h : ℕ} {M : MultiGraph V} {shore E : Bool → Finset V} {base : I → Finset V}
    {p : I → Bool} {special low : Finset V} {palette : Fin q ⊕ Fin 7 → Finset (Fin k)}
    {θ β ε : ℝ} {profile : X → Finset V} {group : Fin q → Fin 7}
    {ready : Side p false → (I → Fin q × J → Finset V) →
      (Bool → Fin q → Finset V) → (Bool → Fin q → Finset V) → Prop}
    (hSample : PreparedRecutLabelling (J := J) M shore E base p q special low palette θ β ε
      profile z c e h group)
    (hReady : ∀ start O El labels,
      RecutLabelledCore profile shore E base p q c e h ε O El labels → ready start O El labels) :
    PreparedRecutLabellingWith M shore E base p q special low palette θ β ε
      profile z c e h group ready := by
  obtain ⟨start,core,seed,π,Y,labels,hMin,hAvg,hCoreVal,hCore,hFine,hCoarse,hOrd,hSpecial,hCap,hBlocks,
    hLabels,_⟩ := hSample
  exact ⟨start,core,seed,π,Y,labels,hMin,hAvg,hCoreVal,hCore,hFine,hCoarse,hOrd,hSpecial,hCap,hBlocks,
    hLabels,hReady start _ _ _ hLabels⟩

set_option maxHeartbeats 700000 in
/-- Once the exterior palettes have been fixed, the same roles define
the minimum-weight boundary and the inputs to the joint recut labelling. -/
theorem exists_boundary_and_recut_labelling_for_palettes
    (q z : ℕ) (hq : 0 < q) (β θmin lambdaMin Ccore Cout testRate cellRate ε : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θmin) (hθβ : θmin ≤ β)
    (hLambda : 0 < lambdaMin) (hCcore : 0 < Ccore) (hCout : 0 ≤ Cout)
    (hRate : 0 ≤ testRate) (hCell : 0 < cellRate) (hε : 0 < ε) (hεOne : ε ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ {V I J X : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype X]
      {k : ℕ} (M : MultiGraph V) (shore E : Bool → Finset V) (base : I → Finset V)
      (p : I → Bool) [Nonempty (Side p false)] (special low : Finset V)
      (palette : Fin q ⊕ Fin 7 → Finset (Fin k)) (θ : ℝ)
      (profile : X → Finset V) (c e h a : ℕ) (group : Fin q → Fin 7),
      N ≤ k → 0 < k → (a:ℝ) ≤ η*k →
      Disjoint (shore false) (shore true) →
      Pairwise (fun i j => Disjoint (base i) (base j)) →
      (∀ b, let B := (univ : Finset I).filter (fun i => p i = b)
        B.card = h ∧ Disjoint (E b) (B.biUnion base) ∧
          E b ∪ B.biUnion base = shore b ∧ (E b).card = e) →
      (∀ i, (base i).card = q*Fintype.card J*c) →
      2 ≤ Fintype.card J*c → q ∣ e → (e = 0 ∨ 2*q ≤ e) →
      Function.Surjective group →
      (Fintype.card (I × (Fin q × J) × X):ℝ) ≤ testRate*k → cellRate*k ≤ (c:ℝ) →
      θmin ≤ θ → special.card ≤ z →
      (∀ b, lambdaMin ≤ ((palette b).card:ℝ)/k) →
      let U := shore false ∪ shore true
      let d (x : V) := M.degreeInto U x
      let active := Uᶜ \ low
      let ordinary := Uᶜ \ special
      (U.card:ℝ) ≤ Ccore*k → (Uᶜ.card:ℝ) ≤ Cout*k →
      (∀ v ∈ U, M.degree v ≤ a) → (∀ v ∈ ordinary, M.degree v ≤ k) →
      (∀ x ∈ ordinary, β*k ≤ (d x:ℝ)) →
      (∀ x ∈ ordinary, d x - (M.neighboursInto U x).card ≤ a ∨
        β*k ≤ min ((M.neighboursInto (shore false) x).card:ℝ)
          ((M.neighboursInto (shore true) x).card:ℝ)) →
      (∀ x ∈ active, θ*k ≤ (d x:ℝ)) →
      PreparedRecutLabelling (J := J) M shore E base p q special low palette θ β ε profile z c e h group := by
  let δ : ℝ := 1/(q:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η,hη,N,hSample⟩ := exists_joint_palette_labelling_of_recut
    β θmin δ (θmin/2^16) Ccore ((q+7)*Cout) ((q+7)*z) ((q+7)*2) testRate cellRate ε
    hβ hθ hδ (by positivity) hCcore (by positivity) (by positivity) (by positivity)
    hRate hCell hε hεOne
  let Nround := ⌈64/(lambdaMin*θmin)⌉₊
  let small := min η (min (β/10) (δ*θmin/4096))
  refine ⟨small,lt_min hη (lt_min (by positivity) (by positivity)),max N Nround,?_⟩
  intro V I J X _ _ _ _ k M shore E base p _ special low palette θ profile c e h a group
    hN hk ha hShore hDis hPart hBase hc hDiv hESize hGroup hCount hCellRate hTheta hz hf
    U d active ordinary hCoreSize hOutsideSize hDegree hOrdDegree hcOrd hOrd hActive
  let pref := rextPreferredSide M shore
  let role := exteriorPaletteRole (shore false) (shore true) low pref
  let specialActive := active ∩ special
  let family (b : Bool) := if b then palettePlusCopies (ends M) role univ
    else paletteMinusCopies (ends M) role univ
  let large := {b : Bool // θ*k/2^16 ≤ ((family b).card:ℝ)}
  let P := RecutPalettePart base E
  let W (i : P) := ↥(recutPart base E i.1)
  let prop := recutPaletteProportion group
  let fraction (b : Fin q ⊕ Fin 7) := ((palette b).card:ℝ)/k
  obtain ⟨start,hMin,hAvg⟩ := ExpandedCycleVisit.exists_boundary_for_prepared_palette_roles
    M base p false role special z hz θ k hDis
  obtain ⟨core,hCoreVal,hCore⟩ := exists_recut_palette_core_embedding shore E base p hShore hDis
    (fun b => ⟨(hPart b).2.1,(hPart b).2.2.1⟩)
  let Z (b : Bool) := active.filter (fun x => pref x = !b)
  let A (l : large) := rextPaletteCapacityInput M core (rextSamplerShore core shore l.1) (Z l.1)
  have hMass (l : large) : (A l).edgeCount = ((family l.1).card:ℝ) := by
    rw [show (A l).edgeCount = _ from rextPaletteCapacityInput_edgeCount M core
      (rextSamplerShore core shore l.1) (Z l.1),rextSamplerShore_map _ _ _ hCore]
    exact_mod_cast (prepared_correction_family_card M shore low l.1 hShore).symm
  have hLarge (l : large) : θmin/2^16*k ≤ (M.edgesWithin (shore l.1):ℝ) +
      ∑ x ∈ Z l.1, (M.degreeInto (shore l.1) x:ℝ) := by
    have he := prepared_correction_family_card M shore low l.1 hShore
    change (family l.1).card = _ at he
    rw [←Nat.cast_sum,←Nat.cast_add,←he,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTheta (Nat.cast_nonneg _))
      (by positivity : (0:ℝ) ≤ 2^16)).trans l.property
  have hBound (x : ℝ) (hx : small ≤ x) : (a:ℝ) ≤ x*k :=
    ha.trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  have hRounding : 64/(lambdaMin*θmin) ≤ (k:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right N Nround).trans hN)
  obtain ⟨ho,ho',hs,hs',hw,hl,hAdm⟩ := rext_joint_sampler_inputs M core shore hCore hShore
    (fun x : ↥ordinary => x.val) (fun x : ↥specialActive => x.val) active (fun l : large => l.val)
    k a β θmin δ lambdaMin (θmin/2^16) prop fraction hβ hβOne hθ hθβ hδ hLambda
    (fun b => (recut_palette_proportion_bounds group hq
      (fun g => by simpa only [Finset.nonempty_def,mem_filter,mem_univ,true_and] using hGroup g) b).1) hf hRounding
    (by simpa only [div_mul_eq_mul_div] using
      (hBound _ ((min_le_right _ _).trans (min_le_left _ _)) :
        (a:ℝ) ≤ (β/10)*k))
    (hBound _ ((min_le_right _ _).trans (min_le_right _ _))) hDegree
    (fun o => hOrdDegree o o.property)
    (disjoint_compl_right.mono_right sdiff_subset)
    (fun o => hcOrd o o.property) (fun o => hOrd o o.property)
    (fun x => (mem_inter.mp x.property).1)
    (fun x hx => (mul_le_mul_of_nonneg_right hTheta (Nat.cast_nonneg _)).trans (hActive x hx))
    hLarge
  have hOrder : (∑ i : P, (Fintype.card (W i):ℝ)) ≤ Ccore*k := by
    have hEq : Fintype.card (Σ i : P, W i) = U.card := by
      change Fintype.card (Σ i : P, W i) = (shore false ∪ shore true).card
      rw [←hCore,card_map,card_univ]
    rw [←Nat.cast_sum,←Fintype.card_sigma,hEq]
    exact hCoreSize
  have hOC : (ordinary.card:ℝ) ≤ Cout*k :=
    (by exact_mod_cast (card_le_card (sdiff_subset : ordinary ⊆ Uᶜ)) :
      (ordinary.card:ℝ) ≤ Uᶜ.card).trans hOutsideSize
  have hQC : specialActive.card ≤ z := (card_le_card inter_subset_right).trans hz
  have hLC : Fintype.card large ≤ 2 := by
    simpa only [Fintype.card_bool] using
      Fintype.card_le_of_injective (Subtype.val : large → Bool) Subtype.val_injective
  obtain ⟨seed,π,Y,labels,hSeedSize,hImage,hUnion,hPreferred,hSpecial,hCapacity,hLabels⟩ :=
    hSample (J := J) shore E base p profile q c e h group hq hc hShore hDis hPart hBase hDiv hESize
      (fun g => by simpa only [Finset.nonempty_def,mem_filter,mem_univ,true_and] using hGroup g)
      k hk ((le_max_left _ _).trans hN) a (Nat.cast_nonneg _) (hBound _ (min_le_left _ _))
      fraction le_rfl (fun b => hLambda.trans_le (hf b)) hOrder
      (by simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
          exact (mul_le_mul_of_nonneg_left hOC (by positivity)).trans_eq (by ring))
      (by simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
          exact_mod_cast (Nat.mul_le_mul_left (q+7) hQC))
      (by simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
          exact_mod_cast (Nat.mul_le_mul_left (q+7) hLC))
      hCount hCellRate
      (fun o : ↥ordinary => (d o:ℝ)) _ (fun x : ↥specialActive => (d x:ℝ)) _
      (fun x => (d x:ℝ)) A ho ho' hs hs' hw hl hAdm
  let s (b : Fin q ⊕ Fin 7) (i : P) := recutPaletteQuota (J := J) group c e b i.1
  have hFineHost (l : Fin q) :
      (blockPartsSelected (s (.inl l)) (Y (.inl l))).map core =
        labels false l ∪ labels true l :=
    recut_sampled_fine_block p core hCoreVal seed π (s (.inl l)) (Y (.inl l)) labels l
      (hImage l) hSeedSize (fun bit => hLabels.2.2.2.2.1 bit l)
  have hUnion' (g : Fin 7) (i : P) : (Y (.inr g) i).val =
      (univ.filter (fun l => group l = g)).biUnion (fun l => (Y (.inl l) i).val) := by
    ext x
    simpa only [mem_biUnion,mem_filter,mem_univ,true_and] using
      (Finset.ext_iff.mp (hUnion g i) x)
  refine ⟨start,core,seed,π,Y,labels,hMin,hAvg,hCoreVal,hCore,hImage,hUnion',
    fun b x hx => hPreferred b ⟨x,hx⟩,fun b x hx => hSpecial b ⟨x,hx⟩,?_,?_,hLabels,trivial⟩
  · intro b l
    change (13/8:ℝ)*fraction b*(family l.1).card ≤
      (A l).statistic (prop b) (fraction b) (fun x => (d x:ℝ))
        (blockPartsSelected (fun i => recutPaletteQuota (J := J) group c e b i.1) (Y b))
    simpa only [←hMass l] using hCapacity b l
  · intro b
    cases b with
    | inl l => exact hFineHost l
    | inr g =>
      have h := sampled_coarse_block_eq_union core group s Y (fun g i => by
        ext x
        simpa only [mem_biUnion,mem_filter,mem_univ,true_and] using
          (Finset.ext_iff.mp (hUnion' g i) x)) g
      simp only [hFineHost] at h
      ext v
      simpa only [s,mem_biUnion,mem_filter,mem_univ,true_and] using Finset.ext_iff.mp h v

end OverfullWork.ChenShan
