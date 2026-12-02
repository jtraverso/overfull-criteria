module

public import OverfullWork.ChenShanColourableCoreTrimming
public import OverfullWork.ChenShanPreparedRecutLabelling
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies BiUniversalWalkPadding
open scoped Classical

/-- Exterior degree data on the same two shores as the sampled palettes. -/
def ExteriorMatchingDegrees {V : Type*} [Fintype V] (N : MultiGraph V)
    (A B : Finset V) (k : ℕ) (θmin δ : ℝ) : Prop :=
  0 < k ∧ Even (Fintype.card V) ∧
  (∀ v ∈ (A ∪ B)ᶜ, N.degree v = k) ∧
  (∑ v ∈ A, N.degree v) = ∑ v ∈ B, N.degree v ∧
  ∃ cap : ℕ, (cap:ℝ) ≤ δ*θmin*k/4 ∧ ∀ v ∈ A ∪ B, N.degree v ≤ cap

set_option maxHeartbeats 900000 in
/-- Jointly sample the boundary and labels on the ambient recut with
the two specified palette sizes, keeping its degree and balance data. -/
theorem exists_palettes_and_labelling_after_recut_with_sizes
    (q z maxRemoved : ℕ) (hq : 0 < q)
    (β θ₀ Ccore Cout testRate cellRate ε δ : ℝ) (hδ : 0 < δ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hCcore : 0 < Ccore) (hCout : 0 ≤ Cout) (hRate : 0 ≤ testRate)
    (hCell : 0 < cellRate) (hε : 0 < ε) (hεOne : ε ≤ 1) :
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ cap : ℝ, 0 < cap ∧ ∃ N : ℕ,
    ∀ {V I J X : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype X]
      {k k₁ k₂ : ℕ} (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (A B Y special : Finset V) (a : ℕ)
      (E : Bool → Finset V) (base : I → Finset V)
      (p : I → Bool) [Nonempty (Side p false)]
      (profile : X → Finset V) (c e h : ℕ) (group : Fin q → Fin 7),
      ExteriorPaletteSizes q k k₁ k₂ (β/2) θmin δ → N ≤ k → (a:ℝ) ≤ cap*k → Y.card ≤ maxRemoved →
      Disjoint A B → Y ⊆ A ∪ B →
      (∀ x y, H.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) →
      Even (Fintype.card V) → (A \ Y).card = (B \ Y).card →
      (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
      (∀ v ∈ A ∪ B, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
      (∀ x ∉ A ∪ B, x ∉ special →
        β*k ≤ (M.degreeInto (A ∪ B) x:ℝ) ∧
        (M.degreeInto (A ∪ B) x - (M.neighboursInto (A ∪ B) x).card ≤ a ∨
          β*k ≤ min ((M.neighboursInto A x).card:ℝ) ((M.neighboursInto B x).card:ℝ))) →
      special.card ≤ z →
      let shore : Bool → Finset V := fun b => if b then B \ Y else A \ Y
      let U := shore false ∪ shore true
      let R := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
      (U.card:ℝ) ≤ Ccore*k → (Uᶜ.card:ℝ) ≤ Cout*k →
      Pairwise (fun i j => Disjoint (base i) (base j)) →
      (∀ b, let T := (univ : Finset I).filter (fun i => p i = b)
        T.card = h ∧ Disjoint (E b) (T.biUnion base) ∧
          E b ∪ T.biUnion base = shore b ∧ (E b).card = e) →
      (∀ i, (base i).card = q*Fintype.card J*c) →
      2 ≤ Fintype.card J*c → q ∣ e → (e = 0 ∨ 2*q ≤ e) →
      Function.Surjective group →
      (Fintype.card (I × (Fin q × J) × X):ℝ) ≤ testRate*k → cellRate*k ≤ (c:ℝ) →
      ExteriorMatchingDegrees R (shore false) (shore true) k θmin δ ∧
      ∃ (θ : ℝ) (low : Finset V) (balanced : R.EdgeColoring k)
        (colour : Copies R → Fin k) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
        ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ R
          (shore false) (shore true) θ low balanced colour k₁ k₂ P ∧
        PreparedRecutLabelling (J := J) R shore E base p q special low P θ (β/2) ε profile z c e h group := by
  intro θmin
  have hHalf : 0 < β/2 := by positivity
  have hHalfOne : β/2 ≤ 1 := by linarith only [hβOne]
  have hMin : 0 < θmin := by dsimp [θmin]; positivity
  have hMinHalf : θmin ≤ β/2 := by
    refine (div_le_self hθ.le ?_).trans hθβ
    exact one_le_pow₀ (by nlinarith only [Nat.cast_nonneg (α := ℝ) z])
  obtain ⟨ζ,hζ,Npalette,hPalettes⟩ :=
    exists_two_exterior_palette_families_with_sizes q z Cout Ccore (β/2) θ₀ δ hδ
      hCout hHalfOne hθ hθβ
  obtain ⟨η,hη,Nlabel,hLabelling⟩ :=
    exists_boundary_and_recut_labelling_for_palettes q z hq (β/2) θmin δ
      Ccore Cout testRate cellRate ε hHalf hHalfOne hMin hMinHalf hδ hCcore hCout
      hRate hCell hε hεOne
  let budget := min η (min (ζ/(4*Ccore)) (min (1/4) (δ*θmin/4)))
  have hBudget : 0 < budget :=
    lt_min hη (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  let cap := min (β/20) (budget/2)
  let room := min (β/4) (budget/2)
  have hRoom : 0 < room := lt_min (by positivity) (by positivity)
  let Nroom := ⌈(maxRemoved:ℝ)/room⌉₊
  refine ⟨cap,lt_min (by positivity) (by positivity),
    max (max Npalette Nlabel) (max 1 Nroom),?_⟩
  intro V I J X _ _ _ _ k k₁ k₂ M H _ A B Y special a E base p _ profile c e h group
    hSizes hN hCap hRemoved hAB hY hCross hEven hSize hRegular hSmall hColour hOld hZ
    shore U R hCoreSize hOutSize hDisjoint hPart hCellSize hCellTwo hDiv hESize hGroup hTest hRateCell
  have hBase := (le_max_right (max Npalette Nlabel) (max 1 Nroom)).trans hN
  have hk : 0 < k := (le_max_left 1 Nroom).trans hBase
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hNroom : (maxRemoved:ℝ)/room ≤ k := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 1 Nroom).trans hBase)
  have hYBudget : (maxRemoved:ℝ) ≤ room*k := by
    simpa only [mul_comm] using (div_le_iff₀ hRoom).mp hNroom
  obtain ⟨hLoss,_,hCombined⟩ := recut_exterior_budgets
    a Y.card maxRemoved k β budget hRemoved hCap hYBudget
  have hSlack : 3*(a+Y.card) < k := by
    have hQuarter := hCombined.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hkr.le)
    exact_mod_cast (show (3:ℝ)*((a:ℝ)+Y.card) < k by linarith only [hQuarter,hkr])
  have hShore : Disjoint (shore false) (shore true) := hAB.mono sdiff_subset sdiff_subset
  have hSupport (x y : V) (hx : H.Adj x y) : x ∈ A ∪ B ∧ y ∈ A ∪ B :=
    (hCross x y hx).elim (fun p => ⟨mem_union_left _ p.1,mem_union_right _ p.2⟩)
      (fun p => ⟨mem_union_right _ p.1,mem_union_left _ p.2⟩)
  obtain ⟨hRColour,hParity,hSat,hBalance,hCoreCap⟩ :=
    exterior_palette_data_after_core_deletion M H A B Y hAB hY hCross
      k a hSize hRegular hSmall hColour hSlack
  have hRows (x : V) (hx : x ∈ Uᶜ) (hs : x ∉ special) :=
    ordinary_neighborhoods_after_recut M H A B Y special hSupport k a β
      hβOne hRegular hSmall hLoss hOld x (mem_compl.mp hx) hs
  have hShoreSize : ((shore false).card:ℝ) ≤ Ccore*k :=
    (by exact_mod_cast (card_le_card (subset_union_left : shore false ⊆ U)) :
      ((shore false).card:ℝ) ≤ U.card).trans hCoreSize
  have hConcentration : 4*Ccore*((a+Y.card:ℕ):ℝ) ≤ ζ*k := by
    have hLimit := hCombined.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hkr.le)
    have hDiv := (le_div_iff₀ (show 0 < 4*Ccore by positivity)).mp (show
      (a:ℝ)+Y.card ≤ (ζ*k)/(4*Ccore) by simpa only [div_mul_eq_mul_div] using hLimit)
    simpa only [Nat.cast_add,mul_comm] using hDiv
  have hThreshold := (le_max_left (max Npalette Nlabel) (max 1 Nroom)).trans hN
  obtain ⟨θ,low,balanced,colour,P,hCertificate⟩ :=
    hPalettes (shore false) (shore true) special (a+Y.card)
      hSizes hRColour ((le_max_left _ _).trans hThreshold) hShore (hParity hEven) hSat hBalance
      (fun v hv => hCoreCap v (mem_union_left _ hv)) hShoreSize hConcentration hOutSize hZ
      (fun x hx hs => (hRows x hx hs).1)
  have hOrd (x : V) (hx : x ∈ Uᶜ \ special) :
      R.degreeInto U x - (R.neighboursInto U x).card ≤ a+Y.card ∨
        (β/2)*k ≤ min ((R.neighboursInto (shore false) x).card:ℝ)
          ((R.neighboursInto (shore true) x).card:ℝ) := by
    rcases (hRows x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).2 with hRep | hBoth
    · exact Or.inl (hRep.trans (Nat.le_add_right _ _))
    · exact Or.inr hBoth
  have hData := hCertificate
  obtain ⟨hTheta,_,_,_,_,hActive,_,_,_,_,_,_,_,hPaletteSizes,_⟩ := hData
  have hFloor (b : Fin q ⊕ Fin 7) : δ ≤ ((P b).card:ℝ)/k := by
    have h := hPaletteSizes b
    rw [h.2]
    exact h.1
  have hMatchingCap : ((a+Y.card:ℕ):ℝ) ≤ δ*θmin*k/4 := by
    push_cast
    have h := hCombined.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hkr.le)
    exact h.trans_eq (by ring)
  refine ⟨⟨hk,hEven,hSat,hBalance,a+Y.card,hMatchingCap,hCoreCap⟩,
    θ,low,balanced,colour,P,hCertificate,?_⟩
  have hSamplerCap : ((a+Y.card:ℕ):ℝ) ≤ η*k := by
    push_cast
    exact hCombined.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hkr.le)
  exact hLabelling R shore E base p special low P θ profile c e h (a+Y.card) group
    ((le_max_right _ _).trans hThreshold) hk hSamplerCap
    hShore hDisjoint hPart hCellSize hCellTwo hDiv hESize hGroup hTest hRateCell
    hTheta hZ hFloor hCoreSize hOutSize hCoreCap
    (fun v hv => (hSat v (mem_sdiff.mp hv).1).le)
    (fun x hx => (hRows x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1)
    hOrd hActive

/-- Prepare and sample exterior palettes when the two sizes may be
chosen solely from the palette inequalities. -/
theorem exists_palettes_and_labelling_after_recut
    (q z maxRemoved : ℕ) (hq : 0 < q)
    (β θ₀ Ccore Cout testRate cellRate ε : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hCcore : 0 < Ccore) (hCout : 0 ≤ Cout) (hRate : 0 ≤ testRate)
    (hCell : 0 < cellRate) (hε : 0 < ε) (hεOne : ε ≤ 1) :
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ δ cap : ℝ, 0 < δ ∧ 0 < cap ∧ ∃ N : ℕ,
    ∀ {V I J X : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype X]
      {k : ℕ} (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (A B Y special : Finset V) (a : ℕ)
      (E : Bool → Finset V) (base : I → Finset V)
      (p : I → Bool) [Nonempty (Side p false)]
      (profile : X → Finset V) (c e h : ℕ) (group : Fin q → Fin 7),
      N ≤ k → (a:ℝ) ≤ cap*k → Y.card ≤ maxRemoved →
      Disjoint A B → Y ⊆ A ∪ B →
      (∀ x y, H.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) →
      Even (Fintype.card V) → (A \ Y).card = (B \ Y).card →
      (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
      (∀ v ∈ A ∪ B, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
      (∀ x ∉ A ∪ B, x ∉ special →
        β*k ≤ (M.degreeInto (A ∪ B) x:ℝ) ∧
        (M.degreeInto (A ∪ B) x - (M.neighboursInto (A ∪ B) x).card ≤ a ∨
          β*k ≤ min ((M.neighboursInto A x).card:ℝ) ((M.neighboursInto B x).card:ℝ))) →
      special.card ≤ z →
      let shore : Bool → Finset V := fun b => if b then B \ Y else A \ Y
      let U := shore false ∪ shore true
      let R := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
      (U.card:ℝ) ≤ Ccore*k → (Uᶜ.card:ℝ) ≤ Cout*k →
      Pairwise (fun i j => Disjoint (base i) (base j)) →
      (∀ b, let T := (univ : Finset I).filter (fun i => p i = b)
        T.card = h ∧ Disjoint (E b) (T.biUnion base) ∧
          E b ∪ T.biUnion base = shore b ∧ (E b).card = e) →
      (∀ i, (base i).card = q*Fintype.card J*c) →
      2 ≤ Fintype.card J*c → q ∣ e → (e = 0 ∨ 2*q ≤ e) →
      Function.Surjective group →
      (Fintype.card (I × (Fin q × J) × X):ℝ) ≤ testRate*k → cellRate*k ≤ (c:ℝ) →
      ExteriorMatchingDegrees R (shore false) (shore true) k θmin δ ∧
      ∃ (θ : ℝ) (low : Finset V) (balanced : R.EdgeColoring k)
        (colour : Copies R → Fin k) (k₁ k₂ : ℕ) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
        ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ R
          (shore false) (shore true) θ low balanced colour k₁ k₂ P ∧
        PreparedRecutLabelling (J := J) R shore E base p q special low P θ (β/2) ε profile z c e h group := by
  intro θmin
  have hMin : 0 < θmin := by dsimp only [θmin]; positivity
  obtain ⟨δ,hδ,Nsize,hSizes⟩ :=
    exists_even_palette_sizes q hq (β/2) θmin (by positivity) hMin
  obtain ⟨cap,hCap,N,hHost⟩ :=
    exists_palettes_and_labelling_after_recut_with_sizes
      q z maxRemoved hq β θ₀ Ccore Cout testRate cellRate ε δ hδ
      hβ hβOne hθ hθβ hCcore hCout hRate hCell hε hεOne
  refine ⟨δ,cap,hδ,hCap,max Nsize N,?_⟩
  intro V I J X _ _ _ _ k M H _ A B Y special a E base p _ profile c e h group
    hN ha hRemoved hAB hY hCross hEven hSides hReg hDegree hColour hOrd hSpecial
    shore U R hCore hOut hDisjoint hPartition hBase hCells hDiv hExtra hGroup hTests hRate'
  obtain ⟨k₁,k₂,hSizes'⟩ := hSizes k ((le_max_left _ _).trans hN)
  have hFixed : ExteriorPaletteSizes q k k₁ k₂ (β/2) θmin δ := hSizes'
  obtain ⟨hDegrees,θ,low,balanced,colour,P,hPalette,hLabel⟩ :=
    hHost M H A B Y special a E base p profile c e h group
      hFixed ((le_max_right _ _).trans hN) ha hRemoved hAB hY hCross hEven hSides
      hReg hDegree hColour hOrd hSpecial hCore hOut hDisjoint hPartition hBase
      hCells hDiv hExtra hGroup hTests hRate'
  exact ⟨hDegrees,θ,low,balanced,colour,k₁,k₂,P,hPalette,hLabel⟩

end OverfullWork.ChenShan
