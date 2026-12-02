module

public import OverfullWork.ChenShanFixedDensityLabelledRecut
public import OverfullWork.ChenShanAmbientRecutPalettes
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies
  DirectedClusterQuotient DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

private theorem map_indexed_union {W V A : Type*}
    (emb : W ↪ V) (S : Finset A) (F : A → Finset W) :
    (S.biUnion F).map emb = S.biUnion (fun i => (F i).map emb) := by
  ext x
  simp only [mem_map,mem_biUnion]
  constructor
  · rintro ⟨v,⟨i,hi,hv⟩,rfl⟩
    exact ⟨i,hi,v,hv,rfl⟩
  · rintro ⟨i,hi,v,hv,rfl⟩
    exact ⟨v,⟨i,hi,hv⟩,rfl⟩

variable {W V I : Type*} [Fintype W] [Fintype I]
  {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
  {kMin K f q L cellMin bOther m₀ : ℕ}

/-- Carry the fixed-density recut into the ambient graph by one embedding.
The mapped shores are exactly the old shores minus the mapped deletions. -/
theorem FixedDensityRecut.ambient_partition
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (emb : W ↪ V) :
    let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
    let Y := (R.del false ∪ R.del true).map emb
    let base (i : I) := (cluster R.retained i).map emb
    let E (b : Bool) := (R.pool b).map emb
    Disjoint (A false) (A true) ∧ Y ⊆ A false ∪ A true ∧
    Y.card ≤ 2*(bOther*(12*K*q*(2*(L+1)))) ∧
    Pairwise (fun i j => Disjoint (base i) (base j)) ∧
    (∀ i, (base i).card = q*(3*(2*(L+1)))*R.cell) ∧
    ∀ b, let T := (univ : Finset I).filter (fun i => R.side i = b)
      A b \ Y = (R.shore b).map emb ∧
      (A b \ Y).card = R.m ∧ T.card = R.h ∧
      Disjoint (E b) (T.biUnion base) ∧
      E b ∪ T.biUnion base = A b \ Y ∧ (E b).card = R.extra := by
  intro A Y base E
  let old (b : Bool) := (univ : Finset W).filter (fun x => side x = b)
  have hSep : Disjoint (old false) (old true) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hSub : R.del false ∪ R.del true ⊆ old false ∪ old true :=
    union_subset ((R.deleted false).1.trans subset_union_left)
      ((R.deleted true).1.trans subset_union_right)
  have hY : Y ⊆ A false ∪ A true := by
    change (R.del false ∪ R.del true).map emb ⊆ (old false).map emb ∪ (old true).map emb
    rw [← map_union]
    exact map_subset_map.mpr hSub
  have hh : R.h ≤ K := by
    have hs := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hs
    have hK := R.cluster_upper
    omega
  have hBound (b : Bool) : (R.del b).card ≤ bOther*(12*K*q*(2*(L+1))) :=
    (R.deleted b).2.le.trans (by gcongr)
  have hTotal : Y.card ≤ 2*(bOther*(12*K*q*(2*(L+1)))) := by
    change ((R.del false ∪ R.del true).map emb).card ≤ _
    rw [card_map]
    have h := card_union_le (R.del false) (R.del true)
    have h₀ := hBound false
    have h₁ := hBound true
    omega
  refine ⟨(disjoint_map emb).mpr hSep,hY,hTotal,?_,?_,?_⟩
  · exact fun i j hij => (disjoint_map emb).mpr (clusters_disjoint R.retained hij)
  · intro i
    exact (card_map _).trans (R.recut_size i)
  · intro b T
    have hShore : A b \ Y = (R.shore b).map emb := by
      change (old b).map emb \ (R.del false ∪ R.del true).map emb = _
      rw [← Finset.map_sdiff]
      congr 1
      ext x
      simp only [FixedDensityRecut.shore,mem_sdiff,mem_union,not_or]
      change (x ∈ old b ∧ x ∉ R.del false ∧ x ∉ R.del true) ↔
        (x ∈ old b ∧ x ∉ R.del b)
      constructor
      · cases b <;> tauto
      · rintro ⟨hx,hn⟩
        cases b
        · exact ⟨hx,hn,fun h => (Finset.disjoint_left.mp hSep hx) ((R.deleted true).1 h)⟩
        · exact ⟨hx,(fun h => (Finset.disjoint_left.mp hSep ((R.deleted false).1 h)) hx),hn⟩
    have hMap : (T.biUnion (cluster R.retained)).map emb = T.biUnion base :=
      map_indexed_union emb T (cluster R.retained)
    obtain ⟨hCount,hDis,hCover,hSize⟩ := R.label_parts b
    refine ⟨hShore,?_,hCount,?_,?_,?_⟩
    · rw [hShore,card_map]
      exact R.shore_card b
    · rw [← hMap]
      exact (disjoint_map emb).mpr hDis
    · rw [hShore,← hMap]
      change (R.pool b).map emb ∪ _ = _
      rw [← map_union,hCover]
    · exact (card_map _).trans hSize

set_option maxHeartbeats 800000 in
/-- Prepare fixed-size palettes and sample their common labelling on the
actual embedded recut after the reduced graph is given. -/
theorem exists_ambient_palettes_of_fixed_density_recut_with_sizes
    (K q L bOther z : ℕ) (hK : 0 < K) (hq : 0 < q)
    (β θ₀ C degreeRate profileRate ε δ : ℝ) (hδ : 0 < δ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hProfileRate : 0 ≤ profileRate)
    (hε : 0 < ε) (hεOne : ε ≤ 1) :
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    let J := ExpandedCycleVisit × Fin (2*(L+1))
    ∃ cap : ℝ, 0 < cap ∧ ∃ N : ℕ,
    ∀ {W V I X : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
      {D : Digraph W} {side : W → Bool} {ν τ α d regε θMax : ℝ}
      {kMin f cellMin m₀ k k₁ k₂ : ℕ}
      (R : FixedDensityRecut (I := I) D side ν τ α d regε θMax kMin K f q L cellMin bOther m₀)
      (emb : W ↪ V) (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (special : Finset V) (a : ℕ) (profile : X → Finset V) (group : Fin q → Fin 7),
      let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
      let Y := (R.del false ∪ R.del true).map emb
      let shore (b : Bool) := (R.shore b).map emb
      let E (b : Bool) := (R.pool b).map emb
      let base (i : I) := (cluster R.retained i).map emb
      let M' := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
      ExteriorPaletteSizes q k k₁ k₂ (β/2) θmin δ → N ≤ k → (a:ℝ) ≤ cap*k → 2 ≤ cellMin →
      (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
      (Fintype.card X:ℝ) ≤ profileRate*k → Function.Surjective group →
      (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
      Even (Fintype.card V) →
      (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
      (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
      (∀ x ∉ A false ∪ A true, x ∉ special →
        β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
        (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
          β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
            ((M.neighboursInto (A true) x).card:ℝ))) →
      special.card ≤ z →
      ExteriorMatchingDegrees M' (shore false) (shore true) k θmin δ ∧
      ∃ (θ : ℝ) (low : Finset V) (balanced : M'.EdgeColoring k)
        (colour : Copies M' → Fin k) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
        ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ M'
          (shore false) (shore true) θ low balanced colour k₁ k₂ P ∧
        PreparedRecutLabelling (J := J) M' shore E base R.side q special low P θ (β/2) ε
          profile z R.cell R.extra R.h group := by
  intro θmin J
  let maxRemoved := 2*(bOther*(12*K*q*(2*(L+1))))
  let tests : ℝ := ((K:ℝ)*(q*(3*(2*(L+1))))*profileRate)
  let cells : ℝ := 1/(degreeRate*(4*K*(q*(3*(2*(L+1))))))
  have hTests : 0 ≤ tests := by dsimp [tests]; positivity
  have hCells : 0 < cells := by dsimp [cells]; positivity
  obtain ⟨cap,hcap,N,hPalettes⟩ := exists_palettes_and_labelling_after_recut_with_sizes
    q z maxRemoved hq β θ₀ C C tests cells ε δ hδ hβ hβOne hθ hθβ
    hC hC.le hTests hCells hε hεOne
  refine ⟨cap,hcap,N,?_⟩
  intro W V I X _ _ _ _ D side ν τ α d regε θMax kMin f cellMin m₀ k k₁ k₂ R emb M H _
    special a profile group A Y shore E base M' hSizes' hN ha hMin hk hHost hProfile hGroup
    hCross hEven hReg hSmall hColour hOld hz
  obtain ⟨hAB,hY,hRemoved,hDis,hSizes,hPartition⟩ := R.ambient_partition emb
  have hShore (b : Bool) : A b \ Y = shore b := (hPartition b).1
  have hCard (b : Bool) : (A b \ Y).card = R.m := (hPartition b).2.1
  let shore' (b : Bool) := if b then A true \ Y else A false \ Y
  have hShoreEq : shore' = shore := by
    funext b
    cases b
    · exact hShore false
    · exact hShore true
  have hCardJ : Fintype.card J = 3*(2*(L+1)) := by
    have hThree : Fintype.card ExpandedCycleVisit = 3 := by decide
    simp only [J,Fintype.card_prod,Fintype.card_fin,hThree]
  have hCell : 2 ≤ Fintype.card J*R.cell :=
    (hMin.trans R.cell_lower).trans (Nat.le_mul_of_pos_left _ (by rw [hCardJ]; omega))
  have hBound (S : Finset V) : (S.card:ℝ) ≤ C*k :=
    (by exact_mod_cast card_le_univ S : (S.card:ℝ) ≤ Fintype.card V).trans hHost
  let _ : Nonempty (Side R.side false) := Fintype.card_pos_iff.mp
    (by rw [R.side_card false]; exact R.h_pos)
  have hResult := hPalettes (J := J) M H (A false) (A true) Y special a E base R.side profile
    R.cell R.extra R.h group hSizes' hN ha hRemoved hAB hY hCross hEven
    ((hCard false).trans (hCard true).symm) hReg hSmall hColour hOld hz
    (hBound _) (hBound _) hDis (fun b => by
      have hp := (hPartition b).2.2
      cases b <;> exact hp)
    (fun i => by rw [hCardJ]; exact hSizes i) hCell R.extra_div R.extra_size hGroup
    (R.profile_test_count k profileRate hProfile) (R.cell_rate k degreeRate hDegreeRate hk hK hq)
  change ExteriorMatchingDegrees M' (shore' false) (shore' true) k θmin δ ∧
    ∃ (θ : ℝ) (low : Finset V) (balanced : M'.EdgeColoring k)
    (colour : Copies M' → Fin k) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
    ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ M'
      (shore' false) (shore' true) θ low balanced colour k₁ k₂ P ∧
    PreparedRecutLabelling (J := J) M' shore' E base R.side q special low P θ (β/2) ε
      profile z R.cell R.extra R.h group at hResult
  exact hShoreEq ▸ hResult

/-- Prepare both palettes when their sizes can be chosen from (5.2)
without a prescribed number of rounds. -/
theorem exists_ambient_palettes_of_fixed_density_recut
    (K q L bOther z : ℕ) (hK : 0 < K) (hq : 0 < q)
    (β θ₀ C degreeRate profileRate ε : ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hProfileRate : 0 ≤ profileRate)
    (hε : 0 < ε) (hεOne : ε ≤ 1) :
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    let J := ExpandedCycleVisit × Fin (2*(L+1))
    ∃ δ cap : ℝ, 0 < δ ∧ 0 < cap ∧ ∃ N : ℕ,
    ∀ {W V I X : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
      {D : Digraph W} {side : W → Bool} {ν τ α d regε θMax : ℝ}
      {kMin f cellMin m₀ k : ℕ}
      (R : FixedDensityRecut (I := I) D side ν τ α d regε θMax kMin K f q L cellMin bOther m₀)
      (emb : W ↪ V) (M : MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (special : Finset V) (a : ℕ) (profile : X → Finset V) (group : Fin q → Fin 7),
      let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
      let Y := (R.del false ∪ R.del true).map emb
      let shore (b : Bool) := (R.shore b).map emb
      let E (b : Bool) := (R.pool b).map emb
      let base (i : I) := (cluster R.retained i).map emb
      let M' := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
      N ≤ k → (a:ℝ) ≤ cap*k → 2 ≤ cellMin →
      (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
      (Fintype.card X:ℝ) ≤ profileRate*k → Function.Surjective group →
      (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
      Even (Fintype.card V) →
      (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
      (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
      (∀ x ∉ A false ∪ A true, x ∉ special →
        β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
        (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
          β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
            ((M.neighboursInto (A true) x).card:ℝ))) →
      special.card ≤ z →
      ExteriorMatchingDegrees M' (shore false) (shore true) k θmin δ ∧
      ∃ (θ : ℝ) (low : Finset V) (balanced : M'.EdgeColoring k)
        (colour : Copies M' → Fin k) (k₁ k₂ : ℕ) (P : Fin q ⊕ Fin 7 → Finset (Fin k)),
        ExteriorPaletteCertificate q z k (β/2) θmin θ₀ δ M'
          (shore false) (shore true) θ low balanced colour k₁ k₂ P ∧
        PreparedRecutLabelling (J := J) M' shore E base R.side q special low P θ (β/2) ε
          profile z R.cell R.extra R.h group := by
  intro θmin J
  have hMin : 0 < θmin := by dsimp only [θmin]; positivity
  obtain ⟨δ,hδ,Nsize,hSizes⟩ :=
    exists_even_palette_sizes q hq (β/2) θmin (by positivity) hMin
  obtain ⟨cap,hCap,N,hHost⟩ :=
    exists_ambient_palettes_of_fixed_density_recut_with_sizes
      K q L bOther z hK hq β θ₀ C degreeRate profileRate ε δ hδ
      hβ hβOne hθ hθβ hC hDegreeRate hProfileRate hε hεOne
  refine ⟨δ,cap,hδ,hCap,max Nsize N,?_⟩
  intro W V I X _ _ _ _ D side ν τ α d regε θMax kMin f cellMin m₀ k R emb M H _
    special a profile group A Y shore E base M' hN ha hCell hk hBound hCount hGroup
    hCross hEven hReg hDegree hColour hOrd hSpecial
  obtain ⟨k₁,k₂,hSizes'⟩ := hSizes k ((le_max_left _ _).trans hN)
  have hFixed : ExteriorPaletteSizes q k k₁ k₂ (β/2) θmin δ := hSizes'
  obtain ⟨hDegrees,θ,low,balanced,colour,P,hPalette,hLabels⟩ :=
    hHost R emb M H special a profile group hFixed ((le_max_right _ _).trans hN)
      ha hCell hk hBound hCount hGroup hCross hEven hReg hDegree hColour hOrd hSpecial
  exact ⟨hDegrees,θ,low,balanced,colour,k₁,k₂,P,hPalette,hLabels⟩

/-- Pull the chosen cells and labels back to the core for the walk
cleaning. Each returned set maps to the original sampled set, and
the profile counts are preserved even for ambient profiles. -/
theorem recut_labelling_of_ambient_labelling
    {W V I J X : Type*} [Fintype W] [Fintype I] [Fintype J]
    (emb : W ↪ V) (profile : X → Finset V)
    (shore E : Bool → Finset W) (base : I → Finset W) (p : I → Bool)
    (q c e h : ℕ) (ε : ℝ)
    (O : I → Fin q × J → Finset V) (El labels : Bool → Fin q → Finset V)
    (hLabelled : RecutLabelledCore profile (fun b => (shore b).map emb) (fun b => (E b).map emb)
      (fun i => (base i).map emb) p q c e h ε O El labels) :
    ∃ O₀ El₀ labels₀,
      (∀ i t, (O₀ i t : Finset W).map emb = O i t) ∧
      (∀ b l, (El₀ b l : Finset W).map emb = El b l) ∧
      (∀ b l, (labels₀ b l : Finset W).map emb = labels b l) ∧
      RecutLabelledCore (fun j => univ.filter (fun x => emb x ∈ profile j))
        shore E base p q c e h ε O₀ El₀ labels₀ := by
  let pull (S : Finset V) := (univ : Finset W).filter (fun x => emb x ∈ S)
  have hPull (S : Finset V) (hS : S ⊆ univ.map emb) : (pull S).map emb = S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hv).2
    · intro hx
      obtain ⟨v,_,rfl⟩ := mem_map.mp (hS hx)
      exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hCount (S : Finset W) (T : Finset V) :
      profileCount S (pull T) = profileCount (S.map emb) T := by
    have hInter : (S ∩ pull T).map emb = S.map emb ∩ T := by
      ext x
      constructor
      · rintro hx
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
        exact mem_inter.mpr ⟨mem_map.mpr ⟨v,(mem_inter.mp hv).1,rfl⟩,
          (mem_filter.mp (mem_inter.mp hv).2).2⟩
      · intro hx
        obtain ⟨hm,ht⟩ := mem_inter.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hm
        exact mem_map.mpr ⟨v,mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,ht⟩⟩,rfl⟩
    simp only [profileCount,← hInter,card_map]
  rcases hLabelled with ⟨hCover,hCells,hDis,hEl,hLabels,hShore,hLabelDis,hLabelCard⟩
  let O₀ i t := pull (O i t)
  let El₀ b l := pull (El b l)
  let labels₀ b l := pull (labels b l)
  have hSpan (S : Finset W) : S.map emb ⊆ univ.map emb := map_subset_map.mpr (subset_univ _)
  have hO₀ (i) (t : Fin q × J) : (O₀ i t).map emb = O i t :=
    hPull _ ((hCells i t.1 t.2).2.1.trans (hSpan _))
  have hEl₀ b l : (El₀ b l).map emb = El b l :=
    hPull _ (((hEl b).2.2 l).1.trans (hSpan _))
  have hLabels₀ b l : (labels₀ b l).map emb = labels b l := by
    apply hPull
    exact (subset_biUnion_of_mem _ (mem_univ l)).trans (by rw [hShore b]; exact hSpan _)
  refine ⟨O₀,El₀,labels₀,hO₀,hEl₀,hLabels₀,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    apply Finset.map_injective emb
    simpa only [map_indexed_union,hO₀] using hCover i
  · intro i l j
    obtain ⟨hSize,hSub,hProfile⟩ := hCells i l j
    refine ⟨by rw [← card_map (f := emb),hO₀]; exact hSize,?_,?_⟩
    · apply (map_subset_map (f := emb)).mp
      rwa [hO₀]
    · intro x hx
      change ε*((base i).card:ℝ) ≤ profileCount (base i) (pull (profile x)) at hx
      rw [hCount,← card_map (f := emb)] at hx
      change |profileCount (O₀ i (l,j)) (pull (profile x)) -
        profileCount (base i) (pull (profile x))/(q*Fintype.card J:ℕ)| ≤
        ε*(profileCount (base i) (pull (profile x))/(q*Fintype.card J:ℕ))
      rw [hCount,hCount,hO₀]
      exact hProfile x hx
  · intro x y hxy
    apply (disjoint_map emb).mp
    simpa only [hO₀] using hDis hxy
  · intro b
    obtain ⟨hSep,hUnion,hEach⟩ := hEl b
    refine ⟨?_,?_,?_⟩
    · intro l l' hne
      apply (disjoint_map emb).mp
      simpa only [hEl₀] using hSep hne
    · apply Finset.map_injective emb
      simpa only [map_indexed_union,hEl₀] using hUnion
    · intro l
      obtain ⟨hSub,hSize⟩ := hEach l
      constructor
      · apply (map_subset_map (f := emb)).mp
        rwa [hEl₀]
      · rw [← card_map (f := emb),hEl₀]
        exact hSize
  · intro b l
    apply Finset.map_injective emb
    simpa only [map_union,map_indexed_union,hO₀,hEl₀,hLabels₀] using hLabels b l
  · intro b
    apply Finset.map_injective emb
    simpa only [map_indexed_union,hLabels₀] using hShore b
  · intro x y hxy
    apply (disjoint_map emb).mp
    simpa only [hLabels₀] using hLabelDis hxy
  · intro b l
    rw [← card_map (f := emb),hLabels₀]
    exact hLabelCard b l

/-- Use the exact divisibility of the recut to obtain insertion pools
for the cells of its anchored walk, preserving all cleaning data. -/
theorem FixedDensityRecut.anchored_with_insertion_pools
    {W I X Labels T : Type*} [Fintype W] [Fintype I] [Fintype Labels] [Fintype T]
    {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (start : I) (profiles : X → Finset W) (κ tol profileError : ℝ) :
    let q := Fintype.card (Labels × Fin f × T)
    ∀ (O : I → Fin q × (ExpandedCycleVisit × Fin (2*(L+1))) → Finset W)
      (El labels : Bool → Fin q → Finset W),
      0 < q →
      AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
        (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
        profiles O El labels R.cell R.extra R.h κ tol profileError →
      AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
        (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
        profiles O El labels R.cell R.extra R.h κ tol profileError
        (RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*q)) labels) := by
  intro q O El labels hq hClean
  obtain ⟨g,tail,w,hCycle,hSide,hCross,hLoop,hSame,hNext,hReq,hRoute,
    C,lost,hCell,hDis,hIn,hCover,hLabelDis,hExceptional,hSize,hLost,hPos,hLoss,hSub,hSep,hSuper,_⟩ :=
    hClean
  have hMass : R.h*(q*(3*(2*(L+1)))*R.cell)+R.extra = 3*R.h*q*(R.m/(3*R.h*q)) :=
    R.recut_mass.symm.trans R.target_mass
  have hPools := recut_insertion_pools_of_cells R.side R.cell R.extra R.h
    (R.m/(3*R.h*q)) lost labels (recutWalkCell O) C R.side_card
    hq R.h_pos (by omega) R.extra_div R.target_div hMass hSize
    (fun a z => ⟨(hSub a z).1,(hSub a z).2.1⟩) hIn hDis
  exact ⟨g,tail,w,hCycle,hSide,hCross,hLoop,hSame,hNext,hReq,hRoute,
    C,lost,hCell,hDis,hIn,hCover,hLabelDis,hExceptional,hSize,hLost,hPos,hLoss,hSub,hSep,hSuper,hPools⟩

/-- The cleaned walk runs from the sampled boundary. Its input
sets are exactly the preimages of the sampled ordinary cells,
exceptional cells and shore labels. -/
theorem FixedDensityRecut.clean_sampled_palette_labelling
    {W V I X Labels T : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
    [Fintype Labels] [Fintype T]
    {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k z : ℕ}
    (κ tol profileError : ℝ)
    (emb : W ↪ V) (profile : X → Finset V)
    (M : MultiGraph V) (special low : Finset V) (θ β : ℝ) :
    let q := Fintype.card (Labels × Fin f × T)
    let J := ExpandedCycleVisit × Fin (2*(L+1))
    let profiles (j : X) := (univ : Finset W).filter (fun v => emb v ∈ profile j)
    ∀ (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax
        kMin K f q L cellMin bOther m₀)
      (palette : Fin q ⊕ Fin 7 → Finset (Fin k)) (group : Fin q → Fin 7),
      let shore (b : Bool) := (R.shore b).map emb
      let E (b : Bool) := (R.pool b).map emb
      let base (i : I) := (cluster R.retained i).map emb
      (∀ (ready : Side R.side false → (I → Fin q × J → Finset W) →
          (Bool → Fin q → Finset W) → (Bool → Fin q → Finset W) → Prop),
        (∃ start O El labels, ready start O El labels ∧
          RecutLabelledCore profiles R.shore R.pool (cluster R.retained) R.side q
            R.cell R.extra R.h profileError O El labels) →
        ∃ (start : Side R.side false), ∃ O El labels, ready start O El labels ∧
          AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
            (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
            profiles O El labels R.cell R.extra R.h κ tol profileError) →
      PreparedRecutLabelling (J := J) M shore E base R.side q special low palette θ β profileError
        profile z R.cell R.extra R.h group →
      0 < q →
      PreparedRecutLabellingWith (J := J) M shore E base R.side q special low palette θ β
        profileError profile z R.cell R.extra R.h group (fun start O El labels =>
        ∃ (O₀ : I → Fin q × J → Finset W) (El₀ labels₀ : Bool → Fin q → Finset W),
          (∀ i t, (O₀ i t).map emb = O i t) ∧
          (∀ b l, (El₀ b l).map emb = El b l) ∧
          (∀ b l, (labels₀ b l).map emb = labels b l) ∧
          AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
            (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
            profiles O₀ El₀ labels₀ R.cell R.extra R.h κ tol profileError
            (RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*q)) labels₀)) := by
  intro q J profiles R palette group shore E base clean sample hq
  apply sample.with_conclusion
  intro start O El labels hLabels
  obtain ⟨O₀,El₀,labels₀,hO,hEl,hMapLabels,hCore⟩ := recut_labelling_of_ambient_labelling
    emb profile R.shore R.pool (cluster R.retained) R.side q R.cell R.extra R.h
    profileError O El labels hLabels
  obtain ⟨start',O',El',labels',hSame,hClean⟩ :=
    clean (fun b C F S => b = start ∧ C = O₀ ∧ F = El₀ ∧ S = labels₀)
      ⟨start,O₀,El₀,labels₀,⟨rfl,rfl,rfl,rfl⟩,hCore⟩
  rw [hSame.1,hSame.2.1,hSame.2.2.1,hSame.2.2.2] at hClean
  exact ⟨O₀,El₀,labels₀,hO,hEl,hMapLabels,
    R.anchored_with_insertion_pools start profiles κ tol profileError O₀ El₀ labels₀ hq hClean⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
