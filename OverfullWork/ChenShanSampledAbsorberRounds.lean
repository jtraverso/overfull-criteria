module

public import OverfullWork.ChenShanSampledAnchoredRecut
public import OverfullWork.ChenShanSpecialFactorScales
public import OverfullWork.ChenShanExteriorRecutBiSetup
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v

/-- The original regular graph bounds the degree relative to the retained
shore size once the bounded deletions and exterior cap fit their budgets. -/
theorem FixedDensityRecut.absorber_degree_range
    {W V I : Type*} [Fintype W] [Fintype V] [Fintype I]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj] (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ k a : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f q L cellMin bOther m₀)
    (hm₀ : 0 < m₀) (hα : 0 < α)
    (hSides : ∀ b, Fintype.card (Side side b) = m₀)
    (hMinimum : ∀ x, α*(m₀:ℝ) ≤ (inDegree (retainedDigraph (H.comap emb)) x:ℝ))
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hCap : (a:ℝ) ≤ k/4)
    (hDeletion : 4*(2*(bOther*(12*K*q*(2*(L+1))))) ≤ m₀) :
    let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
    (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
    (∀ v ∈ A false ∪ A true, M.degree v ≤ a) →
    0 < k ∧ α*R.m ≤ (k:ℝ) ∧ k ≤ 2*R.m := by
  intro A hCross hDegree
  let Y := (R.del false ∪ R.del true).map emb
  obtain ⟨_,_,hRemoved,_,_,hPartition⟩ := R.ambient_partition emb
  have hCard (b : Bool) : (A b).card = m₀ := by
    rw [show A b = _ from rfl,card_map,← Fintype.card_subtype]
    exact hSides b
  have hRetained : R.m ≤ m₀ :=
    ((hPartition false).2.1.symm.trans_le (card_le_card sdiff_subset)).trans_eq (hCard false)
  have hLoss : m₀ ≤ R.m+Y.card := by
    have hh := card_sdiff_add_card_inter (A false) Y
    rw [hCard false,(hPartition false).2.1] at hh
    have hi : (A false ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    omega
  obtain ⟨v,hv⟩ := card_pos.mp ((hCard false).symm ▸ hm₀)
  obtain ⟨x,_,rfl⟩ := mem_map.mp hv
  have hDegreeLower : inDegree (retainedDigraph (H.comap emb)) x ≤ H.degree (emb x) := by
    rw [← H.card_neighborFinset_eq_degree]
    unfold inDegree inNeighbours
    rw [← card_map emb]
    apply card_le_card
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact (H.mem_neighborFinset _ _).mpr
      (show H.Adj (emb w) (emb x) from (mem_filter.mp hw).2).symm
  have hDegreeUpper : H.degree (emb x) ≤ m₀ := by
    rw [← hCard true,← H.card_neighborFinset_eq_degree]
    apply card_le_card
    intro y hy
    rcases hCross _ _ ((H.mem_neighborFinset _ _).mp hy) with h | h
    · exact h.2
    · exact (Finset.disjoint_left.mp (R.ambient_partition emb).1 hv h.1).elim
  have hk := hRegular (emb x)
  rw [MultiGraph.degree_addCopies,MultiGraph.degree_ofSimpleGraph] at hk
  have hLower : α*(m₀:ℝ) ≤ k :=
    (hMinimum x).trans (by exact_mod_cast hDegreeLower.trans (by omega))
  have hUpper : k ≤ m₀+a := by
    have h := hDegree (emb x) (mem_union_left _ hv)
    omega
  have hFour : 4*Y.card ≤ m₀ := (Nat.mul_le_mul_left _ hRemoved).trans hDeletion
  have hUpperR : (k:ℝ) ≤ (m₀:ℝ)+a := by exact_mod_cast hUpper
  have hLossR : (m₀:ℝ) ≤ (R.m:ℝ)+Y.card := by exact_mod_cast hLoss
  have hFourR : 4*(Y.card:ℝ) ≤ m₀ := by exact_mod_cast hFour
  refine ⟨?_,(mul_le_mul_of_nonneg_left (by exact_mod_cast hRetained) hα.le).trans hLower,?_⟩
  · exact_mod_cast (mul_pos hα (show 0 < (m₀:ℝ) by exact_mod_cast hm₀)).trans_le hLower
  · exact_mod_cast (show (k:ℝ) ≤ 2*R.m by linarith only [hUpperR,hLossR,hFourR,hCap])

/-- An anchored sample whose palettes use the rounds of its retained recut. -/
def SampledAnchoredRecutWithRounds
    {W V I X Labels T : Type*} [Fintype W] [Fintype V] [Fintype I] [Fintype X]
    [Fintype Labels] [Fintype T]
    {D : Digraph W} {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k z g : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    (profile : X → Finset V) (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (κ tol profileError β θmin θ₀ δ ρ ξ : ℝ) : Prop :=
  ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Labels × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ,
    SampledAnchoredRecut (Labels := Labels) (T := T) R emb H M special profile group
      κ tol profileError β θmin θ₀ δ (k := k) (z := z)
      (paletteSizes := fun s₁ s₂ => s₁ = 2*rounds.r₃ ∧ s₂ = 2*rounds.rDiamond)

set_option maxHeartbeats 1000000 in
/-- Choose the round counts only after the actual retained recut is
known, then sample palettes of those exact sizes. -/
theorem exists_sampled_anchored_recut_with_absorber_rounds
    (ν τ α densityCut θMax : ℝ) (kMin f cellMin bClean bOther z g : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ tol εMax profileError β θ₀ C degreeRate profileRate ρ : ℝ) (hρ : 0 < ρ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol) (hεMax : 0 < εMax)
    (hProfile : 0 < profileError) (hProfileOne : profileError ≤ 1)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hProfileRate : 0 ≤ profileRate)
    (ξCap : ℕ → {x : ℝ // 0 < x} := fun _ => ⟨1, by norm_num⟩)
    (extraCell : ℕ → ℝ → ℕ := fun _ _ => 0) :
    let L := ⌈72/(ν/4)^4⌉₊
    let q := Fintype.card (Labels × Fin f × T)
    let θmin := θ₀/(2^16*((z:ℝ)+1))^z
    ∃ ε ξ δ cap : ℝ, 0 < ε ∧ ε ≤ εMax ∧ 0 < ξ ∧ 0 < δ ∧ 0 < cap ∧
    ∃ N K Nk : ℕ, 0 < K ∧ ξ ≤ (ξCap K).val ∧
    ∀ {W : Type u} {V : Type*} {X : Type v} [Fintype W] [Fintype V] [Fintype X]
      (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
      (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V)
      (profile : X → Finset V) (group : Fin q → Fin 7),
      let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
      let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
      N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
      (∀ bit, Fintype.card (Side side bit) = m₀) →
      (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
      BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
      (Fintype.card X:ℝ) ≤ profileRate*k → Function.Surjective group →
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
        ∃ minCell ≥ max cellMin (extraCell K ξ),
        ∃ R : FixedDensityRecut (I := I) D side ν τ α (densityCut/2) ε θMax
          (max kMin (coarsePaletteClusterThreshold ρ α (β/2) θmin)) K f q L minCell bOther m₀,
        SampledAnchoredRecutWithRounds (Labels := Labels) (T := T) R emb H M special
          profile group κ tol profileError β θmin θ₀ δ ρ ξ (k := k) (z := z) (g := g) := by
  intro L q θmin
  let lower := max kMin (coarsePaletteClusterThreshold ρ α (β/2) θmin)
  obtain ⟨ε,hε,hεUpper,K,hK,hRecut⟩ :=
    exists_labelled_cleaned_recut_with_cell_threshold.{u,v}
      ν τ α densityCut θMax lower f bClean bOther Labels T κ tol εMax profileError
      hν hα hαOne hντ hτα hd hdν hdα hθMax hf hbClean hbOther hκ hκOne htol hεMax
  have hq : 0 < q := by
    dsimp only [q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos (Nat.mul_pos hf Fintype.card_pos)
  have hDiv : f ∣ q := by
    use Fintype.card Labels*Fintype.card T
    simp only [q,Fintype.card_prod,Fintype.card_fin]
    ring
  have hθmin : 0 < θmin := by dsimp only [θmin]; positivity
  obtain ⟨ξ,δ,hξ,hξCap,hδ,Nround,hRound⟩ := exists_recut_special_factor_palettes K f q L g
    hK hf hq hDiv ρ α (β/2) θmin hρ hα (by positivity) hθmin (ξCap := ξCap K)
  obtain ⟨cap,hCap,Nk,hPalette⟩ := exists_ambient_anchored_recut_with_sizes
    K f L bOther z hK Labels T hq κ tol β θ₀ C degreeRate profileRate profileError δ hδ
    hβ hβOne hθ hθβ hC hDegreeRate hProfileRate hProfile hProfileOne
  let needed := max 2 (max (max cellMin (extraCell K ξ)) Nround)
  obtain ⟨N,hHost⟩ := hRecut needed
  let deleted := 2*(bOther*(12*K*q*(2*(L+1))))
  refine ⟨ε,ξ,δ,min cap (1/4),hε,hεUpper,hξ,hδ,lt_min hCap (by norm_num),
    max N (max 1 (4*deleted)),K,Nk,hK,hξCap,?_⟩
  intro W V X _ _ _ emb H _ M side m₀ k a special profile group D A
    hN hNk ha hSides hCross hExp hMin hKbound hHostSize hProfileCount hGroup
    hEven hRegular hCore hColour hOrd hSpecial
  have hSideOf {x : W} {b : Bool} (hx : emb x ∈ A b) : side x = b := by
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    exact (emb.injective he) ▸ (mem_filter.mp hy).2
  have hCrossD x y (hxy : D.Adj x y) : side y = !side x := by
    rcases hCross _ _ hxy with h | h
    · simp [hSideOf h.1,hSideOf h.2]
    · simp [hSideOf h.1,hSideOf h.2]
  obtain ⟨I,hI,minCell,hCell,R,hClean⟩ := hHost D side m₀ ((le_max_left _ _).trans hN)
    hSides hCrossD (fun x y h => (show H.Adj (emb x) (emb y) from h).symm) hExp hMin
  let _ := hI
  have hm₀ : 0 < m₀ := Nat.zero_lt_one.trans_le ((le_max_left _ _).trans
    ((le_max_right _ _).trans hN))
  have hFourth : (a:ℝ) ≤ (k:ℝ)/4 := by
    have h := ha.trans (mul_le_mul_of_nonneg_right (min_le_right cap (1/4)) (Nat.cast_nonneg _))
    linarith only [h]
  obtain ⟨hk,hDegree,hDegreeUpper⟩ := R.absorber_degree_range emb H M hm₀ hα
    hSides hMin hRegular hFourth ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    hCross hCore
  have hMinOrder : coarsePaletteClusterThreshold ρ α (β/2) θmin ≤ Fintype.card (Copy (Fin f) I) := by
    have hBase := (le_max_right _ _).trans R.cluster_lower
    simp only [Copy,Fintype.card_prod,Fintype.card_fin,show Fintype.card ExpandedCycleVisit = 3 by decide]
    exact hBase.trans ((Nat.le_mul_of_pos_right _ (by decide)).trans (Nat.le_mul_of_pos_left _ hf))
  obtain ⟨rounds,hSizes⟩ := hRound R
    ((le_max_right _ _).trans ((le_max_right _ _).trans hCell)) hk hDegree hDegreeUpper hMinOrder
  have hCap' : (a:ℝ) ≤ cap*k :=
    ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  refine ⟨I,hI,minCell,?_,R,?_⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hCell)
  refine ⟨rounds,?_⟩
  exact hPalette R emb M H special a profile group hSizes hNk hCap'
    ((le_max_left _ _).trans hCell) hKbound hHostSize hProfileCount hGroup
    hCross hEven hRegular hCore hColour hOrd hSpecial (hClean _)

/-- Matchings and reserves with the round counts used for both palettes. -/
def SampledRecutMatchingFamiliesWithRounds
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (β θmin εFinal d₀ ρ ξ : ℝ) : Prop :=
  ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
      (Fintype.card (Labels × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ,
    SampledRecutMatchingFamilies (Labels := Labels) (T := T) emb H M special R group
      β θmin εFinal d₀ (k := k)
      (paletteSizes := fun s₁ s₂ => s₁ = 2*rounds.r₃ ∧ s₂ = 2*rounds.rDiamond)

/-- Transfer, sample the reserves, and select matchings while retaining
the very same round counts as the anchored sample. -/
theorem FixedDensityRecut.complete_anchored_matching_families_with_rounds
    {W V I Labels : Type*} {T : Type}
    [Fintype W] [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    [Nonempty Labels] [Nonempty T]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ k z g : ℕ}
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
    (ρ ξ : ℝ) :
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
    SampledAnchoredRecutWithRounds (Labels := Labels) (T := T) R emb H M special
      profile group p.κ cleanTol profileError β θmin θ₀ δ ρ ξ (k := k) (z := z) (g := g) →
    SampledRecutMatchingFamiliesWithRounds (Labels := Labels) (T := T) emb H M special
      R group β θmin εFinal d₀ ρ ξ (k := k) (g := g) := by
  intro q p₁ p₂ hOrder hBudget hBoundary hq hGroup hScales hSample
  obtain ⟨rounds,hSelected⟩ := hSample
  exact ⟨rounds,R.complete_anchored_matching_families emb H M special profile group p
    cleanTol profileError β θmin θ₀ δ θMove μ σ ηMove εTest γ weightError dTest εFinal d₀
    hp hf hα hαOne hγ hγMax hSides hCross hDegree hη hDensity hProfile hProfMax hCleanMax
    hProfiles hMargins hν hMove hdTest hdTestUpper hWeight hβ hβOne hθmin hθ₀ hδ
    ηMax γMax tol Nnum hMin hOrder hBudget hBoundary hq hGroup hScales hSelected⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
