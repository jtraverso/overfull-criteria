module

public import OverfullWork.ChenShanBoundaryFirstDeletion
public import OverfullWork.ChenShanBoundaryResidualFactorization
public import OverfullWork.ChenShanPerfectMatchingDecomposition

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies KLOS
open scoped Classical

universe u v

noncomputable local instance boundaryFactorizationCopyDecidableEq {V : Type*}
    (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

private theorem boundary_final_palette_slack (h ℓ a r₀ : ℕ) (hLarge : 24 ≤ h)
    (hHalf : 2 * ℓ ≤ h) (hBudget : 8 * (h - r₀ + a) ≤ h) :
    3 * max (a + 1) (h - r₀ + a) ≤ h - ℓ := by
  rw [mul_max]
  exact max_le (by omega) (by omega)

set_option maxHeartbeats 1900000 in
/-- Lemma 5.18. A heavy boundary pattern with at most four parts
gives a factorization. All three stages use a common order and
error threshold, starting with the given scaled matching law. -/
theorem lemma518_boundary_factorization (α c ν τ : ℝ) (t : ℕ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hc : 0 < c)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ α / 8) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type u} [Fintype V] {I : Type v} [Fintype I]
        (G : MultiGraph V) (k a : ℕ) (M : I → SimpleGraph V) (weight : I → ℝ)
        (A B : Finset V) (_hAB : Disjoint A B) (_hA : A.Nonempty)
        (p₀ : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V)),
      let Z := (A ∪ B)ᶜ
      let pWeight := boundaryPatternWeight (fun i => boundaryPatternOfMatching (M i) A B Z) weight
      N ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ k →
      G.IsRegularOfDegree k → (∀ X : Finset V, Odd X.card → k ≤ G.cutSize X) →
      (∀ i, 0 ≤ weight i) → (∑ i, weight i) = k →
      (∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e) →
      (∀ i v, ∃! w, (M i).Adj v w) →
      Z.card ≤ t → (a : ℝ) + 1 ≤ ε * Fintype.card V → c * k ≤ pWeight p₀ →
      p₀.internalPairs.card + (if B.Nonempty then 2 else 1) ≤ 4 →
      (∀ b : Bool, let S := if b then B else A
        S.Nonempty → α * (Fintype.card V : ℝ) ≤ S.card ∧
          ∃ Q : SimpleGraph ↥S, Q ≤ G.supportGraph.induce (S : Set V) ∧
            (∀ v, k - a ≤ Q.degree v) ∧ ExpandsInside Q ν τ univ) →
      ∃ C : G.EdgeColoring k, C.IsFactorization := by
  let δ := min 1 (c * α / 3)
  let γ := δ / 2
  let κ : ℝ := 1 / 8
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδOne : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ c * α / 3 := min_le_right _ _
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let σ₁ := min (δ / 8) (c * α / 30)
  have hσ₁ : 0 < σ₁ := lt_min (by positivity) (by positivity)
  have hσ₁small : σ₁ ≤ c * α / 30 := min_le_right _ _
  have hσ₁δ : σ₁ ≤ δ / 8 := min_le_left _ _
  obtain ⟨ε₁,ν₁,N₁,hε₁,hν₁,hFirst⟩ := exists_boundary_first_deletion.{u,v}
    α c ν τ σ₁ t hα hαOne hc hν hντ hτ hσ₁ hσ₁small (by linarith)
  obtain ⟨τ₀,hτ₀,hPiece⟩ := exists_boundary_piece_factorizer.{u,u} t γ hγ
  let σ₂ := min (τ₀ / 2) (1 / 4)
  have hσ₂ : 0 < σ₂ := lt_min (by positivity) (by norm_num)
  have hσ₂half : σ₂ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  let μ₁ := min ν₁ σ₁
  have hμ₁ : 0 < μ₁ := lt_min hν₁ hσ₁
  obtain ⟨η,ε₂,ν₂,N₂,hη,hηOne,hε₂,hν₂,hSecond⟩ :=
    exists_boundary_second_deletion_of_first_bounds.{u} α c δ κ μ₁ σ₁ σ₂ t
      hα hc hδ hδOne hδc (by norm_num [κ]) (by norm_num [κ]) hμ₁ (min_le_right _ _)
      hσ₁δ hσ₂
  let μ₂ := min ν₂ σ₂
  have hμ₂ : 0 < μ₂ := lt_min hν₂ hσ₂
  have hμ₂σ₂ : μ₂ ≤ σ₂ := min_le_right _ _
  have hμ₂One : μ₂ ≤ 1 := by linarith
  have hTau : 2 * σ₂ ≤ τ₀ := by
    have hh : σ₂ ≤ τ₀ / 2 := min_le_left _ _
    linarith
  obtain ⟨ε₃,N₃,hε₃,hFactor⟩ := hPiece (μ₂ / 2) (2 * σ₂) (by positivity) (by linarith) hTau
  let ε := min ε₁ (min ε₂ (ε₃ * α / 2))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  let T : ℝ := N₁ + N₂ + 1 + (N₃ + 1) / α + 2 / α +
    4 / (σ₂ * α) + 8 / (μ₂ * α) + 24 / δ
  obtain ⟨N,hN⟩ := exists_nat_ge T
  refine ⟨ε,N,hε,?_⟩
  intro V _ I _ G k a M weight A B hAB hA p₀ Z pWeight hn hk hReg hOdd hWeights hTotal hMarg
    hPerfect hZ ha hp₀ hParts hCore
  let n := Fintype.card V
  have hN' : T ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hTerm1 : 0 ≤ ((N₃ : ℝ) + 1) / α := by positivity
  have hTerm2 : 0 ≤ 2 / α := by positivity
  have hTerm3 : 0 ≤ 4 / (σ₂ * α) := by positivity
  have hTerm4 : 0 ≤ 8 / (μ₂ * α) := by positivity
  have hTerm5 : 0 ≤ 24 / δ := by positivity
  have hN₁n : N₁ ≤ n := by
    have hh : (N₁ : ℝ) ≤ T := by
      dsimp only [T]
      linarith only [Nat.cast_nonneg (α := ℝ) N₂,hTerm1,hTerm2,hTerm3,hTerm4,hTerm5]
    exact_mod_cast hh.trans hN'
  have hN₂n : N₂ ≤ n := by
    have hh : (N₂ : ℝ) ≤ T := by
      dsimp only [T]
      linarith only [Nat.cast_nonneg (α := ℝ) N₁,hTerm1,hTerm2,hTerm3,hTerm4,hTerm5]
    exact_mod_cast hh.trans hN'
  have hThreshold (x : ℝ)
      (hx : x = (N₃ + 1) / α ∨ x = 2 / α ∨ x = 4 / (σ₂ * α) ∨
        x = 8 / (μ₂ * α) ∨ x = 24 / δ) : x ≤ (n : ℝ) := by
    apply le_trans _ hN'
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only [T] <;>
      linarith only [Nat.cast_nonneg (α := ℝ) N₁,Nat.cast_nonneg (α := ℝ) N₂,
        hTerm1,hTerm2,hTerm3,hTerm4,hTerm5]
  have hn2 := (div_le_iff₀ hα).mp (hThreshold _ (Or.inr (Or.inl rfl)))
  have hn3 := (div_le_iff₀ hα).mp (hThreshold _ (Or.inl rfl))
  have hn4 := (div_le_iff₀ (mul_pos hσ₂ hα)).mp (hThreshold _ (Or.inr (Or.inr (Or.inl rfl))))
  have hn8 := (div_le_iff₀ (mul_pos hμ₂ hα)).mp
    (hThreshold _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hn24 := (div_le_iff₀ hδ).mp (hThreshold _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hAf (e : ℝ) (he : ε ≤ e) : (a : ℝ) + 1 ≤ e * n :=
    ha.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  let r₀ := ⌊pWeight p₀ / 2⌋₊
  have hpPos : 0 < pWeight p₀ := by
    have hkPos : (0 : ℝ) < k := by linarith only [hk,hn2,mul_comm (n : ℝ) α]
    exact (mul_pos hc hkPos).trans_le hp₀
  have hHas : ∃ i, boundaryPatternOfMatching (M i) A B Z = p₀ := by
    by_contra! hNone
    have hZero : pWeight p₀ = 0 := by
      change ∑ i ∈ univ.filter (fun i => boundaryPatternOfMatching (M i) A B Z = p₀), weight i = 0
      rw [filter_eq_empty_iff.mpr (fun i _ => hNone i),sum_empty]
    exact hpPos.ne' hZero
  obtain ⟨i,hi⟩ := hHas
  obtain ⟨count,_,H,_,hHP,hHD,hRegR,hOddR,hMass,hRh,hUpper,hReserve,hCores,_⟩ :=
    hFirst G k a M weight A B hAB p₀ η hN₁n hk hReg hOdd hWeights hTotal hMarg hPerfect hZ
      (hAf _ (min_le_left _ _)) hp₀ hη hηOne hCore
  let h := k - Fintype.card (BoundaryColor count)
  let R := boundaryGraphOfCopies G (univ \ univ.biUnion H)
  have hRun (b : Bool) : let S := if b then B else A
      S.Nonempty → α * (n : ℝ) ≤ S.card ∧
        (∀ x : ↥S, h - a ≤ (R.supportGraph.induce (S : Set V)).degree x) ∧
        ExpandsInside (R.supportGraph.induce (S : Set V)) μ₁ σ₁ univ := by
    intro S hs
    obtain ⟨hMin,hExp⟩ := hCores b hs
    let Q := R.supportGraph.induce (S : Set V)
    have hMin' : ∀ x : ↥S, h - a ≤ Q.degree x := hMin
    have hExp' : ExpandsInside Q ν₁ σ₁ univ := hExp
    exact ⟨(hCore b hs).1,hMin',expandsInside_mono_margin Q (min_le_left _ _) hExp'⟩
  have hNewReserve : ∀ j, boundaryResourceUsed j (boundaryPatternOfMatching (M i) A B Z) = true →
      r₀ ≤ (boundaryResourceCopies R A B j).card := by simpa only [hi] using hReserve
  have hNewParts : (boundaryPatternOfMatching (M i) A B Z).internalPairs.card +
      (if B.Nonempty then 2 else 1) ≤ 4 := by rwa [hi]
  obtain ⟨ℓ,H',L,hHalf,hBudget,hHP',hHD',hLeft,hCard,hBetween,hRetained⟩ :=
    hSecond R A B hAB (M i) (hPerfect i) k h a r₀ hN₂n hk hRegR hOddR
      (hAf _ ((min_le_right _ _).trans (min_le_left _ _))) hZ hMass hRh hUpper hNewParts hNewReserve hRun
  have hh : δ * (n : ℝ) ≤ h := by
    have h₁ := mul_le_mul_of_nonneg_right hδc (Nat.cast_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left hk hc.le
    have h₃ : (r₀ : ℝ) ≤ h := by exact_mod_cast hRh
    nlinarith only [h₁,h₂,h₃,hMass]
  have hLarge : 24 ≤ h := by
    exact_mod_cast (show (24 : ℝ) ≤ h by linarith only [hh,hn24,mul_comm δ (n : ℝ)])
  have hℓ : ℓ ≤ h := by omega
  have hHalf' : (2 : ℝ) * ℓ ≤ h := by exact_mod_cast hHalf
  let d := max (a + 1) (h - r₀ + a)
  have hFinal : γ * (n : ℝ) ≤ ((h - ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hℓ]
    dsimp [γ]
    nlinarith only [hh,hHalf']
  have hFirstCount : Fintype.card (BoundaryColor count) ≤ k := by
    obtain ⟨v,_⟩ := hA
    have hGone := boundary_removed_vertex_incidence_card (ends G) H hHP hHD v
    have hAll : (quotientIncidences (ends G) univ v).card = k := by
      rw [← boundary_graph_of_copies_degree]
      exact (congrArg (fun Q : MultiGraph V => Q.degree v)
        (MultiGraph.ext_mult (fun e => edge_fibre_card G e))).trans (hReg v)
    rw [← hGone,← hAll]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  let p := boundaryPatternOfMatching (M i) A B Z
  let P := distinguishedBoundaryQuotient A B p
  have hLeft' : P.real R \ univ.biUnion H' = L := by
    ext e
    rw [← hLeft]
    simp only [mem_sdiff,mem_biUnion,P,p,Z]
  have hResidual := boundary_factor_second_residual R A B hAB hA (M i) (hPerfect i)
    h ℓ a r₀ d t N₃ γ ε₃ μ₂ σ₂ hγ.le hε₃.le hμ₂.le hμ₂One hσ₂.le hσ₂half
    hRegR hZ (le_max_left _ _) (le_max_right _ _) (boundary_final_palette_slack h ℓ a r₀ hLarge hHalf hBudget)
    hFactor H' L hHP' hHD' hLeft' hCard hBetween hNewReserve
  obtain ⟨C,_⟩ := hResidual (fun b hs => by
    obtain ⟨hS,hMin,_⟩ := hRun b hs
    let S := if b then B else A
    change α * (n : ℝ) ≤ S.card at hS
    have hSize : (N₃ : ℝ) + 1 ≤ S.card := by linarith only [hS,hn3,mul_comm (n : ℝ) α]
    have hTwo : 2 ≤ S.card := by exact_mod_cast (show (2 : ℝ) ≤ S.card by linarith only [hS,hn2,mul_comm (n : ℝ) α])
    have hSize' : α * (n : ℝ) / 2 ≤ ((S.card - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      have hTwo' : (2 : ℝ) ≤ S.card := by exact_mod_cast hTwo
      linarith only [hS,hTwo']
    have hError := hAf _ ((min_le_right _ _).trans (min_le_right _ _))
    have hWindow := mul_le_mul_of_nonneg_left hS hσ₂.le
    have hSurplus := mul_le_mul_of_nonneg_left hS hμ₂.le
    have hNCore : N₃ + 1 ≤ S.card := by exact_mod_cast hSize
    obtain ⟨Q,hQ,hExp,hUnused⟩ := hRetained b hs
    refine ⟨hMin,hNCore,?_,?_,?_,?_,Q,hQ,expandsInside_mono_margin _ (min_le_left _ _) hExp,hUnused⟩
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ S) hγ.le).trans hFinal
    · push_cast
      calc
        (a : ℝ) + 1 ≤ (ε₃ * α / 2) * n := hError
        _ = ε₃ * (α * n / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSize' hε₃.le
    · nlinarith only [hWindow,hn4]
    · nlinarith only [hSurplus,hn8])
  obtain ⟨D,_⟩ := boundary_restore_deleted_palette R h hRegR (by simpa using hℓ) H' hHP' hHD'
    ⟨by simpa using C⟩
  exact boundary_restore_deleted_palette G k hReg hFirstCount H hHP hHD ⟨D⟩

end OverfullWork.ChenShan
