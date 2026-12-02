module

public import OverfullWork.ChenShanPairedCutExpansionLift

@[expose] public section

namespace OverfullWork.ChenShan

/-- The first count in Lemma 3.21. A tested set in one shore
must meet sufficiently many clusters in at least the prescribed
number of vertices. -/
theorem paired_cut_source_cluster_count {γ ε m t w s u τ : ℝ}
    (hγ : 0 < γ) (hγτ : γ ≤ τ) (hε : 0 ≤ ε) (hεγ : ε ≤ γ/1000) (hεHalf : ε ≤ 1/2)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hw : 0 < w) (hu : u ≤ t)
    (hClusters : (1-ε)*m ≤ w*t) (hCover : w*t ≤ m)
    (hTest : 2*τ*m ≤ s)
    (hMass : s ≤ (1/2+ε)*w*u+(γ/20)*w*t+ε*m) :
    2*s ≤ w*u+(γ/4)*w*t ∧ 2*τ*t ≤ u := by
  have hwt : 0 ≤ w*t := mul_nonneg hw.le ht
  have hRoom : m ≤ 2*(w*t) := by
    have h := mul_le_mul_of_nonneg_right hεHalf hm
    nlinarith only [h,hClusters]
  have hwu : w*u ≤ m := (mul_le_mul_of_nonneg_left hu hw.le).trans hCover
  have hεu := mul_le_mul_of_nonneg_left hwu hε
  have hεm := mul_le_mul_of_nonneg_left hRoom hε
  have hεwt := mul_le_mul_of_nonneg_right hεγ hwt
  have hCount : 2*s ≤ w*u+(γ/4)*w*t := by
    nlinarith only [hMass,hεu,hεm,hεwt,mul_nonneg hγ.le hwt]
  refine ⟨hCount,?_⟩
  apply (mul_le_mul_iff_of_pos_left hw).mp
  have hτ : 0 ≤ τ := hγ.le.trans hγτ
  have hBounds := mul_le_mul_of_nonneg_left hCover hτ
  have hγBound := mul_le_mul_of_nonneg_right hγτ hwt
  have hτwt := mul_nonneg hτ hwt
  nlinarith only [hCount,hTest,hBounds,hγBound,hτwt]

/-- The second count in Lemma 3.21. Use the full reduced-neighborhood
bound within its range, and use the rounded upper endpoint when
the set of source clusters is larger than that range. -/
theorem paired_cut_target_cluster_surplus {γ ε m t w s u v τ : ℝ}
    (hγ : 0 < γ) (hγτ : γ ≤ τ) (hτ : τ ≤ 1/8)
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ/1000) (hεHalf : ε ≤ 1/2)
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hv : v ≤ t)
    (hClusters : (1-ε)*m ≤ w*t) (hCover : w*t ≤ m) (hCell : w ≤ γ*m/100)
    (hSource : 2*s ≤ w*u+(γ/4)*w*t)
    (hTest : s ≤ (1-4*τ)*m/2)
    (hReduced : u+γ*t ≤ v ∨ (1-2*τ+γ)*t-1 ≤ v) :
    s+γ*m/6 ≤ (1/2-ε)*w*v := by
  have hwt : 0 ≤ w*t := by
    have h := mul_nonneg (sub_nonneg.mpr (hεHalf.trans (by norm_num : (1/2:ℝ) ≤ 1))) hm
    exact h.trans hClusters
  have hHalf : m/2 ≤ w*t := by
    have h := mul_le_mul_of_nonneg_right hεHalf hm
    nlinarith only [h,hClusters]
  have hvw : w*v ≤ w*t := mul_le_mul_of_nonneg_left hv hw
  have hLoss := mul_le_mul_of_nonneg_left hvw hε
  rcases hReduced with h | h
  · have hTarget := mul_le_mul_of_nonneg_left h hw
    have hεwt := mul_le_mul_of_nonneg_right hεγ hwt
    have hγWT := mul_le_mul_of_nonneg_left hHalf hγ.le
    have hγWT₀ := mul_nonneg hγ.le hwt
    nlinarith only [hTarget,hLoss,hεwt,hSource,hγWT,hγWT₀]
  · have hTarget := mul_le_mul_of_nonneg_left h hw
    let a := 1/2-τ+γ/2
    have ha : 0 ≤ a := by dsimp only [a]; linarith only [hτ,hγ]
    have ha₁ : a ≤ 1 := by dsimp only [a]; linarith only [hτ,hγτ,hγ]
    have hA := mul_le_mul_of_nonneg_left hClusters ha
    have hA₁ := mul_le_mul_of_nonneg_right ha₁ (mul_nonneg hε hm)
    have hεm := mul_le_mul_of_nonneg_right hεγ hm
    have hεw := mul_le_mul_of_nonneg_left hCover hε
    have hγm := mul_nonneg hγ.le hm
    have hτm := mul_le_mul_of_nonneg_right hγτ hm
    dsimp only [a] at hA hA₁
    nlinarith only [hTarget,hLoss,hA,hA₁,hεm,hεw,hγm,hτm,hTest,hCell]

end OverfullWork.ChenShan
