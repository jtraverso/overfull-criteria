module

public import OverfullWork.KLOSRobustPartition

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS

/-- The weighted part count in Proposition 2.6. A bipartite part
uses two units of the bound (D6). -/
theorem quarter_weighted_core_count {θ ρ : ℝ} {n n' d q l : ℕ}
    (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ (θ/100)^3)
    (hn : 0 < n) (hOrder : n' ≤ n) (hDegree : (1/4 + θ)*(n:ℝ) ≤ d)
    (hCount : ((q:ℝ)+2*l)*d ≤ (1+ρ^((1:ℝ)/3))*(n':ℝ)) :
    q+2*l ≤ 3 := by
  have hCube : ((θ/100)^3:ℝ)^((1:ℝ)/3) = θ/100 := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ θ/100)]
    norm_num
  have hRoot : ρ^((1:ℝ)/3) ≤ θ/100 :=
    (Real.rpow_le_rpow hρ hρsmall (by norm_num)).trans_eq hCube
  have hRootNonneg : 0 ≤ ρ^((1:ℝ)/3) := Real.rpow_nonneg hρ _
  have hn' : (n':ℝ) ≤ (n:ℝ) := by exact_mod_cast hOrder
  have hCost : ((q:ℝ)+2*l)*d ≤ (1+θ/100)*n :=
    hCount.trans ((mul_le_mul_of_nonneg_left hn' (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hRoot]) (Nat.cast_nonneg _)))
  by_contra hp
  have hQ : (4:ℝ) ≤ (q:ℝ)+2*l := by exact_mod_cast (show 4 ≤ q+2*l by omega)
  have hLower : (4:ℝ)*((1/4+θ)*n) ≤ ((q:ℝ)+2*l)*d :=
    (mul_le_mul_of_nonneg_left hDegree (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg _))
  have hθn : 0 < θ*(n:ℝ) := mul_pos hθ (by exact_mod_cast hn)
  nlinarith only [hLower.trans hCost,hθn]

/-- At the quarter threshold the five possible pairs of counts in
(2.4) exhaust the nonempty compact partitions. -/
theorem quarter_core_configurations {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {θ ρ ν τ : ℝ} {D n : ℕ} (P : RobustPartition G D ρ ν τ)
    (hθ : 0 < θ) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ (θ/100)^3)
    (hOrder : Fintype.card V ≤ n) (hDegree : (1/4+θ)*(n:ℝ) ≤ D) :
    let l := P.bipartite.card
    let q := P.labels.card-l
    (q = 1 ∧ l = 0) ∨ (q = 2 ∧ l = 0) ∨ (q = 0 ∧ l = 1) ∨
      (q = 3 ∧ l = 0) ∨ (q = 1 ∧ l = 1) := by
  intro l q
  have hl : l ≤ P.labels.card := (card_le_univ P.bipartite).trans_eq (Fintype.card_coe P.labels)
  have hSum : q+l = P.labels.card := Nat.sub_add_cancel hl
  have hCount : ((q:ℝ)+2*l)*D ≤ (1+ρ^((1:ℝ)/3))*(Fintype.card V:ℝ) := by
    have he : (q:ℝ)+(l:ℝ) = (P.labels.card:ℝ) := by exact_mod_cast hSum
    rw [show (q:ℝ)+2*l = (P.labels.card:ℝ)+l by linarith only [he]]
    exact P.count
  have hp : 0 < Fintype.card V := Fintype.card_pos
  have hLimit := quarter_weighted_core_count hθ hρ hρsmall (hp.trans_le hOrder) hOrder hDegree hCount
  have hNonempty : 0 < P.labels.card := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact card_pos.mpr ⟨(P.assign v).val,(P.assign v).property⟩
  omega

end OverfullWork.ChenShan
