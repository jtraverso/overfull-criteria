module

public import OverfullWork.ChenShanRetainedCrossingHost
public import OverfullWork.ChenShanRecutDegree515
public import OverfullWork.ChenShanCrossingRecutMargins

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding PrunedCore
open scoped Classical

variable {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
variable (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
variable {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
variable (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
  kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)

local notation "q" => Fintype.card (Unit × Fin f × T)
local notation "t" => Fintype.card (Copy (Fin f) I)
local notation "shoreA" => Finset.map emb (R.shore false)
local notation "shoreB" => Finset.map emb (R.shore true)
local notation "recutHost" => (H \ restoredCoreEdges H (Finset.map emb (R.del false ∪ R.del true)))

set_option maxHeartbeats 1400000 in
/-- Expansion and order for the graph left by the real §5.1.5
deletions, expressed directly in the coordinates of the packer. -/
theorem FixedDensityRecut.crossing_expansion_for_packing {g : ℕ} {ρ ξ : ℝ}
    (rounds : SpecialFactorRounds t f q (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ)
    (F : SimpleGraph V) (p : ℝ) (N : ℕ)
    (hf : 0 < f) (hq : 0 < q)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hp : 0 < p) (hm₀ : 0 < m₀) (hSides : ∀ b, Fintype.card (Side side b) = m₀)
    (hCross : ∀ x y, H.Adj (emb x) (emb y) → side y = !side x)
    (hExpand : BipartiteExpandsAt (retainedDigraph (H.comap emb)) side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊)
    (hMin : ∀ x, α*(m₀:ℝ) ≤ (inDegree (retainedDigraph (H.comap emb)) x:ℝ))
    (hRounding : 1 ≤ ρ*((R.m/(3*R.h*f):ℕ):ℝ)) (hSmall : 240*ρ ≤ ν*(t:ℝ))
    (hDelete : ∀ v ∈ shoreA ∪ shoreB, F.degree v ≤ 2*(q*rounds.r₃+7*rounds.rDiamond-rounds.r)) :
    let B := bOther*(12*K*q*(2*(L+1)))
    let a := 3*α/4
    let σ := min (2*τ) (p*a/200)
    let μ := min (ν/4) (a*σ/8)
    max (N+B) ⌈(B:ℝ)/(min (ν/2) (α/4))⌉₊ ≤ m₀ →
      N ≤ R.m ∧ 0 < μ ∧ μ ≤ σ ∧ σ < p*a/100 ∧
        CrossingExpandsReal (crossingPhysicalEdges (recutHost \ F) shoreA shoreB) μ σ := by
  intro B a σ μ hCut
  have hη : 0 < min (ν/2) (α/4) := lt_min (by positivity) (by positivity)
  obtain ⟨hN,hRemoved⟩ := R.retained_crossing_size emb H _ hη N hSides hCut
  have hRetained := R.retained_crossing_guarantees emb H hν hντ
    (by linarith only [hτα,hαOne]) hα hm₀ hSides hCross hExpand hMin hRemoved
  have hSize : min a (ν/2) / 2 = ν/4 := by
    dsimp only [a]
    rw [min_eq_right (by linarith only [hντ,hτα,hα])]
    ring
  have hBound : 60*ρ ≤ (min a (ν/2)/2)*(t:ℝ) := by
    rw [hSize]
    linarith only [hSmall]
  have hRange : 2*τ < a/16 := by
    dsimp only [a]
    linarith only [hτα,hα]
  have hExp := recut_physical_deletion_expands (R := R) rounds recutHost F a (ν/2) (2*τ) p
    hf hq (by dsimp [a]; positivity) (by dsimp [a]; linarith only [hαOne,hα])
    (by positivity) (by linarith only [hν,hντ]) hp hRange hRounding hBound
    (hRetained false).2 (hRetained true).2 (hRetained false).1 hDelete
  exact ⟨hN,by simpa only [σ,μ,show ν/2/2 = ν/4 by ring] using hExp⟩

omit [Fintype V] [DecidableRel H.Adj] in
/-- The cluster count and a cutoff on the retained shore size pay
for both rounding and loss of expansion. These cutoffs depend only
on the uniform cluster bounds and the chosen reserve density. -/
theorem FixedDensityRecut.crossing_cluster_cutoffs (ρ : ℝ)
    (hρ : 0 < ρ) (hν : 0 < ν) (hf : 0 < f) (hq : 0 < q)
    (hLow : ⌈240*ρ/ν⌉₊ ≤ kMin)
    (hMass : ⌈((3*f*K:ℕ):ℝ)/(2*ρ)⌉₊ ≤ R.m) :
    1 ≤ ρ*((R.m/(3*R.h*f):ℕ):ℝ) ∧ 240*ρ ≤ ν*(t:ℝ) := by
  have hDiv : f ∣ q := ⟨Fintype.card T,by simp⟩
  obtain ⟨_,ht,_,hSize⟩ := R.special_factor_dimensions hf hq hDiv
  have hCastSize : 2*(R.m:ℝ) = (t:ℝ)*((R.m/(3*R.h*f):ℕ):ℝ) := by exact_mod_cast hSize
  have hTop : ((3*f*K:ℕ):ℝ)/(2*ρ) ≤ (R.m:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hMass)
  have htR : (t:ℝ) ≤ ((3*f*K:ℕ):ℝ) := by exact_mod_cast ht
  have htPos : 0 < (t:ℝ) := by exact_mod_cast (R.special_factor_dimensions hf hq hDiv).1
  constructor
  · have h := (div_le_iff₀ (by positivity : 0 < 2*ρ)).mp hTop
    have hBound : (t:ℝ)*1 ≤ (t:ℝ)*(ρ*((R.m/(3*R.h*f):ℕ):ℝ)) := by
      nlinarith only [htR,h,congrArg (fun x : ℝ => ρ*x) hCastSize]
    exact le_of_mul_le_mul_left hBound htPos
  · have hBase : kMin ≤ t := by
      have hN := R.cluster_lower
      have hT : Fintype.card I ≤ t := by
        simp only [Fintype.card_prod,Fintype.card_fin,show Fintype.card ExpandedCycleVisit = 3 by decide]
        calc
          _ ≤ Fintype.card I*3 := Nat.le_mul_of_pos_right _ (by decide)
          _ ≤ _ := Nat.le_mul_of_pos_left _ hf
      exact hN.trans hT
    have h := (Nat.le_ceil (240*ρ/ν)).trans
      (show (⌈240*ρ/ν⌉₊:ℝ) ≤ t by exact_mod_cast hLow.trans hBase)
    exact (div_le_iff₀ hν).mp h |>.trans_eq (mul_comm _ _)

end OverfullWork.ChenShan.ExpandedCycleVisit
