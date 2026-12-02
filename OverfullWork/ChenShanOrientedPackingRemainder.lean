module

public import OverfullWork.EvenRegularOrientation
public import OverfullWork.MaximumMatchingPeeling
public import OverfullWork.ChenShanSpecialFactorScales

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem degree_union_of_disjoint {I : Type*} [Fintype I]
    (M : I → SimpleGraph V) (hDis : Pairwise (fun i j => Disjoint (M i) (M j))) (v : V) :
    (⨆ i, M i).degree v = ∑ i, (M i).degree v := by
  have hSet : (⨆ i, M i).neighborFinset v = univ.biUnion (fun i => (M i).neighborFinset v) := by
    ext w
    simp only [mem_neighborFinset,mem_biUnion,mem_univ,true_and,iSup_adj]
  rw [← card_neighborFinset_eq_degree,hSet,card_biUnion]
  · simp only [card_neighborFinset_eq_degree]
  · intro i _ j _ hij
    refine disjoint_left.mpr fun w hi hj => ?_
    have hBot : ((M i) ⊓ (M j)).Adj v w :=
      ⟨(mem_neighborFinset _ _ _).mp hi,(mem_neighborFinset _ _ _).mp hj⟩
    exact disjoint_iff_inf_le.mp (hDis hij) hBot

/-- The degree balance of §5.1.6 after the remaining exterior colors
have been extended. A vertex omitted from one crossing matching is
already covered by its exterior color. -/
theorem oriented_remainder_after_crossing_matchings (H₀ : SimpleGraph V)
    (q r : ℕ) (omitted : Fin q → Finset V) (M : Fin q → SimpleGraph V)
    (hSub : ∀ i, M i ≤ H₀) (hDis : Pairwise (fun i j => Disjoint (M i) (M j)))
    (hMatch : ∀ i v, (M i).degree v = if v ∈ omitted i then 0 else 1)
    (hH₀ : ∀ v, H₀.degree v + (univ.filter (fun i => v ∈ omitted i)).card = q+2*r)
    {C : SimpleGraph V} (hC : Disjoint H₀ C) :
    let U := ⨆ i, M i
    (∀ v, (H₀ \ U).degree v = 2*r) ∧
      ∃ D : Digraph V, IsOrientationOf D (H₀ \ U) ∧
        (∀ v, inDegree D v = r ∧ outDegree D v = r) ∧
        Disjoint D (⟨C.Adj⟩ : Digraph V) := by
  intro U
  have hUH : U ≤ H₀ := iSup_le hSub
  have hDegree (v : V) : U.degree v + (univ.filter (fun i => v ∈ omitted i)).card = q := by
    have h := degree_union_of_disjoint M hDis v
    change U.degree v = _ at h
    rw [h]
    have hCount :
        (∑ i : Fin q, if v ∈ omitted i then 0 else 1) =
        (univ.filter (fun i : Fin q => v ∉ omitted i)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : v ∈ omitted i <;> simp [hi]
    simp only [hMatch]
    rw [hCount,add_comm]
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin q))) (fun i => v ∈ omitted i))
  have hReg (v : V) : (H₀ \ U).degree v = 2*r := by
    have hd := MaximumMatching.degree_sdiff_add_of_le H₀ U hUH v
    have hU := hDegree v
    have hH := hH₀ v
    omega
  obtain ⟨D,hD,hDreg⟩ := exists_balanced_even_regular_orientation (H₀ \ U) r hReg
  refine ⟨hReg,D,hD,fun v => ⟨(hDreg v).2,(hDreg v).1⟩,disjoint_iff_inf_le.mpr ?_⟩
  intro x y h
  exact disjoint_iff_inf_le.mp hC ⟨(hD.1 x y h.1).1,h.2⟩

/-- Equations (5.13)–(5.15). The number of colors left and the nominal
degree of the crossing graph differ by exactly twice the residual
semidegree. -/
theorem special_rounds_remaining_color_budget {t f q visits g mcl k : ℕ} {ρ ξ : ℝ}
    (R : SpecialFactorRounds t f q visits g mcl ρ ξ) (hq : 0 < q)
    (hK : 2*(q*R.r₃+7*R.rDiamond) ≤ k) :
    let s := q*R.r₃+7*R.rDiamond
    q*(2*R.r₃)+7*(2*R.rDiamond) = 2*s ∧
      s-R.r = R.r₁+R.r₂+R.r₃+6*R.rDiamond ∧
      k-2*(s-R.r) = (k-2*s)+2*R.r := by
  intro s
  have hEq : q*R.r₃ = (q-1)*R.r₃+R.r₃ := by
    have he : q = q-1+1 := by omega
    calc
      q*R.r₃ = (q-1+1)*R.r₃ := congrArg (· * R.r₃) he
      _ = _ := by rw [Nat.add_mul,one_mul]
  have hs : s = R.r₁+R.r₂+R.r+R.r₃+6*R.rDiamond := by
    change q*R.r₃+7*R.rDiamond = _
    have hCoarse := R.coarse_eq
    omega
  refine ⟨by dsimp only [s]; ring,by omega,?_⟩
  change 2*s ≤ k at hK
  omega

/-- The total selected colors also bound the degree of the physical
deletion in (5.15). A lower bound on the cluster count makes the loss
small on the scale of the retained shore. -/
theorem special_rounds_used_degree_bound {t f q visits g mcl m : ℕ} {ρ ξ δ : ℝ}
    (R : SpecialFactorRounds t f q visits g mcl ρ ξ)
    (hRounding : 1 ≤ ρ*(mcl:ℝ)) (hMass : t*mcl = 2*m)
    (hSmall : 60*ρ ≤ δ*(t:ℝ)) :
    ((2*(q*R.r₃+7*R.rDiamond):ℕ):ℝ) ≤ δ*(m:ℝ) := by
  have hCoarse : (R.rDiamond:ℝ) ≤ R.r₁+R.r₂+R.r := by
    have hEq : (R.rDiamond:ℝ)+(((q-1)*R.r₃:ℕ):ℝ) = R.r₁+R.r₂+R.r := by
      exact_mod_cast R.coarse_eq
    linarith only [hEq,Nat.cast_nonneg (α := ℝ) ((q-1)*R.r₃)]
  have hSlack : (100:ℝ)*((R.r₂:ℝ)+R.r+(q:ℝ)*R.r₃) ≤ R.r₁ := by
    exact_mod_cast R.slack
  have hNonneg : 0 ≤ (q:ℝ)*R.r₃ := by positivity
  have hSum : 2*((q:ℝ)*R.r₃+7*R.rDiamond) ≤ 15*R.r₁ := by
    linarith only [hCoarse,hSlack,hNonneg,Nat.cast_nonneg (α := ℝ) R.r₁]
  have hBound : 15*(R.r₁:ℝ) ≤ 30*ρ*mcl := by
    linarith only [R.r₁_upper,hRounding]
  have hCast : (t:ℝ)*mcl = 2*m := by exact_mod_cast hMass
  have hPaid := mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg (α := ℝ) mcl)
  push_cast
  nlinarith only [hSum,hBound,hPaid,congrArg (fun x : ℝ => δ*x) hCast]

/-- A lower bound on the residual semidegree supplies the positive
reserve required by Theorem 3.15, uniformly in every realized cluster
count up to `T`. -/
theorem special_rounds_positive_matching_reserve {t f q visits g mcl m T : ℕ} {ρ ξ : ℝ}
    (R : SpecialFactorRounds t f q visits g mcl ρ ξ)
    (hm : 0 < m) (ht : t ≤ T) (hMass : t*mcl = 2*m)
    (γ : ℝ) (hγ : 0 < γ) (hγScale : γ*T < 4*ξ) :
    γ*m < 2*R.r := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hMassR : (t:ℝ)*mcl = 2*m := by exact_mod_cast hMass
  have hmcl : (0:ℝ) < mcl := by
    by_contra! h
    have hz : (mcl:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg mcl)
    linarith only [show (t:ℝ)*mcl = 0 by rw [hz,mul_zero],hMassR,hmR]
  have hT : (t:ℝ) ≤ T := by exact_mod_cast ht
  have hScale := (mul_le_mul_of_nonneg_left hT hγ.le).trans_lt hγScale
  have h := mul_lt_mul_of_pos_right hScale hmcl
  rw [mul_assoc,hMassR] at h
  linarith only [h,R.r_lower]

end OverfullWork.ChenShan
