module

public import OverfullWork.ChenShanOrdinaryMatchingRepair

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- For a sufficiently small linear number of holes, the local reserve
repair has a uniform order threshold and spends at most a fixed number
of reserve edges per hole. -/
theorem exists_ordinary_reserve_repair_with_linear_budget (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/8)
    (hα : 0 < α) (hτDegree : τ ≤ α/24) :
    ∃ (δ L : ℝ) (N : ℕ), 0 < δ ∧ 0 < L ∧
      ∀ {V : Type u} [Fintype V]
        (G R : SimpleGraph V) [DecidableRel R.Adj] (M : G.Subgraph) (b : ℕ),
        N ≤ Fintype.card V → Even (Fintype.card V) → M.IsMatching →
        M.vertsᶜ.ncard ≤ b → (b:ℝ) ≤ δ*Fintype.card V →
        (∀ x y, M.Adj x y → ¬ R.Adj x y) →
        ExpandsInside R ν τ univ → (∀ v, α*(Fintype.card V:ℝ) ≤ R.degree v) →
        ∃ Q : (G ⊔ R).Subgraph, Q.IsPerfectMatching ∧
          (∀ x y, Q.Adj x y → M.Adj x y ∨ R.Adj x y) ∧
          (Nat.card (R ⊓ Q.spanningCoe).edgeSet:ℝ) ≤ L*b := by
  obtain ⟨η,hη,N,hRepair⟩ := exists_ordinary_reserve_perfect_repair.{u} ν τ α hν hντ hτ hτCap hα
  let L := 1/η+4
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := min η α/(12*L)
  have hδ : 0 < δ := div_pos (lt_min hη hα) (by positivity)
  let N₀ := max N (max ⌈4/η⌉₊ ⌈12/α⌉₊)
  refine ⟨δ,L,N₀,hδ,hL,?_⟩
  intro V _ G R _ M b hn hEven hM hHoles hSmall hSeparate hRob hDegree
  let n := Fintype.card V
  obtain ⟨m,hm⟩ := hEven
  have hmNat : n = 2*m := by omega
  have hmReal : (n:ℝ) = 2*m := by exact_mod_cast hmNat
  have hηBig : 4 ≤ η*(n:ℝ) := by
    have hNat : ⌈4/η⌉₊ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hReal : 4/η ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNat)
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hReal
  have hαBig : 12 ≤ α*(n:ℝ) := by
    have hNat : ⌈12/α⌉₊ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hReal : 12/α ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNat)
    simpa only [mul_comm] using (div_le_iff₀ hα).mp hReal
  let step := ⌈η*(n:ℝ)/2⌉₊
  have hStepLo : η*(n:ℝ)/2 ≤ (step:ℝ) := Nat.le_ceil _
  have hStep : 0 < step := by
    have h : (0:ℝ) < step := by linarith only [hStepLo,hηBig]
    exact_mod_cast h
  have hStepHi : (step:ℝ) ≤ 3*η*(n:ℝ)/4 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ η*(n:ℝ)/2 by positivity)
    change (step:ℝ) < η*(n:ℝ)/2+1 at h
    linarith only [h,hηBig]
  have hLength : ((m/step+4:ℕ):ℝ) ≤ L := by
    have hDiv : ((m/step:ℕ):ℝ)*(step:ℝ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m step
    have hLo := mul_le_mul_of_nonneg_left hStepLo (Nat.cast_nonneg (α := ℝ) (m/step))
    have hPos : (0:ℝ) < n := by
      by_contra! hp
      have hz : (n:ℝ) = 0 := le_antisymm hp (Nat.cast_nonneg _)
      rw [hz,mul_zero] at hηBig
      norm_num at hηBig
    have hCoeff : ((m/step:ℕ):ℝ)*η ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_right hPos).mp
      nlinarith only [hDiv,hLo,hmReal]
    have hDiv' := (le_div_iff₀ hη).mpr hCoeff
    dsimp [L]
    push_cast
    linarith only [hDiv']
  have hδL : 12*L*δ = min η α := by
    dsimp [δ]
    field_simp [hL.ne']
  have hSpend : ((b*(m/step+4):ℕ):ℝ) ≤ L*b := by
    rw [Nat.cast_mul,mul_comm (b:ℝ)]
    exact mul_le_mul_of_nonneg_right hLength (Nat.cast_nonneg _)

  change (b:ℝ) ≤ δ*(n:ℝ) at hSmall
  have hSmallL : L*b ≤ min η α*(n:ℝ)/12 := by
    have h := mul_le_mul_of_nonneg_left hSmall hL.le
    nlinarith only [h,mul_le_mul_of_nonneg_right hδL.le (Nat.cast_nonneg (α := ℝ) n)]
  have hRough (x : ℝ) (hx : min η α ≤ x) :
      ((b*(m/step+4):ℕ):ℝ) ≤ x*(n:ℝ)/12 := by
    have h := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h,hSmallL,hSpend]
  have hRepairRoom : b*(m/step+4)+step ≤ ⌈η*(n:ℝ)⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    have hηN : 0 ≤ η*(n:ℝ) := by positivity
    linarith only [hRough η (min_le_left _ _),hStepHi,hηN,Nat.le_ceil (η*(n:ℝ))]
  have hCross : ((⌈4*τ*(m:ℝ)⌉₊+b*(m/step+4):ℕ):ℝ) ≤ α*(n:ℝ)/3 := by
    have hTime := Nat.ceil_lt_add_one (show 0 ≤ 4*τ*(m:ℝ) by positivity)
    have hτM := mul_le_mul_of_nonneg_right hτDegree (Nat.cast_nonneg (α := ℝ) m)
    have hSizeMul := congrArg (fun x : ℝ => α*x) hmReal
    rw [Nat.cast_add]
    nlinarith only [hTime,hτM,hSizeMul,hRough α (min_le_right _ _),hαBig]
  obtain ⟨Q,hQ,hQAdj,hCount⟩ := hRepair G R M m b step
    ((le_max_left _ _).trans hn) hmNat hM hHoles hSeparate hRob hDegree hStep hRepairRoom hCross
  exact ⟨Q,hQ,hQAdj,(by exact_mod_cast hCount :
    (Nat.card (R ⊓ Q.spanningCoe).edgeSet:ℝ) ≤ ((b*(m/step+4):ℕ):ℝ)).trans hSpend⟩

end OverfullWork.ChenShan
