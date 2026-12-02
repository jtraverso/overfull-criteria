module

public import OverfullWork.ChenShanRecutMatchingIntervals
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

/-- The fine and coarse intervals and column sizes have the
dimensions of (5.10)–(5.12) on the retained recut. -/
theorem FixedDensityRecut.special_factor_partition_scales
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ refinement : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f (f*refinement) L cellMin bOther m₀)
    (hf : 0 < f) (hRef : 0 < refinement) (hSeven : 7 ∣ f) :
    let t := Fintype.card (Copy (Fin f) I)
    let h := Fintype.card I
    let mcl := R.m/(3*R.h*f)
    let n := R.m/(3*R.h*(f*refinement))
    t = f*(h*3) ∧
    t/(2*f) = 3*R.h ∧ t/14 = (f/7)*(3*R.h) ∧
    mcl = refinement*n ∧ 2*R.m = t*mcl ∧
    2*(t/(2*f)) = h*3 ∧ 2*(t/14) = (f/7)*(h*3) := by
  intro t h mcl n
  have hh : h = 2*R.h := by
    have hSides := side_card_add R.side
    rw [R.side_card false,R.side_card true] at hSides
    dsimp only [h]
    omega
  have ht : t = f*(h*3) := by
    simp [t,h,show Fintype.card ExpandedCycleVisit = 3 by decide]
  have hSizeF : t = (2*f)*(3*R.h) := by rw [ht,hh]; ring
  have hSevenMul : 7*(f/7) = f := Nat.mul_div_cancel' hSeven
  have hSizeC : t = 14*((f/7)*(3*R.h)) := by
    calc
      t = f*((2*R.h)*3) := by rw [ht,hh]
      _ = (7*(f/7))*((2*R.h)*3) := congrArg (fun x => x*((2*R.h)*3)) hSevenMul.symm
      _ = _ := by ring
  have hFine : t/(2*f) = 3*R.h := by
    rw [hSizeF,Nat.mul_div_cancel_left _ (by positivity)]
  have hCoarse : t/14 = (f/7)*(3*R.h) := by
    rw [hSizeC,Nat.mul_div_cancel_left _ (by decide)]
  have hMass : R.m = (3*R.h*f)*(refinement*n) := by
    calc
      R.m = 3*R.h*(f*refinement)*n := R.target_mass
      _ = _ := by ring
  have hCluster : mcl = refinement*n := by
    dsimp only [mcl]
    rw [hMass,Nat.mul_div_cancel_left _ (by have := R.h_pos; positivity)]
  obtain ⟨_,_,_,hCore⟩ := R.special_factor_dimensions hf (Nat.mul_pos hf hRef)
    (dvd_mul_right f refinement)
  exact ⟨ht,hFine,hCoarse,hCluster,hCore,by rw [hFine,hh]; ring,by rw [hCoarse,hh]; ring⟩

/-- The modulus of the retained recut and the choice of f give the
seven divisibilities required by the bipartite absorber theorem. -/
theorem FixedDensityRecut.absorber_divisibilities
    {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ g refinement : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hf : 0 < f) (hq : q = f*refinement) (hDiv : 7*g*(g-1) ∣ f) :
    let t := Fintype.card (Copy (Fin f) I)
    let mcl := R.m/(3*R.h*f)
    14 ∣ t ∧ f ∣ t ∧ g ∣ t ∧ f ∣ q ∧
      4*(L+1) ∣ mcl ∧ refinement ∣ mcl ∧ 3*g*(g-1) ∣ 2*f*t := by
  intro t mcl
  have hh : Fintype.card I = 2*R.h := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    omega
  have ht : t = 6*f*R.h := by
    simp only [t,Fintype.card_prod,Fintype.card_fin,hh,
      show Fintype.card ExpandedCycleVisit = 3 by decide]
    ring
  have hSeven : 7 ∣ f := (dvd_mul_right 7 g).trans ((dvd_mul_right (7*g) (g-1)).trans hDiv)
  have hg : g ∣ f := (dvd_mul_left g 7).trans ((dvd_mul_right (7*g) (g-1)).trans hDiv)
  have hft : f ∣ t := ⟨6*R.h,by rw [ht]; ring⟩
  have h14 : 14 ∣ t := by
    obtain ⟨w,hw⟩ := hSeven
    refine ⟨3*w*R.h,?_⟩
    rw [ht]
    exact (congrArg (fun x => 6*x*R.h) hw).trans (by ring)
  obtain ⟨j,hj⟩ := R.modulus
  have hMass : R.m = (3*R.h*f)*(8*(L+1)*refinement*(bOther*j)) := by
    calc
      R.m = bOther*(12*R.h*q*(2*(L+1)))*j := hj
      _ = bOther*(12*R.h*(f*refinement)*(2*(L+1)))*j :=
        congrArg (fun x => bOther*(12*R.h*x*(2*(L+1)))*j) hq
      _ = _ := by ring
  have hmcl : mcl = 8*(L+1)*refinement*(bOther*j) := by
    dsimp only [mcl]
    rw [hMass,Nat.mul_div_cancel_left _ (by have := R.h_pos; positivity)]
  have hLast : 3*g*(g-1) ∣ 2*f*t := by
    obtain ⟨w,hw⟩ := hDiv
    refine ⟨28*f*R.h*w,?_⟩
    calc
      2*f*t = (12*f*R.h)*f := by rw [ht]; ring
      _ = (12*f*R.h)*(7*g*(g-1)*w) := congrArg (fun x => (12*f*R.h)*x) hw
      _ = _ := by ring
  refine ⟨h14,hft,hg.trans hft,⟨refinement,hq⟩,?_,?_,hLast⟩
  · exact ⟨2*refinement*(bOther*j),hmcl.trans (by ring)⟩
  · exact ⟨8*(L+1)*(bOther*j),hmcl.trans (by ring)⟩

/-- Fix the style count to be the number of windings. These choices
can be made before the reduced order is known. They give integral
groups of fine factors and ten-system batches for the chord proof. -/
theorem exists_wound_chord_batch_parameters (g lower : ℕ) (hg : 2 ≤ g) :
    ∃ f ≥ lower, 0 < f ∧ 7*g*(g-1) ∣ f ∧
      ∀ k r r₃ : ℕ, 0 < k → f ∣ k → f*f*r₃ = r*f*k →
        ∃ u t b d : ℕ, 0 < u ∧ 0 < d ∧
          f = g*u ∧ f*t = k ∧ r₃ = r*t ∧ b*10 = f*k ∧ b*10 = d*3*g.choose 2 := by
  have hTri : 0 < g.choose 2 := Nat.choose_pos hg
  have hgPos : 0 < g := by omega
  have hgPred : 0 < g-1 := by omega
  let modulus := (7*g*(g-1))*10*(3*g.choose 2)
  have hMod : 0 < modulus := by dsimp [modulus]; positivity
  let f := modulus*(lower+1)
  have hf : 0 < f := by dsimp [f]; positivity
  have hSeven : 7*g*(g-1) ∣ f :=
    (dvd_mul_right _ 10).trans ((dvd_mul_right _ (3*g.choose 2)).trans (dvd_mul_right _ _))
  have hTen : 10 ∣ f :=
    (dvd_mul_left 10 (7*g*(g-1))).trans ((dvd_mul_right _ (3*g.choose 2)).trans (dvd_mul_right _ _))
  have hThree : 3*g.choose 2 ∣ f :=
    (dvd_mul_left (3*g.choose 2) ((7*g*(g-1))*10)).trans (dvd_mul_right _ _)
  have hG : g ∣ f := (dvd_mul_left g 7).trans ((dvd_mul_right _ (g-1)).trans hSeven)
  refine ⟨f, (Nat.le_succ lower).trans (Nat.le_mul_of_pos_left _ hMod),hf,hSeven,?_⟩
  intro k r r₃ hk hkDiv hFine
  obtain ⟨u,hu⟩ := hG
  obtain ⟨t,ht⟩ := hkDiv
  obtain ⟨b,hb⟩ := hTen.trans (dvd_mul_right f k)
  obtain ⟨d,hd⟩ := hThree.trans (dvd_mul_right f k)
  have huPos : 0 < u := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hu
    exact hf.ne' hu
  have hdPos : 0 < d := by
    by_contra! h
    simp only [Nat.eq_zero_of_le_zero h,mul_zero] at hd
    exact (Nat.mul_pos hf hk).ne' hd
  have hRounds : r₃ = r*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hf hf)
    calc
      f*f*r₃ = r*f*k := hFine
      _ = f*f*(r*t) := by rw [ht]; ring
  have hB : b*10 = f*k := (Nat.mul_comm _ _).trans hb.symm
  exact ⟨u,t,b,d,huPos,hdPos,hu,ht.symm,hRounds,hB,hB.trans (by rw [hd]; ring)⟩

/-- A column of the actual matching partition has the fine size
used in (5.12) when all the refinement labels are column indices. -/
theorem FixedDensityRecut.special_factor_column_size
    {V I U J T : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ m : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hf : 0 < f) (hSeven : 7 ∣ f) (hq : q = f*Fintype.card T)
    (P : Finset U) (F : ProductRefinement (J := J) (K := T) P m)
    (hP : P.card = 2*R.m/Fintype.card (Copy (Fin f) I)) (t : T) :
    (F.column t).card = R.m/(3*R.h*q) := by
  subst q
  obtain ⟨_,_,_,hRef,hMass,_,_⟩ := R.special_factor_partition_scales hf Fintype.card_pos hSeven
  obtain ⟨ht,_,_,_⟩ := R.special_factor_dimensions hf
    (Nat.mul_pos hf (Fintype.card_pos (α := T))) (dvd_mul_right f (Fintype.card T))
  have hActual : P.card = R.m/(3*R.h*f) := by
    rw [hP,hMass,Nat.mul_div_cancel_left _ ht]
  apply Nat.mul_left_cancel (Fintype.card_pos (α := T))
  rw [← F.column_card_relation t,hActual,hRef]

/-- Choose the tolerance and order threshold before the retained
partition and its rounded palettes are known. -/
theorem exists_uniform_targets_for_rounded_blocks
    (T f refinement visits g : ℕ) (d ρ ξ : ℝ)
    (hT : 0 < T) (hf : 0 < f) (hRef : 0 < refinement)
    (hd : 0 < d) (hρ : 0 < ρ) (hξ : 0 < ξ) (hρSmall : ρ ≤ d^2/2048) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ t mcl : ℕ, 0 < t → t ≤ T → 512 ≤ d^2*(t:ℝ) →
        2048 ≤ d^2*(mcl:ℝ) →
        ∀ rounds : SpecialFactorRounds t f (f*refinement) visits g mcl ρ ξ,
        ∀ m a blockFine blockCoarse : ℕ,
          N ≤ (m:ℝ) → (a:ℝ) ≤ δ*m →
          2*m = t*mcl → refinement ∣ mcl →
          blockFine*(f*refinement) ≤ m → blockCoarse*7 ≤ m →
          ∃ bFine bCoarse : ℕ,
            SpecialFactorTargetBounds (t/(2*f)) rounds.r₃ (mcl/refinement)
              (blockFine*a) bFine d ∧
            SpecialFactorTargetBounds (t/14) rounds.rDiamond mcl (blockCoarse*a) bCoarse d := by
  let μfine := 2*ξ/refinement
  let μcoarse := (((99/100:ℝ)*2*ρ)/T)
  obtain ⟨δ,N,hδ,hN,hTargets⟩ := exists_uniform_fine_coarse_targets_of_paper_scales
    T f refinement d μfine μcoarse hT hf hRef hd (by positivity) (by positivity)
  refine ⟨δ,N,hδ,hN,?_⟩
  intro t mcl ht htUpper hFineDensity hLarge rounds m a blockFine blockCoarse
    hm ha hSize hDiv hBlockF hBlockC
  have hr₁ : (rounds.r₁:ℝ) ≤ d^2*mcl/1024 := by
    have hMul := mul_le_mul_of_nonneg_right hρSmall (Nat.cast_nonneg (α := ℝ) mcl)
    linarith only [hMul,rounds.r₁_upper,hLarge]
  have hDiamond := (special_factor_coarse_round_bounds rounds.r₁ rounds.r₂ rounds.r rounds.r₃
    rounds.rDiamond (f*refinement) mcl d rounds.coarse_eq rounds.slack hr₁).1
  have hRoundEq : rounds.r₃*(f*refinement) = rounds.r*f*t := by
    simpa only [Nat.mul_comm rounds.r₃ (f*refinement)] using rounds.fine_eq
  have hFine := special_factor_fine_round_identity rounds.r t f refinement rounds.r₃ hf hRoundEq
  obtain ⟨hLoF,hLoC⟩ := special_factor_palette_lower_fractions m t mcl refinement
    rounds.r rounds.r₁ rounds.r₃ rounds.rDiamond ξ ρ ht hRef hSize hFine
    rounds.r_lower rounds.r₁_lower hDiamond
  have hCoarseFraction : μcoarse ≤ ((99/100:ℝ)*2*ρ)/t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast htUpper)
  exact hTargets t ht htUpper hFineDensity m mcl a rounds.r₁ rounds.r₂ rounds.r
    rounds.r₃ rounds.rDiamond blockFine blockCoarse (blockFine*a) (blockCoarse*a)
    hm ha hSize hDiv hRoundEq rounds.square_budget rounds.coarse_eq rounds.slack hr₁
    hLoF ((mul_le_mul_of_nonneg_right hCoarseFraction (Nat.cast_nonneg _)).trans hLoC)
    hBlockF hBlockC le_rfl le_rfl

/-- The thresholds for (5.12) apply directly to the actual recut
and its rounded palettes. The supplied block sizes can be the exact
shore sizes from the matching certificate. -/
theorem exists_uniform_recut_special_factor_targets
    (K f refinement L g : ℕ) (d₀ ρ ξ : ℝ)
    (hK : 0 < K) (hf : 0 < f) (hRef : 0 < refinement) (hSeven : 7 ∣ f)
    (hd₀ : 0 < d₀) (hρ : 0 < ρ) (hξ : 0 < ξ) (hρSmall : ρ ≤ d₀^2/2048) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
        {ν τ α d ε θMax : ℝ} {kMin cellMin bOther m₀ q : ℕ}
        (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀),
        q = f*refinement →
        512 ≤ d₀^2*((f*(kMin*3):ℕ):ℝ) →
        2048 ≤ d₀^2*(cellMin:ℝ) → N ≤ (cellMin:ℝ) →
        let t := Fintype.card (Copy (Fin f) I)
        let mcl := R.m/(3*R.h*f)
        let n := R.m/(3*R.h*q)
        ∀ rounds : SpecialFactorRounds t f q (2*(L+1)) g mcl ρ ξ,
        ∀ (cap : ℕ) (block : Fin q ⊕ Fin 7 → ℕ),
          (cap:ℝ) ≤ δ*R.m →
          (∀ i, block i * Sum.elim (fun _ => q) (fun _ => 7) i = R.m) →
          ∃ bFine bCoarse : ℕ,
            (∀ l, SpecialFactorTargetBounds (3*R.h) rounds.r₃ n
              (block (.inl l)*cap) bFine d₀) ∧
            (∀ j, SpecialFactorTargetBounds ((f/7)*(3*R.h)) rounds.rDiamond mcl
              (block (.inr j)*cap) bCoarse d₀) := by
  obtain ⟨δ,N,hδ,hN,hTargets⟩ := exists_uniform_targets_for_rounded_blocks
    (3*f*K) f refinement (2*(L+1)) g d₀ ρ ξ (by positivity) hf hRef hd₀ hρ hξ hρSmall
  refine ⟨δ,N,hδ,hN,?_⟩
  intro V I _ _ D a ν τ α d ε θMax kMin cellMin bOther m₀ q R hq hFineDensity hLarge hNCell
  subst q
  intro t mcl n rounds cap block hCap hBlock
  let l₀ : Fin (f*refinement) := ⟨0,Nat.mul_pos hf hRef⟩
  have hBlockF (l : Fin (f*refinement)) : block (.inl l)*(f*refinement) = R.m := hBlock (.inl l)
  have hBlockC (j : Fin 7) : block (.inr j)*7 = R.m := hBlock (.inr j)
  obtain ⟨ht,hUpper,hCell,hMass⟩ := R.special_factor_dimensions hf (Nat.mul_pos hf hRef)
    (dvd_mul_right f refinement)
  obtain ⟨hCard,hFine,hCoarse,hRefine,_,_,_⟩ := R.special_factor_partition_scales hf hRef hSeven
  have hTmin : f*(kMin*3) ≤ t := by
    dsimp only [t]
    rw [hCard]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ R.cluster_lower)
  have hFineDensity' : 512 ≤ d₀^2*(t:ℝ) :=
    hFineDensity.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hTmin) (sq_nonneg d₀))
  have hLarge' : 2048 ≤ d₀^2*(mcl:ℝ) :=
    hLarge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hCell) (sq_nonneg d₀))
  have hm : N ≤ (R.m:ℝ) := hNCell.trans (by exact_mod_cast hCell.trans (Nat.div_le_self _ _))
  have hDiv : refinement ∣ mcl := ⟨n,hRefine⟩
  have hn : mcl/refinement = n := by
    have hSized : mcl = refinement*n := hRefine
    rw [hSized,Nat.mul_div_cancel_left _ hRef]
  obtain ⟨bF,bC,hF,hC⟩ := hTargets t mcl ht hUpper hFineDensity' hLarge' rounds
    R.m cap (block (.inl l₀)) (block (.inr 0)) hm hCap hMass hDiv
      (hBlockF l₀).le (hBlockC 0).le
  have hFLength : t/(2*f) = 3*R.h := hFine
  have hCLength : t/14 = (f/7)*(3*R.h) := hCoarse
  refine ⟨bF,bC,?_,?_⟩
  · intro l
    have he : block (.inl l) = block (.inl l₀) :=
      Nat.mul_right_cancel (Nat.mul_pos hf hRef) ((hBlockF l).trans (hBlockF l₀).symm)
    simpa only [hFLength,hn,he] using hF
  · intro j
    have he : block (.inr j) = block (.inr 0) :=
      Nat.mul_right_cancel (by decide : 0 < 7) ((hBlockC j).trans (hBlockC 0).symm)
    simpa only [hCLength,he] using hC

/-- State the uniform targets with the exact block masses consumed
by the path construction. The recut divisibility supplies both
canonical block sizes. -/
theorem exists_uniform_recut_special_path_targets
    (K f refinement L g : ℕ) (d₀ ρ ξ : ℝ)
    (hK : 0 < K) (hf : 0 < f) (hRef : 0 < refinement) (hSeven : 7 ∣ f)
    (hd₀ : 0 < d₀) (hρ : 0 < ρ) (hξ : 0 < ξ) (hρSmall : ρ ≤ d₀^2/2048) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ {V I : Type*} [Fintype V] [Fintype I] {D : Digraph V} {a : V → Bool}
        {ν τ α d ε θMax : ℝ} {kMin cellMin bOther m₀ q : ℕ}
        (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀),
        q = f*refinement →
        512 ≤ d₀^2*((f*(kMin*3):ℕ):ℝ) →
        2048 ≤ d₀^2*(cellMin:ℝ) → N ≤ (cellMin:ℝ) →
        let t := Fintype.card (Copy (Fin f) I)
        let mcl := R.m/(3*R.h*f)
        let n := R.m/(3*R.h*q)
        ∀ rounds : SpecialFactorRounds t f q (2*(L+1)) g mcl ρ ξ,
        ∀ cap : ℕ, (cap:ℝ) ≤ δ*R.m →
          ∃ bFine bCoarse : ℕ,
            SpecialFactorTargetBounds (t/(2*f)) rounds.r₃ n (R.m/q*cap) bFine d₀ ∧
            SpecialFactorTargetBounds (t/14) rounds.rDiamond mcl (R.m/7*cap) bCoarse d₀ := by
  obtain ⟨δ,N,hδ,hN,hTargets⟩ := exists_uniform_recut_special_factor_targets
    K f refinement L g d₀ ρ ξ hK hf hRef hSeven hd₀ hρ hξ hρSmall
  refine ⟨δ,N,hδ,hN,?_⟩
  intro V I _ _ D a ν τ α d ε θMax kMin cellMin bOther m₀ q R hq hFD hLarge hNCell
  subst q
  intro t mcl n rounds cap hCap
  have hqPos := Nat.mul_pos hf hRef
  have hDiv : f*refinement ∣ R.m := by
    refine ⟨(3*R.h)*(R.m/(3*R.h*(f*refinement))),?_⟩
    calc
      R.m = 3*R.h*(f*refinement)*(R.m/(3*R.h*(f*refinement))) := R.target_mass
      _ = _ := by ring
  have hDiv7 : 7 ∣ R.m := hSeven.trans ((dvd_mul_right f refinement).trans hDiv)
  let block : Fin (f*refinement) ⊕ Fin 7 → ℕ :=
    Sum.elim (fun _ => R.m/(f*refinement)) (fun _ => R.m/7)
  have hBlock (z : Fin (f*refinement) ⊕ Fin 7) :
      block z * Sum.elim (fun _ => f*refinement) (fun _ => 7) z = R.m := by
    cases z
    · exact Nat.div_mul_cancel hDiv
    · exact Nat.div_mul_cancel hDiv7
  obtain ⟨bF,bC,hF,hC⟩ := hTargets R rfl hFD hLarge hNCell rounds cap block hCap hBlock
  obtain ⟨_,hFine,hCoarse,_,_,_,_⟩ := R.special_factor_partition_scales hf hRef hSeven
  have hFLength : t/(2*f) = 3*R.h := hFine
  have hCLength : t/14 = (f/7)*(3*R.h) := hCoarse
  rw [hFLength,hCLength]
  exact ⟨bF,bC,hF ⟨0,hqPos⟩,hC 0⟩

/-- The actual exterior cap on the retained core is bounded by the
original cap plus the number of vertices removed by the recut. -/
theorem FixedDensityRecut.exterior_cap_le_original_add_deletions
    {W V I : Type*} [Fintype W] [Fintype V] [Fintype I]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj] (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side
      ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (k a : ℕ) :
    let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
    let Y := (R.del false ∪ R.del true).map emb
    let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
    (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
    (∀ x y, H.Adj x y → x ∈ A false ∪ A true ∧ y ∈ A false ∪ A true) →
    (∀ v ∈ A false ∪ A true, M.degree v ≤ a) →
    Nonempty (M.EdgeColoring k) → 3*(a+Y.card) < k →
    (((R.shore false).map emb ∪ (R.shore true).map emb).sup N.degree) ≤
      a+2*(bOther*(12*K*q*(2*(L+1)))) := by
  intro A Y N hRegular hSupport hCap hColour hSlack
  obtain ⟨_,hY,hBound,_,_,hShore⟩ := R.ambient_partition emb
  obtain ⟨_,hRetained⟩ := colourable_exterior_after_core_deletion M H
    (A false ∪ A true) Y hY hSupport k a hRegular hCap hColour hSlack
  have hCore : (A false ∪ A true) \ Y = (R.shore false).map emb ∪ (R.shore true).map emb := by
    rw [union_sdiff_distrib]
    exact congrArg₂ (· ∪ ·) (hShore false).1 (hShore true).1
  apply Finset.sup_le
  intro v hv
  exact (hRetained v (hCore.symm ▸ hv)).trans (Nat.add_le_add_left hBound a)

/-- Allocate half the retained exterior budget to the original cap
and half to the bounded deletion loss. -/
theorem FixedDensityRecut.exterior_cap_fits_target_budget
    {W V I : Type*} [Fintype W] [Fintype V] [Fintype I]
    (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj] (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side
      ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (k a : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
    let Y := (R.del false ∪ R.del true).map emb
    let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
    (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
    (∀ x y, H.Adj x y → x ∈ A false ∪ A true ∧ y ∈ A false ∪ A true) →
    (∀ v ∈ A false ∪ A true, M.degree v ≤ a) →
    Nonempty (M.EdgeColoring k) → 3*(a+Y.card) < k →
    (k:ℝ) ≤ 2*R.m → (a:ℝ) ≤ (δ/4)*k →
    ((2*(bOther*(12*K*q*(2*(L+1)))):ℕ):ℝ) ≤ δ*R.m/2 →
    ↑(((R.shore false).map emb ∪ (R.shore true).map emb).sup N.degree : ℕ) ≤ δ*R.m := by
  intro A Y N hRegular hSupport hCap hColour hSlack hk ha hLoss
  have hExterior := R.exterior_cap_le_original_add_deletions emb H M k a
    hRegular hSupport hCap hColour hSlack
  have hReal : ↑(((R.shore false).map emb ∪ (R.shore true).map emb).sup N.degree : ℕ) ≤
      (a:ℝ)+((2*(bOther*(12*K*q*(2*(L+1)))):ℕ):ℝ) := by
    exact_mod_cast hExterior
  have hBudget := mul_le_mul_of_nonneg_left hk (show 0 ≤ δ/4 by positivity)
  linarith only [hReal,ha,hLoss,hBudget]

/-- With a singleton auxiliary label, each fine palette is indexed
by exactly a physical column and one expanded base traversal. -/
noncomputable def columnPaletteIndex (T : Type) [Fintype T] (f : ℕ) :
    T × Fin f ≃ Fin (Fintype.card (Unit × Fin f × T)) :=
  Equiv.trans
    { toFun := fun p => ((),p.2,p.1)
      invFun := fun p => (p.2.2,p.2.1)
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨a,w,t⟩; cases a; rfl }
    (recutLabelIndex Unit T f)

@[simp] theorem columnPaletteIndex_apply (T : Type) [Fintype T] (f : ℕ) (p : T × Fin f) :
    columnPaletteIndex T f p = recutLabelIndex Unit T f ((),p.2,p.1) := rfl

/-- The coarse canonical order is the fine order with consecutive
traversals grouped in blocks of width f/7, including the shared
terminal boundary. -/
theorem canonicalSpecialPosition_coarse {f h ℓ : ℕ}
    (hf : 0 < f) (hh : 0 < h) (hSeven : 7 ∣ f) (hℓ : 0 < ℓ)
    (hLength : 2*ℓ = (f/7)*(h*3)) (g : Fin 7) (i : ℕ) :
    let hTotal : 7*(2*ℓ) = f*(h*3) := by
      rw [hLength,← Nat.mul_assoc,Nat.mul_div_cancel' hSeven]
    finCongr hTotal (canonicalSpecialPosition (by decide) (by omega) g i) =
      canonicalSpecialPosition hf (by omega) (coarseIntervalStart hf hSeven g) i := by
  intro hTotal
  apply Fin.ext
  change (g.val*(2*ℓ)+i)%(7*(2*ℓ)) = ((g.val*(f/7))*(h*3)+i)%(f*(h*3))
  rw [hTotal,hLength,Nat.mul_assoc]

end OverfullWork.ChenShan.ExpandedCycleVisit
