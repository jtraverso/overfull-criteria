module

public import OverfullWork.ChenShanPureBipartitePartition
public import OverfullWork.ChenShanBipartiteHamilton

@[expose] public section

/-! The symmetric-host case of Chen–Shan Lemma 5.4(1). Thresholds
are rounded up relative to one side, on the same quotient that
carries the pure regular pairs. -/

namespace OverfullWork.ChenShan
open Finset DirectedClusterQuotient DirectedRobustExpansion DirectedRegularPairs
  BiUniversalWalkPadding
open scoped Classical
universe u

private theorem exceptional_card_add {V I : Type*} [Fintype V] [Fintype I]
    (g : V → Option I) (a : V → Bool) :
    ((exceptional g).filter (fun v => a v = false)).card +
      ((exceptional g).filter (fun v => a v = true)).card = (exceptional g).card := by
  have hFilter : (exceptional g).filter (fun v => a v = true) =
      (exceptional g).filter (fun v => ¬ a v = false) := by
    ext v
    simp only [mem_filter]
    cases a v <;> simp
  rw [hFilter,card_filter_add_card_filter_not]

/-- If two side sizes differ only by the exceptional pool, the window
`2*τ` in the quotient fits into the `τ` window of the host. The two
radius budgets pay for separate inequalities, while both errors are
charged against the minimum degree. -/
theorem normalized_quotient_rounding (m n h E L : ℕ) (ν τ α : ℝ)
    (hν : 0 < ν) (hτ : 0 ≤ τ) (hα : 0 < α)
    (hVol : m*h ≤ n) (hHalf : n ≤ 2*(m*h))
    (hνh : 4 ≤ ν*(h:ℝ)) (hαh : 4 ≤ α*(h:ℝ))
    (hLoss : (L:ℝ) ≤ ν*(n:ℝ)/2) (hExc : (E:ℝ) ≤ ν*(n:ℝ)/2)
    (hDegree : (L:ℝ)+(E:ℝ) ≤ α*(n:ℝ)/4) :
    ⌈τ*(n:ℝ)⌉₊ ≤ m*⌈(2*τ)*(h:ℝ)⌉₊ ∧
    L+m*⌈(ν/4)*(h:ℝ)⌉₊ ≤ ⌈ν*(n:ℝ)⌉₊ ∧
    E+m*⌈(ν/4)*(h:ℝ)⌉₊ ≤ ⌈ν*(n:ℝ)⌉₊ ∧
    m*⌈(α/2)*(h:ℝ)⌉₊ + L + E ≤ ⌈α*(n:ℝ)⌉₊ := by
  have hV : (m:ℝ)*(h:ℝ) ≤ n := by exact_mod_cast hVol
  have hH : (n:ℝ) ≤ 2*((m:ℝ)*(h:ℝ)) := by exact_mod_cast hHalf
  have hWindow := mul_le_mul_of_nonneg_left hH hτ
  have hWindowCeil := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2*τ)*(h:ℝ))) (Nat.cast_nonneg m)
  have hMν := mul_le_mul_of_nonneg_right hνh (Nat.cast_nonneg m : (0:ℝ) ≤ _)
  have hMα := mul_le_mul_of_nonneg_right hαh (Nat.cast_nonneg m : (0:ℝ) ≤ _)
  have hVν := mul_le_mul_of_nonneg_left hV hν.le
  have hVα := mul_le_mul_of_nonneg_left hV hα.le
  have hRadius := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (show 0 ≤ (ν/4)*(h:ℝ) by positivity)).le (Nat.cast_nonneg m)
  have hDelta := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (show 0 ≤ (α/2)*(h:ℝ) by positivity)).le (Nat.cast_nonneg m)
  refine ⟨Nat.ceil_le.mpr ?_,?_,?_,?_⟩
  · push_cast
    linarith only [hWindow,hWindowCeil]
  · apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil (ν*(n:ℝ)))
    push_cast
    linarith only [hMν,hVν,hRadius,hLoss]
  · apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil (ν*(n:ℝ)))
    push_cast
    linarith only [hMν,hVν,hRadius,hExc]
  · apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil (α*(n:ℝ)))
    push_cast
    linarith only [hMα,hVα,hDelta,hDegree]

private theorem separated_loss_linear_bound (n : ℕ) (θ d ε : ℝ)
    (hθ : 0 < θ) (hθOne : θ ≤ 1) (hLarge : 1 ≤ 2*θ*(n:ℝ)) (hdε : 0 ≤ d+ε) :
    ((⌈θ^2*(2*(n:ℝ))⌉₊ + ⌈(d+ε)*(2*(n:ℝ))⌉₊ : ℕ):ℝ) ≤
      (6*θ+2*(d+ε))*(n:ℝ) := by
  have hθSq := mul_le_mul_of_nonneg_right hθOne hθ.le
  have hSquare := mul_le_mul_of_nonneg_right hθSq (show 0 ≤ 2*(n:ℝ) by positivity)
  have hCeil₁ := Nat.ceil_lt_add_one (show 0 ≤ θ^2*(2*(n:ℝ)) by positivity)
  have hCeil₂ := Nat.ceil_lt_add_one (mul_nonneg hdε (show 0 ≤ 2*(n:ℝ) by positivity))
  push_cast
  linarith only [hSquare,hCeil₁,hCeil₂,hLarge]

/-- The separated low-density loss fits the same normalized quotient
bounds. This keeps the density threshold independent of the size of
the exceptional pool. -/
theorem normalized_quotient_rounding_of_separated_loss
    (m n h E : ℕ) (ν τ α θ d ε : ℝ)
    (hν : 0 < ν) (hτ : 0 ≤ τ) (hα : 0 < α)
    (hθ : 0 < θ) (hθOne : θ ≤ 1) (hLarge : 1 ≤ 2*θ*(n:ℝ)) (hdε : 0 ≤ d+ε)
    (hνLoss : 6*θ+2*(d+ε) ≤ ν/2) (hνExc : 32*θ ≤ ν)
    (hαLoss : 22*θ+2*(d+ε) ≤ α/4)
    (hVol : m*h ≤ n) (hHalf : n ≤ 2*(m*h))
    (hνh : 4 ≤ ν*(h:ℝ)) (hαh : 4 ≤ α*(h:ℝ))
    (hE : (E:ℝ) ≤ 16*θ*(n:ℝ)) :
    let L := ⌈θ^2*(2*(n:ℝ))⌉₊ + ⌈(d+ε)*(2*(n:ℝ))⌉₊
    ⌈τ*(n:ℝ)⌉₊ ≤ m*⌈(2*τ)*(h:ℝ)⌉₊ ∧
    L+m*⌈(ν/4)*(h:ℝ)⌉₊ ≤ ⌈ν*(n:ℝ)⌉₊ ∧
    E+m*⌈(ν/4)*(h:ℝ)⌉₊ ≤ ⌈ν*(n:ℝ)⌉₊ ∧
    m*⌈(α/2)*(h:ℝ)⌉₊ + L + E ≤ ⌈α*(n:ℝ)⌉₊ := by
  intro L
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hL : (L:ℝ) ≤ (6*θ+2*(d+ε))*(n:ℝ) :=
    separated_loss_linear_bound n θ d ε hθ hθOne hLarge hdε
  refine normalized_quotient_rounding m n h E L ν τ α hν hτ hα hVol hHalf hνh hαh
    (hL.trans ?_) (hE.trans ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_right hνLoss hn]
  · have h := mul_le_mul_of_nonneg_right hνExc hn
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_right hαLoss hn
    linarith only [h,hL,hE]

private abbrev PurePartitionSource (ε d θ : ℝ) (k : ℕ) (loss : ℕ → ℕ) : Prop :=
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool),
      N ≤ Fintype.card V → 1 ≤ θ*(Fintype.card V:ℝ) →
      Fintype.card (Side a false) = Fintype.card (Side a true) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (g : V → Option I) (p : I → Bool) (H : Digraph V) (m : ℕ),
          0 < m ∧ k ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          (∀ i, (cluster g i).card = m) ∧
          (∀ v i, g v = some i → a v = p i) ∧
          Fintype.card (Side p false) = Fintype.card (Side p true) ∧
          (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤
            4*θ*(Fintype.card V:ℝ)) ∧
          H ≤ D ∧ (∀ x y, H.Adj x y → H.Adj y x) ∧
          (∀ v, inDegree (D \ H) v ≤ loss (Fintype.card V) ∧
            outDegree (D \ H) v ≤ loss (Fintype.card V)) ∧
          ∀ i j, (quotient H g).Adj i j →
            p j = !p i ∧ IsUniform D (2*ε) (cluster g i) (cluster g j) ∧
            d-ε ≤ density D (cluster g i) (cluster g j) ∧
            (∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y)

abbrev RobustPurePartitionSource (ν τ α ε d θ : ℝ) (k : ℕ) (loss : ℕ → ℕ) : Prop :=
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (n : ℕ),
      N ≤ n → (∀ b, Fintype.card (Side a b) = n) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(n:ℝ)⌉₊ ⌈τ*(n:ℝ)⌉₊ →
      (∀ v, α*(n:ℝ) ≤ (inDegree D v:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (g : V → Option I) (p : I → Bool) (H : Digraph V) (m h : ℕ),
          0 < m ∧ k ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          (∀ i, (cluster g i).card = m) ∧
          (∀ v i, g v = some i → a v = p i) ∧ (∀ b, Fintype.card (Side p b) = h) ∧
          (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤ 8*θ*(n:ℝ)) ∧
          H ≤ D ∧ (∀ x y, H.Adj x y → H.Adj y x) ∧
          (∀ v, inDegree (D \ H) v ≤ loss (2*n) ∧
            outDegree (D \ H) v ≤ loss (2*n)) ∧
          BipartiteExpandsAt (quotient H g) p ⌈(ν/4)*(h:ℝ)⌉₊ ⌈(2*τ)*(h:ℝ)⌉₊ ∧
          (∀ i, ⌈(α/2)*(h:ℝ)⌉₊ ≤ inDegree (quotient H g) i ∧
            ⌈(α/2)*(h:ℝ)⌉₊ ≤ outDegree (quotient H g) i) ∧
          ∀ i j, (quotient H g).Adj i j →
            p j = !p i ∧ IsUniform D (2*ε) (cluster g i) (cluster g j) ∧
            d-ε ≤ density D (cluster g i) (cluster g j) ∧
            (∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y)

private theorem robust_pure_partition_of_source
    (ν τ α ε d θ : ℝ) (k : ℕ) (loss : ℕ → ℕ)
    (hν : 0 < ν) (hτ : 0 ≤ τ) (hα : 0 < α) (hθ : 0 < θ) (hθSmall : θ ≤ 1/16)
    (hkν : 8 ≤ ν*(k:ℝ)) (hkα : 8 ≤ α*(k:ℝ))
    (hBounds : ∀ n : ℕ, 1 ≤ 2*θ*(n:ℝ) →
      (loss (2*n):ℝ) ≤ ν*(n:ℝ)/2 ∧ 16*θ*(n:ℝ) ≤ ν*(n:ℝ)/2 ∧
      (loss (2*n):ℝ)+16*θ*(n:ℝ) ≤ α*(n:ℝ)/4)
    (source : PurePartitionSource.{u} ε d θ k loss) :
    RobustPurePartitionSource.{u} ν τ α ε d θ k loss := by
  obtain ⟨N,K,hPure⟩ := source
  refine ⟨max N ⌈1/θ⌉₊,K,?_⟩
  intro V _ D a n hN hSideD hCross hSymm hRob hDeg
  have hOrder := side_card_add a
  rw [hSideD false,hSideD true,←two_mul] at hOrder
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLarge : 1 ≤ θ*(Fintype.card V:ℝ) := by
    have hInv : 1/θ ≤ (n:ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right N ⌈1/θ⌉₊).trans hN)
    have ht := (div_le_iff₀ hθ).mp hInv
    rw [←hOrder,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [ht]
  obtain ⟨I,hI,g,p,H,m,hm,hkI,hIK,hSize,hSide,hBal,hE,hLe,hSym,hL,hPairs⟩ :=
    hPure D a (by rw [←hOrder]; omega) hLarge
      ((hSideD false).trans (hSideD true).symm) hCross hSymm
  let _ := hI
  let h := Fintype.card (Side p true)
  let E := (exceptional g).card
  let L := loss (2*n)
  have hSideR (b : Bool) : Fintype.card (Side p b) = h := by
    cases b
    · exact hBal
    · rfl
  have hCount := side_card_add p
  rw [hSideR false,hSideR true,←two_mul] at hCount
  have hVol := quotient_side_order_eq g m a p hSize hSide false
  rw [hSideD false,hSideR false] at hVol
  have hExc (b : Bool) : (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤ 8*θ*(n:ℝ) := by
    have hh := hE b
    rw [←hOrder,Nat.cast_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  have hETotal : (E:ℝ) ≤ 16*θ*(n:ℝ) := by
    have he := congrArg (fun z : ℕ => (z:ℝ)) (exceptional_card_add g a)
    push_cast at he
    linarith only [he,hExc false,hExc true]
  have hLH (v : V) : inDegree (D \ H) v ≤ L ∧ outDegree (D \ H) v ≤ L := by
    simpa only [L,←hOrder,Nat.cast_mul,Nat.cast_ofNat] using hL v
  have hHalf : n ≤ 2*(m*h) := by
    have hSmall := mul_le_mul_of_nonneg_right hθSmall hn
    have hv : (n:ℝ) = (((exceptional g).filter (fun v => a v = false)).card:ℝ)+(m:ℝ)*(h:ℝ) := by
      exact_mod_cast hVol
    exact_mod_cast (show (n:ℝ) ≤ 2*((m:ℝ)*(h:ℝ)) by linarith only [hSmall,hv,hExc false])
  have hSizeK : (k:ℝ) ≤ 2*(h:ℝ) := by
    exact_mod_cast hCount ▸ hkI
  have hSizeν : 4 ≤ ν*(h:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hSizeK hν.le
    linarith only [hh,hkν]
  have hSizeα : 4 ≤ α*(h:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hSizeK hα.le
    linarith only [hh,hkα]
  have hLargeSide : 1 ≤ 2*θ*(n:ℝ) := by
    rw [←hOrder,Nat.cast_mul,Nat.cast_ofNat] at hLarge
    linarith only [hLarge]
  obtain ⟨hLossN,hExcN,hDegN⟩ := hBounds n hLargeSide
  obtain ⟨hCut,hThreshold,hSurplus,hDegree⟩ := normalized_quotient_rounding m n h E L ν τ α
    hν hτ hα (by omega) hHalf hSizeν hSizeα
    hLossN (hETotal.trans hExcN) (by linarith only [hETotal,hDegN])
  refine ⟨I,hI,g,p,H,m,h,hm,hkI,hIK,hSize,hSide,hSideR,hExc,hLe,hSym,hLH,?_,?_,hPairs⟩
  · exact quotient_bipartiteExpandsAt_of_deleted_indegree D H hLe g m a p _ _ _ _ L
      hm hSize hSide hRob (fun v _ => (hLH v).1) hCut hThreshold hSurplus
  · exact quotient_min_semidegree D H g m _ L hm hSize hSym
      (fun v _ => hDegree.trans (Nat.ceil_le.mpr (hDeg v)))
      (fun A v _ => RobustClusterQuotient.neighbour_loss_of_deleted_indegree D H hLe L
        (fun w => (hLH w).1) A v)

/-- One choice of the purification scale and minimum cluster count
makes the paper's radius, window, and semidegree hold simultaneously.
The printed real thresholds are represented by their exact ceilings. -/
theorem exists_robust_pure_bipartite_partition
    (ν τ α ε ζ d θ : ℝ) (k : ℕ)
    (hν : 0 < ν) (hτ : 0 ≤ τ) (hα : 0 < α)
    (hε : 0 < ε) (hεHalf : ε ≤ 1/2) (hζ : 0 < ζ) (hd : 0 ≤ d)
    (hθ : 0 < θ) (hθSmall : θ ≤ 1/16) (hζθ : ζ ≤ θ)
    (hθν : 64*θ ≤ ν) (hθα : 80*θ ≤ α)
    (hkν : 8 ≤ ν*(k:ℝ)) (hkα : 8 ≤ α*(k:ℝ))
    (hBudget : 2*ζ+ε+d+1/(2*(k:ℝ)) ≤ θ^4/2) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (n : ℕ),
      N ≤ n → (∀ b, Fintype.card (Side a b) = n) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(n:ℝ)⌉₊ ⌈τ*(n:ℝ)⌉₊ →
      (∀ v, α*(n:ℝ) ≤ (inDegree D v:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (g : V → Option I) (p : I → Bool) (H : Digraph V) (m h : ℕ),
          0 < m ∧ k ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          (∀ i, (cluster g i).card = m) ∧
          (∀ v i, g v = some i → a v = p i) ∧ (∀ b, Fintype.card (Side p b) = h) ∧
          (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤ 8*θ*(n:ℝ)) ∧
          H ≤ D ∧ (∀ x y, H.Adj x y → H.Adj y x) ∧
          (∀ v, inDegree (D \ H) v ≤ ⌈θ^2*(2*(n:ℝ))⌉₊ ∧
            outDegree (D \ H) v ≤ ⌈θ^2*(2*(n:ℝ))⌉₊) ∧
          BipartiteExpandsAt (quotient H g) p ⌈(ν/4)*(h:ℝ)⌉₊ ⌈(2*τ)*(h:ℝ)⌉₊ ∧
          (∀ i, ⌈(α/2)*(h:ℝ)⌉₊ ≤ inDegree (quotient H g) i ∧
            ⌈(α/2)*(h:ℝ)⌉₊ ≤ outDegree (quotient H g) i) ∧
          ∀ i j, (quotient H g).Adj i j →
            p j = !p i ∧ IsUniform D (2*ε) (cluster g i) (cluster g j) ∧
            d-ε ≤ density D (cluster g i) (cluster g j) ∧
            (∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y) := by
  have hk : 0 < k := by
    by_contra! hn
    norm_num [Nat.eq_zero_of_le_zero hn] at hkν
  have hBounds (n : ℕ) (hLarge : 1 ≤ 2*θ*(n:ℝ)) :
      ((⌈θ^2*(2*(n:ℝ))⌉₊:ℕ):ℝ) ≤ ν*(n:ℝ)/2 ∧ 16*θ*(n:ℝ) ≤ ν*(n:ℝ)/2 ∧
      ((⌈θ^2*(2*(n:ℝ))⌉₊:ℕ):ℝ)+16*θ*(n:ℝ) ≤ α*(n:ℝ)/4 := by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hθSq : θ^2 ≤ θ := by nlinarith only [hθ,hθSmall,
      mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith only [hθSmall]) hθ.le]
    have hSquare := mul_le_mul_of_nonneg_right hθSq (show 0 ≤ 2*(n:ℝ) by positivity)
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ θ^2*(2*(n:ℝ)) by positivity)
    have hνn := mul_le_mul_of_nonneg_right hθν hn
    have hαn := mul_le_mul_of_nonneg_right hθα hn
    have hθn := mul_nonneg hθ.le hn
    exact ⟨by linarith only [hSquare,hCeil,hLarge,hνn,hθn],
      by linarith only [hνn,hθn],by linarith only [hSquare,hCeil,hLarge,hαn]⟩
  simpa only [RobustPurePartitionSource,Nat.cast_mul,Nat.cast_ofNat] using
    (robust_pure_partition_of_source.{u} ν τ α ε d θ k (fun n => ⌈θ^2*(n:ℝ)⌉₊)
      hν hτ hα hθ hθSmall hkν hkα (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hBounds)
      (exists_pure_bipartite_partition.{u} ε ζ d θ k hk hε hεHalf hζ hd hθ hθSmall hζθ hBudget))

/-- Degree-form regularity and robust transfer with a density cutoff
independent of the exceptional budget. -/
theorem exists_robust_pure_bipartite_partition_separated
    (ν τ α ε ζ d θ : ℝ) (k : ℕ)
    (hν : 0 < ν) (hτ : 0 ≤ τ) (hα : 0 < α)
    (hε : 0 < ε) (hεHalf : ε ≤ 1/2) (hζ : 0 < ζ) (hd : 0 ≤ d)
    (hθ : 0 < θ) (hθSmall : θ ≤ 1/16) (hζθ : ζ ≤ θ)
    (hνLoss : 6*θ+2*(d+ε) ≤ ν/2) (hνExc : 32*θ ≤ ν)
    (hαLoss : 22*θ+2*(d+ε) ≤ α/4)
    (hkν : 8 ≤ ν*(k:ℝ)) (hkα : 8 ≤ α*(k:ℝ))
    (hBudget : 2*ζ+3*ε+1/(2*(k:ℝ)) ≤ θ^4/2) :
    RobustPurePartitionSource.{u} ν τ α ε d θ k
      (fun n => ⌈θ^2*(n:ℝ)⌉₊ + ⌈(d+ε)*(n:ℝ)⌉₊) := by
  have hk : 0 < k := by
    by_contra! hn
    norm_num [Nat.eq_zero_of_le_zero hn] at hkν
  apply robust_pure_partition_of_source.{u} ν τ α ε d θ k _ hν hτ hα hθ hθSmall hkν hkα ?_
    (exists_pure_bipartite_partition_separated.{u} ε ζ d θ k hk hε hεHalf hζ hd hθ hθSmall hζθ hBudget)
  intro n hLarge
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hL := separated_loss_linear_bound n θ d ε hθ
    (by linarith only [hθSmall]) hLarge (by positivity)
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  have hνn := mul_le_mul_of_nonneg_right hνLoss hn
  have hνe := mul_le_mul_of_nonneg_right hνExc hn
  have hαn := mul_le_mul_of_nonneg_right hαLoss hn
  exact ⟨by linarith only [hL,hνn],by linarith only [hνe],by linarith only [hL,hαn]⟩

/-- The normalized outputs also pay the finite width, semidegree and
length budgets used to build the expanded bi-universal walk. The
choice of its visit parameter depends on the host radius alone. -/
theorem reduced_walk_parameters (h : ℕ) (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α) (hα : α ≤ 1)
    (hOrder : 1 ≤ τ*(h:ℝ)) :
    let r := ⌈(ν/4)*(h:ℝ)⌉₊
    let t := ⌈(2*τ)*(h:ℝ)⌉₊
    let L := ⌈72/(ν/4)^4⌉₊
    0 < r ∧ r ≤ t ∧ 2*t ≤ h ∧ 6*r ≤ h ∧
      2*t+r ≤ ⌈(α/2)*(h:ℝ)⌉₊ ∧ 144*h^4 ≤ (2*L)*r^4 := by
  dsimp only
  let r := ⌈(ν/4)*(h:ℝ)⌉₊
  let t := ⌈(2*τ)*(h:ℝ)⌉₊
  let L := ⌈72/(ν/4)^4⌉₊
  have hτ : 0 < τ := hν.trans_le hντ
  have hh : (0:ℝ) < h := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hOrder) hτ.le
  have hτh := mul_le_mul_of_nonneg_right hτα hh.le
  have hαh := mul_le_mul_of_nonneg_right hα hh.le
  have hνh := mul_le_mul_of_nonneg_right hντ hh.le
  have hr : (r:ℝ) < (ν/4)*(h:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have ht : (t:ℝ) < (2*τ)*(h:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hδ := Nat.le_ceil ((α/2)*(h:ℝ))
  refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_mono (by linarith only [hνh,hOrder]),
    ?_,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)*(t:ℝ) ≤ (h:ℝ) by linarith only [ht,hOrder,hτh,hαh])
  · exact_mod_cast (show (6:ℝ)*(r:ℝ) ≤ (h:ℝ) by linarith only [hr,hOrder,hνh,hτh,hαh])
  · exact_mod_cast (show (2:ℝ)*(t:ℝ)+(r:ℝ) ≤ (⌈(α/2)*(h:ℝ)⌉₊:ℝ) by
      linarith only [hr,ht,hδ,hOrder,hνh,hτh])
  · have hPow : 0 < (ν/4)^4 := by positivity
    have hL : 72 ≤ (L:ℝ)*(ν/4)^4 :=
      (div_le_iff₀ hPow).mp (Nat.le_ceil (72/(ν/4)^4))
    have hrLower : (ν/4)*(h:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
    have hPowR := pow_le_pow_left₀ (show 0 ≤ (ν/4)*(h:ℝ) by positivity) hrLower 4
    have hLh := mul_le_mul_of_nonneg_right hL (pow_nonneg hh.le 4)
    have hLr := mul_le_mul_of_nonneg_left hPowR (Nat.cast_nonneg L)
    exact_mod_cast (show (144:ℝ)*(h:ℝ)^4 ≤ (2*(L:ℝ))*(r:ℝ)^4 by linarith only [hLh,hLr])

abbrev HamiltonianPurePartitionSource
    (ν τ α ε d θ : ℝ) (kMin : ℕ) (loss : ℕ → ℕ) : Prop :=
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (n : ℕ),
      N ≤ n → (∀ b, Fintype.card (Side a b) = n) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(n:ℝ)⌉₊ ⌈τ*(n:ℝ)⌉₊ →
      (∀ v, α*(n:ℝ) ≤ (inDegree D v:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (g : V → Option I) (p : I → Bool) (H : Digraph V) (m h : ℕ)
          (e : Fin (Fintype.card I) ≃ I),
          0 < m ∧ kMin ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          (∀ i, (cluster g i).card = m) ∧
          (∀ v i, g v = some i → a v = p i) ∧ (∀ b, Fintype.card (Side p b) = h) ∧
          (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤ 8*θ*(n:ℝ)) ∧
          H ≤ D ∧ (∀ x y, H.Adj x y → H.Adj y x) ∧
          (∀ v, inDegree (D \ H) v ≤ loss (2*n) ∧
            outDegree (D \ H) v ≤ loss (2*n)) ∧
          BipartiteExpandsAt (quotient H g) p ⌈(ν/4)*(h:ℝ)⌉₊ ⌈(2*τ)*(h:ℝ)⌉₊ ∧
          (∀ i, ⌈(α/2)*(h:ℝ)⌉₊ ≤ inDegree (quotient H g) i ∧
            ⌈(α/2)*(h:ℝ)⌉₊ ≤ outDegree (quotient H g) i) ∧
          (∀ i, (quotient H g).Adj (e i) (e (finRotate (Fintype.card I) i))) ∧
          (let r := ⌈(ν/4)*(h:ℝ)⌉₊
           let t := ⌈(2*τ)*(h:ℝ)⌉₊
           let L := ⌈72/(ν/4)^4⌉₊
           0 < r ∧ r ≤ t ∧ 2*t ≤ h ∧ 6*r ≤ h ∧
             2*t+r ≤ ⌈(α/2)*(h:ℝ)⌉₊ ∧ 144*h^4 ≤ (2*L)*r^4) ∧
          ∀ i j, (quotient H g).Adj i j →
            p j = !p i ∧ IsUniform D (2*ε) (cluster g i) (cluster g j) ∧
            d-ε ≤ density D (cluster g i) (cluster g j) ∧
            (∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y)

private theorem hamiltonian_pure_partition_of_source
    (ν τ α ε d θ mass : ℝ) (kMin : ℕ) (loss : ℕ → ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1)
    (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hBudget : mass < θ^4/2)
    (source : ∀ k : ℕ, 8 ≤ ν*(k:ℝ) → 8 ≤ α*(k:ℝ) →
      mass+1/(2*(k:ℝ)) ≤ θ^4/2 → RobustPurePartitionSource.{u} ν τ α ε d θ k loss) :
    HamiltonianPurePartitionSource.{u} ν τ α ε d θ kMin loss := by
  have hτ : 0 < τ := hν.trans_le hντ
  obtain ⟨N₀,hHam⟩ := exists_bipartite_hamilton_threshold.{u} (ν/4) (2*τ) (α/2)
    (by positivity) (by linarith only [hντ,hτ])
    (by linarith only [hτα]) (by linarith only [hαOne])
  let slack := θ^4/2-(mass)
  have hSlack : 0 < slack := sub_pos.mpr hBudget
  let k := max (max kMin (2*max N₀ ⌈1/τ⌉₊)) (max ⌈8/ν⌉₊ (max ⌈8/α⌉₊ ⌈1/(2*slack)⌉₊))
  have hνk : 8 ≤ ν*(k:ℝ) := by
    have hk : ⌈8/ν⌉₊ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have hh := (div_le_iff₀ hν).mp ((Nat.le_ceil _).trans (by exact_mod_cast hk : (⌈8/ν⌉₊:ℝ) ≤ k))
    simpa only [mul_comm] using hh
  have hαk : 8 ≤ α*(k:ℝ) := by
    have hk : ⌈8/α⌉₊ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hh := (div_le_iff₀ hα).mp ((Nat.le_ceil _).trans (by exact_mod_cast hk : (⌈8/α⌉₊:ℝ) ≤ k))
    simpa only [mul_comm] using hh
  have hk : (0:ℝ) < k := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hν.le hn
    linarith only [hνk,h]
  have hBudget' : mass+1/(2*(k:ℝ)) ≤ θ^4/2 := by
    have hCeil : ⌈1/(2*slack)⌉₊ ≤ k := (le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have hh := (div_le_iff₀ (show 0 < 2*slack by positivity)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast hCeil : (⌈1/(2*slack)⌉₊:ℝ) ≤ k))
    have hl := (div_le_iff₀ (show 0 < 2*(k:ℝ) by positivity)).mpr
      (show 1 ≤ slack*(2*(k:ℝ)) by linarith only [hh])
    dsimp only [slack] at hl
    linarith only [hl]
  obtain ⟨N,K,hPart⟩ := source k hνk hαk hBudget'
  refine ⟨N,K,?_⟩
  intro V _ D a n hN hSides hCross hSym hRob hDeg
  obtain ⟨I,hI,g,p,H,m,h,hm,hLower,hUpper,hSize,hMap,hSide,hExc,hLe,hHSym,hLoss,
    hExp,hDeg',hPairs⟩ := hPart D a n hN hSides hCross hSym hRob hDeg
  let _ := hI
  have hCard := side_card_add p
  rw [hSide false,hSide true] at hCard
  have hk' : 2*max N₀ ⌈1/τ⌉₊ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hMinSide : max N₀ ⌈1/τ⌉₊ ≤ h := by
    have h := hk'.trans hLower
    omega
  have hN₀ : N₀ ≤ h := (le_max_left _ _).trans hMinSide
  have hWindow : 1 ≤ τ*(h:ℝ) := by
    have hCeil := (le_max_right N₀ ⌈1/τ⌉₊).trans hMinSide
    have hInv : 1/τ ≤ (h:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hCeil)
    simpa only [mul_comm] using (div_le_iff₀ hτ).mp hInv
  have hC := hHam (quotient H g) p h hN₀ hSide (fun i j hij => (hPairs i j hij).1)
    hExp (fun i => Nat.ceil_le.mp (hDeg' i).1) (fun i => Nat.ceil_le.mp (hDeg' i).2)
  obtain ⟨e,hOrder⟩ := exists_spanning_cycle_order (quotient H g) hC
  have hMin : kMin ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  exact ⟨I,hI,g,p,H,m,h,e,hm,hMin.trans hLower,hUpper,hSize,hMap,hSide,hExc,hLe,hHSym,hLoss,
    hExp,hDeg',hOrder,reduced_walk_parameters h ν τ α hν hντ hτα hαOne hWindow,hPairs⟩

/-- Choose the lower bound on the number of clusters after obtaining
the Hamiltonicity threshold. The regular pairs and the alternating
cycle are on the same actual reduced graph. -/
theorem exists_hamiltonian_robust_pure_bipartite_partition
    (ν τ α ε ζ d θ : ℝ) (kMin : ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1)
    (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hε : 0 < ε) (hεHalf : ε ≤ 1/2) (hζ : 0 < ζ) (hd : 0 ≤ d)
    (hθ : 0 < θ) (hθSmall : θ ≤ 1/16) (hζθ : ζ ≤ θ)
    (hθν : 64*θ ≤ ν) (hθα : 80*θ ≤ α)
    (hBudget : 2*ζ+ε+d < θ^4/2) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (n : ℕ),
      N ≤ n → (∀ b, Fintype.card (Side a b) = n) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(n:ℝ)⌉₊ ⌈τ*(n:ℝ)⌉₊ →
      (∀ v, α*(n:ℝ) ≤ (inDegree D v:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (g : V → Option I) (p : I → Bool) (H : Digraph V) (m h : ℕ)
          (e : Fin (Fintype.card I) ≃ I),
          0 < m ∧ kMin ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          (∀ i, (cluster g i).card = m) ∧
          (∀ v i, g v = some i → a v = p i) ∧ (∀ b, Fintype.card (Side p b) = h) ∧
          (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤ 8*θ*(n:ℝ)) ∧
          H ≤ D ∧ (∀ x y, H.Adj x y → H.Adj y x) ∧
          (∀ v, inDegree (D \ H) v ≤ ⌈θ^2*(2*(n:ℝ))⌉₊ ∧
            outDegree (D \ H) v ≤ ⌈θ^2*(2*(n:ℝ))⌉₊) ∧
          BipartiteExpandsAt (quotient H g) p ⌈(ν/4)*(h:ℝ)⌉₊ ⌈(2*τ)*(h:ℝ)⌉₊ ∧
          (∀ i, ⌈(α/2)*(h:ℝ)⌉₊ ≤ inDegree (quotient H g) i ∧
            ⌈(α/2)*(h:ℝ)⌉₊ ≤ outDegree (quotient H g) i) ∧
          (∀ i, (quotient H g).Adj (e i) (e (finRotate (Fintype.card I) i))) ∧
          (let r := ⌈(ν/4)*(h:ℝ)⌉₊
           let t := ⌈(2*τ)*(h:ℝ)⌉₊
           let L := ⌈72/(ν/4)^4⌉₊
           0 < r ∧ r ≤ t ∧ 2*t ≤ h ∧ 6*r ≤ h ∧
             2*t+r ≤ ⌈(α/2)*(h:ℝ)⌉₊ ∧ 144*h^4 ≤ (2*L)*r^4) ∧
          ∀ i j, (quotient H g).Adj i j →
            p j = !p i ∧ IsUniform D (2*ε) (cluster g i) (cluster g j) ∧
            d-ε ≤ density D (cluster g i) (cluster g j) ∧
            (∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y) := by
  have hτ : 0 ≤ τ := (hν.trans_le hντ).le
  have hSource (k : ℕ) (hkν : 8 ≤ ν*(k:ℝ)) (hkα : 8 ≤ α*(k:ℝ))
      (hk : 2*ζ+ε+d+1/(2*(k:ℝ)) ≤ θ^4/2) :
      RobustPurePartitionSource.{u} ν τ α ε d θ k (fun n => ⌈θ^2*(n:ℝ)⌉₊) := by
    simpa only [RobustPurePartitionSource,Nat.cast_mul,Nat.cast_ofNat] using
      (exists_robust_pure_bipartite_partition.{u} ν τ α ε ζ d θ k
        hν hτ hα hε hεHalf hζ hd hθ hθSmall hζθ hθν hθα hkν hkα hk)
  simpa only [HamiltonianPurePartitionSource,Nat.cast_mul,Nat.cast_ofNat] using
    (hamiltonian_pure_partition_of_source.{u} ν τ α ε d θ (2*ζ+ε+d) kMin
      (fun n => ⌈θ^2*(n:ℝ)⌉₊) hν hα hαOne hντ hτα hBudget hSource)

/-- Build the Hamiltonian reduced graph with a fixed density cutoff
and an independently chosen exceptional fraction. The same quotient
and cluster cells satisfy the finite budgets for the expanded walk. -/
theorem exists_hamiltonian_robust_pure_bipartite_partition_separated
    (ν τ α ε ζ d θ : ℝ) (kMin : ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1)
    (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hε : 0 < ε) (hεHalf : ε ≤ 1/2) (hζ : 0 < ζ) (hd : 0 ≤ d)
    (hθ : 0 < θ) (hθSmall : θ ≤ 1/16) (hζθ : ζ ≤ θ)
    (hνLoss : 6*θ+2*(d+ε) ≤ ν/2) (hνExc : 32*θ ≤ ν)
    (hαLoss : 22*θ+2*(d+ε) ≤ α/4)
    (hBudget : 2*ζ+3*ε < θ^4/2) :
    HamiltonianPurePartitionSource.{u} ν τ α ε d θ kMin
      (fun n => ⌈θ^2*(n:ℝ)⌉₊ + ⌈(d+ε)*(n:ℝ)⌉₊) := by
  have hτ : 0 ≤ τ := (hν.trans_le hντ).le
  exact hamiltonian_pure_partition_of_source.{u} ν τ α ε d θ (2*ζ+3*ε) kMin
    _ hν hα hαOne hντ hτα hBudget (fun k hkν hkα hk =>
      exists_robust_pure_bipartite_partition_separated.{u} ν τ α ε ζ d θ k
        hν hτ hα hε hεHalf hζ hd hθ hθSmall hζθ hνLoss hνExc hαLoss hkν hkα hk)

/-- Fix the density cutoff first. Both the exceptional fraction and
the regularity error can then be bounded by arbitrarily small tolerances,
while keeping the Hamiltonian quotient and its walk budgets. -/
theorem exists_hamiltonian_partition_at_fixed_density
    (ν τ α d θMax εMax : ℝ) (kMin : ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1)
    (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < d) (hdν : d ≤ ν/16) (hdα : d ≤ α/32)
    (hθMax : 0 < θMax) (hεMax : 0 < εMax) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ ≤ θMax ∧ θ ≤ 1/16 ∧
      0 < ε ∧ ε ≤ εMax ∧ ε ≤ d/2 ∧
      HamiltonianPurePartitionSource.{u} ν τ α ε d θ kMin
        (fun n => ⌈θ^2*(n:ℝ)⌉₊ + ⌈(d+ε)*(n:ℝ)⌉₊) := by
  let θ := min (min θMax (1/16)) (min (ν/64) (α/176))
  have hθ : 0 < θ :=
    lt_min (lt_min hθMax (by norm_num)) (lt_min (by positivity) (by positivity))
  have hθM : θ ≤ θMax := (min_le_left _ _).trans (min_le_left _ _)
  have hθS : θ ≤ 1/16 := (min_le_left _ _).trans (min_le_right _ _)
  have hθν : θ ≤ ν/64 := (min_le_right _ _).trans (min_le_left _ _)
  have hθα : θ ≤ α/176 := (min_le_right _ _).trans (min_le_right _ _)
  let ε := min (min εMax (d/2)) (min (1/2) (θ^4/32))
  have hε : 0 < ε :=
    lt_min (lt_min hεMax (by positivity)) (lt_min (by norm_num) (by positivity))
  have hεM : ε ≤ εMax := (min_le_left _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεHalf : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεθ : ε ≤ θ^4/32 := (min_le_right _ _).trans (min_le_right _ _)
  let ζ := min θ (θ^4/32)
  have hζ : 0 < ζ := lt_min hθ (by positivity)
  have hζθ : ζ ≤ θ := min_le_left _ _
  have hζpow : ζ ≤ θ^4/32 := min_le_right _ _
  refine ⟨θ,ε,hθ,hθM,hθS,hε,hεM,hεd,?_⟩
  exact exists_hamiltonian_robust_pure_bipartite_partition_separated.{u}
    ν τ α ε ζ d θ kMin hν hα hαOne hντ hτα hε hεHalf hζ hd.le hθ hθS hζθ
    (by linarith only [hθν,hdν,hεd,hν]) (by linarith only [hθν,hν])
    (by linarith only [hθα,hdα,hεd,hα])
    (by linarith only [hζpow,hεθ,pow_pos hθ 4])

end OverfullWork.ChenShan
