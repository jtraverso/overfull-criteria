module

public import OverfullWork.ChenShanOrdinaryInternalSetup
public import OverfullWork.ChenShanOrdinaryResidualFactorization
public import OverfullWork.KLOSExpansionStability
public import OverfullWork.EquitableRecolouring

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS PrunedCore RobustExpansion
open scoped Classical

universe u v

/-- Round the two residual degree budgets down together. The number
of remaining colors pays for the greedy exterior step and meets the
density hypothesis of Theorem 5.1 on shores of order `m`. -/
theorem ordinary_sampled_residual_scales
    (m k r a : ℕ) (α p δ μ η ε : ℝ)
    (hm : 0 < m) (hα : 0 < α) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (hDense : α*(2*(m:ℝ)) ≤ k) (hr : (r:ℝ) ≤ 3*(k:ℝ)/5)
    (ha : (a:ℝ) ≤ δ*(2*(m:ℝ)))
    (hError : p+2*δ+μ ≤ ε/2) (hGreedy : p+2*δ+μ ≤ α/10)
    (hLoss : μ ≤ η/2) :
    let n := 2*(m:ℝ)
    let d := ⌊(p+δ)*n⌋₊
    let b := ⌊μ*n⌋₊
    (∀ x : ℕ, (x:ℝ) ≤ (p+δ)*n → x ≤ d) ∧
    (∀ x : ℕ, (x:ℝ) ≤ μ*n → x ≤ b) ∧
    (b:ℝ) ≤ (η/2)*n ∧
    (α/2)*(m:ℝ) ≤ ((k-r:ℕ):ℝ) ∧
    ((a+(d+b):ℕ):ℝ) ≤ ε*(m:ℝ) ∧
    2*(a+(d+b)-1) < k-r := by
  intro n d b
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; positivity
  have hd : (d:ℝ) ≤ (p+δ)*n := Nat.floor_le (by positivity)
  have hb : (b:ℝ) ≤ μ*n := Nat.floor_le (by positivity)
  have hOrder : r ≤ k := by
    exact_mod_cast (show (r:ℝ) ≤ k by linarith only [hr,Nat.cast_nonneg (α := ℝ) k])
  have hRemain : 2*(k:ℝ)/5 ≤ ((k-r:ℕ):ℝ) := by
    rw [Nat.cast_sub hOrder]
    linarith only [hr]
  have hSum : ((a+(d+b):ℕ):ℝ) ≤ (p+2*δ+μ)*n := by
    push_cast
    nlinarith only [ha,hd,hb]
  refine ⟨fun x hx => Nat.le_floor hx,fun x hx => Nat.le_floor hx,
    hb.trans (mul_le_mul_of_nonneg_right hLoss hn.le),?_,?_,?_⟩
  · nlinarith only [hRemain,hDense,mul_pos hα hm']
  · have h := hSum.trans (mul_le_mul_of_nonneg_right hError hn.le)
    dsimp [n] at h
    linarith only [h]
  · have ha₂ : ((a+(d+b):ℕ):ℝ) ≤ (α/10)*n :=
      hSum.trans (mul_le_mul_of_nonneg_right hGreedy hn.le)
    have h : 2*((a+(d+b):ℕ):ℝ) < ((k-r:ℕ):ℝ) := by
      dsimp [n] at ha₂
      nlinarith only [ha₂,hRemain,hDense,mul_pos hα hm']
    have h' : 2*(a+(d+b)) < k-r := by exact_mod_cast h
    omega

set_option maxHeartbeats 1800000 in
/-- Lemma 5.15. Choose the cut margin, residual tolerance, reserve
density and repair tolerance before the sampling error and order
threshold. All applications use the same realized cut and reserve. -/
theorem lemma515_ordinary_factorization (α : ℝ) (z : ℕ)
    (hα : 0 < α) (hαOne : α ≤ 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
        (emb : W ↪ V) (H : SimpleGraph W) [DecidableRel H.Adj]
        (E : MultiGraph V) (m k a : ℕ),
        N ≤ Fintype.card W → Fintype.card W = 2*m →
        α*(Fintype.card W:ℝ) ≤ k → (a:ℝ) ≤ ε*(Fintype.card W:ℝ) →
        Fintype.card V-Fintype.card W ≤ z → Even (Fintype.card V) →
        (E.addCopies (ofSimpleGraph (H.map emb))).IsRegularOfDegree k →
        (∀ w, k-a ≤ H.degree w) → ExpandsInside H ν τ univ →
        Nonempty (E.EdgeColoring k) →
        ∃ C : (E.addCopies (ofSimpleGraph (H.map emb))).EdgeColoring k, C.IsFactorization := by
  obtain ⟨τExt,hτExt,hExterior⟩ := ordinary_finish_factorization_of_completed_matchings.{u,v}
    (α/2) z (by positivity)
  let τ₀ := min (α/8) (τExt/4)
  refine ⟨τ₀,lt_min (by positivity) (by positivity),?_⟩
  intro ν τ hν hντ hτ
  have hτPos : 0 < τ := hν.trans_le hντ
  have hτA : τ ≤ α/8 := hτ.trans (min_le_left ..)
  have hRange : 4*τ ≤ τExt := by
    have h := hτ.trans (min_le_right (α/8) (τExt/4))
    linarith only [h]
  obtain ⟨η,hη,hSample⟩ := exists_sampled_ordinary_internal_setup.{u}
    α ν τ hα hαOne hν hντ hτA
  let η' := min η (4*τ)
  have hη' : 0 < η' := lt_min hη (by positivity)
  have hηη : η' ≤ η := min_le_left ..
  obtain ⟨εB,NB,hεB,hFinish⟩ := hExterior η' (4*τ) hη' (min_le_right ..) hRange
  let cap := min (εB/16) (α/100)
  have hc : 0 < cap := lt_min (by positivity) (by positivity)
  let p := min (1/2) cap
  have hp : 0 < p := lt_min (by norm_num) hc
  have hpHalf : p ≤ 1/2 := min_le_left ..
  have hpCap : p ≤ cap := min_le_right ..
  let ζ := p*α/2
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  let σ := min τ (min (1/32) (ζ/384))
  have hσ : 0 < σ := lt_min hτPos (lt_min (by norm_num) (by positivity))
  have hστ : σ ≤ τ := min_le_left ..
  have hσCap : σ ≤ 1/32 := (min_le_right ..).trans (min_le_left ..)
  have hσDeg : σ ≤ ζ/384 := (min_le_right ..).trans (min_le_right ..)
  let ξ := p*min ν (α*σ/8)/4
  have hξ : 0 < ξ := by dsimp [ξ]; exact div_pos (mul_pos hp (lt_min hν (by positivity))) (by norm_num)
  have hξσ : ξ ≤ σ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ν (α*σ/8)) hp.le
    have h' := mul_le_mul_of_nonneg_right hαOne hσ.le
    dsimp [ξ]
    nlinarith only [h,h',mul_le_mul_of_nonneg_left (show α*σ/8 ≤ σ/8 by linarith) hp.le,
      mul_le_mul_of_nonneg_right hpHalf hσ.le,hσ]
  let μ := min (ξ/2) (min (η'/2) cap)
  have hμ : 0 < μ := lt_min (by positivity) (lt_min (by positivity) hc)
  have hμξ : μ ≤ ξ/2 := min_le_left ..
  have hμη : μ ≤ η'/2 := (min_le_right ..).trans (min_le_left ..)
  have hμCap : μ ≤ cap := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨t,NT,ht,hComplete⟩ := exists_ordinary_completion_of_balanced_colouring.{u}
    2 ζ ξ σ (by norm_num) hζ hξ hξσ hσ hσCap hσDeg μ hμ hμξ
  let δ := min cap (t/(42/α+8))
  have hδ : 0 < δ := lt_min hc (by positivity)
  have hδCap : δ ≤ cap := min_le_left ..
  have hδα : δ ≤ α/100 := hδCap.trans (min_le_right ..)
  have hδTol : (42/α+8)*δ ≤ t := by
    have h := (le_div_iff₀ (show 0 < 42/α+8 by positivity)).mp (min_le_right cap (t/(42/α+8)))
    simpa only [mul_comm] using h
  have hCostε : p+2*δ+μ ≤ εB/2 := by
    have h : cap ≤ εB/16 := min_le_left ..
    linarith only [h,hpCap,hδCap,hμCap,hεB]
  have hCostα : p+2*δ+μ ≤ α/10 := by
    have h : cap ≤ α/100 := min_le_right ..
    linarith only [h,hpCap,hδCap,hμCap,hα]
  obtain ⟨εS,hεS,NS,hSample'⟩ := hSample p σ δ hp (by linarith only [hpHalf]) hσ hστ hδ
  obtain ⟨D,hD,hColour⟩ := ordinary_core_balanced_colouring_verified.{u} (δ^2) (sq_pos_of_pos hδ)
  let ε := min εS δ
  let N := 1+2*NB+NT+NS+⌈1/δ⌉₊+⌈8*(D:ℝ)/α⌉₊
  refine ⟨ε,N,lt_min hεS hδ,?_⟩
  intro W V _ _ _ _ emb H _ E m k a hN hOrder hDense ha hZ hEven hReg hCore hExpand ⟨B₀⟩
  let n := Fintype.card W
  have hn : 0 < n := by dsimp [n,N] at *; omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < m := by dsimp [n] at hn; omega
  have hn2 : (n:ℝ) = 2*(m:ℝ) := by exact_mod_cast hOrder
  have haδ : (a:ℝ) ≤ δ*n := ha.trans
    (mul_le_mul_of_nonneg_right (min_le_right ..) hnR.le)
  have hMass : 1 ≤ δ*(n:ℝ) := by
    have hceil : ⌈1/δ⌉₊ ≤ n := by dsimp [n,N] at *; omega
    have h := (Nat.le_ceil (1/δ)).trans (by exact_mod_cast hceil : ((⌈1/δ⌉₊:ℕ):ℝ) ≤ n)
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp h
  have hCoreUpper (w : W) : H.degree w ≤ k := by
    have h := hReg (emb w)
    rw [degree_addCopies,degree_ofSimpleGraph,H.degree_map_apply emb] at h
    omega
  have hExternal (w : W) : E.degree (emb w) ≤ a := by
    have h := hReg (emb w)
    rw [degree_addCopies,degree_ofSimpleGraph,H.degree_map_apply emb] at h
    have hw := hCore w
    omega
  have hExtDegree (v : V) (hv : v ∉ Set.range emb) : E.degree v = k := by
    have h := hReg v
    rw [degree_addCopies,degree_ofSimpleGraph,
      (degree_eq_zero_iff_notMem_support _ v).mpr ?_,add_zero] at h
    · exact h
    · rw [support_map]
      exact fun ⟨w,_,hw⟩ => hv ⟨w,hw⟩
  have hNear (w : W) : |(H.degree w:ℝ)-k| ≤ εS*n := by
    have haS := ha.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hnR.le)
    have hLower : (k:ℝ) ≤ (H.degree w:ℝ)+a := by exact_mod_cast (show k ≤ H.degree w+a by
      have h := hCore w; omega)
    have hUpper : (H.degree w:ℝ) ≤ k := by exact_mod_cast hCoreUpper w
    exact abs_le.mpr ⟨by linarith only [haS,hLower],by linarith only [hUpper,mul_pos hεS hnR]⟩
  have hkUpper : (k:ℝ) ≤ 2*n := by
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp hn
    have hw : H.degree w ≤ n := (H.degree_lt_card_verts w).le
    have h : (k:ℝ) ≤ n+a := by exact_mod_cast (show k ≤ n+a by have h := hCore w; omega)
    have hδOne : δ ≤ 1 := by linarith only [hδα,hαOne]
    have haN := haδ.trans (by simpa using mul_le_mul_of_nonneg_right hδOne hnR.le)
    linarith only [h,haN]
  obtain ⟨A,R,hA,hB,hR,hAB,hBA,hRob,hMin,_,hRShore,hHin⟩ :=
    hSample' H k m (by dsimp [N] at hN; omega) hOrder hDense hNear (by convert hExpand)
  let H₀ := H \ R
  let I := H₀ \ H₀.between (A : Set W) (Aᶜ : Finset W)
  obtain ⟨r,hrLo,_,hrHi,hrLists,hrDeficit⟩ := exists_ordinary_internal_palette_size I k a α p δ
    hα hαOne hp.le (by linarith only [hpHalf]) hδ hδα hMass hDense haδ (by convert hHin)
  have hrk : r ≤ k := by exact_mod_cast
    (show (r:ℝ) ≤ k by linarith only [hrHi,Nat.cast_nonneg (α := ℝ) k])
  let S := (univ : Finset (Fin r)).map (Fin.castLEEmb hrk)
  have hS : S.card = r := by simp [S]
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hIlo (w : W) : (α/8)*n ≤ I.degree w := by
    have hs : |(I.degree w:ℝ)-(1-p)*(k:ℝ)/2| ≤ δ*n := by convert hHin w
    have hL : (k:ℝ)/4 ≤ (1-p)*(k:ℝ)/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hpHalf (Nat.cast_nonneg (α := ℝ) k)]
    nlinarith only [(abs_le.mp hs).1,hL,hDense,mul_le_mul_of_nonneg_right hδα hnR.le]
  have hMax : D ≤ I.maxDegree := by
    have hceil : ⌈8*(D:ℝ)/α⌉₊ ≤ n := by dsimp [n,N] at *; omega
    have h := (Nat.le_ceil (8*(D:ℝ)/α)).trans (by exact_mod_cast hceil : ((⌈8*(D:ℝ)/α⌉₊:ℕ):ℝ) ≤ n)
    have hD' : (D:ℝ) ≤ (α/8)*n := by
      have ht' := (div_le_iff₀ hα).mp h
      linarith only [ht']
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp hn
    have hdeg : (I.degree w:ℝ) ≤ (I.maxDegree:ℝ) := by exact_mod_cast I.degree_le_maxDegree w
    exact_mod_cast hD'.trans ((hIlo w).trans hdeg)
  obtain ⟨Bext,hEq⟩ := B₀.exists_equitable
  let forbidden (w : W) := univ.filter (fun i => (Bext.colourGraph i).degree (emb w) = 1)
  let X (i : Fin k) : Finset W := univ.filter (fun w => (Bext.colourGraph i).degree (emb w) = 1)
  have hX (i : Fin k) : univ.filter (fun w => i ∈ forbidden w) = X i := by ext w; simp [forbidden,X]
  have hForbidden (w : W) : (forbidden w).card ≤ a :=
    (exterior_forbidden_colours_card Bext (emb w)).trans_le (hExternal w)
  obtain ⟨C,hAvoid,hZero,hBalance⟩ := hColour I S forbidden a hMax hForbidden (by rw [hS]; exact hrLists)
  have hAvoid' : AvoidsColourBlocks C X := by simpa only [hX] using hAvoid
  have hBal' : ∀ i ∈ S, ∀ j ∈ S, C.colourMass i ≤ C.colourMass j + (X j).card + 1 := by
    simpa only [hX] using hBalance
  obtain ⟨hBlock,hOutside⟩ := ordinary_embedded_exterior_blocks emb Bext a
    (by rw [hOrder]; exact ⟨m,by omega⟩) hEven hEq hExternal hExtDegree
  have hrDensity : α*n ≤ 4*(S.card:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hpHalf (Nat.cast_nonneg (α := ℝ) k)
    rw [hS]
    nlinarith only [h,hrLo,hDense]
  obtain ⟨d,f,hd,hf,hfSmall,hdSmall,hScale⟩ :=
    ordinary_completion_budgets_of_palette n k S.card a α t δ hα hαOne hδ hMass hDense hrDensity haδ hδTol
  have hIDis : Disjoint I R := by
    apply SimpleGraph.disjoint_left.mpr
    exact fun _ _ hi hr => hi.1.2 hr
  obtain ⟨P,hPDis,hHost,hCover,hUsed,hReleased⟩ := hComplete I R S C X d f
    (by dsimp [N] at hN; omega) (by rw [hS]; linarith only [hrHi,hkUpper,hnR])
    (by convert hRob) (by convert hMin) hIDis (by rw [hOrder]; exact ⟨m,by omega⟩)
    hAvoid' (fun i _ => (hBlock i).1) (fun i _ => hf _ (hBlock i).2) hZero
    (fun w => by
      rw [hS]
      have h : (r:ℝ) ≤ (I.degree w:ℝ)+(d:ℝ) := by linarith only [hrDeficit w,hd]
      exact_mod_cast h)
    hBal' hfSmall hdSmall hScale
  let M (i : Fin S.card) := (C.colourGraph (e i).val).supportGraph
  have hMCover : (⨆ i, M i) = I := ordinary_internal_matchings_cover C S hZero
  obtain ⟨hDis,hMH,_,_⟩ := ordinary_internal_matchings C hIDis
  have hMDis : Pairwise fun i j => Disjoint (M i) (M j) :=
    fun _ _ h => hDis (fun h' => h (e.injective (Subtype.ext h')))
  have hPH (i : Fin S.card) : P i ≤ H :=
    (hHost i).trans (sup_le ((hMH (e i).val).trans (sdiff_le.trans sdiff_le)) hR)
  let U := ⨆ i, P i
  let J := H.between (A : Set W) (Aᶜ : Finset W) \ U
  let B := ⌊μ*(n:ℝ)⌋₊
  let L := ⌊(p+δ)*(n:ℝ)⌋₊
  obtain ⟨hFloor,hFloor',hLoss,hNewDense,hNewError,hNewGreedy⟩ := ordinary_sampled_residual_scales
    m k r a α p δ μ η' εB hm hα hp.le hδ.le hμ.le
    (by rw [← hn2]; exact hDense) hrHi (by rw [← hn2]; exact haδ) hCostε hCostα hμη
  rw [← hn2] at hFloor hFloor' hLoss hNewError hNewGreedy
  have hRes (w : W) : (R \ R.between (A : Set W) (Aᶜ : Finset W)).degree w ≤ L := by
    apply hFloor
    rw [ordinary_internal_piece_degree]
    have hpK := mul_le_mul_of_nonneg_left hkUpper hp.le
    split_ifs
    · have hA' : (neighboursIn R A w:ℝ)-p*(k:ℝ)/2 ≤ δ*n := by
        convert (abs_le.mp (hRShore w).1).2
      nlinarith only [hA',hpK]
    · have hB' : (neighboursIn R Aᶜ w:ℝ)-p*(k:ℝ)/2 ≤ δ*n := by
        convert (abs_le.mp (hRShore w).2).2
      nlinarith only [hB',hpK]
  have hAB' : ExpandsAcross H η' (4*τ) A Aᶜ :=
    expandsAcross_mono H A Aᶜ hηη le_rfl (by convert hAB)
  have hBA' : ExpandsAcross H η' (4*τ) Aᶜ A :=
    expandsAcross_mono H Aᶜ A hηη le_rfl (by convert hBA)
  obtain ⟨hJAB,hJBA,hJDegree⟩ := ordinary_completion_residual_budgets H R A M P η' (4*τ) B L
    hR hMCover hMDis hHost hη'.le hLoss hAB' hBA'
    (fun w => hFloor' _ (by convert hUsed w))
    (fun w => hFloor' _ (by convert hReleased w)) hRes
  have hJ : J ≤ H \ U := fun _ _ h => ⟨(between_adj.mp h.1).1,h.2⟩
  refine hFinish emb H J E A m k a (L+B) Bext S e P
    (by dsimp [N] at hN; omega) (by rw [hS]; exact hNewDense)
    (by exact hNewError)
    (by rw [hS]; exact hNewGreedy)
    hZ hA (by convert hB) (fun _ _ h => (between_adj.mp h.1).2) (by convert hJAB) (by convert hJBA) hEven hReg
    hPDis hPH hJ ?_ (fun i => hOutside (e i).val) hExternal (by convert hJDegree)
  intro i w
  simpa only [X,mem_filter,mem_univ,true_and] using hCover i w

/-- Lemma 5.15 with any positive input density. -/
theorem lemma515_ordinary_factorization_of_positive_density (α : ℝ) (z : ℕ)
    (hα : 0 < α) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
        (emb : W ↪ V) (H : SimpleGraph W) [DecidableRel H.Adj]
        (E : MultiGraph V) (m k a : ℕ),
        N ≤ Fintype.card W → Fintype.card W = 2*m →
        α*(Fintype.card W:ℝ) ≤ k → (a:ℝ) ≤ ε*(Fintype.card W:ℝ) →
        Fintype.card V-Fintype.card W ≤ z → Even (Fintype.card V) →
        (E.addCopies (ofSimpleGraph (H.map emb))).IsRegularOfDegree k →
        (∀ w, k-a ≤ H.degree w) → ExpandsInside H ν τ univ →
        Nonempty (E.EdgeColoring k) →
        ∃ C : (E.addCopies (ofSimpleGraph (H.map emb))).EdgeColoring k, C.IsFactorization := by
  let β := min α 1
  obtain ⟨τ₀,hτ₀,hFactor⟩ := lemma515_ordinary_factorization.{u,v} β z
    (lt_min hα zero_lt_one) (min_le_right ..)
  refine ⟨τ₀,hτ₀,?_⟩
  intro ν τ hν hντ hτ
  obtain ⟨ε,N,hε,hFinish⟩ := hFactor ν τ hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro W V _ _ _ _ emb H _ E m k a hN hOrder hDense
  exact hFinish emb H E m k a hN hOrder
    ((mul_le_mul_of_nonneg_right (min_le_left α 1) (Nat.cast_nonneg _)).trans hDense)

end OverfullWork.ChenShan
