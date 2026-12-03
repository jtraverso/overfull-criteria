module

public import OverfullWork.ChenShanExceptionalTwoStage
public import OverfullWork.ChenShanClusterRestartSchedule

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

universe u v

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 3000 in
/-- Proposition 5.26. Choose all constants before the graph. The
two absorptions and the intervening matching deletions leave at most
a fixed number of exceptional vertices and meet the prescribed
error function at the selected bound. -/
theorem exists_cluster_bounded_exception_reduction_uniform
    (κ β ν τ : ℝ) (c : ℕ)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (hβ : 0 < β)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ κ / 32) :
    ∃ (μ σ : ℝ), 0 < μ ∧ 0 < σ ∧ μ ≤ σ ∧ σ ≤ κ / 10240 ∧
      ∀ f : ℕ → ℝ, (∀ t, 0 < f t) → ∃ (δ : ℝ) (N T : ℕ), 0 < δ ∧
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [Nonempty I]
        (G : SimpleGraph V) (U : I → Finset V) (h a : ℕ)
        (assign : ↥((univ.biUnion U)ᶜ : Finset V) → I),
      N ≤ Fintype.card V → κ * Fintype.card V ≤ h → h ≤ Fintype.card V →
      Fintype.card I ≤ 4 → (a : ℝ) ≤ δ * Fintype.card V →
      (((univ.biUnion U)ᶜ : Finset V).card : ℝ) ≤ δ * Fintype.card V →
      (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, β * Fintype.card V ≤ (U i).card) →
      (∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G.induce (U i : Set V)) ν τ univ) →
      (clusterUnassignedEdges G U assign).card ≤ c * h →
      ∃ (F : SimpleGraph V) (k t : ℕ) (W : I → Finset V),
        F ≤ G ∧ k ≤ h ∧ 3 * h ≤ 4 * k ∧ t ≤ T ∧
        Relation.ReflTransGen ClusterPerfectMatchingDeletion G F ∧
        (ofSimpleGraph F).IsRegularOfDegree k ∧ (ofSimpleGraph F).NoOddOverfull k ∧
        (Pairwise fun i j => Disjoint (W i) (W j)) ∧ (∀ i, U i ⊆ W i) ∧
        ((univ.biUnion W)ᶜ : Finset V).card ≤ t ∧
        (∀ i v, v ∈ W i → ((F.neighborFinset v \ W i).card : ℝ) ≤ f t * k) ∧
        (∀ i, ExpandsInside (F.induce (W i : Set V)) μ σ univ) := by
  let κ' := κ/2
  let σ := κ/20480
  have hκ' : 0 < κ' := by dsimp [κ']; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hτpos : 0 < τ := hν.trans_le hντ
  have hτHalf : τ ≤ 1/2 := by linarith only [hτ,hκOne]
  have hνOne : ν ≤ 1 := hντ.trans (hτHalf.trans (by norm_num))
  have hσHalf : σ ≤ 1/2 := by dsimp [σ]; linarith only [hκOne]
  have hσRange : 5120 * σ ≤ κ' := by dsimp [σ,κ']; linarith only [hκ]
  obtain ⟨ε,μ,Nr,hε,hμ,hμσ,hRestart⟩ := exists_cluster_phase_restart.{u,v}
    κ' (κ/4) (ν/2) (2*τ) σ hκ' (by dsimp [κ']; linarith only [hκOne])
    (by positivity) (by positivity) (by linarith only [hντ,hτpos])
    (by dsimp [κ']; linarith only [hτ]) hσ
  let δstar := min (κ'/20480) (ε*β/8)
  have hδstar : 0 < δstar := lt_min (by positivity) (by positivity)
  have hμout : μ/2 ≤ 2*σ := by linarith only [hμσ,hσ]
  have hσout : 2*σ ≤ κ/10240 := by dsimp [σ]; linarith
  refine ⟨μ/2,2*σ,by positivity,by positivity,hμout,hσout,?_⟩
  intro f hf
  let g (t : ℕ) := min (δstar/4) (f t/8)
  have hg (t : ℕ) : 0 < g t := lt_min (by positivity) (div_pos (hf t) (by norm_num))
  obtain ⟨ρ,hρ,hρPos,hρStep⟩ := exists_exceptional_degree_thresholds c g hg
  let l := 8*c+1
  let cap (i : ℕ) := ⌈(c : ℝ) / ρ i⌉₊
  let T := cap l
  let J := range (T+1)
  have hJ : J.Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ T)⟩
  let fmin := J.inf' hJ f
  have hfmin : 0 < fmin := (lt_inf'_iff hJ).mpr (fun i _ => hf i)
  let δ := min (δstar/4) (min (κ / (8 * ((T : ℝ)+1)))
    (min (τ*β/4) (min (ν*β/8) (fmin*κ/16))))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hδstar' : δ ≤ δstar/4 := min_le_left _ _
  have hδMass : δ ≤ κ / (8*((T : ℝ)+1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδτ : δ ≤ τ*β/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδν : δ ≤ ν*β/8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδf : δ ≤ fmin*κ/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Nb,hNb⟩ := exists_cluster_uniform_phase_margins_at_fixed_error
    κ' β μ ε σ hκ' hβ hμ hε hσ T Nr
  let D : ℕ := 11 * 2^(T+4)
  let L := max ((T : ℝ)/δstar) (max (4*(T : ℝ)/(σ*β))
    (max (8*(T : ℝ)/(μ*β)) (8*((D : ℝ)+1)/(fmin*κ))))
  obtain ⟨N,hN⟩ := exists_nat_gt L
  refine ⟨δ,max Nb N,T,hδ,?_⟩
  intro V I _ _ _ G U h a oldAssign hOrder hDensity hUpper hI ha hExc hReg hNo hDis hCore hExterior hExp hAssigned
  let n := Fintype.card V
  let Z : Finset V := (univ.biUnion U)ᶜ
  let assign (v : V) : I := if hv : v ∈ Z then oldAssign ⟨v,hv⟩ else Classical.choice inferInstance
  let d := fun v => (otherCoreNeighbours G U assign v).card
  have hTotal : ∑ v ∈ Z, d v ≤ c*h := by
    rw [other_core_degree_sum_eq_unassigned_edges G U assign hDis]
    have he : (fun v : ↥Z => assign v.val) = oldAssign := by
      funext v
      simp only [assign,dite_eq_left v.property]
      rfl
    rw [he]
    exact hAssigned
  have hLarge : L < (n : ℝ) := hN.trans_le (by exact_mod_cast (le_max_right Nb N).trans hOrder)
  have hLn (x : ℝ) (hx : x ≤ L) : x < (n : ℝ) := hx.trans_lt hLarge
  have hnPos : 0 < (n : ℝ) :=
    (div_nonneg (Nat.cast_nonneg T) hδstar.le).trans_lt (hLn _ (le_max_left _ _))
  have hhReal : 0 < (h : ℝ) := (mul_pos hκ hnPos).trans_le hDensity
  have hh : 0 < h := by exact_mod_cast hhReal
  obtain ⟨i,hi,hLight⟩ := exists_light_exceptional_degree_band Z d ρ c h l hρ.antitone
    hh (by dsimp [l]; omega) hTotal
  let ρlo := ρ (i+1)
  let ρhi := ρ i
  let A := Z.filter (fun v => (d v : ℝ) < ρlo * h)
  let B := Z.filter (fun v => ρlo * h ≤ d v ∧ (d v : ℝ) < ρhi * h)
  let W := absorbAssignedCores U A assign
  let a₁ := max a (⌈ρlo*h⌉₊ + Z.card)
  have hlo : 0 < ρlo := (hρPos _).1
  have hhi : 0 < ρhi := (hρPos _).1
  have hρle : ρlo ≤ ρhi := hρ.antitone (Nat.le_succ _)
  have hCap (j : ℕ) (hj : j ≤ l) : cap j ≤ T := by
    exact Nat.ceil_le_ceil (div_le_div_of_nonneg_left (Nat.cast_nonneg c) (hρPos l).1
      (hρ.antitone hj))
  have hCapHi := hCap i hi.le
  have hCapLo := hCap (i+1) (Nat.succ_le_of_lt hi)
  have hFcap : fmin ≤ f (cap i) := inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hCapHi))
  have hρstar : ρlo ≤ δstar/4 := (hρStep i).le.trans (min_le_left _ _)
  have hρf : ρlo ≤ f (cap i)/8 := (hρStep i).le.trans (min_le_right _ _)
  have hSmallMass : 8 * (cap (i+1) * Z.card) ≤ h := by
    have hδm := (le_div_iff₀ (by positivity : 0 < 8 * ((T : ℝ)+1))).mp hδMass
    have hnPay := mul_le_mul_of_nonneg_right hδm hnPos.le
    have hZ : (Z.card : ℝ) ≤ δ * n := hExc
    have hTR : (cap (i+1) : ℝ) ≤ T := by exact_mod_cast hCapLo
    have hPay := mul_le_mul hTR hZ (Nat.cast_nonneg _) (Nat.cast_nonneg T)
    have hδn : 0 ≤ δ * (n : ℝ) := by positivity
    have hr : 8 * ((cap (i+1) : ℝ) * Z.card) ≤ h := by
      nlinarith only [hPay,hnPay,hDensity,hδn]
    exact_mod_cast hr
  have hA : A ⊆ Z := filter_subset _ _
  have hW := absorb_assigned_cores_partition U A assign hDis hA
  have hWCore (j : I) : β * n ≤ (W j).card :=
    (hCore j).trans (by exact_mod_cast card_le_card (absorb_assigned_cores_subset U A assign j))
  obtain ⟨_,_,_,_,hWExt⟩ := exceptional_absorption_band_budgets G U assign c h a
    ρlo ρhi hlo hρle hh hDis hExterior hTotal hLight hSmallMass
  have hCeil : (⌈ρlo*h⌉₊ : ℝ) < ρlo*h+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ha₁ : (a₁ : ℝ) ≤ δstar * n + 3 := by
    have hδn := mul_le_mul_of_nonneg_right hδstar' hnPos.le
    have hρn := mul_le_mul_of_nonneg_right hρstar hnPos.le
    have hrn : ρlo * (h : ℝ) ≤ ρlo * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hUpper) hlo.le
    have hZ : (Z.card : ℝ) ≤ δ*n := hExc
    dsimp only [a₁]
    rw [Nat.cast_max,Nat.cast_add]
    exact max_le (by linarith only [ha,hδn, (mul_pos hδstar hnPos).le])
      (by linarith only [hCeil,hZ,hδn,hρn,hrn,(mul_pos hδstar hnPos).le])
  have ht : (T : ℝ) ≤ δstar*n + 3 := by
    have he := (div_lt_iff₀ hδstar).mp (hLn _ (le_max_left _ _))
    linarith only [he,mul_comm (n : ℝ) δstar]
  have hDensity' (p : ℕ) (hp : p ≤ h/4) : κ' * n ≤ (↑(h-p) : ℝ) := by
    have hpr : (4 : ℝ) * p ≤ h := by exact_mod_cast (show 4*p ≤ h by omega)
    have hph : p ≤ h := by omega
    rw [Nat.cast_sub hph]
    dsimp [κ']
    linarith only [hDensity,hpr,hhReal]
  have hParam (p : ℕ) (hp : p ≤ h/4) (j : I) :=
    hNb n (h-p) a₁ T (W j).card ((le_max_left Nb N).trans hOrder)
      (hDensity' p hp) ha₁ ht (hWCore j)
  have hStartParam := hParam 0 (Nat.zero_le _)
  have hGeom (p : ℕ) (hp : p < h/4) :
      1 < h-p ∧ 10*a₁ ≤ h-p-1 ∧ ∀ j,
      σ * (W j).card ≤ ((h-p-1 : ℕ) : ℝ)/10 ∧
      ((h-p-1 : ℕ) : ℝ) < (μ/2 * (W j).card)^2 := by
    let j₀ : I := Classical.choice inferInstance
    have H := hParam p hp.le j₀
    have hk : h-p ≤ 256 * (h-p) := by omega
    have hNats := cluster_phase_natural_margins (h-p) (h-p) a₁ T T hk
      H.sampling H.marked H.exterior H.cut
    have hTwo : 1 < h-p := by
      have hPow : 0 < (2 : ℕ) ^ (T+4) := by positivity
      have hBig := hNats.1
      omega
    refine ⟨hTwo,hNats.2.1,fun j => ?_⟩
    have geom := cluster_phase_real_margins n (h-p) (h-p) 0 (W j).card κ' β μ σ
      hβ hμ (hDensity' p hp.le) hk hTwo ((Nat.sub_le _ _).trans hUpper)
      (Nat.zero_le _) (hWCore j) (card_le_univ _) hσRange hσ.le (hParam p hp.le j).cut_scale
    refine ⟨geom.1,?_⟩
    have he : ((h-p-1 : ℕ) : ℝ) ≤ (↑(h-p) : ℝ) := by exact_mod_cast Nat.sub_le (h-p) 1
    linarith only [he,geom.2]
  have hEdit (j : I) : 4 * (T : ℝ) ≤ σ * (W j).card ∧ 8 * (T : ℝ) ≤ μ * (W j).card := by
    have hs := (div_lt_iff₀ (mul_pos hσ hβ)).mp
      (hLn _ ((le_max_left _ _).trans (le_max_right _ _)))
    have hm := (div_lt_iff₀ (mul_pos hμ hβ)).mp
      (hLn _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    constructor
    · calc
        _ ≤ (n : ℝ) * (σ * β) := hs.le
        _ = σ * (β * (n : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hWCore j) hσ.le
    · calc
        _ ≤ (n : ℝ) * (μ * β) := hm.le
        _ = μ * (β * (n : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hWCore j) hμ.le
  have hInitExpand (j : I) : ExpandsInside (G.induce (W j : Set V)) (ν/2) (2*τ) univ := by
    have hAZ : (A.card : ℝ) ≤ Z.card := by exact_mod_cast card_le_card hA
    have hAcard := hAZ.trans hExc
    have hτn := mul_le_mul_of_nonneg_right hδτ hnPos.le
    have hνn := mul_le_mul_of_nonneg_right hδν hnPos.le
    apply absorb_assigned_cores_expansion G U A assign j ν τ hν.le hνOne hτpos.le hτHalf hDis hA (hExp j)
    · linarith only [hAcard,hτn,mul_le_mul_of_nonneg_left (hCore j) hτpos.le,mul_assoc τ β (n : ℝ)]
    · linarith only [hAcard,hνn,mul_le_mul_of_nonneg_left (hCore j) hν.le,mul_assoc ν β (n : ℝ)]
  have hDense (j : I) : κ * (W j).card ≤ h :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (W j)) hκ.le).trans hDensity
  have hQreal : (4:ℝ) * ↑(h/4 : ℕ) ≤ h := by exact_mod_cast (show 4*(h/4) ≤ h by omega)
  obtain ⟨R,P,hState⟩ := hRestart G W h (h/4) a₁
    (fun v => (degree_ofSimpleGraph G v).symm.trans (hReg v))
    (by intro j; rw [Fintype.card_coe]; exact (hStartParam j).order)
    (by intro j; rw [Fintype.card_coe]; dsimp [κ']; linarith only [hDense j,hhReal])
    (by intro j; rw [Fintype.card_coe]; linarith only [hDense j,hQreal,hhReal])
    (by intro j; rw [Fintype.card_coe]; linarith only [(hStartParam j).room])
    (fun j v => hWExt j v.val v.property) hInitExpand
  obtain ⟨F,k,hFG,hk,hKeep,hTrace,hFR,hFN,hDis',hCore',hExc',hError,hRobust⟩ :=
    exists_two_stage_exceptional_absorption G U assign c h a T (h/4) ρlo ρhi ε μ (μ/2) σ
      hlo hρle hh hI (by linarith only [hμ]) (by positivity) (hμσ.trans (hσHalf.trans (by norm_num)))
      hσ.le hσHalf hReg hNo hDis hExterior hCapLo le_rfl hTotal hLight hSmallMass
      (by
        intro j
        change (1 : ℝ) ≤ (μ - μ / 2) * (W j).card
        calc
          _ ≤ (8 : ℝ) / 2 := by norm_num
          _ ≤ μ * (W j).card / 2 :=
            div_le_div_of_nonneg_right (hStartParam j).trim_surplus (by norm_num)
          _ = _ := by ring) hGeom
      (by
        intro j
        rw [Fintype.card_coe]
        have he : (2 * (T+T+(Fintype.card I-1) : ℕ) : ℝ) ≤
            2 * ((4096*(T+6) : ℕ) + T + 3) := by
          exact_mod_cast (show 2*(T+T+(Fintype.card I-1)) ≤ 2*(4096*(T+6)+T+3) by omega)
        exact he.trans (hStartParam j).omission)
      (by intro j; rw [Fintype.card_coe]; exact (hStartParam j).room) hEdit ⟨R,P,hState⟩
  have hSmallFinal : 8*((D : ℝ)+1) ≤ fmin * (κ * n) := by
    have he := (div_lt_iff₀ (mul_pos hfmin hκ)).mp
      (hLn _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    linarith only [he,mul_comm (n : ℝ) (fmin*κ),mul_assoc fmin κ (n : ℝ)]
  have hFcapPos := hf (cap i)
  have hSmallFinal' : 8*((D : ℝ)+1) ≤ f (cap i)*h :=
    hSmallFinal.trans (mul_le_mul hFcap hDensity (by positivity) hFcapPos.le)
  have hδn := mul_le_mul_of_nonneg_right hδf hnPos.le
  have hδpay : δ*n ≤ f (cap i)*h/16 := by
    have he := mul_le_mul hFcap hDensity (by positivity) hFcapPos.le
    linarith only [hδn,he,mul_assoc fmin κ (n : ℝ)]
  have hKeep' : (3 : ℝ)*h ≤ 4*k := by exact_mod_cast hKeep
  have hFinalDegree : (3/4 : ℝ) * h ≤ k := by linarith only [hKeep']
  have hFinalPay := mul_le_mul_of_nonneg_left hFinalDegree hFcapPos.le
  have hρpay := mul_le_mul_of_nonneg_right hρf hhReal.le
  have hZ : (Z.card : ℝ) ≤ δ*n := hExc
  have hFinalBound : (max a₁ D : ℕ) ≤ f (cap i)*k := by
    rw [Nat.cast_max]
    refine max_le ?_ (by linarith only [hSmallFinal',hFinalPay])
    dsimp only [a₁]
    rw [Nat.cast_max,Nat.cast_add]
    exact max_le (by linarith only [ha,hδpay,hFinalPay])
      (by linarith only [hCeil,hρpay,hZ,hδpay,hSmallFinal',hFinalPay])
  refine ⟨F,k,cap i,absorbAssignedCores W B assign,hFG,hk,hKeep,hCapHi,hTrace,hFR,hFN,hDis',hCore',
    hExc',?_,hRobust⟩
  intro j v hv
  have he : ((F.neighborFinset v \ absorbAssignedCores W B assign j).card : ℝ) ≤
      (max a₁ D : ℕ) := by exact_mod_cast hError j v hv
  exact he.trans hFinalBound


/-- Proposition 5.26. Choose all constants before the graph. The
two absorptions and the intervening matching deletions leave at most
a fixed number of exceptional vertices and meet the prescribed
error function at the selected bound. -/
theorem exists_cluster_bounded_exception_reduction
    (κ β ν τ : ℝ) (c : ℕ) (f : ℕ → ℝ)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (hβ : 0 < β)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ κ / 32) (hf : ∀ t, 0 < f t) :
    ∃ (δ μ σ : ℝ) (N T : ℕ), 0 < δ ∧ 0 < μ ∧ 0 < σ ∧
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [Nonempty I]
        (G : SimpleGraph V) (U : I → Finset V) (h a : ℕ)
        (assign : ↥((univ.biUnion U)ᶜ : Finset V) → I),
      N ≤ Fintype.card V → κ * Fintype.card V ≤ h → h ≤ Fintype.card V →
      Fintype.card I ≤ 4 → (a : ℝ) ≤ δ * Fintype.card V →
      (((univ.biUnion U)ᶜ : Finset V).card : ℝ) ≤ δ * Fintype.card V →
      (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, β * Fintype.card V ≤ (U i).card) →
      (∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G.induce (U i : Set V)) ν τ univ) →
      (clusterUnassignedEdges G U assign).card ≤ c * h →
      ∃ (F : SimpleGraph V) (k t : ℕ) (W : I → Finset V),
        F ≤ G ∧ k ≤ h ∧ 3 * h ≤ 4 * k ∧ t ≤ T ∧
        Relation.ReflTransGen ClusterPerfectMatchingDeletion G F ∧
        (ofSimpleGraph F).IsRegularOfDegree k ∧ (ofSimpleGraph F).NoOddOverfull k ∧
        (Pairwise fun i j => Disjoint (W i) (W j)) ∧ (∀ i, U i ⊆ W i) ∧
        ((univ.biUnion W)ᶜ : Finset V).card ≤ t ∧
        (∀ i v, v ∈ W i → ((F.neighborFinset v \ W i).card : ℝ) ≤ f t * k) ∧
        (∀ i, ExpandsInside (F.induce (W i : Set V)) μ σ univ) := by
  obtain ⟨μ,σ,hμ,hσ,_,_,hReduce⟩ := exists_cluster_bounded_exception_reduction_uniform.{u,v}
    κ β ν τ c hκ hκOne hβ hν hντ hτ
  obtain ⟨δ,N,T,hδ,hResult⟩ := hReduce f hf
  exact ⟨δ,μ,σ,N,T,hδ,hμ,hσ,hResult⟩

end OverfullWork.ChenShan
