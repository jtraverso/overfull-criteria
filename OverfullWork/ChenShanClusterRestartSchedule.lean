module

public import OverfullWork.ChenShanClusterPhaseHandoff

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u v

/-- The expansion conditions for sampling the reserve of one phase. -/
structure ClusterRestartRequest (α : ℝ) where
  surplus : ℝ
  window : ℝ
  surplus_pos : 0 < surplus
  surplus_le_window : surplus ≤ window
  window_le : window ≤ α / 8

/-- A reserve choice that is uniform in the vertex types and the current graph. -/
structure ClusterRestartChoice (α γ σ : ℝ) (input : ClusterRestartRequest α) where
  tolerance : ℝ
  surplus : ℝ
  minOrder : ℕ
  tolerance_pos : 0 < tolerance
  surplus_pos : 0 < surplus
  surplus_le_window : surplus ≤ σ
  start : ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I]
      (G : SimpleGraph V) (U : I → Finset V) (h q a : ℕ),
    (∀ v, G.degree v = h) →
    (∀ i, minOrder ≤ Fintype.card ↥(U i)) →
    (∀ i, α * Fintype.card ↥(U i) ≤ (h : ℝ)) →
    (∀ i, (q : ℝ) ≤ (h : ℝ) - γ * Fintype.card ↥(U i)) →
    (∀ i, (a : ℝ) ≤ tolerance * Fintype.card ↥(U i)) →
    (∀ i (v : ↥(U i)), (G.neighborFinset v.val \ U i).card ≤ a) →
    (∀ i, ExpandsInside (G.induce (U i : Set V)) input.surplus input.window univ) →
    ∃ R : ∀ i, SimpleGraph ↥(U i),
      ∃ P : ∀ i, OrdinaryReservePrefixSystem (G.induce (U i : Set V)) (R i)
          tolerance surplus σ q,
        ClusterAdaptivePhaseState U (fun i => G.induce (U i : Set V)) R tolerance surplus σ q 0 a P G

/-- Choose the output of the reserve-sampling theorem before the graph. -/
noncomputable def ClusterRestartChoice.ofRequest {α γ σ : ℝ}
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hσ : 0 < σ)
    (input : ClusterRestartRequest α) : ClusterRestartChoice.{u,v} α γ σ input :=
  Classical.choice (by
    obtain ⟨ε,ν,N,hε,hν,hνσ,hStart⟩ := exists_cluster_phase_restart.{u,v}
      α γ input.surplus input.window σ hα hαOne hγ input.surplus_pos
      input.surplus_le_window input.window_le hσ
    exact ⟨⟨ε,ν,N,hε,hν,hνσ,hStart⟩⟩)

/-- The next sampling input is exactly the expansion obtained by trimming. -/
noncomputable def ClusterRestartChoice.next {α γ σ : ℝ} {input : ClusterRestartRequest α}
    (C : ClusterRestartChoice.{u,v} α γ σ input) (hσ : 0 < σ)
    (hWindow : 2 * σ ≤ α / 8) : ClusterRestartRequest α where
  surplus := C.surplus / 2
  window := 2 * σ
  surplus_pos := by linarith only [C.surplus_pos]
  surplus_le_window := by linarith only [C.surplus_le_window,hσ]
  window_le := hWindow

/-- The first four entries of this schedule suffice for the outer induction. -/
structure ClusterRestartSchedule (α γ σ : ℝ) (initial : ClusterRestartRequest α) where
  request : ℕ → ClusterRestartRequest α
  phase : ∀ j, ClusterRestartChoice.{u,v} α γ σ (request j)
  request_zero : request 0 = initial
  step_surplus : ∀ j, (request (j + 1)).surplus = (phase j).surplus / 2
  step_window : ∀ j, (request (j + 1)).window = 2 * σ

noncomputable def ClusterRestartSchedule.ofRequest {α γ σ : ℝ}
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hσ : 0 < σ)
    (hWindow : 2 * σ ≤ α / 8) (initial : ClusterRestartRequest α) :
    ClusterRestartSchedule.{u,v} α γ σ initial := by
  let pick (req : ClusterRestartRequest α) : ClusterRestartChoice.{u,v} α γ σ req :=
    ClusterRestartChoice.ofRequest hα hαOne hγ hσ req
  let req : ℕ → ClusterRestartRequest α := Nat.rec initial (fun _ r => (pick r).next hσ hWindow)
  exact ⟨req,fun j => pick (req j),rfl,fun _ => rfl,fun _ => rfl⟩

/-- One surplus floor, one error tolerance, and one minimum order work
for all the phases that can occur in Proposition 5.24. -/
theorem ClusterRestartSchedule.uniform_margins {α γ σ : ℝ}
    {initial : ClusterRestartRequest α} (S : ClusterRestartSchedule.{u,v} α γ σ initial) :
    ∃ (μ ε : ℝ) (N : ℕ), 0 < μ ∧ 0 < ε ∧ ∀ j ≤ 3,
      μ ≤ (S.phase j).surplus ∧ ε ≤ (S.phase j).tolerance ∧ (S.phase j).minOrder ≤ N := by
  let J := range 4
  have hJ : J.Nonempty := ⟨0,mem_range.mpr (by decide)⟩
  let μ := J.inf' hJ (fun j => (S.phase j).surplus)
  let ε := J.inf' hJ (fun j => (S.phase j).tolerance)
  let N := J.sup (fun j => (S.phase j).minOrder)
  refine ⟨μ,ε,N,?_,?_,?_⟩
  · exact (lt_inf'_iff hJ).mpr (fun j _ => (S.phase j).surplus_pos)
  · exact (lt_inf'_iff hJ).mpr (fun j _ => (S.phase j).tolerance_pos)
  · intro j hj
    have hj' : j ∈ J := mem_range.mpr (by omega)
    exact ⟨inf'_le _ hj',inf'_le _ hj',le_sup (f := fun i => (S.phase i).minOrder) hj'⟩


/-- The scheduled choice at the successor phase starts fresh histories
on the new cores using expansion inherited from the actual current run. -/
theorem ClusterRestartSchedule.start_after_trim {α γ σ : ℝ}
    {initial : ClusterRestartRequest α} (S : ClusterRestartSchedule.{u,v} α γ σ initial)
    {V : Type u} {I : Type v} [Fintype V] [Fintype I]
    (j : ℕ) (F : SimpleGraph V) (U W : I → Finset V)
    (H A : ∀ i, SimpleGraph ↥(U i)) (q s a h q' : ℕ)
    (P : ∀ i, OrdinaryReservePrefixSystem (H i) (A i) (S.phase j).tolerance (S.phase j).surplus σ q)
    (hState : ClusterAdaptivePhaseState U H A (S.phase j).tolerance (S.phase j).surplus σ q s a P F)
    (hs : s ≤ q) (hσ : 0 ≤ σ) (hσHalf : σ ≤ 1 / 2)
    (hSub : ∀ i, W i ⊆ U i) (hDrop : ∀ i, (U i \ W i).card ≤ 1)
    (hWindow : ∀ i, 4 ≤ σ * (U i).card)
    (hSurplus : ∀ i, 8 ≤ (S.phase j).surplus * (U i).card)
    (hDegree : ∀ v, F.degree v = h)
    (hOrder : ∀ i, (S.phase (j+1)).minOrder ≤ Fintype.card ↥(W i))
    (hDense : ∀ i, α * Fintype.card ↥(W i) ≤ (h : ℝ))
    (hQ : ∀ i, (q' : ℝ) ≤ (h : ℝ) - γ * Fintype.card ↥(W i))
    (hError : ∀ i, ((a+1 : ℕ) : ℝ) ≤ (S.phase (j+1)).tolerance * Fintype.card ↥(W i)) :
    ∃ R : ∀ i, SimpleGraph ↥(W i),
      ∃ P' : ∀ i, OrdinaryReservePrefixSystem (F.induce (W i : Set V)) (R i)
          (S.phase (j+1)).tolerance (S.phase (j+1)).surplus σ q',
        ClusterAdaptivePhaseState W (fun i => F.induce (W i : Set V)) R
          (S.phase (j+1)).tolerance (S.phase (j+1)).surplus σ q' 0 (a+1) P' F := by
  have hNew (i : I) := hState.trimmed_core_expansion_and_exterior hs i (W i) (hSub i) (hDrop i)
    (S.phase j).surplus_pos.le ((S.phase j).surplus_le_window.trans (hσHalf.trans (by norm_num)))
    hσ hσHalf (hWindow i) (hSurplus i)
  apply (S.phase (j+1)).start F W h q' (a+1) hDegree hOrder hDense hQ hError
  · exact fun i => (hNew i).2
  · intro i
    rw [S.step_surplus,S.step_window]
    convert (hNew i).1 using 1

/-- A window of three quarters of the current degree leaves the
sampling slack in every phase, even at the final degree floor. -/
theorem cluster_restart_degree_slack (κ : ℝ) (hκ : 0 ≤ κ) (n k₀ h m : ℕ)
    (hDensity : κ * n ≤ k₀) (hRetained : k₀ ≤ 256 * h) (hm : m ≤ n) :
    κ / 256 * m ≤ (h : ℝ) ∧
      (↑(3 * h / 4) : ℝ) ≤ (h : ℝ) - κ / 1024 * m := by
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hRetained' : (k₀ : ℝ) ≤ 256 * h := by exact_mod_cast hRetained
  have hFloor := (mul_le_mul_of_nonneg_left hm' hκ).trans (hDensity.trans hRetained')
  have hd : (4 * (3 * h / 4) : ℕ) ≤ 3 * h := by omega
  have hd' : (4 : ℝ) * ↑(3 * h / 4 : ℕ) ≤ 3 * (h : ℝ) := by exact_mod_cast hd
  constructor <;> linarith only [hFloor,hd']

/-- Numerical budgets supplied by a phase's order and density hypotheses. -/
structure ClusterUniformPhaseBudget (β μ ε σ : ℝ) (t₀ N₀ n k₀ a t m : ℕ) : Prop where
  sampling : (256 * (44 * 2^(t₀ + 4)) : ℕ) < k₀
  marked : 10240 * t₀ ≤ k₀
  exterior : 5120 * a ≤ k₀
  cut : 2560 * (2 * (t + t₀ + 4096 * (t₀ + 6) + 30)) ≤ k₀
  omission : (2 * ((4096 * (t₀ + 6) : ℕ) + t + 3) : ℝ) ≤ ε * m
  room : (a : ℝ) + 1 ≤ ε * m
  trim_window : 4 ≤ σ * m
  trim_surplus : 8 ≤ μ * m
  cut_scale : 2 * (n : ℝ) < (μ / 2 * (β * n))^2
  order : N₀ ≤ m

/-- A single ambient order pays the reserve, cut, and omission
inequalities after as many as three refinements. -/
theorem exists_cluster_uniform_phase_margins_at_fixed_error (κ β μ ε σ : ℝ)
    (hκ : 0 < κ) (hβ : 0 < β) (hμ : 0 < μ) (hε : 0 < ε) (hσ : 0 < σ)
    (t₀ N₀ : ℕ) :
    let δ := min (κ / 20480) (ε * β / 8)
    ∃ N : ℕ,
      ∀ n k₀ a t m : ℕ, N ≤ n → κ * n ≤ k₀ →
        (a : ℝ) ≤ δ * n + 3 → (t : ℝ) ≤ δ * n + 3 → β * n ≤ m →
        ClusterUniformPhaseBudget β μ ε σ t₀ N₀ n k₀ a t m := by
  intro δ
  let q₀ : ℕ := 4096 * (t₀ + 6)
  let C : ℕ := 256 * (44 * 2^(t₀ + 4)) + 10240 * t₀ +
    30720 + 10240 * (t₀ + q₀ + 33) + 1
  let D : ℕ := 4 * (q₀ + 6) + 8
  let L := max (2 * (C : ℝ) / κ) (max (D / (ε * β))
    (max (4 / (σ * β)) (max (8 / (μ * β))
      (max (2 / (μ / 2 * β)^2) (N₀ / β)))))
  obtain ⟨N,hN⟩ := exists_nat_gt L
  have hδκ : δ ≤ κ / 20480 := min_le_left _ _
  have hδε : δ ≤ ε * β / 8 := min_le_right _ _
  refine ⟨N,?_⟩
  intro n k₀ a t m hn hk ha ht hm
  let q := 4096 * (t₀ + 6)
  let b := 2 * (t + t₀ + q + 30)
  have hnReal : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hLarge := hN.trans_le hnReal
  have hLn (x : ℝ) (hx : x ≤ L) : x < (n : ℝ) := hx.trans_lt hLarge
  have hc : 2 * (C : ℝ) < κ * n := by
    have he := (div_lt_iff₀ hκ).mp (hLn _ (le_max_left _ _))
    simpa only [mul_comm (n : ℝ)] using he
  have hnPos : (0 : ℝ) < n := (div_pos (by
    have : 0 < C := by dsimp [C]; omega
    positivity) hκ).trans (hLn _ (le_max_left _ _))
  have hd : (D : ℝ) < ε * β * n := by
    have he := (div_lt_iff₀ (mul_pos hε hβ)).mp
      (hLn _ ((le_max_left _ _).trans (le_max_right _ _)))
    simpa only [mul_comm (n : ℝ)] using he
  have hδnκ : δ * n ≤ (κ / 20480) * n := mul_le_mul_of_nonneg_right hδκ hnPos.le
  have hδnε : δ * n ≤ (ε * β / 8) * n := mul_le_mul_of_nonneg_right hδε hnPos.le
  have hεm := mul_le_mul_of_nonneg_left hm hε.le
  have hCm : (((256 * (44 * 2^(t₀ + 4)) + 10240 * t₀ +
      30720 + 10240 * (t₀ + q₀ + 33) + 1 : ℕ) : ℝ)) = C := rfl
  push_cast at hCm
  have hDm : (4 * ((q₀ : ℝ) + 6) + 8 : ℝ) = D := by
    simp only [D,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hB (x y : ℝ) (hy : 0 < y) (hxy : x / (y * β) ≤ L) : x ≤ y * m := by
    have ht' := (div_lt_iff₀ (mul_pos hy hβ)).mp (hLn _ hxy)
    have htm := mul_le_mul_of_nonneg_left hm hy.le
    linarith only [ht',htm, mul_assoc y β (n : ℝ)]
  have hσm := hB 4 σ hσ ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _))
  have hμm := hB 8 μ hμ ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
    |>.trans (le_max_right _ _))
  have hSq : 2 < (μ / 2 * β)^2 * n := by
    have he := (div_lt_iff₀ (by positivity : 0 < (μ / 2 * β)^2)).mp
      (hLn _ ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
        |>.trans (le_max_right _ _) |>.trans (le_max_right _ _)))
    simpa only [mul_comm (n : ℝ)] using he
  have hCut : 2 * (n : ℝ) < (μ / 2 * (β * n))^2 := by
    have he := mul_lt_mul_of_pos_right hSq hnPos
    convert he using 1
    all_goals ring
  have hOrder : N₀ ≤ m := by
    have hTerm : (N₀ : ℝ) / β ≤ L := by simp [L,le_max_iff]
    have he := (div_lt_iff₀ hβ).mp (hLn _ hTerm)
    have : (N₀ : ℝ) ≤ m := by linarith only [he,hm,mul_comm (n : ℝ) β]
    exact_mod_cast this
  have hq : (q : ℝ) = q₀ := rfl
  have hb : (b : ℝ) = 2 * ((t : ℝ) + t₀ + q₀ + 30) := by
    simp only [b,q,q₀,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hPow : (0 : ℝ) ≤ (2 : ℝ)^(t₀ + 4) := by positivity
  have haR : (5120 : ℝ) * a ≤ k₀ := by
    linarith only [hk,hc,hCm,hPow,ha,hδnκ,Nat.cast_nonneg (α := ℝ) t₀,Nat.cast_nonneg (α := ℝ) q₀]
  have hbR : (2560 : ℝ) * b ≤ k₀ := by
    linarith only [hk,hc,hCm,hPow,ht,hδnκ,hb,Nat.cast_nonneg (α := ℝ) t₀,Nat.cast_nonneg (α := ℝ) q₀]
  refine ⟨?_,?_,by exact_mod_cast haR,by exact_mod_cast hbR,?_,?_,hσm,hμm,hCut,hOrder⟩
  · have hR : (256 * (44 * (2 : ℝ)^(t₀ + 4))) < k₀ := by
      linarith only [hk,hc,hCm,hPow,Nat.cast_nonneg (α := ℝ) t₀,Nat.cast_nonneg (α := ℝ) q₀]
    exact_mod_cast hR
  · have hR : (10240 : ℝ) * t₀ ≤ k₀ := by
      linarith only [hk,hc,hCm,hPow,Nat.cast_nonneg (α := ℝ) t₀,Nat.cast_nonneg (α := ℝ) q₀]
    exact_mod_cast hR
  · rw [hq]
    linarith only [ht,hδnε,hεm,hd,hDm,mul_assoc ε β (n : ℝ)]
  · linarith only [ha,hδnε,hεm,hd,hDm,mul_assoc ε β (n : ℝ),Nat.cast_nonneg (α := ℝ) q₀]

theorem exists_cluster_uniform_phase_margins (κ β μ ε σ : ℝ)
    (hκ : 0 < κ) (hβ : 0 < β) (hμ : 0 < μ) (hε : 0 < ε) (hσ : 0 < σ)
    (t₀ N₀ : ℕ) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ n k₀ a t m : ℕ, N ≤ n → κ * n ≤ k₀ →
        (a : ℝ) ≤ δ * n + 3 → (t : ℝ) ≤ δ * n + 3 → β * n ≤ m →
        ClusterUniformPhaseBudget β μ ε σ t₀ N₀ n k₀ a t m := by
  obtain ⟨N,hN⟩ := exists_cluster_uniform_phase_margins_at_fixed_error
    κ β μ ε σ hκ hβ hμ hε hσ t₀ N₀
  exact ⟨min (κ / 20480) (ε * β / 8),N,lt_min (by positivity) (by positivity),hN⟩

/-- Choose the reserves and all phase thresholds together. The
requested size, exception count, and exterior budget may vary with
the actual phase, within the margins transported by the outer induction. -/
theorem exists_cluster_scheduled_phase_budget (κ β σ : ℝ) (t₀ : ℕ)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (hβ : 0 < β) (hσ : 0 < σ)
    (hWindow : 2 * σ ≤ (κ / 256) / 8)
    (initial : ClusterRestartRequest (κ / 256)) :
    ∃ (S : ClusterRestartSchedule.{u,v} (κ / 256) (κ / 1024) σ initial) (δ : ℝ) (N : ℕ),
      0 < δ ∧ ∀ j ≤ 3, ∀ n k₀ a t m : ℕ, N ≤ n → κ * n ≤ k₀ →
        (a : ℝ) ≤ δ * n + 3 → (t : ℝ) ≤ δ * n + 3 → β * n ≤ m →
        ClusterUniformPhaseBudget β (S.phase j).surplus (S.phase j).tolerance σ
          t₀ (S.phase j).minOrder n k₀ a t m := by
  let S : ClusterRestartSchedule.{u,v} (κ / 256) (κ / 1024) σ initial :=
    ClusterRestartSchedule.ofRequest (by positivity) (by linarith only [hκOne])
      (by positivity) hσ hWindow initial
  obtain ⟨μ,ε,N₀,hμ,hε,hUniform⟩ := S.uniform_margins
  obtain ⟨δ,N,hδ,hBudget⟩ := exists_cluster_uniform_phase_margins
    κ β μ ε σ hκ hβ hμ hε hσ t₀ N₀
  refine ⟨S,δ,N,hδ,?_⟩
  intro j hj n k₀ a t m hn hk ha ht hm
  obtain ⟨hμj,hεj,hNj⟩ := hUniform j hj
  have B := hBudget n k₀ a t m hn hk ha ht hm
  have hE := mul_le_mul_of_nonneg_right hεj (Nat.cast_nonneg m)
  have hM := mul_le_mul_of_nonneg_right hμj (Nat.cast_nonneg m)
  have hSci := div_le_div_of_nonneg_right hμj (by norm_num : (0 : ℝ) ≤ 2)
  have hBase := mul_le_mul_of_nonneg_right hSci (show 0 ≤ β * (n : ℝ) by positivity)
  have hSq := pow_le_pow_left₀ (show 0 ≤ μ / 2 * (β * (n : ℝ)) by positivity) hBase 2
  exact ⟨B.sampling,B.marked,B.exterior,B.cut,B.omission.trans hE,B.room.trans hE,
    B.trim_window,B.trim_surplus.trans hM,B.cut_scale.trans_le hSq,hNj.trans B.order⟩

end OverfullWork.ChenShan
