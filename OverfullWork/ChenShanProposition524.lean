module

public import OverfullWork.ChenShanClusterFullPhase

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

universe u v

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
/-- Proposition 5.24 with explicit initial margins. The residual is
reached by perfect-matching deletions, its cores retain uniform
robust expansion, and the total number of incidences to cores other
than the assigned ones is linear in its regular degree. -/
theorem exists_cluster_exceptional_boundary_reduction (κ β : ℝ) (t₀ : ℕ)
    (ht₀ : 40960020 ≤ t₀) (hκ : 0 < κ) (hκOne : κ ≤ 1) (hβ : 0 < β)
    (initial : ClusterRestartRequest (κ / 256)) :
    ∃ (δ μ σ : ℝ) (N : ℕ), 0 < δ ∧ 0 < μ ∧ 0 < σ ∧ μ ≤ σ ∧ σ ≤ κ / 8192 ∧
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [Nonempty I]
        (G₀ : SimpleGraph V) (U : I → Finset V) (k₀ a t : ℕ),
      let n := Fintype.card V
      let c₂ := 256 * (2 * (4096 * (t₀ + 6)) + 4 * 135720 + 6 + t₀)
      N ≤ n → κ * n ≤ k₀ → k₀ ≤ n → Fintype.card I ≤ 4 →
      (ofSimpleGraph G₀).IsRegularOfDegree k₀ → (ofSimpleGraph G₀).NoOddOverfull k₀ →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, β * n + 3 ≤ (U i).card) →
      (a : ℝ) ≤ δ * n → (t : ℝ) ≤ δ * n →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (∀ i (v : ↥(U i)), (G₀.neighborFinset v.val \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G₀.induce (U i : Set V)) initial.surplus initial.window univ) →
      ∃ (F : SimpleGraph V) (h : ℕ) (W : I → Finset V)
        (assign : ↥((univ.biUnion W)ᶜ : Finset V) → I),
        F ≤ G₀ ∧ h ≤ k₀ ∧ k₀ ≤ 256 * h ∧
        Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F ∧
        (ofSimpleGraph F).IsRegularOfDegree h ∧ (ofSimpleGraph F).NoOddOverfull h ∧
        (Pairwise fun i j => Disjoint (W i) (W j)) ∧
        (∀ i, W i ⊆ U i ∧ (U i \ W i).card ≤ 3 ∧ β * n ≤ (W i).card) ∧
        ((univ.biUnion W)ᶜ : Finset V).card ≤ t + 3 ∧
        (∀ i (v : ↥(W i)), (F.neighborFinset v.val \ W i).card ≤ a + 3) ∧
        (∀ i, ExpandsInside (F.induce (W i : Set V)) μ σ univ) ∧
        (clusterUnassignedEdges F W assign).card ≤ c₂ * h := by
  let σ := κ / 10240
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσHalf : σ ≤ 1 / 2 := by dsimp [σ]; linarith only [hκOne]
  have hσRange : 5120 * σ ≤ κ := by dsimp [σ]; linarith only [hκ]
  have hWindow : 2 * σ ≤ (κ / 256) / 8 := by dsimp [σ]; linarith only [hκ]
  obtain ⟨S,δ,N,hδ,hBudget⟩ := exists_cluster_scheduled_phase_budget.{u,v}
    κ β σ t₀ hκ hκOne hβ hσ hWindow initial
  obtain ⟨μ,_,_,hμ,_,hUniform⟩ := S.uniform_margins
  have hμσ := (hUniform 0 (by decide)).1.trans (S.phase 0).surplus_le_window
  have hσcap : σ ≤ κ / 8192 := by dsimp [σ]; linarith only [hκ]
  refine ⟨δ,μ,σ,N,hδ,hμ,hσ,hμσ,hσcap,?_⟩
  intro V I _ _ _ G₀ U k₀ a t n c₂ hN hDensity hOrder hI hReg hNo hDis
    hCore ha ht hExc hExterior hExp
  let B := ClusterRefinementFrame.initial G₀ k₀ U hDis
  let Ready (G : SimpleGraph V) (h : ℕ) (R : ClusterRefinementFrame G I k₀) :=
    let j := R.history.length
    Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ G ∧
    (∀ i, R.core i ⊆ U i ∧ (U i \ R.core i).card ≤ j) ∧
    ((univ.biUnion R.core)ᶜ : Finset V).card ≤ t + j ∧
    ∃ A : ∀ i, SimpleGraph ↥(R.core i),
      ∃ P : ∀ i, OrdinaryReservePrefixSystem (G.induce (R.core i : Set V)) (A i)
          (S.phase j).tolerance (S.phase j).surplus σ (3 * h / 4),
        ClusterAdaptivePhaseState R.core (fun i => G.induce (R.core i : Set V)) A
          (S.phase j).tolerance (S.phase j).surplus σ (3 * h / 4) 0 (a + j) P G
  let Done (F : SimpleGraph V) (h : ℕ) (R : ClusterRefinementFrame F I k₀) :=
    Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F ∧
    (∀ i, R.core i ⊆ U i ∧ (U i \ R.core i).card ≤ 3 ∧ β * n ≤ (R.core i).card) ∧
    ((univ.biUnion R.core)ᶜ : Finset V).card ≤ t + 3 ∧
    (∀ i (v : ↥(R.core i)), (F.neighborFinset v.val \ R.core i).card ≤ a + 3) ∧
    (∀ i, ExpandsInside (F.induce (R.core i : Set V)) μ σ univ) ∧
    ∃ assign : ↥((univ.biUnion R.core)ᶜ : Finset V) → I,
      (clusterUnassignedEdges F R.core assign).card ≤ c₂ * h
  have hCores (W : I → Finset V) (j : ℕ) (hj : j ≤ 3)
      (hDrop : ∀ i, W i ⊆ U i ∧ (U i \ W i).card ≤ j) (i : I) :
      β * n ≤ (W i).card := by
    have hCard := card_sdiff_add_card_inter (U i) (W i)
    rw [inter_eq_right.mpr (hDrop i).1] at hCard
    have hCard' : ((U i).card : ℝ) ≤ (W i).card + 3 := by
      exact_mod_cast (show (U i).card ≤ (W i).card + 3 from by
        have he := (hDrop i).2.trans hj
        omega)
    linarith only [hCore i,hCard']
  have hStage (j : ℕ) (hj : j ≤ 3) (W : I → Finset V)
      (hLow : ∀ i, β * n ≤ (W i).card) (i : I) :
      ClusterUniformPhaseBudget β (S.phase j).surplus (S.phase j).tolerance σ t₀
        (S.phase j).minOrder n k₀ (a + j) (t + j) (W i).card := by
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    apply hBudget j hj n k₀ (a+j) (t+j) _ hN hDensity _ _ (hLow i)
    · push_cast
      linarith only [ha,hj']
    · push_cast
      linarith only [ht,hj']
  have hInitial : Ready G₀ k₀ B := by
    have hBase (i : I) : U i ⊆ U i ∧ (U i \ U i).card ≤ 0 := by simp
    have hLow := hCores U 0 (by decide) hBase
    have H := hStage 0 (by decide) U hLow
    have hDegree (v : V) : G₀.degree v = k₀ :=
      (degree_ofSimpleGraph G₀ v).symm.trans (hReg v)
    have hSlack (i : I) := cluster_restart_degree_slack κ hκ.le n k₀ k₀
      (U i).card hDensity (by omega) (card_le_univ (U i))
    obtain ⟨A,P,hP⟩ := (S.phase 0).start G₀ U k₀ (3*k₀/4) a hDegree
      (by intro i; rw [Fintype.card_coe]; exact (H i).order)
      (by intro i; rw [Fintype.card_coe]; exact (hSlack i).1)
      (by intro i; rw [Fintype.card_coe]; exact (hSlack i).2)
      (by intro i; rw [Fintype.card_coe]; have he := (H i).room; simp only [Nat.add_zero] at he;
          linarith only [he])
      hExterior (by intro i; rw [S.request_zero]; convert hExp i using 1)
    exact ⟨.refl,hBase,hExc,A,P,hP⟩
  obtain ⟨F,h,T,hFG,hUpper,hRet,hFR,hFN,_,hDone⟩ :=
    exists_cluster_run_through_refinements G₀ k₀ U hI hDis hReg hNo Ready Done hInitial (by
      intro G k R _ hk hRetk hGR hGN hReady
      obtain ⟨hDeleted,hDrop,hExcR,A,P,hP⟩ := hReady
      let j := R.history.length
      have hj : j ≤ 3 := R.history_length_le_three hI
      have hLow := hCores R.core j hj hDrop
      have H := hStage j hj R.core hLow
      obtain ⟨p,F,hp,hFG,hKeep,hFR,hFN,hNext,hTrace,hEnd⟩ :=
        R.run_phase hI k (a+j) (t+j) t₀ (S.phase j).minOrder ht₀ κ β (S.phase j).tolerance
          (S.phase j).surplus σ hβ (S.phase j).surplus_pos hσ.le hσHalf hσRange hDensity
          hOrder hk hRetk hGR hGN hLow hExcR H (fun i => G.induce (R.core i : Set V)) A P hP
      let l := k - p
      have hRetl : k₀ ≤ 256 * l :=
        (cluster_full_phase_degree_budget j k k₀ hj hRetk).trans
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hp _))
      have hFdeg (v : V) : F.degree v = l := (degree_ofSimpleGraph F v).symm.trans (hFR v)
      have hCoreData := hNext.core_expansion_and_exterior hp
      have hTrace' := hDeleted.trans hTrace
      refine ⟨F,l,hFG,Nat.sub_le _ _,hKeep,hFR,hFN,?_⟩
      rcases hEnd with ⟨_,assign,hAssign⟩ | hCut
      · apply Or.inl
        refine ⟨hTrace',fun i => ⟨(hDrop i).1,(hDrop i).2.trans hj,hLow i⟩,
          hExcR.trans (Nat.add_le_add_left hj _),?_,?_,assign,hAssign⟩
        · intro i v
          exact ((hCoreData i).2 v).trans (Nat.add_le_add_left hj _)
        · intro i
          change ExpandsInside (F.induce (R.core i : Set V)) μ σ univ
          have he := expandsInside_mono (F.induce (R.core i : Set V)) univ (hUniform j hj).1
            le_rfl (by convert (hCoreData i).1 using 1)
          convert he using 1
      · apply Or.inr
        let b := 2 * (t + j + t₀ + 4096 * (t₀ + 6) + 30)
        let i₀ : I := Classical.choice inferInstance
        have hNat := cluster_phase_natural_margins k₀ l (a+j) (t+j) t₀
          hRetl (H i₀).sampling (H i₀).marked (H i₀).exterior (H i₀).cut
        have hTwo : 2 ≤ l := by
          have hPow : 0 < (2 : ℕ)^(t₀+4) := by positivity
          have hLarge := hNat.1
          omega
        have hbb : b ≤ l := (Nat.le_mul_of_pos_left b (by decide : 0 < 10)).trans hNat.2.2.2.2
        have hScale (i : I) := cluster_phase_real_margins n k₀ l b (R.core i).card
          κ β (S.phase j).surplus σ hβ (S.phase j).surplus_pos hDensity hRetl hTwo
          ((Nat.sub_le k p).trans (hk.trans hOrder)) hbb (hLow i) (card_le_univ _) hσRange hσ.le
          (H i).cut_scale
        have hOrderR (i : I) : 2 ≤ (R.core i).card := by
          have hPay := mul_le_mul_of_nonneg_right hσHalf (Nat.cast_nonneg (α := ℝ) (R.core i).card)
          have hTwoR : (2 : ℝ) ≤ (R.core i).card := by linarith only [hPay,(H i).trim_window]
          exact_mod_cast hTwoR
        have hMin (i : I) (v : ↥(R.core i)) :
            l - (a+j) ≤ (F.induce (R.core i : Set V)).degree v := by
          have he := cluster_core_degree_add_exterior F (R.core i) v
          rw [hFdeg] at he
          have hExt := (hCoreData i).2 v
          have hWant : l - (a+j) ≤ _ := Nat.sub_le_of_le_add
            (he.symm.le.trans (Nat.add_le_add_left hExt _))
          convert hWant using 1
        have hSurplus : (S.phase j).surplus / 2 ≤ (S.phase j).surplus := by
          linarith only [(S.phase j).surplus_pos]
        have hExpansion (i : I) :
            ExpandsInside (F.induce (R.core i : Set V)) ((S.phase j).surplus/2) σ univ := by
          apply expandsInside_mono _ _ hSurplus le_rfl
          convert (hCoreData i).1 using 1
        have hRange (i : I) : σ * (R.core i).card ≤ (l : ℝ) / 10 :=
          (hScale i).1.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le l 1) (by norm_num))
        let RF := R.restrict hFG
        obtain ⟨X,hNear,hSplit,hSize⟩ := RF.phase_cut_geometry l (a+j) b (by omega)
          ((Nat.sub_le _ _).trans hk) (hNat.2.1.trans (Nat.sub_le l 1)) hNat.2.2.2.2
          ((S.phase j).surplus/2) σ (div_nonneg (S.phase j).surplus_pos.le (by norm_num))
          hσHalf hMin hExpansion hRange
          (fun i => (hScale i).2) hCut
        refine ⟨X,hOrderR,hNear,hSplit,hSize,?_⟩
        intro R' hLen hTrim hExc'
        have he : R'.history.length = j + 1 := hLen
        have hj' : j + 1 ≤ 3 := he ▸ R'.history_length_le_three hI
        have hDrop' (i : I) : R'.core i ⊆ U i ∧ (U i \ R'.core i).card ≤ j + 1 := by
          have hSub := (hTrim i).1
          refine ⟨hSub.trans (hDrop i).1,?_⟩
          rw [← sdiff_union_sdiff_cancel (hDrop i).1 hSub]
          exact (card_union_le _ _).trans (Nat.add_le_add (hDrop i).2 (hTrim i).2.2)
        have hLow' := hCores R'.core (j+1) hj' hDrop'
        have H' := hStage (j+1) hj' R'.core hLow'
        have hSlack' (i : I) := cluster_restart_degree_slack κ hκ.le n k₀ l (R'.core i).card
          hDensity hRetl (card_le_univ (R'.core i))
        obtain ⟨A',P',hP'⟩ := S.start_after_trim j F R.core R'.core
          (fun i => G.induce (R.core i : Set V)) A (3*k/4) p (a+j) l (3*l/4) P
          hNext hp hσ.le hσHalf (fun i => (hTrim i).1) (fun i => (hTrim i).2.2)
          (fun i => (H i).trim_window) (fun i => (H i).trim_surplus) hFdeg
          (by intro i; rw [Fintype.card_coe]; exact (H' i).order)
          (by intro i; rw [Fintype.card_coe]; exact (hSlack' i).1)
          (by intro i; rw [Fintype.card_coe]; exact (hSlack' i).2)
          (by
            intro i
            rw [Fintype.card_coe]
            have he := (H' i).room
            rw [← Nat.add_assoc] at he
            linarith only [he])
        have hExc'' : ((univ.biUnion R'.core)ᶜ : Finset V).card ≤ t + (j+1) :=
          hExc'.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_right hExcR 1)
        dsimp only [Ready]
        rw [he]
        exact ⟨hTrace',hDrop',hExc'',A',P',by simpa only [Nat.add_assoc] using hP'⟩)
  obtain ⟨hDeleted,hDrop,hExc',hExt,hRob,assign,hAssign⟩ := hDone
  exact ⟨F,h,T.core,assign,hFG,hUpper,hRet,hDeleted,hFR,hFN,T.disjoint_cores,
    hDrop,hExc',hExt,hRob,hAssign⟩

end OverfullWork.ChenShan
