module

public import OverfullWork.ChenShanExceptionalStarAdaptive
public import OverfullWork.ChenShanClusterRestartSchedule

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

universe u v

set_option maxHeartbeats 1800000 in
/-- Lemma 5.25 with the paper's order of choices. The input expansion
range and the core error tolerance are fixed before the bound on the
number of exceptional vertices. The minimum graph order may depend on it. -/
theorem exists_exceptional_star_deletion (κ β ν τ : ℝ)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (hβ : 0 < β)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ κ / 8) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, ∃ n₀ : ℕ,
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [Nonempty I]
        (G : SimpleGraph V) (U : I → Finset V) (h a : ℕ),
      n₀ ≤ Fintype.card V → κ * Fintype.card V ≤ h → h ≤ Fintype.card V →
      Fintype.card I ≤ 4 → (a : ℝ) ≤ δ * Fintype.card V →
      (ofSimpleGraph G).IsRegularOfDegree h → (ofSimpleGraph G).NoOddOverfull h →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (∀ i, β * Fintype.card V ≤ (U i).card) →
      (∀ i (w : ↥(U i)), (G.neighborFinset w.val \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G.induce (U i : Set V)) ν τ univ) →
      ∀ (v : V) (P : Sym2 V → Prop), (∀ i, v ∉ U i) → (∀ e, P e → v ∈ e) →
      11 * 2^(t+4) < (G.edgeFinset.filter P).card →
      ∃ M : SimpleGraph V, M ≤ G ∧ (∀ x, ∃! y, M.Adj x y) ∧
        (M.edgeFinset.filter P).Nonempty ∧
        (ofSimpleGraph (G \ M)).IsRegularOfDegree (h - 1) ∧
        (ofSimpleGraph (G \ M)).NoOddOverfull (h - 1) := by
  let σ := κ / 10240
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσHalf : σ ≤ 1 / 2 := by dsimp [σ]; linarith only [hκOne]
  have hσRange : 5120 * σ ≤ κ := by dsimp [σ]; linarith only [hκ]
  obtain ⟨ε,μ,N,hε,hμ,_,hRestart⟩ := exists_cluster_phase_restart.{u,v}
    κ (κ/2) ν τ σ hκ hκOne (by positivity) hν hντ hτ hσ
  let δ := min (κ / 20480) (ε * β / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,fun t => ?_⟩
  obtain ⟨Nt,hNt⟩ := exists_cluster_uniform_phase_margins_at_fixed_error κ β μ ε σ
    hκ hβ hμ hε hσ t N
  obtain ⟨Nz,hNz⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨max Nt Nz,?_⟩
  intro V I _ _ _ G U h a hn hk hOrder hI ha hReg hNo hDis hExc hCore hExterior hExp v P hv hStar hSize
  let n := Fintype.card V
  have hn' : (Nz : ℝ) ≤ n := by exact_mod_cast (le_max_right Nt Nz |>.trans hn)
  have ht : (t : ℝ) ≤ δ * n := by
    have he := (div_lt_iff₀ hδ).mp (hNz.trans_le hn')
    linarith only [he,mul_comm (n : ℝ) δ]
  have B (i : I) := hNt n h a t (U i).card (le_max_left Nt Nz |>.trans hn) hk
    (by linarith only [ha]) (by linarith only [ht]) (hCore i)
  let i₀ : I := Classical.choice inferInstance
  have hHH : h ≤ 256 * h := by omega
  have hNat := cluster_phase_natural_margins h h a t t hHH
    (B i₀).sampling (B i₀).marked (B i₀).exterior (B i₀).cut
  have hTwo : 1 < h := by
    have hBig := hNat.1
    have hPow : 0 < (2 : ℕ)^(t+4) := by positivity
    omega
  have hDegree (w : V) : G.degree w = h := (degree_ofSimpleGraph G w).symm.trans (hReg w)
  have hDense (i : I) : κ * (U i).card ≤ h :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (U i)) hκ.le).trans hk
  obtain ⟨R,Psys,hState⟩ := hRestart G U h 1 a hDegree
    (by intro i; rw [Fintype.card_coe]; exact (B i).order)
    (by intro i; rw [Fintype.card_coe]; exact hDense i)
    (by
      intro i
      rw [Fintype.card_coe]
      have he : (2 : ℝ) ≤ h := by exact_mod_cast hTwo
      linarith only [he,hDense i])
    (by intro i; rw [Fintype.card_coe]; linarith only [(B i).room])
    hExterior (by intro i; convert hExp i using 1)
  have hGeo (i : I) := cluster_phase_real_margins n h h 0 (U i).card κ β μ σ
    hβ hμ hk hHH hTwo hOrder (Nat.zero_le _) (hCore i) (card_le_univ _) hσRange hσ.le
    (B i).cut_scale
  obtain ⟨M,hMG,hM,hHit,hRegM,hNoM,_⟩ := lemma525_with_adaptive_prefixes G U h a t ε μ (μ/2) σ
    hI hTwo hNat.2.1 (by linarith only [hμ]) (by positivity) hσHalf hReg hNo hDis hExc
    (by intro i; linarith only [(B i).trim_surplus])
    (fun i => (hGeo i).1)
    (by
      intro i
      have he : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
      linarith only [he,(hGeo i).2])
    v hv P hStar hSize (fun i => G.induce (U i : Set V)) R 1 0 (by decide) Psys hState
    (by
      intro i
      rw [Fintype.card_coe]
      have he : t ≤ 4096 * (t + 6) := by omega
      have hn' : 2 * (t + t + (Fintype.card I - 1)) ≤ 2 * (4096 * (t + 6) + t + 3) := by omega
      have hr : (2 * (t + t + (Fintype.card I - 1) : ℕ) : ℝ) ≤
          2 * ((4096 * (t + 6) : ℕ) + t + 3) := by exact_mod_cast hn'
      exact hr.trans (B i).omission)
    (by intro i; rw [Fintype.card_coe]; exact (B i).room)
  exact ⟨M,hMG,hM,hHit,by convert hRegM using 1,by convert hNoM using 1⟩

end OverfullWork.ChenShan
