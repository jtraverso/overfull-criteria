module

public import OverfullWork.ChenShanProposition524
public import OverfullWork.ChenShanProposition526

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

universe u v

set_option maxHeartbeats 1700000 in
/-- Apply Proposition 5.26 to the actual output of Proposition 5.24.
The original error and minimum order accommodate both reductions. -/
theorem exists_bounded_exception_reduction_from_initial_cores_uniform
    (κ β : ℝ) (t₀ : ℕ) (ht₀ : 40960020 ≤ t₀) (hκ : 0 < κ) (hκOne : κ ≤ 1)
    (hβ : 0 < β) (initial : ClusterRestartRequest (κ / 256))
    :
    ∃ (μ σ : ℝ), 0 < μ ∧ 0 < σ ∧ μ ≤ σ ∧ σ ≤ κ / 2621440 ∧
      ∀ f : ℕ → ℝ, (∀ t, 0 < f t) → ∃ (δ : ℝ) (N T : ℕ), 0 < δ ∧
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [Nonempty I]
        (G₀ : SimpleGraph V) (U : I → Finset V) (k₀ a t : ℕ),
      let n := Fintype.card V
      N ≤ n → κ * n ≤ k₀ → k₀ ≤ n → Fintype.card I ≤ 4 →
      (ofSimpleGraph G₀).IsRegularOfDegree k₀ → (ofSimpleGraph G₀).NoOddOverfull k₀ →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, β*n + 3 ≤ (U i).card) →
      (a : ℝ) ≤ δ*n → (t : ℝ) ≤ δ*n →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (∀ i (v : ↥(U i)), (G₀.neighborFinset v.val \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G₀.induce (U i : Set V)) initial.surplus initial.window univ) →
      ∃ (F : SimpleGraph V) (k s : ℕ) (W : I → Finset V),
        F ≤ G₀ ∧ k ≤ k₀ ∧ 3*k₀ ≤ 1024*k ∧ s ≤ T ∧
        Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F ∧
        (ofSimpleGraph F).IsRegularOfDegree k ∧ (ofSimpleGraph F).NoOddOverfull k ∧
        (Pairwise fun i j => Disjoint (W i) (W j)) ∧
        (∀ i, β*n ≤ (W i).card) ∧ ((univ.biUnion W)ᶜ : Finset V).card ≤ s ∧
        (∀ i v, v ∈ W i → ((F.neighborFinset v \ W i).card : ℝ) ≤ f s * k) ∧
        (∀ i, ExpandsInside (F.induce (W i : Set V)) μ σ univ) := by
  obtain ⟨δ₁,ν₁,τ₁,N₁,hδ₁,hν₁,_,hντ,hτ₁,hFirst⟩ :=
    exists_cluster_exceptional_boundary_reduction.{u,v} κ β t₀ ht₀ hκ hκOne hβ initial
  let c₂ := 256 * (2 * (4096 * (t₀ + 6)) + 4 * 135720 + 6 + t₀)
  obtain ⟨μ,σ,hμ,hσ,hμσ,hσRange,hChoose⟩ :=
    exists_cluster_bounded_exception_reduction_uniform.{u,v} (κ/256) β ν₁ τ₁ c₂
      (by positivity) (by linarith only [hκOne]) hβ hν₁ hντ
      (by linarith only [hτ₁])
  refine ⟨μ,σ,hμ,hσ,hμσ,?_,?_⟩
  · linarith only [hσRange]
  intro f hf
  obtain ⟨δ₂,N₂,T,hδ₂,hSecond⟩ := hChoose f hf
  let δ := min δ₁ (δ₂/2)
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt (6/δ₂)
  refine ⟨δ,max (max N₁ N₂) N₃,T,lt_min hδ₁ (by positivity),?_⟩
  intro V I _ _ _ G₀ U k₀ a t n hn hDensity hk₀ hI hReg hNo hDis hCore ha ht hExc hExt hExp
  have hn₃ : (N₃ : ℝ) ≤ n := by exact_mod_cast (le_max_right (max N₁ N₂) N₃ |>.trans hn)
  have hnBound := hN₃.trans_le hn₃
  have hnPos : 0 < (n : ℝ) := (div_pos (by norm_num) hδ₂).trans hnBound
  have hδ₁n : δ*n ≤ δ₁*n := mul_le_mul_of_nonneg_right (min_le_left _ _) hnPos.le
  have hδ₂n : δ*n ≤ (δ₂/2)*n := mul_le_mul_of_nonneg_right (min_le_right _ _) hnPos.le
  have hRoom : (6 : ℝ) < δ₂*n := by
    have he := (div_lt_iff₀ hδ₂).mp hnBound
    simpa only [mul_comm (n : ℝ)] using he
  obtain ⟨G,h,X,asgn,hGG,hUpper,hFloor,hTrace,hR,hN,hPart,hSize,hXexc,hXext,hXexp,hAssigned⟩ :=
    hFirst G₀ U k₀ a t ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)) hDensity hk₀
      hI hReg hNo hDis hCore (ha.trans hδ₁n) (ht.trans hδ₁n) hExc hExt hExp
  have hDensity' : κ/256*n ≤ h := by
    have he : (k₀ : ℝ) ≤ 256*h := by exact_mod_cast hFloor
    linarith only [hDensity,he]
  have hA : ((a+3 : ℕ) : ℝ) ≤ δ₂*n := by push_cast; linarith only [ha,hδ₂n,hRoom]
  have hZ : (((univ.biUnion X)ᶜ : Finset V).card : ℝ) ≤ δ₂*n := by
    have he : (((univ.biUnion X)ᶜ : Finset V).card : ℝ) ≤ (t:ℝ)+3 := by exact_mod_cast hXexc
    linarith only [he,ht,hδ₂n,hRoom]
  obtain ⟨F,k,s,W,hFG,hk,hKeep,hs,hTrace',hFR,hFN,hW,hXW,hExc',hExt',hRob⟩ :=
    hSecond G X h (a+3) asgn ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)) hDensity'
      (hUpper.trans hk₀) hI hA hZ hR hN hPart (fun i => (hSize i).2.2)
      (fun i v hv => hXext i ⟨v,hv⟩) hXexp hAssigned
  exact ⟨F,k,s,W,hFG.trans hGG,hk.trans hUpper,by omega,hs,hTrace.trans hTrace',hFR,hFN,hW,
    fun i => (hSize i).2.2.trans (by exact_mod_cast card_le_card (hXW i)),hExc',hExt',hRob⟩


/-- Apply Proposition 5.26 to the actual output of Proposition 5.24.
The original error and minimum order accommodate both reductions. -/
theorem exists_bounded_exception_reduction_from_initial_cores
    (κ β : ℝ) (t₀ : ℕ) (ht₀ : 40960020 ≤ t₀) (hκ : 0 < κ) (hκOne : κ ≤ 1)
    (hβ : 0 < β) (initial : ClusterRestartRequest (κ / 256))
    (f : ℕ → ℝ) (hf : ∀ t, 0 < f t) :
    ∃ (δ μ σ : ℝ) (N T : ℕ), 0 < δ ∧ 0 < μ ∧ 0 < σ ∧
      ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] [Nonempty I]
        (G₀ : SimpleGraph V) (U : I → Finset V) (k₀ a t : ℕ),
      let n := Fintype.card V
      N ≤ n → κ * n ≤ k₀ → k₀ ≤ n → Fintype.card I ≤ 4 →
      (ofSimpleGraph G₀).IsRegularOfDegree k₀ → (ofSimpleGraph G₀).NoOddOverfull k₀ →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, β*n + 3 ≤ (U i).card) →
      (a : ℝ) ≤ δ*n → (t : ℝ) ≤ δ*n →
      ((univ.biUnion U)ᶜ : Finset V).card ≤ t →
      (∀ i (v : ↥(U i)), (G₀.neighborFinset v.val \ U i).card ≤ a) →
      (∀ i, ExpandsInside (G₀.induce (U i : Set V)) initial.surplus initial.window univ) →
      ∃ (F : SimpleGraph V) (k s : ℕ) (W : I → Finset V),
        F ≤ G₀ ∧ k ≤ k₀ ∧ 3*k₀ ≤ 1024*k ∧ s ≤ T ∧
        Relation.ReflTransGen ClusterPerfectMatchingDeletion G₀ F ∧
        (ofSimpleGraph F).IsRegularOfDegree k ∧ (ofSimpleGraph F).NoOddOverfull k ∧
        (Pairwise fun i j => Disjoint (W i) (W j)) ∧
        (∀ i, β*n ≤ (W i).card) ∧ ((univ.biUnion W)ᶜ : Finset V).card ≤ s ∧
        (∀ i v, v ∈ W i → ((F.neighborFinset v \ W i).card : ℝ) ≤ f s * k) ∧
        (∀ i, ExpandsInside (F.induce (W i : Set V)) μ σ univ) := by
  obtain ⟨μ,σ,hμ,hσ,_,_,hReduce⟩ :=
    exists_bounded_exception_reduction_from_initial_cores_uniform.{u,v}
      κ β t₀ ht₀ hκ hκOne hβ initial
  obtain ⟨δ,N,T,hδ,hResult⟩ := hReduce f hf
  exact ⟨δ,μ,σ,N,T,hδ,hμ,hσ,hResult⟩

end OverfullWork.ChenShan
