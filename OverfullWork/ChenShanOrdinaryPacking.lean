module

public import OverfullWork.ChenShanOrdinaryPackingSchedule
public import OverfullWork.ChenShanOrdinaryReserveSampling

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- Sample a reserve once and initialise its adaptive prefix
invariant in an almost-regular robust expander. Every subsequent
request can be supplied through the prefix extension interface. -/
theorem exists_ordinary_prefix_system (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧ ν' ≤ σ₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (Δ : ℝ) (q : ℕ),
      N ≤ Fintype.card V → α*(Fintype.card V:ℝ) ≤ Δ →
      (q:ℝ) ≤ Δ-γ*Fintype.card V →
      (∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V) →
      ExpandsInside G ν τ univ →
      ∃ R : SimpleGraph V, Nonempty (OrdinaryReservePrefixSystem G R ε ν' σ₀ q) := by
  let p := min (γ/16) (1/16)
  have hp : 0 < p := lt_min (by positivity) (by norm_num)
  have hpOne : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hpγ : p ≤ γ/4 := (min_le_left _ _).trans (by linarith only [hγ])
  let β := p*α/2
  have hβ : 0 < β := by dsimp [β]; positivity
  let σ := min τ (min (σ₀/2) (min (1/32) (β/384)))
  have hσ : 0 < σ := lt_min (hν.trans_le hντ)
    (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hσMin : σ ≤ min (1/32) (β/384) := (min_le_right _ _).trans (min_le_right _ _)
  have hσWide : 2*σ ≤ σ₀ := by
    have h : σ ≤ σ₀/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  let θ := p*min ν (α*σ/8)/4
  have hθ : 0 < θ := by
    exact div_pos (mul_pos hp (lt_min hν (by positivity))) (by norm_num)
  have hθσ : θ ≤ σ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ν (α*σ/8)) hp.le
    have h₁ := mul_le_mul hpOne hαOne hα.le (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hσ.le
    dsimp [θ]
    nlinarith only [h,h₂,hσ]
  obtain ⟨η,N₁,hη,hPack⟩ := exists_ordinary_sampled_prefix_system.{u}
    θ σ β γ p hθ hθσ hσ (hσMin.trans (min_le_left _ _)) hβ
    (hσMin.trans (min_le_right _ _)) hγ hp.le hpγ
  let ε := min η (β/2)
  have hε : 0 < ε := lt_min hη (by positivity)
  have hεη : ε ≤ η := min_le_left _ _
  have hεβ : 2*ε ≤ β := by
    have h : ε ≤ β/2 := min_le_right _ _
    linarith only [h]
  obtain ⟨N₂,hSample⟩ := exists_sampled_ordinary_reserve_at_range.{u}
    p ν τ σ α ε hp hpOne hν hντ hα hαOne hτ hσ (min_le_left _ _) hε hεβ
  refine ⟨ε,θ/2,max 1 (max N₁ N₂),hε,by positivity,?_,?_⟩
  · linarith only [hθσ,hσWide,hσ]
  · intro V _ G Δ q hN hLower hq hG hRob
    let n := Fintype.card V
    have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
    have hεOne : ε ≤ 1 := by
      have h := mul_le_mul hpOne hαOne hα.le (by norm_num : (0:ℝ) ≤ 1)
      dsimp only [β] at hεβ
      linarith only [h,hεβ]
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hn
    have hUpper : Δ ≤ 2*(n:ℝ) := by
      have hDeg : (G.degree v:ℝ) ≤ n := by
        exact_mod_cast (G.degree_lt_card_verts v).le
      have hErr := (abs_le.mp (hG v)).1
      have hPay := mul_le_mul_of_nonneg_right hεOne (Nat.cast_nonneg (α := ℝ) n)
      linarith only [hDeg,hErr,hPay]
    have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    obtain ⟨R,hRG,hR,hRDegree,hRMin⟩ := hSample G Δ hN₂ hLower hG hRob
    have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hMass := mul_le_mul_of_nonneg_right hεη (Nat.cast_nonneg (α := ℝ) n)
    obtain ⟨P⟩ := hPack G R Δ q hN₁ hq hUpper hRG hR hRMin
      (fun x => (hG x).trans hMass)
      (fun x => (hRDegree x).trans (by linarith only [hMass]))
    refine ⟨R,⟨⟨P.Valid,P.start,P.reserve_le,?_,?_⟩⟩⟩
    · intro s hs J hValid S hSize hEven hEach
      exact P.extend s hs J hValid S (hSize.trans hMass) hEven (fun x => (hEach x).trans hMass)
    · intro s hs J hValid S hS hLo hHi
      have h := mul_le_mul_of_nonneg_right hσWide
        (Nat.cast_nonneg (α := ℝ) (univ : Finset V).card)
      exact P.reserve_expands s hs J hValid S hS (h.trans hLo) (hHi.trans (by linarith only [h]))

/-- Ordinary matching packing from the original almost-regular robust
expander (Lemma 3.22). Requests can depend on the actual previous
matchings. The same robust reserve survives throughout the run. -/
theorem exists_ordinary_adaptive_matching_packing (α γ ν τ σ₀ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hγ : 0 < γ) (hν : 0 < ν)
    (hντ : ν ≤ τ) (hτ : τ ≤ α/8) (hσ₀ : 0 < σ₀) :
    ∃ (ε ν' : ℝ) (N : ℕ), 0 < ε ∧ 0 < ν' ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (Δ : ℝ) (q : ℕ)
        (request : (s : ℕ) → OrdinaryMatchingHistory G s → Finset V),
      N ≤ Fintype.card V → α*(Fintype.card V:ℝ) ≤ Δ →
      (q:ℝ) ≤ Δ-γ*Fintype.card V →
      (∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V) →
      ExpandsInside G ν τ univ →
      (∀ s < q, ∀ J : OrdinaryMatchingHistory G s, OrdinaryAdaptiveRun G request J →
        let S := request s J
        (S.card:ℝ) ≤ ε*Fintype.card V ∧ Even (Fintype.card ↥((S : Set V)ᶜ)) ∧
        ∀ v, (((univ.filter fun i => v ∈ J.omitted i).card:ℕ):ℝ) +
          (if v ∈ S then 1 else 0) ≤ ε*Fintype.card V) →
      ∃ (J : OrdinaryMatchingHistory G q) (R : SimpleGraph V),
        OrdinaryAdaptiveRun G request J ∧ R ≤ G \ J.used ∧ ExpandsInside R ν' σ₀ univ ∧
        ∀ i ≤ q, ∃ I : OrdinaryMatchingHistory G i,
          OrdinaryAdaptiveRun G request I ∧ I.used ≤ J.used ∧ R ≤ G \ I.used := by
  obtain ⟨ε,ν',N,hε,hν',_,hSystem⟩ := exists_ordinary_prefix_system.{u}
    α γ ν τ σ₀ hα hαOne hγ hν hντ hτ hσ₀
  refine ⟨ε,ν',N,hε,hν',?_⟩
  intro V _ G Δ q request hN hLower hq hG hRob hRequest
  obtain ⟨R,⟨P⟩⟩ := hSystem G Δ q hN hLower hq hG hRob
  obtain ⟨J,hJ,hValid⟩ := P.run_requests request hRequest
  have hRest : R \ J.used ≤ G \ J.used := fun _ _ he => ⟨P.reserve_le he.1,he.2⟩
  refine ⟨J,R \ J.used,hJ,hRest,?_,?_⟩
  · intro S hS hLo hHi
    have hOut := P.reserve_expands q le_rfl J hValid S hS hLo hHi
    have hDec : (fun a b => SimpleGraph.Sdiff.adjDecidable V R J.used a b) =
        (fun a b => Classical.propDecidable ((R \ J.used).Adj a b)) := Subsingleton.elim _ _
    rwa [hDec] at hOut
  · intro i hi
    obtain ⟨I,hI,hSub⟩ := hJ.exists_prefix_used_le i hi
    exact ⟨I,hI,hSub,fun _ _ he => ⟨(hRest he).1,fun h => (hRest he).2 (hSub h)⟩⟩

end OverfullWork.ChenShan
