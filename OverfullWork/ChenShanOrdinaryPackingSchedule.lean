module

public import OverfullWork.ChenShanOrdinaryPackingMargins

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- The stored history follows a request rule that may inspect the
entire prefix before specifying the next omission set. -/
inductive OrdinaryAdaptiveRun {V : Type u} (G : SimpleGraph V)
    (request : (s : ℕ) → OrdinaryMatchingHistory G s → Finset V) :
    {s : ℕ} → OrdinaryMatchingHistory G s → Prop where
  | start : OrdinaryAdaptiveRun G request (OrdinaryMatchingHistory.empty G)
  | step {s : ℕ} {J : OrdinaryMatchingHistory G s} {K : OrdinaryMatchingHistory G (s+1)} :
      OrdinaryAdaptiveRun G request J →
      (∀ i : Fin s, K.round i.castSucc = J.round i ∧ K.omitted i.castSucc = J.omitted i) →
      K.omitted (Fin.last s) = request s J →
      OrdinaryAdaptiveRun G request K

/-- Each earlier prefix of an adaptive run uses a subgraph of the terminal history. -/
theorem OrdinaryAdaptiveRun.exists_prefix_used_le {V : Type u} {G : SimpleGraph V}
    {request : (s : ℕ) → OrdinaryMatchingHistory G s → Finset V}
    {s : ℕ} {J : OrdinaryMatchingHistory G s}
    (hJ : OrdinaryAdaptiveRun G request J) (i : ℕ) (hi : i ≤ s) :
    ∃ I : OrdinaryMatchingHistory G i, OrdinaryAdaptiveRun G request I ∧ I.used ≤ J.used := by
  induction hJ with
  | start =>
    have hi₀ : i = 0 := by omega
    subst i
    exact ⟨_,OrdinaryAdaptiveRun.start,le_rfl⟩
  | @step s J K hJ hRounds hOmit ih =>
    by_cases hi₀ : i = s+1
    · subst i
      exact ⟨K,OrdinaryAdaptiveRun.step hJ hRounds hOmit,le_rfl⟩
    · obtain ⟨I,hI,hUsed⟩ := ih (by omega)
      have hJK : J.used ≤ K.used := by
        apply iSup_le
        intro j
        rw [← (hRounds j).1]
        exact le_iSup K.round j.castSucc
      exact ⟨I,hI,hUsed.trans hJK⟩

private theorem ordinary_reserve_loss_degree {V : Type u} [Fintype V]
    (R U : SimpleGraph V) (v : V) :
    (R \ (R \ U)).degree v ≤ (R ⊓ U).degree v := by
  apply card_le_card
  intro w hw
  have he := ((R \ (R \ U)).mem_neighborFinset _ _).mp hw
  exact ((R ⊓ U).mem_neighborFinset _ _).mpr ⟨he.1,by
    by_contra hn
    exact he.2 ⟨he.1,hn⟩⟩

/-- A reserve and its invariant for interleaving adaptive matching
requests with work in other cores. The next omission set may be
chosen after observing the entire current graph. -/
structure OrdinaryReservePrefixSystem {V : Type u} [Fintype V]
    (G R : SimpleGraph V) (ε ν τ : ℝ) (q : ℕ) where
  Valid : (s : ℕ) → OrdinaryMatchingHistory G s → Prop
  start : Valid 0 (OrdinaryMatchingHistory.empty G)
  reserve_le : R ≤ G
  extend : ∀ s < q, ∀ J : OrdinaryMatchingHistory G s, Valid s J →
    ∀ S : Finset V, (S.card : ℝ) ≤ ε * Fintype.card V →
      Even (Fintype.card ↥((S : Set V)ᶜ)) →
      (∀ v, (((univ.filter fun i => v ∈ J.omitted i).card : ℕ) : ℝ) +
        (if v ∈ S then 1 else 0) ≤ ε * Fintype.card V) →
      ∃ K : OrdinaryMatchingHistory G (s + 1), Valid (s + 1) K ∧
        (∀ i : Fin s, K.round i.castSucc = J.round i ∧ K.omitted i.castSucc = J.omitted i) ∧
        K.omitted (Fin.last s) = S
  reserve_expands : ∀ s ≤ q, ∀ J : OrdinaryMatchingHistory G s, Valid s J →
    ExpandsInside (R \ J.used) ν τ univ

/-- Construct the prefix extension system from a sampled ordinary
reserve. It controls the saturation of a single reserve at every
prefix, with the same constants for all allowed next requests. -/
theorem exists_ordinary_sampled_prefix_system (ν τ α γ p : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/32)
    (hα : 0 < α) (hτDegree : τ ≤ α/384) (hγ : 0 < γ)
    (hp : 0 ≤ p) (hpγ : p ≤ γ/4) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type u} [Fintype V] (G R : SimpleGraph V) (Δ : ℝ) (q : ℕ),
      N ≤ Fintype.card V → (q:ℝ) ≤ Δ-γ*Fintype.card V → Δ ≤ 2*(Fintype.card V:ℝ) →
      R ≤ G → ExpandsInside R ν τ univ → (∀ v, α*(Fintype.card V:ℝ) ≤ R.degree v) →
      (∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V) →
      (∀ v, |(R.degree v:ℝ)-p*Δ| ≤ 2*ε*Fintype.card V) →
      Nonempty (OrdinaryReservePrefixSystem G R ε (ν/2) (2*τ) q) := by
  obtain ⟨δ,L,N,hδ,hL,hExtend⟩ := exists_ordinary_prefix_extension.{u}
    ν τ α hν hντ hτ hτCap hα hτDegree
  let μ := ν/4
  let C := 2*L*(30/γ+2)
  let C₀ := Real.exp (2*C)-1
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨ε,hε,hεγ,hεν,hεHalf,hMargins⟩ := exists_ordinary_prefix_margins δ μ ν γ C₀ hδ hμ hν hγ hC₀
  let N₀ := max (2*N) (max ⌈1/ε⌉₊ ⌈2/μ⌉₊)
  refine ⟨ε,N₀,hε,?_⟩
  intro V _ G R Δ q hN hq hDelta hRG hRob hMin hG hR
  let n := Fintype.card V
  have hAtLeast (x : ℝ) (hx : ⌈x⌉₊ ≤ N₀) : x ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx.trans hN)
  have hMass : 1 ≤ ε*(n:ℝ) := by
    have h := (div_le_iff₀ hε).mp (hAtLeast (1/ε) ((le_max_left _ _).trans (le_max_right _ _)))
    simpa only [mul_comm] using h
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    norm_num [hz] at hMass
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hμn : 2 ≤ μ*(n:ℝ) := by
    have h := (div_le_iff₀ hμ).mp (hAtLeast (2/μ) ((le_max_right _ _).trans (le_max_right _ _)))
    simpa only [mul_comm] using h
  let cap := ⌊μ*(n:ℝ)⌋₊
  have hCapLo : μ*(n:ℝ)/2 ≤ (cap:ℝ) := by
    have h := Nat.lt_floor_add_one (μ*(n:ℝ))
    change μ*(n:ℝ) < (cap:ℝ)+1 at h
    linarith only [h,hμn]
  have hCap : 0 < cap := by
    exact_mod_cast (show (0:ℝ) < cap from (show 0 < μ*(n:ℝ)/2 by positivity).trans_le hCapLo)
  have hCapHi : (cap:ℝ) ≤ ν*(n:ℝ)/2 := by
    have h := Nat.floor_le (show 0 ≤ μ*(n:ℝ) by positivity)
    dsimp [μ] at h
    linarith only [h,mul_nonneg hν.le hnR.le]
  have hCharge : p*Δ ≤ γ*(n:ℝ)/2 := by
    have h₁ := mul_le_mul_of_nonneg_left hDelta hp
    have h₂ := mul_le_mul_of_nonneg_right hpγ hnR.le
    nlinarith only [h₁,h₂]
  let bound (s : ℕ) : ℝ := (Real.exp (C*(s:ℝ)/(n:ℝ))-1)*(ε*(n:ℝ)^2)
  have hEnvelope (s : ℕ) (hs : s ≤ q) : bound s ≤ C₀*ε*(n:ℝ)^2 := by
    have hs' : (s:ℝ) ≤ q := by exact_mod_cast hs
    have hs'' : (s:ℝ) ≤ 2*(n:ℝ) := by
      linarith only [hs',hq,hDelta,mul_nonneg hγ.le hnR.le]
    have hExp := Real.exp_le_exp.mpr ((div_le_iff₀ hnR).mpr
      (show C*(s:ℝ) ≤ 2*C*(n:ℝ) by nlinarith only [mul_le_mul_of_nonneg_left hs'' hC]))
    dsimp only [bound,C₀]
    nlinarith only [mul_le_mul_of_nonneg_right hExp (mul_nonneg hε.le (sq_nonneg (n:ℝ)))]
  let Valid (s : ℕ) (J : OrdinaryMatchingHistory G s) : Prop :=
    (∀ v, (R ⊓ J.used).degree v ≤ cap) ∧ (∑ v, ((R ⊓ J.used).degree v:ℝ)) ≤ bound s
  refine ⟨⟨Valid,?_,hRG,?_,?_⟩⟩
  · refine ⟨fun v => ?_,?_⟩
    · simp [OrdinaryMatchingHistory.empty_used]
    · simp [OrdinaryMatchingHistory.empty_used,bound]
  · intro s hlt J hValid S hS hEven hOmits
    obtain ⟨hJCap,hT⟩ := hValid
    let W := ↥((S : Set V)ᶜ)
    let T := ∑ v, ((R ⊓ J.used).degree v:ℝ)
    have hOld (v : V) : ((univ.filter fun i => v ∈ J.omitted i).card:ℝ) ≤ ε*n := by
      have h := hOmits v
      have h₀ : (0:ℝ) ≤ if v ∈ S then 1 else 0 := by split_ifs <;> norm_num
      linarith only [h,h₀]
    have hScomp : (S.card:ℝ)+(Sᶜ.card:ℝ) = n := by exact_mod_cast card_add_card_compl S
    have hHalf : (n:ℝ)/2 ≤ Sᶜ.card := by
      have hE := mul_le_mul_of_nonneg_right hεHalf hnR.le
      linarith only [hScomp,hS,hE]
    have hCard : Fintype.card W = Sᶜ.card := by
      have h : Fintype.card W = Fintype.card V - Fintype.card ↥S :=
        Fintype.card_subtype_compl (fun v : V => v ∈ S)
      rw [Fintype.card_coe] at h
      have h₀ := card_add_card_compl S
      omega
    have hW : N ≤ Fintype.card W := by
      rw [hCard]
      have h := (show (2:ℝ)*(N:ℝ) ≤ n by exact_mod_cast (le_max_left _ _).trans hN)
      exact_mod_cast (show (N:ℝ) ≤ Sᶜ.card by linarith only [h,hHalf])
    have hLoss : (S.card:ℝ) ≤ ν*(n:ℝ)/2 := by
      have hE := mul_le_mul_of_nonneg_right hεν hnR.le
      linarith only [hS,hE]
    have hRound : (s:ℝ)+1 ≤ Δ-γ*n := by
      exact (by exact_mod_cast (show s+1 ≤ q by omega) : (s:ℝ)+1 ≤ q).trans hq
    have hT₀ : 0 ≤ T := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    obtain ⟨hTSat,hTHalf,hTLoss,b,hbEven,hb,hbSmall,hbUpper⟩ := hMargins n (Fintype.card W:ℝ)
      T hnR (by rwa [hCard]) hMass hT₀ (hT.trans (hEnvelope s hlt.le)) cap hCapLo
    obtain ⟨K,hPrefix,hLast,hKCap,hNewT⟩ := hExtend G R s J S Δ p ε γ cap b
      hW hn hγ hε.le hεγ hMass hRG hG hR hOld hS hHalf hLoss hRound hCharge
      hRob hMin hCap hCapHi hJCap hTSat hTHalf hTLoss hb hbSmall hEven hbEven
    refine ⟨K,⟨hKCap,?_⟩,hPrefix,hLast⟩
    apply ordinary_reserve_envelope_step hnR hε.le hC (s := s) hT
    have h := mul_le_mul_of_nonneg_left hbUpper (show 0 ≤ 2*L by positivity)
    dsimp only [C]
    nlinarith only [h,hNewT]
  · intro s hs J hValid
    have hEdges (v : V) : ((R \ (R \ J.used)).degree v:ℝ) ≤ ν*(n:ℝ)/2 := by
      have h := (ordinary_reserve_loss_degree R J.used v).trans (hValid.1 v)
      exact (by exact_mod_cast h : ((R \ (R \ J.used)).degree v:ℝ) ≤ cap).trans hCapHi
    exact ordinary_reserve_expands_after_deletion R (R \ J.used) univ ν τ hν.le hτ.le
      (by linarith only [hτCap]) (by rw [card_univ]; linarith only [hnR])
      (by simp; positivity) hEdges hRob

/-- Follow any request rule by iterating the same prefix system. -/
theorem OrdinaryReservePrefixSystem.run_requests {V : Type u} [Fintype V]
    {G R : SimpleGraph V} {ε ν τ : ℝ} {q : ℕ}
    (P : OrdinaryReservePrefixSystem G R ε ν τ q)
    (request : (s : ℕ) → OrdinaryMatchingHistory G s → Finset V)
    (hRequest : ∀ s < q, ∀ J : OrdinaryMatchingHistory G s, OrdinaryAdaptiveRun G request J →
      let S := request s J
      (S.card:ℝ) ≤ ε*Fintype.card V ∧ Even (Fintype.card ↥((S : Set V)ᶜ)) ∧
        ∀ v, (((univ.filter fun i => v ∈ J.omitted i).card:ℕ):ℝ) +
          (if v ∈ S then 1 else 0) ≤ ε*Fintype.card V) :
    ∃ J : OrdinaryMatchingHistory G q, OrdinaryAdaptiveRun G request J ∧ P.Valid q J := by
  have hRun (s : ℕ) (hs : s ≤ q) :
      ∃ J : OrdinaryMatchingHistory G s, OrdinaryAdaptiveRun G request J ∧ P.Valid s J := by
    induction s with
    | zero => exact ⟨_,OrdinaryAdaptiveRun.start,P.start⟩
    | succ s ih =>
      have hlt : s < q := by omega
      obtain ⟨J,hJ,hValid⟩ := ih hlt.le
      obtain ⟨hSize,hEven,hLoad⟩ := hRequest s hlt J hJ
      obtain ⟨K,hK,hPreserved,hLast⟩ :=
        P.extend s hlt J hValid (request s J) hSize hEven hLoad
      exact ⟨K,OrdinaryAdaptiveRun.step hJ hPreserved hLast,hK⟩
  exact hRun q le_rfl

/-- The adaptive iteration in Lemma 3.22, starting from a sampled
ordinary reserve. The same degree cap and incidence budget apply to
every prefix of the run. -/
theorem exists_ordinary_packing_from_sampled_reserve (ν τ α γ p : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/32)
    (hα : 0 < α) (hτDegree : τ ≤ α/384) (hγ : 0 < γ)
    (hp : 0 ≤ p) (hpγ : p ≤ γ/4) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ {V : Type u} [Fintype V] (G R : SimpleGraph V) (Δ : ℝ) (q : ℕ)
        (request : (s : ℕ) → OrdinaryMatchingHistory G s → Finset V),
      N ≤ Fintype.card V → (q:ℝ) ≤ Δ-γ*Fintype.card V → Δ ≤ 2*(Fintype.card V:ℝ) →
      R ≤ G → ExpandsInside R ν τ univ → (∀ v, α*(Fintype.card V:ℝ) ≤ R.degree v) →
      (∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V) →
      (∀ v, |(R.degree v:ℝ)-p*Δ| ≤ 2*ε*Fintype.card V) →
      (∀ s < q, ∀ J : OrdinaryMatchingHistory G s, OrdinaryAdaptiveRun G request J →
        let S := request s J
        (S.card:ℝ) ≤ ε*Fintype.card V ∧ Even (Fintype.card ↥((S : Set V)ᶜ)) ∧
        ∀ v, (((univ.filter fun i => v ∈ J.omitted i).card:ℕ):ℝ) +
          (if v ∈ S then 1 else 0) ≤ ε*Fintype.card V) →
      ∃ J : OrdinaryMatchingHistory G q, OrdinaryAdaptiveRun G request J ∧
        R \ J.used ≤ G \ J.used ∧ ExpandsInside (R \ J.used) (ν/2) (2*τ) univ := by
  obtain ⟨ε,N,hε,hSystem⟩ := exists_ordinary_sampled_prefix_system.{u}
    ν τ α γ p hν hντ hτ hτCap hα hτDegree hγ hp hpγ
  refine ⟨ε,N,hε,?_⟩
  intro V _ G R Δ q request hN hq hDelta hRG hRob hMin hG hR hRequest
  obtain ⟨P⟩ := hSystem G R Δ q hN hq hDelta hRG hRob hMin hG hR
  obtain ⟨J,hJ,hValid⟩ := P.run_requests request hRequest
  exact ⟨J,hJ,(fun _ _ he => ⟨P.reserve_le he.1,he.2⟩),P.reserve_expands q le_rfl J hValid⟩

end OverfullWork.ChenShan
