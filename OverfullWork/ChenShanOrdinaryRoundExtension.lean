module

public import OverfullWork.ChenShanOrdinaryRoundCompletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

/-- Extend an actual ordinary matching history by one requested
omission set. The bounds on the previous usage are sufficient to
find and protect its saturated vertices. -/
theorem exists_ordinary_prefix_extension (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ) (hτCap : τ ≤ 1/32)
    (hα : 0 < α) (hτDegree : τ ≤ α/384) :
    ∃ (δ L : ℝ) (N : ℕ), 0 < δ ∧ 0 < L ∧
      ∀ {V : Type u} [Fintype V] (G R : SimpleGraph V) (s : ℕ)
        (J : OrdinaryMatchingHistory G s) (S : Finset V) (Δ p ε γ : ℝ) (cap b : ℕ),
      let n := Fintype.card V
      let W := ↥((S : Set V)ᶜ)
      let use := fun v => (R ⊓ J.used).degree v
      let T := ∑ v, (use v:ℝ)
      N ≤ Fintype.card W → 0 < n → 0 < γ → 0 ≤ ε → ε ≤ γ/40 → 1 ≤ ε*n →
      R ≤ G → (∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*n) →
      (∀ v, |(R.degree v:ℝ)-p*Δ| ≤ 2*ε*n) →
      (∀ v, ((univ.filter fun i => v ∈ J.omitted i).card:ℝ) ≤ ε*n) →
      (S.card:ℝ) ≤ ε*n → (n:ℝ)/2 ≤ Sᶜ.card → (S.card:ℝ) ≤ ν*(n:ℝ)/2 →
      (s:ℝ)+1 ≤ Δ-γ*n → p*Δ ≤ γ*(n:ℝ)/2 →
      ExpandsInside R ν τ univ → (∀ v, α*(n:ℝ) ≤ R.degree v) →
      0 < cap → (cap:ℝ) ≤ ν*(n:ℝ)/2 → (∀ v, use v ≤ cap) →
      T < (cap:ℝ)*((2*γ/5)*(n:ℝ)) →
      2*T ≤ (cap:ℝ)*((Fintype.card W:ℝ)/2) →
      2*T ≤ (cap:ℝ)*((ν/2)*(Fintype.card W:ℝ)/2) →
      (30/γ)*(ε*(n:ℝ)+T/n) ≤ b → (b:ℝ) ≤ δ*(Fintype.card W:ℝ) →
      Even (Fintype.card W) → Even b →
      ∃ K : OrdinaryMatchingHistory G (s+1),
        (∀ i : Fin s, K.round i.castSucc = J.round i ∧ K.omitted i.castSucc = J.omitted i) ∧
        K.omitted (Fin.last s) = S ∧
        (∀ v, (R ⊓ K.used).degree v ≤ cap) ∧
        (∑ v, ((R ⊓ K.used).degree v:ℝ)) ≤ T+2*L*b := by
  obtain ⟨δ,L,N,hδ,hL,hComplete⟩ := exists_ordinary_round_completion.{u}
    (ν/2) (2*τ) (α/2) (by positivity) (by linarith only [hντ,hτ]) (by positivity)
    (by linarith only [hτCap]) (by positivity) (by linarith only [hτDegree])
  refine ⟨δ,L,N,hδ,hL,?_⟩
  intro V _ G R s J S Δ p ε γ cap b n W use T
    hN hn hγ hε hεγ hMass hRG hG hR hOmissions hS hHalf hSLoss hRound hCharge hRob hDegree
    hCap hCapLoss hCapUsed hTSat hTHalf hTLoss hBudget hSmall hEven hEvenB
  let U := J.used
  have hHists (i : Fin s) (v : V) : (J.round i).degree v = if v ∈ J.omitted i then 0 else 1 := by
    simpa only [ncard_neighborSet] using J.degree i v
  have hNround : (Fintype.card (Fin s):ℝ)+1 ≤ Δ-γ*n := by simpa only [Fintype.card_fin] using hRound
  obtain ⟨M,hM,hHoles,hSaturated⟩ := exists_ordinary_round_matching G R J.round J.omitted S Δ p ε γ cap b
    hn hγ hε hεγ hMass hRG J.host J.edges_disjoint hHists hOmissions hG hR hS hNround hCharge
    (hEven.add hEvenB) hCap hTSat hBudget
  let Z : Finset W := univ.filter fun v => cap ≤ use v.val
  let e : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hZ : (Z : Set W) ⊆ M.verts := fun _ hv => hSaturated _ (mem_filter.mp hv).2
  have hZSum : (cap:ℝ)*Z.card ≤ T := by
    calc
      _ = ∑ _ ∈ Z, (cap:ℝ) := by simp [mul_comm]
      _ ≤ ∑ v ∈ Z, (use v.val:ℝ) := sum_le_sum (fun v hv => by exact_mod_cast (mem_filter.mp hv).2)
      _ = ∑ v ∈ Z.map e, (use v:ℝ) := by simp [e]
      _ ≤ T := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hCapPos : (0:ℝ) < cap := by exact_mod_cast hCap
  have hZBound (x : ℝ) (h : 2*T ≤ (cap:ℝ)*x) : 2*(Z.card:ℝ) ≤ x :=
    (mul_le_mul_iff_of_pos_left hCapPos).mp (by nlinarith only [h,hZSum])
  have hEdgeLoss (v : V) : ((R \ (R \ U)).degree v:ℝ) ≤ ν*(n:ℝ)/2 := by
    have hSub : (R \ (R \ U)).neighborFinset v ⊆ (R ⊓ U).neighborFinset v := by
      intro w hw
      have he := ((R \ (R \ U)).mem_neighborFinset _ _).mp hw
      exact ((R ⊓ U).mem_neighborFinset _ _).mpr ⟨he.1,by
        by_contra hn
        exact he.2 ⟨he.1,hn⟩⟩
    have h : (R \ (R \ U)).degree v ≤ use v := card_le_card hSub
    exact (by exact_mod_cast h.trans (hCapUsed v) :
      ((R \ (R \ U)).degree v:ℝ) ≤ cap).trans hCapLoss
  obtain ⟨hRestricted,hRestrictedDegree⟩ :=
    ordinary_reserve_induce_complement_after_deletion R (R \ U) S ν τ α hν.le hτ.le
      (by linarith only [hτCap]) (by linarith only [hντ,hτDegree,hα])
      hHalf hSLoss hEdgeLoss hRob hDegree
  obtain ⟨P,hPG,hDis,hPDeg,hProtected,hUsed⟩ :=
    hComplete G R U S M Z b hRG hN hEven hM hZ
      (hZBound _ hTHalf) (hZBound _ hTLoss) hHoles hSmall hRestricted hRestrictedDegree
  let K := J.append S P hPG hDis hPDeg
  have hK : K.used = U ⊔ P := J.append_used S P hPG hDis hPDeg
  have hMatch (v : V) : P.degree v ≤ 1 := by rw [← ncard_neighborSet,hPDeg]; split_ifs <;> decide
  have hAvoid (v : V) (hv : use v = cap) : (R ⊓ P).degree v = 0 := by
    have hN : (R ⊓ P).neighborFinset v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hRvw,hPvw⟩ := ((R ⊓ P).mem_neighborFinset _ _).mp hw
      by_cases hvS : v ∈ S
      · have hd : P.degree v = 0 := by rw [← ncard_neighborSet,hPDeg,ite_eq_left hvS]
        have hpos := card_pos.mpr ⟨w,(P.mem_neighborFinset _ _).mpr hPvw⟩
        rw [card_neighborFinset_eq_degree,hd] at hpos
        omega
      · let x : W := ⟨v,hvS⟩
        exact hProtected x (mem_filter.mpr ⟨mem_univ _,hv.ge⟩) w hPvw hRvw
    rw [← card_neighborFinset_eq_degree,hN,card_empty]
  obtain ⟨hNewCap,hNewT⟩ := ordinary_reserve_use_after_round R U P cap
    (Nat.card (R ⊓ P).edgeSet) hDis hCapUsed hMatch hAvoid le_rfl
  have hTotal : (∑ v, ((R ⊓ (U ⊔ P)).degree v:ℝ)) ≤ T+2*L*b := by
    have h : (∑ v, ((R ⊓ (U ⊔ P)).degree v:ℝ)) ≤ T+2*(Nat.card (R ⊓ P).edgeSet:ℝ) := by
      dsimp only [T,use]
      exact_mod_cast hNewT
    linarith only [h,hUsed]
  refine ⟨K,fun i => ⟨by simp [K,OrdinaryMatchingHistory.append],by simp [K,OrdinaryMatchingHistory.append]⟩,
    by simp [K,OrdinaryMatchingHistory.append],?_,?_⟩
  · intro v
    rw [← ncard_neighborSet,hK]
    have h := hNewCap v
    rw [← ncard_neighborSet] at h
    exact h
  · simp_rw [← ncard_neighborSet,hK]
    simp_rw [← ncard_neighborSet] at hTotal
    exact hTotal

end OverfullWork.ChenShan
