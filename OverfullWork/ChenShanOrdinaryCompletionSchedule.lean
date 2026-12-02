module

public import OverfullWork.ChenShanOrdinaryCompletionRound

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

universe u

set_option maxHeartbeats 900000 in
/-- Complete all the prescribed matchings with bounded reserve usage
and bounded degree of the released edges (Lemma 5.13). -/
theorem exists_ordinary_exterior_matching_completions (b ζ ν τ : ℝ)
    (hb : 0 < b) (hζ : 0 < ζ) (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : 0 < τ)
    (hτCap : τ ≤ 1/32) (hτDegree : τ ≤ ζ/384)
    (μ : ℝ) (hμ : 0 < μ) (hμν : μ ≤ ν/2) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧
      ∀ {V : Type u} [Fintype V] (R : SimpleGraph V) (r : ℕ)
        (M : Fin r → SimpleGraph V) (X : Fin r → Finset V),
      let n := Fintype.card V
      let Y := fun i => univ.filter fun v : V => v ∉ X i ∧ (M i).degree v = 0
      N₀ ≤ n → (r:ℝ) ≤ b*n → ExpandsInside R ν τ univ →
      (∀ v, ζ*(n:ℝ) ≤ R.degree v) →
      (Pairwise fun i j => Disjoint (M i) (M j)) →
      (∀ i, Disjoint (M i) R) → (∀ i v, (M i).degree v ≤ 1) →
      (∀ i, ∀ v ∈ X i, (M i).degree v = 0) →
      (∀ i, Even (Fintype.card ↥((X i : Set V)ᶜ))) →
      (∀ i, ((X i).card:ℝ) ≤ δ*n) → (∀ i, ((Y i).card:ℝ) ≤ δ*n) →
      (∀ v, ((univ.filter fun i : Fin r => v ∈ Y i).card:ℝ) ≤ δ*n) →
      ∃ P : Fin r → SimpleGraph V,
        (Pairwise fun i j => Disjoint (P i) (P j)) ∧
        (∀ i, P i ≤ M i ⊔ R) ∧ (∀ i v, (P i).degree v = if v ∈ X i then 0 else 1) ∧
        (∀ v, ((⨆ i, R ⊓ P i).degree v:ℝ) ≤ μ*n) ∧
        (∀ v, ((⨆ i, M i \ P i).degree v:ℝ) ≤ μ*n) := by
  obtain ⟨η,L,N,hη,hL,hComplete⟩ := exists_ordinary_exterior_completion_round.{u}
    ν τ ζ hν hντ hτ hτCap hζ hτDegree
  let δ := min (η/2) (min (μ/2) (min (1/2) (μ*min 1 ν/(64*(2*L*b+1)))))
  have hδ : 0 < δ := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hδη : δ ≤ η/2 := min_le_left _ _
  have hδμ : δ ≤ μ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδHalf : δ ≤ 1/2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδSat : δ ≤ μ*min 1 ν/(64*(2*L*b+1)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let N₀ := max (2*N) ⌈4/μ⌉₊
  refine ⟨δ,N₀,hδ,?_⟩
  intro V _ R r M X n Y hN hr hRob hMin hMDis hSep hM hAvoid hEven hX hY hEndpoints
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hMass : 4 ≤ μ*(n:ℝ) := by
    have h : (4/μ:ℝ) ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right (2*N) ⌈4/μ⌉₊).trans hN)
    simpa only [mul_comm] using (div_le_iff₀ hμ).mp h
  let cap := ⌊μ*(n:ℝ)/2⌋₊
  have hCapLo : μ*(n:ℝ)/4 ≤ (cap:ℝ) := by
    have h := Nat.lt_floor_add_one (μ*(n:ℝ)/2)
    change μ*(n:ℝ)/2 < (cap:ℝ)+1 at h
    linarith only [h,hMass]
  have hCapHi : (cap:ℝ) ≤ μ*(n:ℝ)/2 := Nat.floor_le (by positivity)
  have hNPos : (0:ℝ) < n := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hμ.le h
    linarith only [hMass,h']
  have hCapPos : (0:ℝ) < cap := (by positivity : 0 < μ*(n:ℝ)/4).trans_le hCapLo
  have hCount (s : ℕ) (hs : s ≤ r) (v : V) :
      (∑ i : Fin s, if v ∈ Y (i.castLE hs) then (1:ℝ) else 0) ≤ δ*n := by
    let e := Fin.castLEEmb hs
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ((univ : Finset (Fin s)).map e))
      (f := fun i => if v ∈ Y i then (1:ℝ) else 0)
      (fun i _ _ => by split_ifs <;> norm_num)
    rw [sum_map] at h
    have hTotal := hEndpoints v
    rw [card_filter,Nat.cast_sum] at hTotal
    push_cast at hTotal
    exact h.trans hTotal
  have hStage (s : ℕ) (hs : s ≤ r) : ∃ P : Fin s → SimpleGraph V,
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      (∀ i, P i ≤ M (i.castLE hs) ⊔ R) ∧
      (∀ i v, (P i).degree v = if v ∈ X (i.castLE hs) then 0 else 1) ∧
      (∀ v, ∑ i, (M (i.castLE hs) \ P i).degree v ≤ cap) ∧
      (∑ v, ((⨆ i, R ⊓ P i).degree v:ℝ)) ≤ 2*L*(s:ℝ)*δ*n := by
    induction s with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
        fun _ => by simp,by simp⟩
    | succ s ih =>
      have hs' : s ≤ r := by omega
      obtain ⟨P,hDis,hHost,hP,hCap,hTotal⟩ := ih hs'
      let U := ⨆ i, R ⊓ P i
      let i₀ := (Fin.last s).castLE hs
      let Z := univ.filter fun v : V =>
        (∑ i, (M (i.castLE hs') \ P i).degree v) = cap ∧ 0 < (M i₀).degree v
      have hUdis : Pairwise fun i j => Disjoint (R ⊓ P i) (R ⊓ P j) :=
        fun _ _ hij => (hDis hij).mono inf_le_right inf_le_right
      have hRelease (v : V) : (U.degree v:ℝ) =
          (∑ i, (M (i.castLE hs') \ P i).degree v : ℕ) +
            ∑ i : Fin s, if v ∈ Y (i.castLE hs') then (1:ℝ) else 0 := by
        rw [degree_iSup_of_pairwise_disjoint _ hUdis, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have h := ordinary_repair_incidence_identity (M (i.castLE hs')) (P i) R
          (X (i.castLE hs')) (hSep _) (hHost i) (hM _) (hAvoid _) (hP i) v
        rw [h,Nat.cast_add]
        simp [Y]
      have hUnused (v : V) : (U.degree v:ℝ) ≤ ν*(n:ℝ)/2 := by
        have h₁ : (↑(∑ i, (M (i.castLE hs') \ P i).degree v) : ℝ) ≤ cap := by exact_mod_cast hCap v
        rw [hRelease]
        have h₂ := hCount s hs' v
        have h₃ := mul_le_mul_of_nonneg_right hδμ hn₀
        have h₄ := mul_le_mul_of_nonneg_right hμν hn₀
        linarith only [h₁,h₂,h₃,h₄,hCapHi]
      have hZsum : (cap:ℝ)*Z.card ≤ ∑ v, (U.degree v:ℝ) := by
        calc
          _ = ∑ _ ∈ Z, (cap:ℝ) := by simp [mul_comm]
          _ ≤ ∑ v ∈ Z, (U.degree v:ℝ) := by
            apply sum_le_sum
            intro v hv
            rw [hRelease,(mem_filter.mp hv).2.1]
            exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      have hTotalBound : (∑ v, (U.degree v:ℝ)) ≤ 2*L*b*δ*(n:ℝ)^2 := by
        have hsr : (s:ℝ) ≤ r := by exact_mod_cast hs'
        have h := mul_le_mul_of_nonneg_right (hsr.trans hr) (show 0 ≤ 2*L*δ*(n:ℝ) by positivity)
        nlinarith only [h,hTotal]
      let W := ↥((X i₀ : Set V)ᶜ)
      have hCard : Fintype.card W = (X i₀)ᶜ.card := by
        have h : Fintype.card W = Fintype.card V-Fintype.card ↥(X i₀) :=
          Fintype.card_subtype_compl (fun v => v ∈ X i₀)
        rw [Fintype.card_coe] at h
        have h' := card_add_card_compl (X i₀)
        omega
      have hHalf : (n:ℝ)/2 ≤ (Fintype.card W:ℝ) := by
        rw [hCard]
        have h : ((X i₀).card:ℝ)+((X i₀)ᶜ.card:ℝ) = n := by exact_mod_cast card_add_card_compl (X i₀)
        have h' := mul_le_mul_of_nonneg_right hδHalf hn₀
        linarith only [h,h',hX i₀]
      have hW : N ≤ Fintype.card W := by
        have hNN : 2*N ≤ n := (le_max_left _ _).trans hN
        have h' : (2:ℝ)*(N:ℝ) ≤ n := by exact_mod_cast hNN
        exact_mod_cast (show (N:ℝ) ≤ Fintype.card W by linarith only [h',hHalf])
      let t := min 1 ν
      have ht : 0 < t := lt_min (by norm_num) hν
      have hSmallZ : 2*(Z.card:ℝ) ≤ t*(Fintype.card W:ℝ)/4 := by
        have hδ₀ := (le_div_iff₀ (show 0 < 64*(2*L*b+1) by positivity)).mp hδSat
        have hδ₁ : 2*L*b*δ ≤ μ*t/64 := by
          change δ*(64*(2*L*b+1)) ≤ μ*t at hδ₀
          nlinarith only [hδ₀,hδ]
        have hLow : μ*t*(n:ℝ)^2/32 ≤ (cap:ℝ)*(t*(Fintype.card W:ℝ)/4) := by
          nlinarith only [mul_le_mul hCapLo hHalf (by positivity : 0 ≤ (n:ℝ)/2) hCapPos.le,
            mul_le_mul_of_nonneg_left
              (show μ*(n:ℝ)/4*((n:ℝ)/2) ≤ (cap:ℝ)*(Fintype.card W:ℝ) from
                mul_le_mul hCapLo hHalf (by positivity) hCapPos.le) ht.le]
        apply (mul_le_mul_iff_of_pos_left hCapPos).mp
        nlinarith only [hLow,hZsum,hTotalBound,mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg (n:ℝ))]
      have hW₀ : (0:ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
      have htOne : t ≤ 1 := min_le_left _ _
      have htν : t ≤ ν := min_le_right _ _
      have hZHalf : 2*(Z.card:ℝ) ≤ (Fintype.card W:ℝ)/2 :=
        hSmallZ.trans (by nlinarith only [mul_le_mul_of_nonneg_right htOne hW₀,hW₀])
      have hZLoss : 2*(Z.card:ℝ) ≤ (ν/2)*(Fintype.card W:ℝ)/2 :=
        hSmallZ.trans (by nlinarith only [mul_le_mul_of_nonneg_right htν hW₀])
      have hLoss : ((X i₀).card:ℝ) ≤ ν*(n:ℝ)/2 := by
        have h := mul_le_mul_of_nonneg_right hδμ hn₀
        have h' := mul_le_mul_of_nonneg_right hμν hn₀
        linarith only [h,h',hX i₀]
      have hRepairSize : ((Y i₀).card:ℝ) ≤ η*(Fintype.card W:ℝ) := by
        have h := mul_le_mul_of_nonneg_right hδη hn₀
        have h' := mul_le_mul_of_nonneg_left hHalf hη.le
        linarith only [h,h',hY i₀]
      obtain ⟨Q,hQ,hQDis,hQDeg,hQZero,hCost⟩ := hComplete R U (M i₀) (X i₀) Z (Y i₀).card
        hW (hEven i₀) (by rwa [← hCard]) hLoss (iSup_le fun _ => inf_le_left)
        (hSep i₀) (hM i₀) (hAvoid i₀)
        (fun v hv => ⟨fun hx => (Nat.ne_of_gt (mem_filter.mp hv).2.2) (hAvoid _ _ hx),
          (mem_filter.mp hv).2.2⟩)
        hZHalf hZLoss le_rfl hRepairSize hUnused hRob hMin
      let P' : Fin (s+1) → SimpleGraph V := Fin.lastCases Q P
      have hCast (i : Fin s) : i.castSucc.castLE hs = i.castLE hs' := rfl
      have hApart (a : Fin s) : Disjoint (P a) Q := by
        apply SimpleGraph.disjoint_left.mpr
        intro x y hp hq
        rcases hHost a hp with hm | hpR
        · rcases hQ hq with hm' | hqR
          · have hIndex : a.castLE hs' ≠ i₀ := by
              intro h
              have he := congrArg Fin.val h
              simp [i₀] at he
              omega
            exact SimpleGraph.disjoint_left.mp (hMDis hIndex) x y hm hm'
          · exact SimpleGraph.disjoint_left.mp (hSep _) x y hm hqR
        · exact SimpleGraph.disjoint_left.mp hQDis x y
            (le_iSup (fun i => R ⊓ P i) a ⟨hpR,hp⟩) hq
      have hP'Dis : Pairwise fun i j => Disjoint (P' i) (P' j) := by
        intro i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last j with ⟨c,rfl⟩ | rfl
        · simpa [P'] using hDis (fun h : a = c => hij (congrArg Fin.castSucc h))
        · simpa [P'] using hApart a
        · simpa [P'] using (hApart c).symm
        · exact (hij rfl).elim
      refine ⟨P',hP'Dis,?_,?_,?_,?_⟩
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl
        · simpa [P',hCast] using hHost a
        · simpa [P',i₀] using hQ
      · intro i v
        rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl
        · simpa only [← ncard_neighborSet,P',Fin.lastCases_castSucc,hCast] using hP a v
        · simpa only [← ncard_neighborSet,P',Fin.lastCases_last,i₀] using hQDeg v
      · intro v
        rw [Fin.sum_univ_castSucc]
        simp only [← ncard_neighborSet,P',Fin.lastCases_castSucc,Fin.lastCases_last,hCast]
        simp only [ncard_neighborSet]
        change (∑ i, (M (i.castLE hs') \ P i).degree v) + (M i₀ \ Q).degree v ≤ cap
        have hle : (M i₀ \ Q).degree v ≤ (M i₀).degree v := by
          apply card_le_card
          intro w hw
          exact ((M i₀).mem_neighborFinset _ _).mpr (((M i₀ \ Q).mem_neighborFinset _ _).mp hw).1
        by_cases hsat : (∑ i, (M (i.castLE hs') \ P i).degree v) = cap
        · by_cases hpos : 0 < (M i₀).degree v
          · have h := hQZero v (mem_filter.mpr ⟨mem_univ _,hsat,hpos⟩)
            omega
          · omega
        · have h := hCap v
          have h₁ := hM i₀ v
          omega
      · have hD : Pairwise fun i j => Disjoint (R ⊓ P' i) (R ⊓ P' j) :=
          fun _ _ hij => (hP'Dis hij).mono inf_le_right inf_le_right
        have hSum (v : V) : (⨆ i, R ⊓ P' i).degree v = U.degree v + (R ⊓ Q).degree v := by
          rw [degree_iSup_of_pairwise_disjoint _ hD, Fin.sum_univ_castSucc,
            degree_iSup_of_pairwise_disjoint _ hUdis]
          simp only [← ncard_neighborSet,P',Fin.lastCases_castSucc,Fin.lastCases_last]
        simp only [hSum,Nat.cast_add,sum_add_distrib]
        have hS : (∑ v, ((R ⊓ Q).degree v:ℝ)) ≤ 2*L*((Y i₀).card:ℝ) := by
          rw [← Nat.cast_sum,sum_degrees_eq_twice_natCard,Nat.cast_mul,Nat.cast_ofNat]
          linarith only [hCost]
        have hY' := mul_le_mul_of_nonneg_left (hY i₀) (show 0 ≤ 2*L by positivity)
        push_cast
        nlinarith only [hTotal,hS,hY']
  obtain ⟨P,hDis,hHost,hP,hCap,_⟩ := hStage r le_rfl
  refine ⟨P,hDis,by simpa using hHost,by simpa using hP,?_,?_⟩
  · intro v
    rw [degree_iSup_of_pairwise_disjoint _ (fun _ _ hij => (hDis hij).mono inf_le_right inf_le_right),
      Nat.cast_sum]
    have hEq (i : Fin r) := ordinary_repair_incidence_identity (M i) (P i) R (X i)
      (hSep i) (by simpa using hHost i) (hM i) (hAvoid i) (by simpa using hP i) v
    have hSum : (∑ i, ((R ⊓ P i).degree v:ℝ)) = (∑ i, ((M i \ P i).degree v:ℝ)) +
        ∑ i, if v ∈ Y i then (1:ℝ) else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [hEq,Nat.cast_add]
      simp [Y]
    rw [hSum]
    have h₁ : (∑ i, ((M i \ P i).degree v:ℝ)) ≤ cap := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show (∑ i, (M i \ P i).degree v) ≤ cap by simpa using hCap v)
    have h₂ : (∑ i, if v ∈ Y i then (1:ℝ) else 0) ≤ δ*n := by simpa using hCount r le_rfl v
    have h₃ := mul_le_mul_of_nonneg_right hδμ hn₀
    linarith only [h₁,h₂,h₃,hCapHi]
  · intro v
    rw [degree_iSup_of_pairwise_disjoint _ (fun _ _ hij => (hMDis hij).mono sdiff_le sdiff_le)]
    have h : (∑ i, (M i \ P i).degree v) ≤ cap := by simpa using hCap v
    exact (by exact_mod_cast h : (↑(∑ i, (M i \ P i).degree v):ℝ) ≤ cap).trans
      (hCapHi.trans (by linarith only [mul_nonneg hμ.le hn₀]))

end OverfullWork.ChenShan
