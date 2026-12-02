module

public import OverfullWork.IndependentBernoulliSampling
public import OverfullWork.RobustExpansionFinite

@[expose] public section

namespace OverfullWork.ChenShan

open Finset IndependentBernoulliSampling
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Choose one member from each pair. Its complement chooses
the other member of each pair. -/
def pairedShore (s : I → Bool) : Finset (I × Bool) :=
  univ.map ⟨fun i => (i,s i),fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_pairedShore (s : I → Bool) (i : I) (b : Bool) :
    (i,b) ∈ pairedShore s ↔ b = s i := by
  unfold pairedShore
  constructor
  · intro h
    obtain ⟨j,_,he⟩ := mem_map.mp h
    obtain ⟨rfl,h₂⟩ := Prod.mk.inj he
    exact h₂.symm
  · rintro rfl
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

private noncomputable def singletonPairIndices (X : Finset (I × Bool)) : Finset I :=
  univ.filter (fun i => ((i,false) ∈ X ∧ (i,true) ∉ X) ∨ ((i,false) ∉ X ∧ (i,true) ∈ X))

private noncomputable def flipSample (X : Finset (I × Bool)) : Equiv.Perm (I → Bool) := by
  let f (s : I → Bool) (i : I) := if (i,false) ∈ X then !(s i) else s i
  have hf : Function.Involutive f := by
    intro s
    funext i
    by_cases hi : (i,false) ∈ X <;> simp [f,hi]
  exact ⟨f,f,hf,hf⟩

private theorem paired_split_deviation (X : Finset (I × Bool)) (s : I → Bool) :
    (((X ∩ pairedShore s).card:ℝ) - X.card/2) =
      count (singletonPairIndices X) (flipSample X s) - mean (fun _ : I => (1/2:ℝ)) (singletonPairIndices X) := by
  have hSelected : ((X ∩ pairedShore s).card:ℝ) =
      ∑ i : I, if (i,s i) ∈ X then (1:ℝ) else 0 := by
    have he : X ∩ pairedShore s = ((univ : Finset I).filter (fun i => (i,s i) ∈ X)).map
        ⟨fun i => (i,s i),fun _ _ h => congrArg Prod.fst h⟩ := by
      ext p
      rcases p with ⟨i,b⟩
      rw [mem_inter,mem_pairedShore,mem_map]
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      · rintro ⟨j,hj,he⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨(mem_filter.mp hj).2,rfl⟩
    rw [he,card_map,card_filter,Nat.cast_sum]
    push_cast
    rfl
  have hTotal : (X.card:ℝ) =
      ∑ i : I, ((if (i,false) ∈ X then (1:ℝ) else 0)+(if (i,true) ∈ X then 1 else 0)) := by
    have hX : X = univ.filter (fun p : I × Bool => p ∈ X) := by ext p; simp
    conv_lhs => rw [hX,card_filter,Nat.cast_sum]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    push_cast
    exact add_comm _ _
  have hS : count (singletonPairIndices X) (flipSample X s) =
      ∑ i : I, if i ∈ singletonPairIndices X ∧ flipSample X s i then (1:ℝ) else 0 := by
    unfold count
    have hF : ((singletonPairIndices X).filter (fun i => flipSample X s i)) =
        univ.filter (fun i => i ∈ singletonPairIndices X ∧ flipSample X s i) := by
      ext i
      simp
    rw [hF,card_filter,Nat.cast_sum]
    push_cast
    rfl
  have hMean : mean (fun _ : I => (1/2:ℝ)) (singletonPairIndices X) =
      ∑ i : I, if i ∈ singletonPairIndices X then (1/2:ℝ) else 0 := by
    unfold mean
    rw [← sum_filter]
    simp
  have hLinear (g : I → ℝ) : (∑ i, g i)/2 = ∑ i, g i/2 := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [hSelected,hTotal,hS,hMean,hLinear,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hs : flipSample X s i = (if (i,false) ∈ X then !(s i) else s i) := rfl
  rw [hs]
  by_cases h₀ : (i,false) ∈ X <;> by_cases h₁ : (i,true) ∈ X <;>
    cases hi : s i <;> norm_num [singletonPairIndices,h₀,h₁,hi]

set_option maxHeartbeats 900000 in
/-- The random paired cut controls all requested set counts
simultaneously. Pairs contained in a set contribute exactly one
selected vertex. Only pairs meeting it once contribute randomness. -/
theorem exists_paired_cut_for_sets (X : J → Finset (I × Bool))
    {M D : ℝ} (hM : 0 < M) (hSize : (Fintype.card I:ℝ)/2 ≤ M)
    (hD : 0 ≤ D) (hDM : D ≤ 2*M)
    (hUnion : (Fintype.card J:ℝ)*(2*Real.exp (-(D^2/(4*M)))) < 1) :
    ∃ s : I → Bool, ∀ j,
      |((X j ∩ pairedShore s).card:ℝ) - (X j).card/2| < D := by
  let p : I → ℝ := fun _ => 1/2
  have hp : ∀ i, 0 ≤ p i := fun _ => by norm_num [p]
  have hp' : ∀ i, p i ≤ 1 := fun _ => by norm_num [p]
  have hMean (Y : Finset I) : mean p Y ≤ M := by
    have hh : (Y.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ Y
    unfold mean
    simp only [p,sum_const,nsmul_eq_mul]
    linarith only [hh,hSize]
  let bad (j : J) (s : I → Bool) := D ≤ |((X j ∩ pairedShore s).card:ℝ) - (X j).card/2|
  let C := 2*Real.exp (-(D^2/(4*M)))
  have hTail (j : J) : (∑ s ∈ univ.filter (bad j), mass p s) ≤ C := by
    have hWeight (s : I → Bool) : mass p s = mass p (flipSample (X j) s) := by
      unfold mass
      apply prod_congr rfl
      intro i _
      cases s i <;> cases flipSample (X j) s i <;> norm_num [p]
    let E := singletonPairIndices (X j)
    let tail (s : I → Bool) := D ≤ |count E s - mean p E|
    rw [sum_filter]
    calc
      _ = ∑ s : I → Bool, if tail (flipSample (X j) s) then mass p (flipSample (X j) s) else 0 := by
        apply sum_congr rfl
        intro s _
        rw [←hWeight]
        simp only [tail,E,p,paired_split_deviation]
      _ = ∑ s : I → Bool, if tail s then mass p s else 0 :=
        Fintype.sum_equiv (flipSample (X j)) _ _ (fun _ => rfl)
      _ ≤ _ := by
        rw [←sum_filter]
        exact abs_tail_bound_of_mean_le p hp hp' E hM (hMean E) hD hDM
  obtain ⟨s,hs⟩ := exists_avoiding_bad_events p hp hp' bad C hTail hUnion
  exact ⟨s,fun j => not_le.mp (hs j)⟩

/-- Transport the cut to a prescribed pairing of an arbitrary
vertex set. Every test is controlled on both shores. -/
theorem exists_balanced_paired_cut {V : Type*} [Fintype V]
    (pairing : (I × Bool) ≃ V) (X : J → Finset V)
    {M D : ℝ} (hM : 0 < M) (hSize : (Fintype.card I:ℝ)/2 ≤ M)
    (hD : 0 ≤ D) (hDM : D ≤ 2*M)
    (hUnion : (Fintype.card J:ℝ)*(2*Real.exp (-(D^2/(4*M)))) < 1) :
    ∃ A : Finset V, A.card = Fintype.card I ∧ Aᶜ.card = Fintype.card I ∧
      (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
      ∀ j, |((X j ∩ A).card:ℝ)-(X j).card/2| < D ∧
        |((X j ∩ Aᶜ).card:ℝ)-(X j).card/2| < D := by
  let Y (j : J) := (X j).map pairing.symm.toEmbedding
  obtain ⟨s,hs⟩ := exists_paired_cut_for_sets Y hM hSize hD hDM hUnion
  let A := (pairedShore s).map pairing.toEmbedding
  have hA : A.card = Fintype.card I := by simp [A,pairedShore]
  have hSizeV : Fintype.card V = Fintype.card I*2 := by
    rw [← Fintype.card_congr pairing,Fintype.card_prod]
    rfl
  have hComp : Aᶜ.card = Fintype.card I := by
    rw [card_compl,hA,hSizeV]
    omega
  refine ⟨A,hA,hComp,?_,?_⟩
  · intro i
    change pairing (i,false) ∈ (pairedShore s).map pairing.toEmbedding ↔
      pairing (i,true) ∈ ((pairedShore s).map pairing.toEmbedding)ᶜ
    simp only [mem_compl,Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_pairedShore]
    cases s i <;> decide
  · intro j
    have hMap : (Y j ∩ pairedShore s).map pairing.toEmbedding = X j ∩ A := by
      rw [map_inter,map_map]
      simp [Y,A]
    have hCount : (Y j ∩ pairedShore s).card = (X j ∩ A).card := by
      rw [← hMap,card_map]
    have h := hs j
    rw [hCount,show (Y j).card = (X j).card by simp [Y]] at h
    have hSplit : (X j ∩ A).card+(X j ∩ Aᶜ).card = (X j).card := by
      have hS : X j ∩ Aᶜ = X j \ A := by ext v; simp
      rw [hS,card_inter_add_card_sdiff]
    have hSum : ((X j ∩ A).card:ℝ)+(X j ∩ Aᶜ).card = (X j).card := by exact_mod_cast hSplit
    refine ⟨h,?_⟩
    rw [show ((X j ∩ Aᶜ).card:ℝ)-(X j).card/2 =
      -(((X j ∩ A).card:ℝ)-(X j).card/2) by linarith only [hSum],abs_neg]
    exact h

/-- The concentration part of Lemma 3.21. The prescribed pairs are
split, all cluster counts are balanced within the stated error,
and the crossing degree at every vertex is at least `αm/3`. -/
theorem exists_balanced_pair_split_with_degree_counts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pairing : (I × Bool) ≃ V) (X : J → Finset V)
    {α M D : ℝ} (hM : 0 < M) (hSize : (Fintype.card I:ℝ)/2 ≤ M)
    (hD : 0 ≤ D) (hDM : D ≤ 2*M) (hSmall : D ≤ α*(Fintype.card V:ℝ)/6)
    (hMin : ∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v)
    (hUnion : ((Fintype.card V:ℝ)+Fintype.card J)*(2*Real.exp (-(D^2/(4*M)))) < 1) :
    ∃ A : Finset V, A.card = Fintype.card I ∧ Aᶜ.card = Fintype.card I ∧
      (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
      (∀ j, |((X j ∩ A).card:ℝ)-(X j).card/2| < D ∧
        |((X j ∩ Aᶜ).card:ℝ)-(X j).card/2| < D) ∧
      (∀ v, α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G A v ∧
        α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G Aᶜ v ∧
          |(PrunedCore.neighboursIn G A v:ℝ)-(G.degree v:ℝ)/2| < D ∧
          |(PrunedCore.neighboursIn G Aᶜ v:ℝ)-(G.degree v:ℝ)/2| < D) := by
  let Y : V ⊕ J → Finset V := Sum.elim (fun v => G.neighborFinset v) X
  have hBudget : (Fintype.card (V ⊕ J):ℝ)*(2*Real.exp (-(D^2/(4*M)))) < 1 := by
    simpa only [Fintype.card_sum,Nat.cast_add] using hUnion
  obtain ⟨A,hA,hComp,hPair,hBalance⟩ := exists_balanced_paired_cut pairing Y hM hSize hD hDM hBudget
  refine ⟨A,hA,hComp,hPair,fun j => hBalance (.inr j),?_⟩
  intro v
  have h := hBalance (.inl v)
  change |((G.neighborFinset v ∩ A).card:ℝ)-(G.neighborFinset v).card/2| < D ∧
    |((G.neighborFinset v ∩ Aᶜ).card:ℝ)-(G.neighborFinset v).card/2| < D at h
  rw [G.card_neighborFinset_eq_degree] at h
  have hRel (B : Finset V) : (G.neighborFinset v ∩ B).card = PrunedCore.neighboursIn G B v := by
    rw [RobustExpansion.neighboursIn_eq_filter_card]
    congr 1
    ext x
    simp [and_comm]
  rw [hRel A,hRel Aᶜ] at h
  exact ⟨by have hh := (abs_lt.mp h.1).1; linarith only [hh,hSmall,hMin v],
    by have hh := (abs_lt.mp h.2).1; linarith only [hh,hSmall,hMin v],h.1,h.2⟩

/-- The concentration part of Lemma 3.21. The prescribed pairs are
split, all cluster counts are balanced within the stated error,
and the crossing degree at every vertex is at least `αm/3`. -/
theorem exists_balanced_pair_split_with_crossing_min {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pairing : (I × Bool) ≃ V) (X : J → Finset V)
    {α M D : ℝ} (hM : 0 < M) (hSize : (Fintype.card I:ℝ)/2 ≤ M)
    (hD : 0 ≤ D) (hDM : D ≤ 2*M) (hSmall : D ≤ α*(Fintype.card V:ℝ)/6)
    (hMin : ∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v)
    (hUnion : ((Fintype.card V:ℝ)+Fintype.card J)*(2*Real.exp (-(D^2/(4*M)))) < 1) :
    ∃ A : Finset V, A.card = Fintype.card I ∧ Aᶜ.card = Fintype.card I ∧
      (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
      (∀ j, |((X j ∩ A).card:ℝ)-(X j).card/2| < D ∧
        |((X j ∩ Aᶜ).card:ℝ)-(X j).card/2| < D) ∧
      (∀ v, α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G A v ∧
        α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G Aᶜ v) := by
  obtain ⟨A,hA,hB,hPair,hTest,hDegree⟩ := exists_balanced_pair_split_with_degree_counts
    G pairing X hM hSize hD hDM hSmall hMin hUnion
  exact ⟨A,hA,hB,hPair,hTest,fun v => ⟨(hDegree v).1,(hDegree v).2.1⟩⟩

/-- Choose a common cutoff before the graph and its pairing. For
a linear family of tests the two-sided Chernoff bound pays for all
cluster and vertex counts at once. -/
theorem exists_uniform_balanced_pair_split_with_degree_counts
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
      (G : SimpleGraph V) [DecidableRel G.Adj] (pairing : (I × Bool) ≃ V) (X : J → Finset V),
      N ≤ Fintype.card V → Fintype.card J ≤ Fintype.card V →
      (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
      ∃ A : Finset V, A.card = Fintype.card I ∧ Aᶜ.card = Fintype.card I ∧
        (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
        (∀ j, |((X j ∩ A).card:ℝ)-(X j).card/2| < ε*Fintype.card V ∧
          |((X j ∩ Aᶜ).card:ℝ)-(X j).card/2| < ε*Fintype.card V) ∧
        (∀ v, α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G A v ∧
          α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G Aᶜ v ∧
          |(PrunedCore.neighboursIn G A v:ℝ)-(G.degree v:ℝ)/2| < ε*Fintype.card V ∧
          |(PrunedCore.neighboursIn G Aᶜ v:ℝ)-(G.degree v:ℝ)/2| < ε*Fintype.card V) := by
  let δ := min ε (min (α/6) (1/2))
  have hδ : 0 < δ := lt_min hε (lt_min (div_pos hα (by norm_num)) (by norm_num))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδα : δ ≤ α/6 := (min_le_right _ _).trans (min_le_left _ _)
  have hδHalf : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⌈16/δ^4⌉₊+1,?_⟩
  intro V I J _ _ _ G _ pairing X hN hJ hMin
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hCut : 16/δ^4 < n := by
    have hh : (⌈16/δ^4⌉₊:ℝ) < n := by
      dsimp only [n]
      exact_mod_cast (show ⌈16/δ^4⌉₊ < Fintype.card V by omega)
    exact (Nat.le_ceil _).trans_lt hh
  have hJ' : (Fintype.card J:ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hJ
  have hPair : (Fintype.card I:ℝ)/2 = n/4 := by
    have h : Fintype.card V = Fintype.card I*2 := by
      rw [← Fintype.card_congr pairing,Fintype.card_prod]
      rfl
    dsimp only [n]
    rw [h,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hExp : 4*n < Real.exp (δ^2*n) := by
    have hSq : 4*n < (δ^2*n/2)^2 := by
      have h := (div_lt_iff₀ (by positivity : 0 < δ^4)).mp hCut
      have hh := mul_lt_mul_of_pos_right h hn
      nlinarith only [hh]
    have hx : δ^2*n/2 ≤ Real.exp (δ^2*n/2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hSq' := pow_le_pow_left₀ (by positivity : 0 ≤ δ^2*n/2) hx 2
    have hEq : (Real.exp (δ^2*n/2))^2 = Real.exp (δ^2*n) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [hEq] at hSq'
    exact hSq.trans_le hSq'
  have hExponent : (δ*n)^2/(4*(n/4)) = δ^2*n := by
    field_simp [ne_of_gt hn]
  have hUnion : (n+Fintype.card J)*(2*Real.exp (-((δ*n)^2/(4*(n/4))))) < 1 := by
    rw [hExponent,Real.exp_neg]
    have hNum : (n+Fintype.card J)*2 ≤ 4*n := by linarith only [hJ']
    rw [← mul_assoc,← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr (hNum.trans_lt hExp)
  obtain ⟨A,hA,hB,hSplit,hTests,hDegrees⟩ :=
    exists_balanced_pair_split_with_degree_counts G pairing X (M := n/4) (D := δ*n)
      (by positivity) hPair.le (by positivity)
      (by have h := mul_le_mul_of_nonneg_right hδHalf hn.le; linarith only [h])
      (by have h := mul_le_mul_of_nonneg_right hδα hn.le; linarith only [h])
      hMin hUnion
  have hRelax := mul_le_mul_of_nonneg_right hδε hn.le
  exact ⟨A,hA,hB,hSplit,fun j => ⟨(hTests j).1.trans_le hRelax,(hTests j).2.trans_le hRelax⟩,fun v =>
    ⟨(hDegrees v).1,(hDegrees v).2.1,(hDegrees v).2.2.1.trans_le hRelax,
      (hDegrees v).2.2.2.trans_le hRelax⟩⟩

/-- Choose a common cutoff before the graph and its pairing. For
a linear family of tests the two-sided Chernoff bound pays for all
cluster and vertex counts at once. -/
theorem exists_uniform_balanced_pair_split
    (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
      (G : SimpleGraph V) [DecidableRel G.Adj] (pairing : (I × Bool) ≃ V) (X : J → Finset V),
      N ≤ Fintype.card V → Fintype.card J ≤ Fintype.card V →
      (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
      ∃ A : Finset V, A.card = Fintype.card I ∧ Aᶜ.card = Fintype.card I ∧
        (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
        (∀ j, |((X j ∩ A).card:ℝ)-(X j).card/2| < ε*Fintype.card V ∧
          |((X j ∩ Aᶜ).card:ℝ)-(X j).card/2| < ε*Fintype.card V) ∧
        (∀ v, α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G A v ∧
          α*(Fintype.card V:ℝ)/3 ≤ PrunedCore.neighboursIn G Aᶜ v) := by
  obtain ⟨N,hCut⟩ := exists_uniform_balanced_pair_split_with_degree_counts α ε hα hε
  refine ⟨N,?_⟩
  intro V I J _ _ _ G _ pairing X hN hJ hMin
  obtain ⟨A,hA,hB,hPair,hTest,hDegrees⟩ := hCut G pairing X hN hJ hMin
  exact ⟨A,hA,hB,hPair,hTest,fun v => ⟨(hDegrees v).1,(hDegrees v).2.1⟩⟩


end OverfullWork.ChenShan
