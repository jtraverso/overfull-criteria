module

public import OverfullWork.ChenShanPairedCutExpansionScales
public import OverfullWork.ChenShanPairedCutSampling

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

private theorem reduced_target_count
    (R : SimpleGraph I) [DecidableRel R.Adj] (P : Finset I) (γ τ : ℝ)
    (hτ : τ ≤ 1/8)
    (hRange : 2*τ*(Fintype.card I:ℝ)+1 ≤ (1-2*τ)*(Fintype.card I:ℝ))
    (hP : 2*τ*(Fintype.card I:ℝ) ≤ P.card)
    (hRobust : ExpandsInside R γ (2*τ) univ) :
    let T := robustNeighbourhoodIn R γ univ P
    (P.card:ℝ)+γ*Fintype.card I ≤ T.card ∨
      (1-2*τ+γ)*(Fintype.card I:ℝ)-1 ≤ T.card := by
  intro T
  let hi := (1-2*τ)*(Fintype.card I:ℝ)
  by_cases hUpper : (P.card:ℝ) ≤ hi
  · have h := hRobust P (subset_univ _) (by simpa only [card_univ] using hP)
      (by simpa only [card_univ] using hUpper)
    exact Or.inl (by simpa only [card_univ] using h)
  have hiPos : 0 ≤ hi := mul_nonneg (by linarith only [hτ]) (Nat.cast_nonneg _)
  have hFloor : (⌊hi⌋₊:ℝ) ≤ hi := Nat.floor_le hiPos
  have hLe : ⌊hi⌋₊ ≤ P.card := Nat.floor_le_of_le (lt_of_not_ge hUpper).le
  obtain ⟨P',hSub,hCard⟩ := exists_subset_card_eq hLe
  have hLower : 2*τ*(Fintype.card I:ℝ) ≤ P'.card := by
    have h := Nat.lt_floor_add_one hi
    rw [hCard]
    dsimp only [hi] at h
    linarith only [h,hRange]
  have hGrow := hRobust P' (subset_univ _) (by simpa only [card_univ] using hLower)
    (by simpa only [card_univ,hCard] using hFloor)
  have hMono : robustNeighbourhoodIn R γ univ P' ⊆ T := by
    intro v hv
    obtain ⟨hvU,hvD⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvU,hvD.trans (by exact_mod_cast neighboursIn_mono R hSub v)⟩
  have hh : ((robustNeighbourhoodIn R γ univ P').card:ℝ) ≤ T.card := by exact_mod_cast card_le_card hMono
  simp only [card_univ,hCard] at hGrow
  have h := Nat.lt_floor_add_one hi
  dsimp only [hi] at h
  exact Or.inr (by linarith only [hh,hGrow,h])

private theorem source_cluster_mass
    (cluster : I → Finset V) (hDis : Pairwise fun i j => Disjoint (cluster i) (cluster j))
    (S A : Finset V) (hSA : S ⊆ A) (w : ℕ) (γ ε : ℝ)
    (hγ : 0 ≤ γ) (hCover : ((univ.biUnion cluster)ᶜ.card:ℝ) ≤ ε*Fintype.card V)
    (hBalance : ∀ i, ((A ∩ cluster i).card:ℝ) ≤ (1/2+ε)*w) :
    let P := univ.filter (fun i => γ*(w:ℝ)/20 ≤ ((S ∩ cluster i).card:ℝ))
    (S.card:ℝ) ≤ (1/2+ε)*w*P.card+(γ/20)*w*Fintype.card I+ε*Fintype.card V := by
  intro P
  let U := univ.biUnion cluster
  have hInter : S ∩ U = univ.biUnion (fun i => S ∩ cluster i) := by
    ext x
    simp only [mem_inter,mem_biUnion,mem_univ,true_and,U]
    constructor
    · rintro ⟨hx,i,hi⟩
      exact ⟨i,hx,hi⟩
    · rintro ⟨i,hx,hi⟩
      exact ⟨hx,i,hi⟩
  have hDis' : ((univ : Finset I) : Set I).PairwiseDisjoint (fun i => S ∩ cluster i) := by
    intro i _ j _ hij
    exact (hDis hij).mono inter_subset_right inter_subset_right
  have hEquation : (S.card:ℝ) = (∑ i : I, ((S ∩ cluster i).card:ℝ)) + ((S \ U).card:ℝ) := by
    have h := card_inter_add_card_sdiff S U
    rw [hInter,card_biUnion hDis'] at h
    exact_mod_cast h.symm
  have hOut : ((S \ U).card:ℝ) ≤ ε*Fintype.card V := by
    refine (show ((S \ U).card:ℝ) ≤ Uᶜ.card from ?_).trans hCover
    exact_mod_cast card_le_card (fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2)
  have hP : (∑ i ∈ P, ((S ∩ cluster i).card:ℝ)) ≤ (1/2+ε)*w*P.card := by
    calc
      _ ≤ ∑ _ ∈ P, (1/2+ε)*(w:ℝ) := by
        apply sum_le_sum
        intro i _
        have h : ((S ∩ cluster i).card:ℝ) ≤ (A ∩ cluster i).card := by
          exact_mod_cast card_le_card (show S ∩ cluster i ⊆ A ∩ cluster i from
            fun _ hx => mem_inter.mpr ⟨hSA (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
        exact h.trans (hBalance i)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hOther : (∑ i ∈ Pᶜ, ((S ∩ cluster i).card:ℝ)) ≤ (γ/20)*w*Fintype.card I := by
    calc
      _ ≤ ∑ _ ∈ Pᶜ, γ*(w:ℝ)/20 := by
        apply sum_le_sum
        intro i hi
        exact le_of_lt (lt_of_not_ge (fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hCard : (Pᶜ.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ Pᶜ
        have h := mul_le_mul_of_nonneg_left hCard (by positivity : 0 ≤ γ*(w:ℝ)/20)
        linarith only [h]
  rw [← sum_add_sum_compl P (fun i => ((S ∩ cluster i).card:ℝ))] at hEquation
  linarith only [hEquation,hOut,hP,hOther]

set_option maxHeartbeats 850000 in
/-- Lift ordinary expansion of the reduced graph to a balanced
cut that splits prescribed pairs. The hypotheses about the cut
are just the cluster balances obtained by paired sampling.
The target normalization here uses the total order, so the
parameter is half of the shore-normalized value in Lemma 3.21. -/
theorem paired_cut_expands_of_reduced_graph
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : SimpleGraph I) [DecidableRel R.Adj]
    (cluster : I → Finset V) (hDis : Pairwise fun i j => Disjoint (cluster i) (cluster j))
    (A : Finset V) (w : ℕ) {γ τ ε d : ℝ}
    (hγ : 0 < γ) (hγτ : γ ≤ τ) (hτ : τ ≤ 1/8)
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ/1000) (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (hw : 0 < w) (hCell : (w:ℝ) ≤ γ*(Fintype.card V:ℝ)/100)
    (hSize : ∀ i, (cluster i).card = w)
    (hCover : ((univ.biUnion cluster)ᶜ.card:ℝ) ≤ ε*Fintype.card V)
    (hBalanced : (A.card:ℝ) = (Fintype.card V:ℝ)/2)
    (hLower : ∀ i, (1/2-ε)*w ≤ ((Aᶜ ∩ cluster i).card:ℝ))
    (hUpper : ∀ i, ((A ∩ cluster i).card:ℝ) ≤ (1/2+ε)*w)
    (hRange : 2*τ*(Fintype.card I:ℝ)+1 ≤ (1-2*τ)*(Fintype.card I:ℝ))
    (hRobust : ExpandsInside R γ (2*τ) univ)
    (hDense : ∀ i j, R.Adj i j → ∀ X ⊆ cluster i, ∀ Y ⊆ cluster j,
      γ*(w:ℝ)/20 ≤ X.card → γ*(w:ℝ)/20 ≤ Y.card →
      d*(X.card:ℝ)*(Y.card:ℝ) ≤ (incidences G X Y:ℝ)) :
    ExpandsAcross G (d*γ^2/200) (4*τ) A Aᶜ := by
  intro S hSA hTest hTestUpper
  let m := (Fintype.card V:ℝ)
  let t := (Fintype.card I:ℝ)
  let P := univ.filter (fun i => γ*(w:ℝ)/20 ≤ ((S ∩ cluster i).card:ℝ))
  let T := robustNeighbourhoodIn R γ univ P
  let q := (d*γ^2/200)*m
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hεHalf : ε ≤ 1/2 := by linarith only [hεγ,hγτ,hτ]
  have hUnion : ((univ.biUnion cluster).card:ℝ) = (w:ℝ)*t := by
    rw [card_biUnion (fun i _ j _ hij => hDis hij)]
    simp only [hSize,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.cast_mul,t]
    exact mul_comm _ _
  have hCover₁ : (w:ℝ)*t ≤ m := by
    rw [← hUnion]
    dsimp only [m]
    exact_mod_cast card_le_univ (univ.biUnion cluster)
  have hCover₂ : (1-ε)*m ≤ (w:ℝ)*t := by
    have h := card_compl_add_card (univ.biUnion cluster)
    have hh : (((univ.biUnion cluster)ᶜ.card:ℝ)) + ((univ.biUnion cluster).card:ℝ) = m := by
      dsimp only [m]
      exact_mod_cast h
    rw [hUnion] at hh
    linarith only [hh,hCover]
  have hTest' : 2*τ*m ≤ (S.card:ℝ) := by rw [hBalanced] at hTest; nlinarith only [hTest]
  have hUp' : (S.card:ℝ) ≤ (1-4*τ)*m/2 := by rw [hBalanced] at hTestUpper; nlinarith only [hTestUpper]
  have hMass := source_cluster_mass cluster hDis S A hSA w γ ε hγ.le hCover hUpper
  have hPCard : (P.card:ℝ) ≤ t := by
    dsimp only [t]
    exact_mod_cast card_le_univ P
  obtain ⟨hSource,hPLower⟩ := paired_cut_source_cluster_count hγ hγτ hε hεγ hεHalf
    hm ht hwR hPCard hCover₂ hCover₁ hTest' hMass
  have hTC : (T.card:ℝ) ≤ t := by
    dsimp only [t]
    exact_mod_cast card_le_univ T
  have hTarget := paired_cut_target_cluster_surplus hγ hγτ hτ hε hεγ hεHalf hm hwR.le hTC
    hCover₂ hCover₁ hCell hSource hUp' (reduced_target_count R P γ τ hτ hRange hPLower hRobust)
  have hTargetMass : (1/2-ε)*(w:ℝ)*T.card ≤ ((T.biUnion (fun i => Aᶜ ∩ cluster i)).card:ℝ) := by
    rw [card_biUnion (fun i _ j _ hij => (hDis hij).mono inter_subset_right inter_subset_right),Nat.cast_sum]
    calc
      _ = ∑ _i ∈ T, (1/2-ε)*(w:ℝ) := by simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum (fun i _ => hLower i)
  have hLocal (j : I) (hj : j ∈ T) :
      (((cluster j).filter (fun v => (neighboursIn G S v:ℝ) < q)).card:ℝ) ≤ γ*(w:ℝ)/20 := by
    let N := P.filter (fun i => R.Adj j i)
    have hN : γ*t ≤ (N.card:ℝ) := by
      have h := (mem_filter.mp hj).2
      rwa [card_univ,neighboursIn_eq_filter_card] at h
    have hW : m/2 ≤ (w:ℝ)*t := by
      have h := mul_le_mul_of_nonneg_right hεHalf hm
      nlinarith only [h,hCover₂]
    have hThreshold : q ≤ d*(γ*(w:ℝ)/20)*(N.card:ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ d*(γ*(w:ℝ)/20))
      have h₂ := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ d*γ^2/20)
      have h₃ := mul_nonneg (show 0 ≤ d*γ^2 by positivity) hm
      dsimp only [q]
      nlinarith only [h₁,h₂,h₃]
    let b := ⌈γ*(w:ℝ)/20⌉₊
    have hb : 0 < b := by
      have hh : (0:ℝ) < γ*(w:ℝ)/20 := by positivity
      exact Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using hh)
    have hSmall := paired_cut_cluster_bad_degree_bound G cluster hDis S j N b hb d _ q hd
      (by positivity) (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
      (fun i hi Z hZ hQ => hDense i j (mem_filter.mp hi).2.symm _ inter_subset_right Z hZ
        ((mem_filter.mp (mem_filter.mp hi).1).2) ((Nat.le_ceil _).trans (by exact_mod_cast hQ))) hThreshold
    exact (Nat.lt_ceil.mp hSmall).le
  have hLoss := mul_le_mul_of_nonneg_right hTC (by positivity : 0 ≤ γ*(w:ℝ)/20)
  have hLoss' := mul_le_mul_of_nonneg_left hCover₁ (by positivity : 0 ≤ γ/20)
  have hq : q ≤ γ*m/100 := by
    have hγ₁ : γ ≤ 1 := by linarith only [hγτ,hτ]
    have hγd := mul_le_mul_of_nonneg_right hdOne (sq_nonneg γ)
    have hγcube := mul_le_mul_of_nonneg_left hγ₁ hγ.le
    have hh := mul_le_mul_of_nonneg_right (show d*γ^2 ≤ γ by nlinarith only [hγd,hγcube]) hm
    dsimp only [q]
    nlinarith only [hh,mul_nonneg hγ.le hm]
  have hSurplus : (S.card:ℝ)+q+(T.card:ℝ)*(γ*(w:ℝ)/20) ≤
      ((T.biUnion (fun i => Aᶜ ∩ cluster i)).card:ℝ) := by
    have h := hTarget.trans hTargetMass
    nlinarith only [h,hLoss,hLoss',hq,mul_nonneg hγ.le hm]
  have hResult := paired_cut_target_surplus G cluster S Aᶜ T _ q q hSurplus hLocal
  have hAB : A ∪ Aᶜ = univ := by ext v; simp
  have hN : ((robustNeighbourhoodIn G (d*γ^2/200) (A ∪ Aᶜ) S) ∩ Aᶜ) =
      Aᶜ.filter (fun v => q ≤ (neighboursIn G S v:ℝ)) := by
    ext v
    rw [mem_inter,robustNeighbourhoodIn,Finset.mem_filter,Finset.mem_filter,hAB,card_univ]
    rw [show v ∈ (univ : Finset V) ↔ True from iff_true_intro (mem_univ v), true_and]
    exact and_comm
  rw [hN,hAB,card_univ]
  exact hResult

/-- Given the ordinary regularity clusters and their robust reduced
graph, the paired cut of Lemma 3.21 is robust in both directions.
The common vertex cutoff depends on the fixed upper bound on the
number of clusters. -/
theorem exists_paired_robust_cut_from_regular_clusters_with_degree_counts
    (α γ τ ε d δ : ℝ) (TMax : ℕ) (hδ : 0 < δ)
    (hα : 0 < α) (hγ : 0 < γ) (hγτ : γ ≤ τ) (hτ : τ ≤ 1/8)
    (hε : 0 < ε) (hεγ : ε ≤ γ/1000) (hd : 0 < d) (hdOne : d ≤ 1) (hMax : 0 < TMax) :
    ∃ N : ℕ, ∀ {V I P : Type*} [Fintype V] [Fintype I] [Fintype P]
      (G : SimpleGraph V) [DecidableRel G.Adj] (R : SimpleGraph I) [DecidableRel R.Adj]
      (pairing : (P × Bool) ≃ V) (cluster : I → Finset V) (w : ℕ),
      N ≤ Fintype.card V → max 2 ⌈100/γ⌉₊ ≤ Fintype.card I → Fintype.card I ≤ TMax →
      0 < w → (∀ i, (cluster i).card = w) →
      (Pairwise fun i j => Disjoint (cluster i) (cluster j)) →
      ((univ.biUnion cluster)ᶜ.card:ℝ) ≤ ε*Fintype.card V →
      (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
      ExpandsInside R γ (2*τ) univ →
      (∀ i j, R.Adj i j → ∀ X ⊆ cluster i, ∀ Y ⊆ cluster j,
        γ*(w:ℝ)/20 ≤ X.card → γ*(w:ℝ)/20 ≤ Y.card →
        d*(X.card:ℝ)*(Y.card:ℝ) ≤ (incidences G X Y:ℝ)) →
      ∃ A : Finset V, A.card = Fintype.card P ∧ Aᶜ.card = Fintype.card P ∧
        (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
        (∀ v, α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G A v ∧
          α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G Aᶜ v ∧
          |(neighboursIn G A v:ℝ)-(G.degree v:ℝ)/2| < δ*Fintype.card V ∧
          |(neighboursIn G Aᶜ v:ℝ)-(G.degree v:ℝ)/2| < δ*Fintype.card V) ∧
        ExpandsAcross G (d*γ^2/200) (4*τ) A Aᶜ ∧
        ExpandsAcross G (d*γ^2/200) (4*τ) Aᶜ A := by
  let ζ := min δ (ε/(2*(TMax:ℝ)))
  have hζ : 0 < ζ := lt_min hδ (by positivity)
  obtain ⟨N,hRandom⟩ := exists_uniform_balanced_pair_split_with_degree_counts α ζ hα hζ
  refine ⟨N,?_⟩
  intro V I P _ _ _ G _ R _ pairing cluster w hn htLow htHigh hw hSize hDis hCover hMin hRobust hDense
  let m := (Fintype.card V:ℝ)
  let t := (Fintype.card I:ℝ)
  have hU : (univ.biUnion cluster).card = Fintype.card I*w := by
    rw [card_biUnion (fun i _ j _ hij => hDis hij)]
    simp [hSize]
  have hTV : Fintype.card I ≤ Fintype.card V := by
    have h := card_le_univ (univ.biUnion cluster)
    rw [hU] at h
    exact (Nat.le_mul_of_pos_right _ hw).trans h
  have hWt : (w:ℝ)*t ≤ m := by
    have h := card_le_univ (univ.biUnion cluster)
    rw [hU,Nat.mul_comm] at h
    dsimp only [m,t]
    exact_mod_cast h
  have hHalf : m/2 ≤ (w:ℝ)*t := by
    have h := card_compl_add_card (univ.biUnion cluster)
    rw [hU,Nat.mul_comm] at h
    have hh : ((univ.biUnion cluster)ᶜ.card:ℝ)+(w:ℝ)*t = m := by
      dsimp only [m,t]
      exact_mod_cast h
    have hεHalf : ε ≤ 1/2 := by linarith only [hεγ,hγτ,hτ]
    have hE := mul_le_mul_of_nonneg_right hεHalf (show 0 ≤ m from Nat.cast_nonneg _)
    nlinarith only [hh,hCover,hE]
  have hTM : t ≤ (TMax:ℝ) := by dsimp only [t]; exact_mod_cast htHigh
  have hζm : ζ*m ≤ ε*(w:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hTM (show (0:ℝ) ≤ w from Nat.cast_nonneg _)
    have hh : m ≤ 2*(TMax:ℝ)*(w:ℝ) := by nlinarith only [hHalf,h]
    have hζ' := mul_le_mul_of_nonneg_right (min_le_right δ (ε/(2*(TMax:ℝ))))
      (show 0 ≤ m from Nat.cast_nonneg _)
    refine hζ'.trans ?_
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(TMax:ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hh hε.le]
  have hCell : (w:ℝ) ≤ γ*m/100 := by
    have hCeil : (⌈100/γ⌉₊:ℝ) ≤ t := by
      dsimp only [t]
      exact_mod_cast (le_max_right 2 ⌈100/γ⌉₊).trans htLow
    have htγ : 100 ≤ t*γ := (div_le_iff₀ hγ).mp ((Nat.le_ceil _).trans hCeil)
    have h := mul_le_mul_of_nonneg_right htγ (show (0:ℝ) ≤ w from Nat.cast_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hWt hγ.le
    nlinarith only [h,hh]
  have hRange : 2*τ*t+1 ≤ (1-2*τ)*t := by
    have ht₂ : (2:ℝ) ≤ t := by dsimp only [t]; exact_mod_cast (le_max_left 2 ⌈100/γ⌉₊).trans htLow
    have hh := mul_le_mul_of_nonneg_right hτ (show 0 ≤ t from Nat.cast_nonneg _)
    nlinarith only [ht₂,hh]
  have hnPair : m = 2*Fintype.card P := by
    dsimp only [m]
    rw [← Fintype.card_congr pairing,Fintype.card_prod]
    push_cast
    norm_num [mul_comm]
  obtain ⟨A,hA,hB,hPair,hTest,hDeg⟩ := hRandom G pairing cluster hn hTV hMin
  have hA' : (A.card:ℝ) = m/2 := by rw [hA,hnPair]; ring
  have hB' : (Aᶜ.card:ℝ) = m/2 := by rw [hB,hnPair]; ring
  have hBounds (i : I) :
      (1/2-ε)*(w:ℝ) ≤ ((A ∩ cluster i).card:ℝ) ∧
      ((A ∩ cluster i).card:ℝ) ≤ (1/2+ε)*(w:ℝ) ∧
      (1/2-ε)*(w:ℝ) ≤ ((Aᶜ ∩ cluster i).card:ℝ) ∧
      ((Aᶜ ∩ cluster i).card:ℝ) ≤ (1/2+ε)*(w:ℝ) := by
    have h := hTest i
    rw [hSize i,inter_comm (cluster i) A,inter_comm (cluster i) Aᶜ] at h
    have ha := abs_lt.mp h.1
    have hb := abs_lt.mp h.2
    exact ⟨by nlinarith only [ha.1,hζm],by nlinarith only [ha.2,hζm],
      by nlinarith only [hb.1,hζm],by nlinarith only [hb.2,hζm]⟩
  have hζδ := mul_le_mul_of_nonneg_right (min_le_left δ (ε/(2*(TMax:ℝ))))
    (show 0 ≤ m from Nat.cast_nonneg _)
  refine ⟨A,hA,hB,hPair,fun v => ⟨(hDeg v).1,(hDeg v).2.1,
    (hDeg v).2.2.1.trans_le hζδ,(hDeg v).2.2.2.trans_le hζδ⟩,?_,?_⟩
  · exact paired_cut_expands_of_reduced_graph G R cluster hDis A w hγ hγτ hτ hε.le hεγ
      hd.le hdOne hw hCell hSize hCover hA' (fun i => (hBounds i).2.2.1)
      (fun i => (hBounds i).2.1) hRange hRobust hDense
  · have hLow (i : I) : (1/2-ε)*(w:ℝ) ≤ ((Aᶜᶜ ∩ cluster i).card:ℝ) := by
      simpa only [compl_compl] using (hBounds i).1
    have h := paired_cut_expands_of_reduced_graph G R cluster hDis Aᶜ w hγ hγτ hτ hε.le hεγ
      hd.le hdOne hw hCell hSize hCover hB' hLow (fun i => (hBounds i).2.2.2) hRange hRobust hDense
    simpa only [compl_compl] using h

theorem exists_paired_robust_cut_from_regular_clusters
    (α γ τ ε d : ℝ) (TMax : ℕ)
    (hα : 0 < α) (hγ : 0 < γ) (hγτ : γ ≤ τ) (hτ : τ ≤ 1/8)
    (hε : 0 < ε) (hεγ : ε ≤ γ/1000) (hd : 0 < d) (hdOne : d ≤ 1) (hMax : 0 < TMax) :
    ∃ N : ℕ, ∀ {V I P : Type*} [Fintype V] [Fintype I] [Fintype P]
      (G : SimpleGraph V) [DecidableRel G.Adj] (R : SimpleGraph I) [DecidableRel R.Adj]
      (pairing : (P × Bool) ≃ V) (cluster : I → Finset V) (w : ℕ),
      N ≤ Fintype.card V → max 2 ⌈100/γ⌉₊ ≤ Fintype.card I → Fintype.card I ≤ TMax →
      0 < w → (∀ i, (cluster i).card = w) →
      (Pairwise fun i j => Disjoint (cluster i) (cluster j)) →
      ((univ.biUnion cluster)ᶜ.card:ℝ) ≤ ε*Fintype.card V →
      (∀ v, α*(Fintype.card V:ℝ) ≤ G.degree v) →
      ExpandsInside R γ (2*τ) univ →
      (∀ i j, R.Adj i j → ∀ X ⊆ cluster i, ∀ Y ⊆ cluster j,
        γ*(w:ℝ)/20 ≤ X.card → γ*(w:ℝ)/20 ≤ Y.card →
        d*(X.card:ℝ)*(Y.card:ℝ) ≤ (incidences G X Y:ℝ)) →
      ∃ A : Finset V, A.card = Fintype.card P ∧ Aᶜ.card = Fintype.card P ∧
        (∀ i, pairing (i,false) ∈ A ↔ pairing (i,true) ∈ Aᶜ) ∧
        (∀ v, α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G A v ∧
          α*(Fintype.card V:ℝ)/3 ≤ neighboursIn G Aᶜ v) ∧
        ExpandsAcross G (d*γ^2/200) (4*τ) A Aᶜ ∧
        ExpandsAcross G (d*γ^2/200) (4*τ) Aᶜ A := by
  obtain ⟨N,hCut⟩ := exists_paired_robust_cut_from_regular_clusters_with_degree_counts
    α γ τ ε d 1 TMax (by norm_num) hα hγ hγτ hτ hε hεγ hd hdOne hMax
  refine ⟨N,?_⟩
  intro V I P _ _ _ G _ R _ pairing cluster w hn htLow htHigh hw hSize hDis hCover hMin hRob hDense
  obtain ⟨A,hA,hB,hPair,hDeg,hAB,hBA⟩ :=
    hCut G R pairing cluster w hn htLow htHigh hw hSize hDis hCover hMin hRob hDense
  exact ⟨A,hA,hB,hPair,fun v => ⟨(hDeg v).1,(hDeg v).2.1⟩,hAB,hBA⟩


end OverfullWork.ChenShan
