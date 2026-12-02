module

public import OverfullWork.ChenShanPairedCut
public import OverfullWork.ChenShanOrdinaryReserveSampling
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

universe u

private theorem neighboursIn_sdiff_add_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (G R : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj]
    (hRG : R ≤ G) (S : Finset V) (v : V) :
    neighboursIn (G \ R) S v+neighboursIn R S v = neighboursIn G S v := by
  rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
  have hSub : S.filter (R.Adj v) ⊆ S.filter (G.Adj v) := by
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,hRG (mem_filter.mp hw).2⟩
  have hEq : S.filter ((G \ R).Adj v) = S.filter (G.Adj v) \ S.filter (R.Adj v) := by
    ext w
    simp only [mem_filter,mem_sdiff]
    change (w ∈ S ∧ G.Adj v w ∧ ¬ R.Adj v w) ↔
      (w ∈ S ∧ G.Adj v w) ∧ ¬(w ∈ S ∧ R.Adj v w)
    tauto
  rw [hEq,card_sdiff_add_card_eq_card hSub]

theorem ordinary_internal_piece_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    let Hin := G \ G.between (A : Set V) (Aᶜ : Finset V)
    Hin.degree v = neighboursIn G (if v ∈ A then A else Aᶜ) v := by
  intro Hin
  rw [neighboursIn_eq_filter_card,← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset,mem_filter]
  change (G.Adj v w ∧ ¬(G.Adj v w ∧ (v ∈ A ∧ w ∈ Aᶜ ∨ v ∈ Aᶜ ∧ w ∈ A))) ↔ _
  by_cases hv : v ∈ A <;> simp only [hv,ite_true,ite_false,mem_compl]
  all_goals tauto

set_option maxHeartbeats 500000 in
/-- The cut and ordinary reserve in the first step of Lemma 5.15.
The bipartite expansion margin is fixed before the reserve density
and the requested degree accuracy. -/
theorem exists_sampled_ordinary_internal_setup
    (α ν τ : ℝ) (hα : 0 < α) (hαOne : α ≤ 1)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτ : τ ≤ α/8) :
    ∃ η : ℝ, 0 < η ∧
      ∀ p σ δ : ℝ, 0 < p → p ≤ 1 → 0 < σ → σ ≤ τ → 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (Δ : ℝ) (m : ℕ),
        N ≤ Fintype.card V → Fintype.card V = 2*m →
        α*(Fintype.card V:ℝ) ≤ Δ →
        (∀ v, |(G.degree v:ℝ)-Δ| ≤ ε*Fintype.card V) → ExpandsInside G ν τ univ →
        ∃ (A : Finset V) (R : SimpleGraph V), A.card = m ∧ Aᶜ.card = m ∧ R ≤ G ∧
          ExpandsAcross G η (4*τ) A Aᶜ ∧ ExpandsAcross G η (4*τ) Aᶜ A ∧
          ExpandsInside R (p*min ν (α*σ/8)/4) σ univ ∧
          (∀ v, (p*α/2)*(Fintype.card V:ℝ) ≤ R.degree v) ∧
          (∀ v, |(R.degree v:ℝ)-p*Δ| ≤ δ*Fintype.card V) ∧
          (∀ v, |(neighboursIn R A v:ℝ)-p*Δ/2| ≤ δ*Fintype.card V ∧
            |(neighboursIn R Aᶜ v:ℝ)-p*Δ/2| ≤ δ*Fintype.card V) ∧
          let F := G \ R
          let Hin := F \ F.between (A : Set V) (Aᶜ : Finset V)
          ∀ v, |(Hin.degree v:ℝ)-(1-p)*Δ/2| ≤ δ*Fintype.card V := by
  obtain ⟨η,hη,hCut⟩ := exists_paired_robust_cut_with_degree_counts.{u,0} ν τ (α/2)
    hν hντ (hν.trans_le hντ) (by linarith only [hτ,hαOne]) (by positivity)
  refine ⟨η,hη,?_⟩
  intro p σ δ hp hpOne hσ hστ hδ
  let ε := min (δ/4) (min (α/2) (p*α/4))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεδ : ε ≤ δ/4 := min_le_left _ _
  have hεα : ε ≤ α/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεp : 2*ε ≤ p*α/2 := by
    have h : ε ≤ p*α/4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h]
  obtain ⟨Na,hA⟩ := hCut (δ/4) (by positivity)
  obtain ⟨Nr,hR⟩ := exists_sampled_ordinary_reserve_at_range_on_shores.{u}
    p ν τ σ α ε hp hpOne hν hντ hα hαOne hτ hσ hστ hε hεp
  refine ⟨ε,hε,max Na Nr,?_⟩
  intro V _ G _ Δ m hN hOrder hDense hNear hExpand
  let n := (Fintype.card V:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hMin (v : V) : (α/2)*n ≤ (G.degree v:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hεα hn
    linarith only [h,(abs_le.mp (hNear v)).1,hDense]
  let pairing : (Fin m × Bool) ≃ V := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hOrder,Nat.mul_comm])
  obtain ⟨A,hAcard,hBcard,_,hCutDeg,hAB,hBA⟩ :=
    hA G pairing ((le_max_left _ _).trans hN) hExpand hMin
  let shore (i : Bool) := if i then Aᶜ else A
  obtain ⟨R,hRG,hRob,hDegree,hMinR,hSample⟩ :=
    hR G Δ shore ((le_max_right _ _).trans hN) hDense hNear hExpand
  have hPay := mul_le_mul_of_nonneg_right hεδ hn
  have hLocal (v : V) (i : Bool) :
      |(neighboursIn G (shore i) v:ℝ)-Δ/2| ≤ (3*δ/8)*n := by
    have h : |(neighboursIn G (shore i) v:ℝ)-(G.degree v:ℝ)/2| < (δ/4)*n := by
      cases i
      · exact (hCutDeg v).2.2.1
      · exact (hCutDeg v).2.2.2
    have hEq : (neighboursIn G (shore i) v:ℝ)-Δ/2 =
        ((neighboursIn G (shore i) v:ℝ)-(G.degree v:ℝ)/2)+((G.degree v:ℝ)-Δ)/2 := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [h.le,hNear v,hPay]
  have hAfter (v : V) (i : Bool) (Q : SimpleGraph V) [DecidableRel Q.Adj] (q : ℝ)
      (hq : 0 ≤ q) (hqOne : q ≤ 1)
      (h : |(neighboursIn Q (shore i) v:ℝ)-q*(neighboursIn G (shore i) v:ℝ)| ≤ ε*n) :
      |(neighboursIn Q (shore i) v:ℝ)-q*Δ/2| ≤ δ*n := by
    have he : (neighboursIn Q (shore i) v:ℝ)-q*Δ/2 =
        ((neighboursIn Q (shore i) v:ℝ)-q*(neighboursIn G (shore i) v:ℝ))+
          q*((neighboursIn G (shore i) v:ℝ)-Δ/2) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hq]
    have hEnergy := mul_le_mul_of_nonneg_left (hLocal v i) hq
    have hCap := mul_le_mul_of_nonneg_right hqOne (show 0 ≤ (3*δ/8)*n by positivity)
    linarith only [h,hEnergy,hCap,hPay,mul_nonneg hδ.le hn]
  refine ⟨A,R,by simpa using hAcard,by simpa using hBcard,hRG,hAB,hBA,hRob,hMinR,?_,?_,?_⟩
  · intro v
    exact (hDegree v).trans (by linarith only [hPay,mul_nonneg hδ.le hn])
  · intro v
    exact ⟨hAfter v false R p hp.le hpOne (hSample v false),
      hAfter v true R p hp.le hpOne (hSample v true)⟩
  · intro F Hin v
    let i := !(decide (v ∈ A))
    have hEq : Hin.degree v = neighboursIn F (shore i) v := by
      have h := ordinary_internal_piece_degree F A v
      by_cases hv : v ∈ A
      · simpa [Hin,shore,i,hv,← ncard_neighborSet] using h
      · simpa [Hin,shore,i,hv,← ncard_neighborSet] using h
    rw [hEq]
    apply hAfter v i F (1-p) (by linarith only [hpOne]) (by linarith only [hp])
    have hCount : (neighboursIn F (shore i) v:ℝ)+(neighboursIn R (shore i) v:ℝ) =
        neighboursIn G (shore i) v := by exact_mod_cast neighboursIn_sdiff_add_of_le G R hRG (shore i) v
    have he : (neighboursIn F (shore i) v:ℝ)-(1-p)*(neighboursIn G (shore i) v:ℝ) =
        -((neighboursIn R (shore i) v:ℝ)-p*(neighboursIn G (shore i) v:ℝ)) := by
      linarith only [hCount]
    rw [he,abs_neg]
    exact hSample v i

/-- Choose the integer palette size in (5.16). The same choice
keeps a linear number of colors for the residual factorization. -/
theorem exists_ordinary_internal_palette_size {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k a : ℕ) (α p δ : ℝ)
    (hα : 0 < α) (hαOne : α ≤ 1) (hp : 0 ≤ p) (hpOne : p ≤ 1)
    (hδ : 0 < δ) (hδSmall : δ ≤ α/100) :
    let n := (Fintype.card V:ℝ)
    let t := (1-p)*k/2
    1 ≤ δ*n → α*n ≤ k → (a:ℝ) ≤ δ*n →
    (∀ v, |(G.degree v:ℝ)-t| ≤ δ*n) →
    ∃ h : ℕ, t ≤ h ∧ (h:ℝ) ≤ t+8*δ*n ∧ (h:ℝ) ≤ 3*(k:ℝ)/5 ∧
      (1+δ^2)*((G.maxDegree:ℝ)+1) ≤ (h:ℝ)-2*a ∧
      ∀ v, (h:ℝ) ≤ (G.degree v:ℝ)+9*δ*n := by
  intro n t hMass hk ha hDegree
  have hn : 0 < n := by
    by_contra! h
    linarith only [hMass,mul_nonpos_of_nonneg_of_nonpos hδ.le h]
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by
    dsimp [n] at hn
    exact_mod_cast hn)
  let x := t+5*δ*n+2
  let h := ⌈x⌉₊
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hLo : x ≤ (h:ℝ) := Nat.le_ceil _
  have hHi : (h:ℝ) < x+1 := Nat.ceil_lt_add_one (by dsimp [x]; positivity)
  have hNear : (h:ℝ) ≤ t+8*δ*n := by
    dsimp [x] at hHi
    linarith only [hHi,hMass]
  have hD : (h:ℝ) ≤ 3*(k:ℝ)/5 := by
    have hT : t ≤ (k:ℝ)/2 := by
      dsimp [t]
      nlinarith only [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) k)]
    have hdN := mul_le_mul_of_nonneg_right hδSmall hn.le
    linarith only [hT,hNear,hdN,hk,mul_pos hα hn]
  have hUpper : (G.maxDegree:ℝ) ≤ t+δ*n := by
    obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    linarith only [(abs_le.mp (hDegree v)).2]
  have hMax : (G.maxDegree:ℝ)+1 ≤ n := by
    dsimp [n]
    exact_mod_cast (Nat.succ_le_of_lt G.maxDegree_lt_card_verts)
  have hδOne : δ ≤ 1 := by linarith only [hδSmall,hαOne]
  have hSquare : δ^2 ≤ δ := by
    nlinarith only [mul_le_mul_of_nonneg_left hδOne hδ.le]
  have hSlack : δ^2*((G.maxDegree:ℝ)+1) ≤ δ*n :=
    (mul_le_mul_of_nonneg_left hMax (sq_nonneg δ)).trans (mul_le_mul_of_nonneg_right hSquare hn.le)
  dsimp [x] at hLo
  refine ⟨h,by linarith only [hLo,hMass],hNear,hD,?_,?_⟩
  · nlinarith only [hUpper,hSlack,hLo,ha,hMass]
  · intro v
    linarith only [(abs_le.mp (hDegree v)).1,hNear]

end OverfullWork.ChenShan
