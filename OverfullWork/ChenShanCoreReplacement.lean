module

public import OverfullWork.ChenShanCoreReplacementPreservation
public import OverfullWork.ChenShanCycleRealization
public import OverfullWork.ChenShanOrdinaryReserveDeletion

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore OddCutDeficit RobustExpansion
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [DecidableEq W] in
private theorem replacement_degree_le_of_le (F G : SimpleGraph W) [DecidableRel F.Adj]
    [DecidableRel G.Adj] (h : F ≤ G) (v : W) : F.degree v ≤ G.degree v := by
  apply card_le_card
  intro w hw
  exact (G.mem_neighborFinset _ _).mpr (h ((F.mem_neighborFinset _ _).mp hw))

set_option maxHeartbeats 650000 in
/-- Delete all exterior edges from a regular robust graph on the
core and compare the resulting graph with the original host. -/
theorem replacement_core_of_regular_expander
    (E : SimpleGraph V) [DecidableRel E.Adj] (e : W ↪ V)
    (H R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj]
    (m k a : ℕ) (μ τ : ℝ) (hk : 0 < k) (ha : a+1 ≤ k)
    (hμ : 0 < μ) (hτ : τ ≤ 1/2)
    (hOrder : Fintype.card W = 2*m) (hHMin : ∀ w, k-a ≤ H.degree w)
    (hHMax : ∀ w, H.degree w ≤ k)
    (hMargin : a+1 ≤ m) (hRange : τ*(Fintype.card W:ℝ) ≤ (k:ℝ)/10)
    (hError : 2*(a:ℝ)+1 ≤ (k:ℝ)/5)
    (hLarge : (k:ℝ) < (μ*(Fintype.card W:ℝ))^2)
    (hLoss : (a:ℝ) ≤ μ*(Fintype.card W:ℝ))
    (hReg : ∀ w, R.degree w = k-a-1) (hRob : ExpandsInside R (2*μ) τ univ)
    (hEH : Disjoint E (H.map e)) (hE : ∀ v, E.degree v ≤ k)
    (hECore : ∀ w, E.degree (e w) ≤ a)
    (hNo : ∀ S : Finset V, internalEdges (E ⊔ H.map e) S ≤ k*(S.card/2)) :
    ∃ Q : SimpleGraph W, ∃ _ : DecidableRel Q.Adj, Disjoint E (Q.map e) ∧
      (∀ w, k-2*a-1 ≤ Q.degree w) ∧ ExpandsInside Q μ τ univ ∧
      (∀ v, (E ⊔ Q.map e).degree v ≤ k) ∧
      ∀ S : Finset V, internalEdges (E ⊔ Q.map e) S ≤ k*(S.card/2) := by
  let F := E.comap e
  let Q := R \ F
  have hQR : Q ≤ R := sdiff_le
  have hF (w : W) : F.degree w ≤ a := by
    have h := card_le_card (show (F.neighborFinset w).map e ⊆ E.neighborFinset (e w) by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact (E.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp hx))
    rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
    exact h.trans (hECore w)
  have hDel (w : W) : (R \ Q).degree w ≤ a := by
    apply (replacement_degree_le_of_le (R \ Q) F ?_ w).trans (hF w)
    intro x y h
    by_contra hn
    exact h.2 ⟨h.1,hn⟩
  have hMin (w : W) : (k:ℝ)-2*a-1 ≤ (Q.degree w:ℝ) := by
    have h : R.degree w ≤ Q.degree w+(R \ Q).degree w := by
      have h := ordinary_neighbour_loss_of_sdiff R Q univ w
      rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card] at h
      have hR : univ.filter (R.Adj w) = R.neighborFinset w := by ext x; simp
      have hQ : univ.filter (Q.Adj w) = Q.neighborFinset w := by ext x; simp
      simpa only [hR,hQ,card_neighborFinset_eq_degree] using h
    have hd := hDel w
    rw [hReg w] at h
    exact_mod_cast (show (k:ℤ)-2*a-1 ≤ (Q.degree w:ℤ) by omega)
  have hQExpand : ExpandsInside Q μ τ univ := by
    intro S hS hLo hHi
    have hSub : robustNeighbourhoodIn R (2*μ) univ S ⊆ robustNeighbourhoodIn Q μ univ S := by
      intro w hw
      obtain ⟨hwU,hwN⟩ := mem_filter.mp hw
      have hD : ((R \ Q).degree w:ℝ) ≤ a := by exact_mod_cast hDel w
      have hC : (neighboursIn R S w:ℝ) ≤ (neighboursIn Q S w:ℝ)+(R \ Q).degree w := by
        exact_mod_cast ordinary_neighbour_loss_of_sdiff R Q S w
      apply mem_filter.mpr
      refine ⟨hwU,?_⟩
      rw [card_univ] at hwN ⊢
      linarith only [hwN,hC,hLoss,hD]
    have hCard : ((robustNeighbourhoodIn R (2*μ) univ S).card:ℝ) ≤
        (robustNeighbourhoodIn Q μ univ S).card := by exact_mod_cast card_le_card hSub
    have h := hRob S hS hLo hHi
    rw [card_univ] at h ⊢
    linarith only [h,hCard,mul_nonneg hμ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card W))]
  have hDis : Disjoint E (Q.map e) := by
    apply SimpleGraph.disjoint_left.mpr
    intro v w hE hQ
    obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj e Q v w).mp hQ
    exact hxy.2 hE
  have hCap (v : V) : (E ⊔ Q.map e).degree v ≤ k := by
    have hUnion : (E ⊔ Q.map e).degree v ≤ E.degree v+(Q.map e).degree v := by
      simp only [← card_neighborFinset_eq_degree,neighborFinset_sup]
      exact card_union_le _ _
    by_cases hCore : v ∈ Set.range e
    · obtain ⟨w,rfl⟩ := hCore
      rw [Q.degree_map_apply e w] at hUnion
      have h₁ := hECore w
      have h₂ := replacement_degree_le_of_le Q R hQR w
      rw [hReg w] at h₂
      omega
    · have hZero : (Q.map e).degree v = 0 := by
        by_contra! h
        obtain ⟨w,hw⟩ := ((Q.map e).degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero h)
        obtain ⟨x,_,_,hx,_⟩ := (SimpleGraph.map_adj e Q v w).mp hw
        exact hCore ⟨x,hx⟩
      simpa only [hZero,Nat.add_zero] using hUnion.trans (by rw [hZero,Nat.add_zero]; exact hE v)
  refine ⟨Q,inferInstance,hDis,fun w => ?_,hQExpand,hCap,?_⟩
  · have h := hMin w
    exact_mod_cast (show (k-2*a-1 : ℕ) ≤ Q.degree w by
      by_cases h' : 2*a+1 ≤ k
      · have hc : ((k-2*a-1:ℕ):ℝ) = (k:ℝ)-2*a-1 := by
          rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        exact_mod_cast (hc.trans_le h)
      · omega)
  · exact replacement_preserves_no_overfull E e H R Q m (k-a-1) k a μ τ
      hOrder hReg (fun w => by have h := hHMin w; omega) hHMax (by omega) hQR hμ hk hτ
      hRange hError hLarge hMin hQExpand hEH hDis hCap hNo

/-- Lemma 4.1. Replace the high-degree core by an ordinary robust
expander while retaining the exterior and all overfull-set bounds. -/
theorem exists_ordinary_core_replacement (β τ : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hτβ : τ ≤ β/10) (hτHalf : τ ≤ 1/2) :
    ∃ (μ ξ : ℝ) (N₀ : ℕ), 0 < μ ∧ 0 < ξ ∧
      ∀ {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (E : SimpleGraph V) [DecidableRel E.Adj] (e : W ↪ V)
        (H : SimpleGraph W) [DecidableRel H.Adj] (m k a : ℕ),
        let n := Fintype.card V
        N₀ ≤ n → β*(n:ℝ) ≤ k → β*(n:ℝ) ≤ m →
        Fintype.card W = 2*m → (a:ℝ)+1 ≤ ξ*n →
        (∀ w, k-a ≤ H.degree w) → (∀ w, H.degree w ≤ k) →
        Disjoint E (H.map e) → (∀ v, E.degree v ≤ k) → (∀ w, E.degree (e w) ≤ a) →
        (∀ S : Finset V, internalEdges (E ⊔ H.map e) S ≤ k*(S.card/2)) →
        ∃ Q : SimpleGraph W, ∃ _ : DecidableRel Q.Adj, Disjoint E (Q.map e) ∧
          (∀ w, k-2*a-1 ≤ Q.degree w) ∧ ExpandsInside Q μ τ univ ∧
          (∀ v, (E ⊔ Q.map e).degree v ≤ k) ∧
          ∀ S : Finset V, internalEdges (E ⊔ Q.map e) S ≤ k*(S.card/2) := by
  obtain ⟨ν,hν,N,hBuild⟩ := exists_robust_graph_with_prescribed_degrees
    (β/2) τ (by positivity) hτ
  let μ := ν/2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let ξ := min (β/20) (min (2*μ*β) 1)
  have hξ : 0 < ξ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hξβ : ξ ≤ β/20 := min_le_left _ _
  have hξμ : ξ ≤ 2*μ*β := (min_le_right _ _).trans (min_le_left _ _)
  have hξOne : ξ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let N₀ := max 1 (max ⌈(N:ℝ)/(2*β)⌉₊ ⌈3/(2*μ*β)^2⌉₊)
  refine ⟨μ,ξ,N₀,hμ,hξ,?_⟩
  intro V W _ _ _ _ E _ e H _ m k a n hN hk hm hOrder hBudget hHMin hHMax hEH hE hECore hNo
  let w := Fintype.card W
  have hn : (0:ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN) : 0 < n)
  have hw : (w:ℝ) ≤ n := by exact_mod_cast Fintype.card_le_of_injective e e.injective
  have hw' : 2*(m:ℝ) = w := by exact_mod_cast hOrder.symm
  have hSmall : (a:ℝ)+1 ≤ (β/20)*(n:ℝ) :=
    hBudget.trans (mul_le_mul_of_nonneg_right hξβ hn.le)
  have hA : a+1 ≤ k := by exact_mod_cast (show (a:ℝ)+1 ≤ k by linarith only [hk,hSmall])
  have hM : a+1 ≤ m := by exact_mod_cast (show (a:ℝ)+1 ≤ m by linarith only [hm,hSmall])
  have hkPos : 0 < k := by exact_mod_cast (lt_of_lt_of_le (mul_pos hβ hn) hk)
  have hWide : 0 < w := by
    exact_mod_cast (show (0:ℝ) < w by linarith only [hm,hw',mul_pos hβ hn])
  obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp hWide
  let r := k-a-1
  have hrLt : r < w := lt_of_le_of_lt (by have h := hHMin v; omega) (H.degree_lt_card_verts v)
  have hrEq : (r:ℝ) = (k:ℝ)-(a:ℝ)-1 := by
    dsimp [r]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have hrLo : (β/2)*(w:ℝ) ≤ r := by
    have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ β/2 by positivity)
    linarith only [h,hk,hSmall,hrEq]
  have hW : N ≤ w := by
    have h : (N:ℝ)/(2*β) ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN :
        (⌈(N:ℝ)/(2*β)⌉₊:ℝ) ≤ n)
    exact_mod_cast (show (N:ℝ) ≤ w by
      linarith only [(div_le_iff₀ (show 0 < 2*β by positivity)).mp h,hm,hw'])
  have hParity : (∑ _x : W, r) % 2 = 0 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change (Fintype.card W*r)%2 = 0
    rw [hOrder,show (2*m)*r = 2*(m*r) by ring]
    omega
  obtain ⟨R,_,hReg,hRob⟩ := hBuild hW (fun _ => r) (fun _ => hrLo)
    (fun _ => hrLt) (fun _ _ => Nat.le_succ _) hParity
  have hRange : τ*(w:ℝ) ≤ (k:ℝ)/10 := by
    have h₁ := mul_le_mul_of_nonneg_left hw hτ.le
    have h₂ := mul_le_mul_of_nonneg_right hτβ hn.le
    linarith only [h₁,h₂,hk]
  have hError : 2*(a:ℝ)+1 ≤ (k:ℝ)/5 := by linarith only [hk,hSmall,mul_pos hβ hn]
  have hLoss : (a:ℝ) ≤ μ*(w:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hξμ hn.le
    have h' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*μ by positivity)
    nlinarith only [h,h',hBudget,congrArg (fun x : ℝ => μ*x) hw']
  have hLarge : (k:ℝ) < (μ*(w:ℝ))^2 := by
    have hCeil : 3/(2*μ*β)^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN :
        (⌈3/(2*μ*β)^2⌉₊:ℝ) ≤ n)
    have h₁ := (div_le_iff₀ (show 0 < (2*μ*β)^2 by positivity)).mp hCeil
    have h₂ := mul_le_mul_of_nonneg_right h₁ hn.le
    have h₃ : (2*μ*β)*(n:ℝ) ≤ μ*(w:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*μ by positivity),
        congrArg (fun x : ℝ => μ*x) hw']
    have h₄ := pow_le_pow_left₀ (show 0 ≤ (2*μ*β)*(n:ℝ) by positivity) h₃ 2
    have hr : (r:ℝ) ≤ w := by exact_mod_cast hrLt.le
    have ha := mul_le_mul_of_nonneg_right hξOne hn.le
    nlinarith only [h₂,h₄,hr,hw,ha,hBudget,hrEq,hn]
  have hνμ : ν = 2*μ := by dsimp [μ]; ring
  exact replacement_core_of_regular_expander E e H R m k a μ τ hkPos hA hμ hτHalf
    hOrder hHMin hHMax hM hRange hError hLarge hLoss hReg (hνμ ▸ hRob) hEH hE hECore hNo

end OverfullWork.ChenShan
