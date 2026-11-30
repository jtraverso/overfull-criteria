module

public import OverfullWork.ChunkedCellPartitions
public import OverfullWork.QuantitativePureRegularization
public import OverfullWork.ChenShanBipartiteReducedQuotient

@[expose] public section

/-! Balancing the cluster counts in Chen–Shan Lemma 5.3 costs only whole
clusters. The exceptional count on each side becomes the larger of
the two original exceptional counts. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding
open Finset DirectedClusterQuotient
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Keep as many clusters as the smaller side has, without changing any
retained cluster. This preserves every certificate on a retained pair. -/
theorem exists_balanced_cluster_restriction (f : V → Option I) (m : ℕ)
    (a : V → Bool) (p : I → Bool)
    (hSize : ∀ i, (cluster f i).card = m)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hHost : Fintype.card (Side a false) = Fintype.card (Side a true)) :
    ∃ (J : Finset I) (g : V → Option J),
      (∀ j, cluster g j = cluster f j.val) ∧
      (∀ v j, g v = some j → a v = p j.val) ∧
      (∀ b, Fintype.card (Side (fun j : J => p j.val) b) =
        min (Fintype.card (Side p false)) (Fintype.card (Side p true))) ∧
      ∀ b, ((exceptional g).filter (fun v => a v = b)).card =
        max (((exceptional f).filter (fun v => a v = false)).card)
          (((exceptional f).filter (fun v => a v = true)).card) := by
  let B (b : Bool) := (univ : Finset I).filter (fun i => p i = b)
  have hB (b : Bool) : (B b).card = Fintype.card (Side p b) := by
    let e : ↥(B b) ≃ Side p b := Equiv.subtypeEquivRight (by intro i; simp [B])
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  let h := min (Fintype.card (Side p false)) (Fintype.card (Side p true))
  obtain ⟨A,hA,hACard⟩ := exists_subset_card_eq (s := B false) (n := h)
    (by rw [hB]; exact min_le_left _ _)
  obtain ⟨C,hC,hCCard⟩ := exists_subset_card_eq (s := B true) (n := h)
    (by rw [hB]; exact min_le_right _ _)
  let J := A ∪ C
  let g := mapCells (fun j : J => cluster f j.val)
  have hCells (j : J) : cluster g j = cluster f j.val :=
    cluster_mapCells _ (fun _ _ hj => clusters_disjoint f (fun eq => hj (Subtype.ext eq))) j
  have hSides (v : V) (j : J) (hvj : g v = some j) : a v = p j.val := by
    apply hSide v j.val
    exact (mem_cluster f j.val v).mp ((hCells j) ▸ (mem_cluster g j v).mpr hvj)
  have hRestrict b (i : I) : i ∈ J ∧ p i = b ↔ i ∈ (if b then C else A) := by
    have hf (hi : i ∈ A) : p i = false := (mem_filter.mp (hA hi)).2
    have ht (hi : i ∈ C) : p i = true := (mem_filter.mp (hC hi)).2
    cases b <;> simp only [J,mem_union,Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨fun ⟨hi,hp⟩ => hi.elim id (fun hi => by simp [ht hi] at hp), fun hi => ⟨Or.inl hi,hf hi⟩⟩
    · exact ⟨fun ⟨hi,hp⟩ => hi.elim (fun hi => by simp [hf hi] at hp) id, fun hi => ⟨Or.inr hi,ht hi⟩⟩
  have hOrders (b : Bool) : Fintype.card (Side (fun j : J => p j.val) b) = h := by
    let e : Side (fun j : J => p j.val) b ≃ ↥(if b then C else A) :=
      { toFun := fun j => ⟨j.val.val,(hRestrict b _).mp ⟨j.val.prop,j.prop⟩⟩
        invFun := fun j => ⟨⟨j.val,((hRestrict b _).mpr j.prop).1⟩,((hRestrict b _).mpr j.prop).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_coe]
    cases b
    · exact hACard
    · exact hCCard
  refine ⟨J,g,hCells,hSides,hOrders,?_⟩
  intro b
  let E (b : Bool) := ((exceptional f).filter (fun v => a v = b)).card
  have hOld (b : Bool) : Fintype.card (Side a b) = E b + m * Fintype.card (Side p b) :=
    quotient_side_order_eq f m a p hSize hSide b
  have hNew := quotient_side_order_eq g m a (fun j => p j.val)
    (fun j => (congrArg card (hCells j)).trans (hSize j.val)) hSides b
  rw [hOrders] at hNew
  have hEq (c : Bool) : Fintype.card (Side a b) = Fintype.card (Side a c) := by
    cases b <;> cases c <;> first | rfl | exact hHost | exact hHost.symm
  change _ = max (E false) (E true)
  rcases le_total (Fintype.card (Side p false)) (Fintype.card (Side p true)) with hle | hle
  · have hMass := Nat.mul_le_mul_left m hle
    have hCount : E true ≤ E false := by have hf := hOld false; have ht := hOld true; omega
    rw [max_eq_left hCount]
    have hmin : h = Fintype.card (Side p false) := min_eq_left hle
    rw [hmin,hEq false,hOld false] at hNew
    omega
  · have hMass := Nat.mul_le_mul_left m hle
    have hCount : E false ≤ E true := by have hf := hOld false; have ht := hOld true; omega
    rw [max_eq_right hCount]
    have hmin : h = Fintype.card (Side p true) := min_eq_right hle
    rw [hmin,hEq true,hOld true] at hNew
    omega

open DirectedRobustExpansion DirectedDegreeTrimming in
/-- Equalize after removing vertices with excessive degree loss, then
balance the surviving cluster counts. The new exceptional set on
each side is bounded by the full exceptional set before balancing. -/
theorem exists_balanced_equalization_with_loss (D H : Digraph V) (f : V → Option I)
    (M : ℕ) (a : V → Bool) (p : I → Bool) (θ : ℝ)
    (hM : 0 < M) (hSize : ∀ i, (cluster f i).card = M)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hHost : Fintype.card (Side a false) = Fintype.card (Side a true))
    (hθ : 0 < θ) (hθHalf : θ ≤ 1/2) (hLarge : 1 ≤ θ*(Fintype.card V:ℝ))
    (hExc : ((exceptional f).card:ℝ) ≤ θ*(Fintype.card V:ℝ))
    (hTotal : (total (D \ H):ℝ) ≤ θ^4*(Fintype.card V:ℝ)^2/2) :
    let L := ⌈θ^2*(Fintype.card V:ℝ)⌉₊
    let q := ⌊θ*(M:ℝ)⌋₊
    let K := retained f (bad (D \ H) L) q
    ∃ (J : Finset K) (g : V → Option J),
      0 < M-q ∧ (∀ j, (cluster g j).card = M-q) ∧
      (∀ j, cluster g j ⊆ cluster f j.val.val) ∧
      (∀ v j, g v = some j → a v = p j.val.val) ∧
      Fintype.card (Side (fun j : J => p j.val.val) false) =
        Fintype.card (Side (fun j : J => p j.val.val) true) ∧
      (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤
        4*θ*(Fintype.card V:ℝ)) ∧
      (∀ v, g v ≠ none → inDegree (D \ H) v ≤ L ∧ outDegree (D \ H) v ≤ L) := by
  dsimp only
  let L := ⌈θ^2*(Fintype.card V:ℝ)⌉₊
  let q := ⌊θ*(M:ℝ)⌋₊
  let K := retained f (bad (D \ H) L) q
  have hn : 0 < Fintype.card V := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hLarge
    norm_num at hLarge
  have hOrder : M*Fintype.card I ≤ Fintype.card V := by rw [order_eq f M hSize]; omega
  obtain ⟨hHalf,hQ,hEqual,hThreshold,_⟩ := floor_ceil_regularization_choices
    (Fintype.card V) M (Fintype.card I) θ hθ hθHalf hLarge hOrder
  obtain ⟨g₀,hSize₀,hPos,hSub₀,hExc₀,hLoss₀⟩ :=
    exists_small_exception_equalization D H f M q L θ hM hHalf hSize hn hθ
      (by linarith only [hθHalf]) hExc hTotal hThreshold hQ hEqual
  have hSide₀ (v : V) (j : K) (hv : g₀ v = some j) : a v = p j.val :=
    hSide v j.val ((mem_cluster f j.val v).mp (hSub₀ j ((mem_cluster g₀ j v).mpr hv)))
  obtain ⟨J,g,hCells,hSide',hOrder',hExc'⟩ := exists_balanced_cluster_restriction
    g₀ (M-q) a (fun j : K => p j.val) hSize₀ hSide₀ hHost
  refine ⟨J,g,hPos,fun j => (congrArg card (hCells j)).trans (hSize₀ j.val),
    fun j => (hCells j).le.trans (hSub₀ j.val),hSide', (hOrder' false).trans (hOrder' true).symm,?_,?_⟩
  · intro b
    rw [hExc' b]
    exact (Nat.cast_le.mpr (max_le (card_le_card (filter_subset _ _))
      (card_le_card (filter_subset _ _)))).trans hExc₀
  · intro v hv
    cases h : g v with
    | none => exact (hv h).elim
    | some j =>
      have hm := (mem_cluster g j v).mpr h
      rw [hCells j] at hm
      exact hLoss₀ v (by rw [(mem_cluster g₀ j.val v).mp hm]; exact Option.some_ne_none _)

end OverfullWork.ChenShan.BiUniversalWalkPadding
