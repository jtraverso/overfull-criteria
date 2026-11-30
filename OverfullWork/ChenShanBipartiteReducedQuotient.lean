module

public import OverfullWork.ChenShanBiUniversalExpansion
public import OverfullWork.RobustClusterQuotient

@[expose] public section

/-! In Chen–Shan §5.1.3 the size window for robust expansion is relative
to the source side. These bounds descend to the actual pure quotient
of a side-preserving partition with equal cluster sizes. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset DirectedRobustExpansion DirectedClusterQuotient
open scoped Classical

variable {V I : Type*}

/-- The pure quotient preserves the bipartition of the host. -/
theorem quotient_crosses (H : Digraph V) (f : V → Option I)
    (a : V → Bool) (p : I → Bool)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hCross : ∀ x y, H.Adj x y → a y = !a x) :
    ∀ i j, (quotient H f).Adj i j → p j = !p i := by
  rintro i j ⟨x,y,hx,hy,hxy⟩
  simpa only [hSide x i hx,hSide y j hy] using hCross x y hxy

/-- Symmetry of the pure host passes to its quotient. -/
theorem quotient_symmetric (H : Digraph V) (f : V → Option I)
    (hSymm : ∀ x y, H.Adj x y → H.Adj y x) :
    ∀ i j, (quotient H f).Adj i j → (quotient H f).Adj j i := by
  rintro i j ⟨x,y,hx,hy,hxy⟩
  exact ⟨y,x,hy,hx,hSymm x y hxy⟩

variable [Fintype V] [Fintype I]

private theorem side_card_eq_filter {W : Type*} [Fintype W] (a : W → Bool) (b : Bool) :
    Fintype.card (Side a b) = ((univ : Finset W).filter (fun v => a v = b)).card := by
  let e : ↥((univ : Finset W).filter (fun v => a v = b)) ≃ Side a b :=
    Equiv.subtypeEquivRight (by intro v; simp)
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm

/-- The two side orders sum to the ambient order. -/
theorem side_card_add {W : Type*} [Fintype W] (a : W → Bool) :
    Fintype.card (Side a false) + Fintype.card (Side a true) = Fintype.card W := by
  rw [side_card_eq_filter,side_card_eq_filter,←card_univ (α := W)]
  have hFilter : (univ : Finset W).filter (fun v => a v = true) =
      univ.filter (fun v => ¬ a v = false) := by
    ext v
    simp only [mem_filter]
    cases a v <;> simp
  rw [hFilter,card_filter_add_card_filter_not]

/-- The order of each side splits exactly into its exceptional vertices
and its cluster fibres. -/
theorem quotient_side_order_eq (f : V → Option I) (m : ℕ)
    (a : V → Bool) (p : I → Bool)
    (hSize : ∀ i, (cluster f i).card = m)
    (hSide : ∀ v i, f v = some i → a v = p i) (b : Bool) :
    Fintype.card (Side a b) =
      ((exceptional f).filter (fun v => a v = b)).card + m * Fintype.card (Side p b) := by
  let B := (univ : Finset I).filter (fun i => p i = b)
  let E := (exceptional f).filter (fun v => a v = b)
  have hDisj : Disjoint E (lift f B) :=
    (exceptional_disjoint_lift f B).mono_left (filter_subset _ _)
  have hEq : E ∪ lift f B = (univ : Finset V).filter (fun v => a v = b) := by
    ext v
    simp only [E,B,mem_union,mem_filter,mem_exceptional,mem_lift,mem_univ,true_and]
    constructor
    · rintro (⟨_,h⟩ | ⟨i,hi,hvi⟩)
      · exact h
      · exact (hSide v i hvi).trans hi
    · intro hv
      cases h : f v with
      | none => exact Or.inl ⟨rfl,hv⟩
      | some i => exact Or.inr ⟨i,(hSide v i h).symm.trans hv,rfl⟩
  rw [side_card_eq_filter a b, ←hEq, card_union_of_disjoint hDisj, lift_card f m hSize,
    side_card_eq_filter p b]

/-- Equal side orders and equal exceptional counts force the same
number of retained clusters on both sides. -/
theorem quotient_balanced (f : V → Option I) (m : ℕ)
    (a : V → Bool) (p : I → Bool)
    (hm : 0 < m) (hSize : ∀ i, (cluster f i).card = m)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hHost : Fintype.card (Side a false) = Fintype.card (Side a true))
    (hExc : ((exceptional f).filter (fun v => a v = false)).card =
      ((exceptional f).filter (fun v => a v = true)).card) :
    Fintype.card (Side p false) = Fintype.card (Side p true) := by
  rw [quotient_side_order_eq f m a p hSize hSide false,
    quotient_side_order_eq f m a p hSize hSide true, hExc, Nat.add_left_cancel_iff,
    Nat.mul_left_cancel_iff hm] at hHost
  exact hHost

/-- The neighbour loss and the exceptional pool pay for different
inequalities. The former pays for the threshold at each retained
vertex, and the latter for the number of distinct target clusters. -/
theorem quotient_bipartiteExpandsAt (D H : Digraph V) (f : V → Option I)
    (m : ℕ) (a : V → Bool) (p : I → Bool) (r t s T L : ℕ)
    (hm : 0 < m) (hSize : ∀ i, (cluster f i).card = m)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hRobust : BipartiteExpandsAt D a r t)
    (hLoss : ∀ A v, f v ≠ none → inNeighbours D A v ≤ inNeighbours H A v + L)
    (hCutoff : t ≤ m*T) (hThreshold : L+m*s ≤ r)
    (hSurplus : (exceptional f).card + m*s ≤ r) :
    BipartiteExpandsAt (quotient H f) p s T := by
  intro b S hS hLo hHi
  have hLiftSide (v : V) (hv : v ∈ lift f S) : a v = b := by
    obtain ⟨i,hi,hvi⟩ := (mem_lift f S v).mp hv
    exact (hSide v i hvi).trans (hS i hi)
  have hLiftLo : t ≤ (lift f S).card := by
    rw [lift_card f m hSize]
    exact hCutoff.trans (Nat.mul_le_mul_left m hLo)
  have hLiftHi : (lift f S).card + t ≤ Fintype.card (Side a b) := by
    have hMul := Nat.mul_le_mul_left m hHi
    rw [Nat.mul_add] at hMul
    rw [lift_card f m hSize, quotient_side_order_eq f m a p hSize hSide b]
    omega
  have hGrow := hRobust b (lift f S) hLiftSide hLiftLo hLiftHi
  rw [lift_card f m hSize] at hGrow
  have hUpper := card_le_exceptional_add_lift f m hSize
    (neighbourhood D r (lift f S)) (neighbourhood (quotient H f) s S) (by
      intro v hv i hvi
      have hSource : r ≤ inNeighbours D (lift f S) v := (mem_filter.mp hv).2
      have hDeleted := hLoss (lift f S) v (by simp [hvi])
      have hCount := inNeighbours_lift_le H f m hSize S v i hvi
      have hMul : m*s ≤ m*inNeighbours (quotient H f) S i := by omega
      exact mem_filter.mpr ⟨mem_univ _, (mul_le_mul_iff_right₀ hm).mp hMul⟩)
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [Nat.mul_add]
  omega

/-- Deleted in-edges are bounded only at vertices retained in the quotient. -/
theorem quotient_bipartiteExpandsAt_of_deleted_indegree (D H : Digraph V) (hLe : H ≤ D)
    (f : V → Option I) (m : ℕ) (a : V → Bool) (p : I → Bool) (r t s T L : ℕ)
    (hm : 0 < m) (hSize : ∀ i, (cluster f i).card = m)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hRobust : BipartiteExpandsAt D a r t)
    (hLoss : ∀ v, f v ≠ none → inDegree (D \ H) v ≤ L)
    (hCutoff : t ≤ m*T) (hThreshold : L+m*s ≤ r)
    (hSurplus : (exceptional f).card + m*s ≤ r) :
    BipartiteExpandsAt (quotient H f) p s T := by
  refine quotient_bipartiteExpandsAt D H f m a p r t s T L hm hSize hSide
    hRobust (fun A v hv => ?_) hCutoff hThreshold hSurplus
  have hPart := DirectedArcSelection.incidence_partition D H hLe A {v}
  simp only [incidences,sum_singleton] at hPart
  have hBound := (RobustClusterQuotient.inNeighbours_mono (D \ H) (subset_univ A) v).trans (hLoss v hv)
  change inNeighbours (D \ H) A v ≤ L at hBound
  omega

/-- Losing at most `L` incoming edges to purification and at most the
exceptional order when restricting to the fibres leaves the stated
minimum indegree in the reduced graph. -/
theorem quotient_min_indegree (D H : Digraph V) (f : V → Option I) (m δ L : ℕ)
    (hm : 0 < m) (hSize : ∀ i, (cluster f i).card = m)
    (hDegree : ∀ v, f v ≠ none → m*δ + L + (exceptional f).card ≤ inDegree D v)
    (hLoss : ∀ A v, f v ≠ none → inNeighbours D A v ≤ inNeighbours H A v + L) :
    ∀ i, δ ≤ inDegree (quotient H f) i := by
  intro i
  have hne : (cluster f i).Nonempty := card_pos.mp (by rw [hSize]; exact hm)
  obtain ⟨v,hv⟩ := hne
  have hvi := (mem_cluster f i v).mp hv
  have hv' : f v ≠ none := by simp [hvi]
  let A := (lift f (univ : Finset I)).filter (fun u => D.Adj u v)
  let E := (exceptional f).filter (fun u => D.Adj u v)
  have hUnion : E ∪ A = (univ : Finset V).filter (fun u => D.Adj u v) := by
    rw [show E ∪ A = (exceptional f ∪ lift f (univ : Finset I)).filter (fun u => D.Adj u v) by
      simp only [E,A,filter_union], exceptional_union_lift]
  have hCount : inDegree D v ≤ (exceptional f).card + inNeighbours D (lift f univ) v := by
    unfold inDegree
    change ((univ : Finset V).filter (fun u => D.Adj u v)).card ≤ (exceptional f).card + A.card
    rw [←hUnion]
    exact (card_union_le E A).trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _)
  have hUpper := inNeighbours_lift_le H f m hSize univ v i hvi
  have hLocal := hLoss (lift f univ) v hv'
  have hHost := hDegree v hv'
  have hMul : m*δ ≤ m*inDegree (quotient H f) i := by
    change _ ≤ m*inNeighbours (quotient H f) univ i
    omega
  exact (mul_le_mul_iff_right₀ hm).mp hMul

/-- In the symmetric reduced graph the indegree bound controls both
semidegrees of the same quotient. -/
theorem quotient_min_semidegree (D H : Digraph V) (f : V → Option I) (m δ L : ℕ)
    (hm : 0 < m) (hSize : ∀ i, (cluster f i).card = m)
    (hSymm : ∀ x y, H.Adj x y → H.Adj y x)
    (hDegree : ∀ v, f v ≠ none → m*δ + L + (exceptional f).card ≤ inDegree D v)
    (hLoss : ∀ A v, f v ≠ none → inNeighbours D A v ≤ inNeighbours H A v + L) :
    ∀ i, δ ≤ inDegree (quotient H f) i ∧ δ ≤ outDegree (quotient H f) i := by
  intro i
  have hIn := quotient_min_indegree D H f m δ L hm hSize hDegree hLoss i
  have hEq : inDegree (quotient H f) i = outDegree (quotient H f) i := by
    unfold inDegree inNeighbours outDegree
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨quotient_symmetric H f hSymm _ _, quotient_symmetric H f hSymm _ _⟩
  exact ⟨hIn,hEq ▸ hIn⟩

/-- The same pure quotient inherits balanced sides, robust expansion, and
both semidegrees. The regularity construction supplies the fibres and
the bound on deleted edges at the retained vertices. -/
theorem balanced_robust_quotient (D H : Digraph V) (f : V → Option I)
    (m : ℕ) (a : V → Bool) (p : I → Bool) (r t s T δ L : ℕ)
    (hm : 0 < m) (hSize : ∀ i, (cluster f i).card = m)
    (hSide : ∀ v i, f v = some i → a v = p i)
    (hHost : Fintype.card (Side a false) = Fintype.card (Side a true))
    (hExc : ((exceptional f).filter (fun v => a v = false)).card =
      ((exceptional f).filter (fun v => a v = true)).card)
    (hCross : ∀ x y, H.Adj x y → a y = !a x)
    (hSymm : ∀ x y, H.Adj x y → H.Adj y x)
    (hRobust : BipartiteExpandsAt D a r t)
    (hDegree : ∀ v, f v ≠ none → m*δ + L + (exceptional f).card ≤ inDegree D v)
    (hLoss : ∀ A v, f v ≠ none → inNeighbours D A v ≤ inNeighbours H A v + L)
    (hCutoff : t ≤ m*T) (hThreshold : L+m*s ≤ r)
    (hSurplus : (exceptional f).card + m*s ≤ r) :
    let R := quotient H f
    Fintype.card (Side p false) = Fintype.card (Side p true) ∧
    (∀ i j, R.Adj i j → p j = !p i) ∧ (∀ i j, R.Adj i j → R.Adj j i) ∧
    BipartiteExpandsAt R p s T ∧ (∀ i, δ ≤ inDegree R i ∧ δ ≤ outDegree R i) :=
  ⟨quotient_balanced f m a p hm hSize hSide hHost hExc,
    quotient_crosses H f a p hSide hCross, quotient_symmetric H f hSymm,
    quotient_bipartiteExpandsAt D H f m a p r t s T L hm hSize hSide
      hRobust hLoss hCutoff hThreshold hSurplus,
    quotient_min_semidegree D H f m δ L hm hSize hSymm hDegree hLoss⟩

end OverfullWork.ChenShan.BiUniversalWalkPadding
