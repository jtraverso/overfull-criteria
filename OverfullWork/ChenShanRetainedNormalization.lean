module

public import OverfullWork.ChenShanNormalizationSampling
public import OverfullWork.ChenShanAddedVertexNormalization
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

private def originalEdges {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ U ∧ y ∉ U
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The two normalization operations in §5.1.3 share one undirected
retained graph. A product cell lies in a designated coarse class.
The rate of each original edge depends only on its two coarse
classes. The input degree estimates refer to original neighbors. -/
theorem exists_retained_normalization {I K : Type*} [Fintype I]
    (τ ε δ : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (U : Finset V) (A : I → Finset V)
        (owner : V → K) (parent : I → K) (request : V → I → Prop)
        (ρ : K → K → ℝ) (d α γ : ℝ),
      Pairwise (fun i j => Disjoint (A i) (A j)) →
      (∀ i x, x ∈ A i → owner x = parent i) →
      (∀ x i, request x i → x ∉ A i) →
      (∀ i, τ*Fintype.card V ≤ ((A i).card : ℝ)) →
      (∀ i, (((A i) ∩ U).card : ℝ) ≤ γ*(A i).card) →
      (∀ a b, ρ a b = ρ b a) → (∀ a b, 0 < ρ a b) →
      0 ≤ d → (∀ a b, d ≤ ρ a b) → 0 ≤ α → 0 ≤ γ →
      (∀ x ∈ U, ∀ i, request x i →
        d*(A i).card ≤ ((((A i) \ U).filter (G.Adj x)).card : ℝ)) →
      (∀ x ∉ U, ∀ i, request x i →
        |((((A i) \ U).filter (G.Adj x)).card : ℝ) - ρ (owner x) (parent i)*(A i).card| ≤
          α*(A i).card) →
      ∃ R : SimpleGraph V, R ≤ G ∧
        (∀ x ∈ U, ∀ y ∈ U, ¬R.Adj x y) ∧
        (∀ x ∈ U, ∀ i, request x i →
          ((A i).filter (R.Adj x)).card = ⌊d*(A i).card⌋₊) ∧
        (∀ x i, request x i →
          |(((A i).filter (R.Adj x)).card : ℝ)-d*(A i).card| ≤
            max 1 ((α+δ+γ)*(A i).card)) ∧
        (∀ i j, i ≠ j → ∀ X ⊆ A i, ∀ Y ⊆ A j,
          ε*((A i).card:ℝ) ≤ X.card → ε*((A j).card:ℝ) ≤ Y.card →
          |density (retainedDigraph R) X Y -
            (d/ρ (parent i) (parent j))*density (retainedDigraph G) X Y| ≤ δ+2*γ/ε) := by
  let η := min 1 (min (δ*τ) (δ*(τ*ε)^2))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη₂ : η ≤ 2 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨N,hN⟩ := exists_normalization_sample (I := I) η hη hη₂
  refine ⟨N,?_⟩
  intro V _ hn G U A owner parent request ρ d α γ hDis hParent hOpp hCells hAdded
    hSym hρ hd hdρ hα hγ hCap hOrig
  let O := originalEdges G U
  let p : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y => d/ρ (owner x) (owner y),fun x y => by
      change d/ρ (owner x) (owner y) = d/ρ (owner y) (owner x)
      rw [hSym (owner x) (owner y)]⟩
  have hRate (x y : V) : p s(x,y) = d/ρ (owner x) (owner y) := rfl
  have hp : ∀ e, 0 ≤ p e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => rw [hRate]; exact div_nonneg hd (hρ _ _).le
  have hpOne : ∀ e, p e ≤ 1 := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => rw [hRate]; exact (div_le_one (hρ _ _)).mpr (hdρ _ _)
  obtain ⟨S,hSO,hDegree,hCut⟩ := hN hn O A p hp hpOne
  have hOG : O ≤ G := fun _ _ h => h.1
  have hOAgree : ∀ x ∉ U, ∀ y ∉ U, G.Adj x y ↔ O.Adj x y :=
    fun _ hx _ hy => ⟨fun h => ⟨h,hx,hy⟩,And.left⟩
  let n : ℝ := Fintype.card V
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hDegreeBudget (i : I) : η*n ≤ δ*(A i).card := by
    calc
      _ ≤ (δ*τ)*n := mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) hn₀
      _ = δ*(τ*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCells i) hδ.le
  have hSample (x : V) (hx : x ∉ U) (i : I) (hi : request x i) :
      |(((A i).filter (S.Adj x)).card : ℝ)-d*(A i).card| ≤ (α+δ)*(A i).card := by
    let r := d/ρ (owner x) (parent i)
    let s : ℝ := ((A i).filter (S.Adj x)).card
    let o : ℝ := (((A i) \ U).filter (G.Adj x)).card
    have hFilter : (A i).filter (O.Adj x) = ((A i) \ U).filter (G.Adj x) := by
      ext y
      simp only [mem_filter,mem_sdiff,O,originalEdges,hx]
      tauto
    have hMean : (∑ y ∈ (A i).filter (O.Adj x), p s(x,y)) = r*o := by
      calc
        _ = ∑ _y ∈ (A i).filter (O.Adj x), r := by
          apply sum_congr rfl
          intro y hy
          rw [hRate,hParent i y (mem_filter.mp hy).1]
        _ = _ := by rw [hFilter]; simp [o,mul_comm]
    have hD := hDegree x i (hOpp x i hi)
    rw [hMean] at hD
    have hr : 0 ≤ r := div_nonneg hd (hρ _ _).le
    have hrOne : r ≤ 1 := (div_le_one (hρ _ _)).mpr (hdρ _ _)
    have hFactor : r*ρ (owner x) (parent i) = d := by
      dsimp [r]
      exact div_mul_cancel₀ _ (hρ _ _).ne'
    have hOrig' := hOrig x hx i hi
    change |o - ρ (owner x) (parent i)*(A i).card| ≤ _ at hOrig'
    change |s-d*(A i).card| ≤ _
    calc
      _ = |(s-r*o) + r*(o-ρ (owner x) (parent i)*(A i).card)| := by
        rw [mul_sub,← mul_assoc r,hFactor]
        congr 1
        ring
      _ ≤ |s-r*o| + |r*(o-ρ (owner x) (parent i)*(A i).card)| := abs_add_le _ _
      _ ≤ δ*(A i).card+α*(A i).card := by
        rw [abs_mul,abs_of_nonneg hr]
        exact add_le_add (hD.le.trans (hDegreeBudget i))
          ((mul_le_of_le_one_left (abs_nonneg _) hrOne).trans hOrig')
      _ = _ := by ring
  obtain ⟨R,hSR,hRG,hQuota,hFinal,hNoAdded,hAgree⟩ :=
    exists_normalized_product_cell_degrees G S (hSO.trans hOG) U
      (fun _ _ h => (hSO h).2) A hDis request d (α+δ) hd hCap hSample
  refine ⟨R,hRG,hNoAdded,hQuota,?_,?_⟩
  · intro x i hi
    exact (hFinal x i hi).trans (max_le_max_left _
      (by nlinarith only [hAdded i]))
  · intro i j hij X hX Y hY hx hy
    let r := d/ρ (parent i) (parent j)
    have hMean : (∑ q ∈ (X ×ˢ Y).filter (fun q => O.Adj q.1 q.2), p s(q.1,q.2)) =
        r*incidences (retainedDigraph O) X Y := by
      calc
        _ = ∑ _q ∈ (X ×ˢ Y).filter (fun q => O.Adj q.1 q.2), r := by
          apply sum_congr rfl
          intro q hq
          have hq' := mem_product.mp (mem_filter.mp hq).1
          rw [hRate,hParent i q.1 (hX hq'.1),hParent j q.2 (hY hq'.2)]
        _ = _ := by
          have hc := card_filter_product_adj (retainedDigraph O) X Y
          change ((X ×ˢ Y).filter (fun q => O.Adj q.1 q.2)).card =
            incidences (retainedDigraph O) X Y at hc
          simp only [sum_const,nsmul_eq_mul,hc,mul_comm]
    have hCut' := hCut X Y ((hDis hij).mono hX hY)
    rw [hMean] at hCut'
    have hLower (k : I) (Z : Finset V) (hZ : ε*((A k).card:ℝ) ≤ Z.card) :
        (τ*ε)*n ≤ (Z.card : ℝ) := by
      calc
        _ = ε*(τ*n) := by ring
        _ ≤ ε*((A k).card:ℝ) := mul_le_mul_of_nonneg_left (hCells k) hε.le
        _ ≤ _ := hZ
    have hArea := mul_le_mul (hLower i X hx) (hLower j Y hy)
      (show 0 ≤ (τ*ε)*n by positivity) (Nat.cast_nonneg _)
    have hDensity : |density (retainedDigraph S) X Y -
        r*density (retainedDigraph O) X Y| ≤ δ := by
      apply scaled_density_of_incidence_discrepancy _ _ _ _ hδ.le
      calc
        _ ≤ η*n^2 := hCut'.le
        _ ≤ (δ*(τ*ε)^2)*n^2 := mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg n)
        _ = δ*(((τ*ε)*n)*((τ*ε)*n)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hArea hδ.le
    exact density_discrepancy_after_adding_vertices G O S R hOG hSR U (A i) (A j) X Y
      hOAgree hAgree (div_nonneg hd (hρ _ _).le) ((div_le_one (hρ _ _)).mpr (hdρ _ _))
      hε hγ hX hY (hAdded i) (hAdded j) hx hy hDensity


/-- The cut and degree estimates of the normalization certify centered
superregularity. The host pair can have a different regularity error
and density error before normalization. -/
theorem normalized_product_pair_superregular {V : Type*} [Fintype V]
    (G R : SimpleGraph V) (A B : Finset V) {ε₀ ε β κ ρ d : ℝ}
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hεOrder : ε₀ ≤ ε)
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hdρ : d ≤ ρ)
    (hBudget : 2*(κ+ε₀+β) < ε)
    (hHostReg : IsUniform (retainedDigraph G) ε₀ A B)
    (hHostDensity : |density (retainedDigraph G) A B-ρ| ≤ β)
    (hRect : ∀ X ⊆ A, ∀ Y ⊆ B, ε*(A.card:ℝ) ≤ X.card → ε*(B.card:ℝ) ≤ Y.card →
      |density (retainedDigraph R) X Y-(d/ρ)*density (retainedDigraph G) X Y| ≤ κ)
    (hOut : ∀ x ∈ A, |((B.filter (R.Adj x)).card : ℝ)-d*B.card| ≤ ε*B.card)
    (hIn : ∀ y ∈ B, |((A.filter (R.Adj y)).card : ℝ)-d*A.card| ≤ ε*A.card) :
    IsSuperregularPair (retainedDigraph R) ε d A B := by
  let p := d/ρ
  have hp : 0 ≤ p := div_nonneg hd hρ.le
  have hpOne : p ≤ 1 := (div_le_one hρ).mpr hdρ
  have hScale : p*ρ = d := div_mul_cancel₀ _ hρ.ne'
  have hCentered (X : Finset V) (hX : X ⊆ A) (Y : Finset V) (hY : Y ⊆ B)
      (hx : (A.card:ℝ)*ε ≤ X.card) (hy : (B.card:ℝ)*ε ≤ Y.card) :
      |density (retainedDigraph R) X Y-d| ≤ κ+ε₀+β := by
    have h1 := hHostReg X hX Y hY
      ((mul_le_mul_of_nonneg_left hεOrder (Nat.cast_nonneg _)).trans hx)
      ((mul_le_mul_of_nonneg_left hεOrder (Nat.cast_nonneg _)).trans hy)
    have h2 := hRect X hX Y hY (by rwa [mul_comm]) (by rwa [mul_comm])
    have hBase : |density (retainedDigraph G) X Y-ρ| ≤ ε₀+β := by
      have hTri := abs_sub_le (density (retainedDigraph G) X Y)
        (density (retainedDigraph G) A B) ρ
      linarith only [hTri,h1,hHostDensity]
    calc
      _ = |(density (retainedDigraph R) X Y-p*density (retainedDigraph G) X Y) +
          p*(density (retainedDigraph G) X Y-ρ)| := by
        rw [mul_sub,hScale]
        congr 1
        ring
      _ ≤ |density (retainedDigraph R) X Y-p*density (retainedDigraph G) X Y| +
          |p*(density (retainedDigraph G) X Y-ρ)| := abs_add_le _ _
      _ ≤ κ+(ε₀+β) := by
        rw [abs_mul,abs_of_nonneg hp]
        exact add_le_add h2 ((mul_le_of_le_one_left (abs_nonneg _) hpOne).trans hBase)
      _ = _ := by ring
  have hFull := hCentered A Subset.rfl B Subset.rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
  refine ⟨?_,hFull.trans (by linarith only [hBudget,hε]),?_,?_⟩
  · intro X hX Y hY hx hy
    have hTri := abs_sub_le (density (retainedDigraph R) X Y) d
      (density (retainedDigraph R) A B)
    rw [abs_sub_comm d] at hTri
    linarith only [hTri,hFull,hCentered X hX Y hY hx hy,hBudget]
  · intro x hx
    have hEq : profileCount B (outProfile (retainedDigraph R) x) =
        (B.filter (R.Adj x)).card := by
      unfold profileCount outProfile
      congr 2
      ext y
      change y ∈ B ∩ (univ.filter (R.Adj x)) ↔ y ∈ B.filter (R.Adj x)
      simp
    simpa only [hEq,mul_comm ε] using hOut x hx
  · intro y hy
    have hEq : profileCount A (inProfile (retainedDigraph R) y) =
        (A.filter (R.Adj y)).card := by
      unfold profileCount inProfile
      congr 2
      ext x
      change x ∈ A ∩ (univ.filter (fun z => R.Adj z y)) ↔ x ∈ A.filter (R.Adj y)
      simp only [mem_inter,mem_filter,mem_univ,true_and]
      exact and_congr_right fun _ => R.adj_comm x y
    simpa only [hEq,mul_comm ε] using hIn y hy

end OverfullWork.ChenShan
