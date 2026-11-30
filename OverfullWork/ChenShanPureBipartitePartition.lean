module

public import OverfullWork.ChenShanSideRegularity
public import OverfullWork.ChenShanBalancedClusterTrimming

@[expose] public section

/-! Degree-form regularity for the symmetric host used in Chen–Shan
§5.1.3. The finite bounds below result from equalizing the full regular
cells and then balancing the sides by discarding whole cells. -/

namespace OverfullWork.ChenShan
open Finset Finpartition DirectedClusterQuotient DirectedDegreeTrimming
  DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical
universe u

private theorem symmetric_regular_pure {V I : Type*} [Fintype V]
    (D : Digraph V) (f : V → Option I) (ε d : ℝ) (hSymm : ∀ x y, D.Adj x y → D.Adj y x) :
    let H := restrictPairs D f (regularReduced D f ε d)
    ∀ x y, H.Adj x y → H.Adj y x := by
  intro H x y
  rintro ⟨hxy,i,j,hi,hj,hij⟩
  have hDensity (A B : Finset V) : density D A B = density D B A := by
    unfold density
    rw [incidences_eq_sum,incidences_eq_sum,mul_comm (A.card:ℝ)]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => by
      rw [show D.Adj u v ↔ D.Adj v u from ⟨hSymm u v,hSymm v u⟩]))
  refine ⟨hSymm x y hxy,j,i,hj,hi,hij.1.symm,?_,?_⟩
  · intro B hB A hA hBsize hAsize
    rw [hDensity B A,hDensity (cluster f j) (cluster f i)]
    exact hij.2.1 A hA B hB hAsize hBsize
  · rw [hDensity (cluster f j) (cluster f i)]
    exact hij.2.2

/-- Construct one balanced pure quotient from the graph, retaining
actual regular pairs and controlling degree loss at every vertex. The explicit fourth-power budget uses the global loss
estimate of the equitable regularity partition. -/
theorem exists_pure_bipartite_partition
    (ε ζ d θ : ℝ) (k : ℕ) (hk : 0 < k)
    (hε : 0 < ε) (hεHalf : ε ≤ 1/2) (hζ : 0 < ζ) (hd : 0 ≤ d)
    (hθ : 0 < θ) (hθSmall : θ ≤ 1/16) (hζθ : ζ ≤ θ)
    (hBudget : 2*ζ+ε+d+1/(2*(k:ℝ)) ≤ θ^4/2) :
    ∃ N K : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool),
      N ≤ Fintype.card V → 1 ≤ θ*(Fintype.card V:ℝ) →
      Fintype.card (Side a false) = Fintype.card (Side a true) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ (g : V → Option I) (p : I → Bool) (H : Digraph V) (m : ℕ),
          0 < m ∧ k ≤ Fintype.card I ∧ Fintype.card I ≤ K ∧
          (∀ i, (cluster g i).card = m) ∧
          (∀ v i, g v = some i → a v = p i) ∧
          Fintype.card (Side p false) = Fintype.card (Side p true) ∧
          (∀ b : Bool, (((exceptional g).filter (fun v => a v = b)).card:ℝ) ≤
            4*θ*(Fintype.card V:ℝ)) ∧
          H ≤ D ∧ (∀ x y, H.Adj x y → H.Adj y x) ∧
          (∀ v, inDegree (D \ H) v ≤ ⌈θ^2*(Fintype.card V:ℝ)⌉₊ ∧
            outDegree (D \ H) v ≤ ⌈θ^2*(Fintype.card V:ℝ)⌉₊) ∧
          ∀ i j, (quotient H g).Adj i j →
            p j = !p i ∧ IsUniform D (2*ε) (cluster g i) (cluster g j) ∧
            d-ε ≤ density D (cluster g i) (cluster g j) ∧
            (∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y) := by
  have hθHalf : θ ≤ 1/2 := by linarith only [hθSmall]
  obtain ⟨N,K,hReg⟩ := exists_side_regular_cluster_map.{u} ε ζ d hε hζ (hζθ.trans hθHalf) hd k
  refine ⟨N,K,?_⟩
  intro V _ D a hN hLarge hHost hCross hSymm
  obtain ⟨M,P,f,p,hM,hMOrder,_,hK,hCells,hSides,hExc,hTotal⟩ := hReg D a hN
  let I := P.parts.filter (fun U => U.card = M)
  let H := restrictPairs D f (regularReduced D f ε d)
  let n := (Fintype.card V:ℝ)
  have hMN : (M:ℝ) ≤ n/(2*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hCast : 2*(k:ℝ)*(M:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hMOrder
    linarith only [hCast]
  have hDel : (total (D \ H):ℝ) ≤ θ^4*n^2/2 := by
    have hMul := mul_le_mul_of_nonneg_right hMN (show 0 ≤ n by positivity)
    calc
      _ ≤ (2*ζ+ε+d)*n^2+(M:ℝ)*n := hTotal
      _ ≤ (2*ζ+ε+d+1/(2*(k:ℝ)))*n^2 := by
        rw [show n/(2*(k:ℝ))*n = 1/(2*(k:ℝ))*n^2 by ring] at hMul
        nlinarith only [hMul]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hBudget (sq_nonneg n)
        linarith only [hh]
  obtain ⟨J,g,hm,hSize,hSub,hSide,hBal,hException,hLoss⟩ :=
    exists_balanced_equalization_with_loss D H f M a p θ hM (fun i => (hCells i).2)
      hSides hHost hθ hθHalf hLarge
      (hExc.trans (mul_le_mul_of_nonneg_right hζθ (by positivity))) hDel
  let q := ⌊θ*(M:ℝ)⌋₊
  let m := M-q
  have hIOrder : M*Fintype.card (↥I) ≤ Fintype.card V := by
    rw [order_eq f M (fun i => (hCells i).2)]
    exact Nat.le_add_left _ _
  have hHalf := (floor_ceil_regularization_choices _ _ _ θ hθ hθHalf hLarge hIOrder).1
  have hOld (j : J) : cluster (mapCells (fun i : J => cluster f i.val.val)) j = cluster f j.val.val :=
    cluster_mapCells _ (fun i j hij => clusters_disjoint f (fun h => hij (Subtype.ext (Subtype.ext h)))) j
  let H' : Digraph V := ⟨fun x y => H.Adj x y ∨
    (D.Adj x y ∧ (g x = none ∨ g y = none))⟩
  have hLe : H' ≤ D := by
    intro x y h
    exact h.elim (fun e => e.1) And.left
  have hSym : ∀ x y, H'.Adj x y → H'.Adj y x := by
    intro x y h
    rcases h with he | ⟨he,hx⟩
    · exact Or.inl (symmetric_regular_pure D f ε d hSymm x y he)
    · exact Or.inr ⟨hSymm x y he,hx.symm⟩
  have hAgree {x y : V} (hx : g x ≠ none) (hy : g y ≠ none) :
      H'.Adj x y ↔ H.Adj x y :=
    ⟨fun h => h.elim id (fun he => (he.2.elim hx hy).elim),Or.inl⟩
  have hDeg (v : V) : inDegree (D \ H') v ≤ ⌈θ^2*n⌉₊ ∧
      outDegree (D \ H') v ≤ ⌈θ^2*n⌉₊ := by
    by_cases hv : g v = none
    · constructor
      · unfold inDegree inNeighbours
        have he : ∀ x : V, ¬ (D \ H').Adj x v :=
          fun _ h => h.2 (Or.inr ⟨h.1,Or.inr hv⟩)
        simp [he]
      · unfold outDegree
        have he : ∀ y : V, ¬ (D \ H').Adj v y :=
          fun _ h => h.2 (Or.inr ⟨h.1,Or.inl hv⟩)
        simp [he]
    · have hIncl (x y : V) (h : (D \ H').Adj x y) : (D \ H).Adj x y :=
        ⟨h.1,fun e => h.2 (Or.inl e)⟩
      have hIn : inDegree (D \ H') v ≤ inDegree (D \ H) v := by
        unfold inDegree inNeighbours
        apply card_le_card
        intro x hx
        simp only [mem_filter,mem_univ,true_and] at hx ⊢
        exact hIncl x v hx
      have hOut : outDegree (D \ H') v ≤ outDegree (D \ H) v := by
        unfold outDegree
        apply card_le_card
        intro y hy
        simp only [mem_filter,mem_univ,true_and] at hy ⊢
        exact hIncl v y hy
      exact ⟨hIn.trans (hLoss v hv).1,hOut.trans (hLoss v hv).2⟩
  have hOrdinary {x : V} {i : J} (hx : x ∈ cluster g i) : g x ≠ none := by
    rw [(mem_cluster g i x).mp hx]
    exact Option.some_ne_none _
  refine ⟨J,inferInstance,g,fun j => p j.val.val,H',m,hm,?_,?_,hSize,hSide,hBal,hException,
    hLe,hSym,hDeg,?_⟩
  · have hOldOrder := side_card_add a
    have hNewOrder := side_card_add (fun j : J => p j.val.val)
    have hSideOrder := quotient_side_order_eq g m a (fun j : J => p j.val.val) hSize hSide false
    have hExcHalf : 4*((exceptional g).filter (fun v => a v = false)).card ≤ Fintype.card V := by
      have hSmall := mul_le_mul_of_nonneg_right hθSmall
        (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
      exact_mod_cast (show (4:ℝ)*(((exceptional g).filter
        (fun v => a v = false)).card:ℝ) ≤ (Fintype.card V:ℝ) by
        linarith only [hException false,hSmall])
    have hM' : m ≤ M := Nat.sub_le _ _
    have hBound : 2*k*m ≤ Fintype.card V := (Nat.mul_le_mul_left (2*k) hM').trans hMOrder
    have hNewMass : Fintype.card V ≤ 2*(m*Fintype.card (↥J)) := by
      rw [←hNewOrder,hBal]
      have hProd : m*(Fintype.card (Side (fun j : J => p j.val.val) true) +
            Fintype.card (Side (fun j : J => p j.val.val) true)) =
          2*(m*Fintype.card (Side (fun j : J => p j.val.val) true)) := by ring
      rw [hProd]
      rw [hBal] at hSideOrder
      omega
    apply (mul_le_mul_iff_left₀ (show 0 < 2*m by omega)).mp
    nlinarith only [hBound,hNewMass]
  · rw [Fintype.card_coe]
    exact (card_le_univ J).trans (by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans (by
        rw [Fintype.card_coe]
        exact (card_le_card (filter_subset _ _)).trans hK))
  · intro i j hArc
    have hCross' := quotient_crosses H' g a (fun j => p j.val.val) hSide
      (fun x y h => hCross x y (hLe h)) i j hArc
    obtain ⟨x,y,hx,hy,he⟩ := hArc
    obtain ⟨_,a',b',ha',hb',hPair⟩ :=
      (hAgree (hOrdinary ((mem_cluster g i x).mpr hx))
        (hOrdinary ((mem_cluster g j y).mpr hy))).mp he
    have ha := (mem_cluster f i.val.val x).mp (hSub i ((mem_cluster g i x).mpr hx))
    have hb := (mem_cluster f j.val.val y).mp (hSub j ((mem_cluster g j y).mpr hy))
    have hParent : (regularReduced D f ε d).Adj i.val.val j.val.val :=
      (Option.some.inj (ha'.symm.trans ha)) ▸ (Option.some.inj (hb'.symm.trans hb)) ▸ hPair
    have hRegular := regular_equal_fibres D (mapCells (fun i : J => cluster f i.val.val)) g m M
      (fun i => by rw [hOld,(hCells i.val.val).2]) hSize
      (fun i => by rw [hOld]; exact hSub i) (by dsimp [m,q]; omega) i j ε d hε.le hεHalf
      (by simpa only [hOld] using hParent.2.1) (by simpa only [hOld] using hParent.2.2)
    refine ⟨hCross',hRegular.1,hRegular.2,?_⟩
    intro u hu v hv
    exact ⟨fun e => hLe e,fun e => Or.inl ⟨e,i.val.val,j.val.val,
      (mem_cluster f i.val.val u).mp (hSub i hu),(mem_cluster f j.val.val v).mp (hSub j hv),hParent⟩⟩

end OverfullWork.ChenShan
