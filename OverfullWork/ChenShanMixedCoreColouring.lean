module

public import OverfullWork.ChenShanDenseCoreNative
public import OverfullWork.ChenShanMixedComparison
public import OverfullWork.ChenShanQuarterConditional

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion OddCutDeficit
open scoped Classical

universe u

private theorem comparison_internalEdges_decidable_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (d d' : DecidableRel G.Adj) :
    @internalEdges V _ _ G d S = @internalEdges V _ _ G d' S := by
  cases Subsingleton.elim d d'
  rfl

set_option maxHeartbeats 650000 in
/-- Section 4.7. The mixed coloring theorem follows from the ordinary
coloring rule on two or three cores. The original graph is an induced
subgraph of the same regular double used for the dense extension. -/
theorem mixed_core_colourings_of_ordinary
    (ν τ η : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (hτSmall : τ < 1/96) (hη : 0 < η)
    (hOrdinary : ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ τ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ q : ℕ, (q = 2 ∨ q = 3) →
        OrdinaryCoreColouringAt.{u} (· ≤ ·) q (1/8) ν₀ τ ε N) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, MixedCoreColouringAt.{u} ν τ η ε N := by
  obtain ⟨νaux,εaux,hνaux,hεaux,Naux,hAux⟩ :=
    exists_regular_completion_for_mixed_cores.{u} τ hτ hτSmall
  obtain ⟨μ,εrep,Nrep,hμ,hεrep,hReplace⟩ :=
    exists_ordinary_core_replacement.{u,u} (1/8) τ (by norm_num) hτ
      (by linarith only [hτSmall]) (by linarith only [hτSmall])
  obtain ⟨εext,Next,hεext,hFactor⟩ := exists_native_dense_bipartite_core_colouring.{u} η hη
  let ν₀ := min ν (min νaux (min μ τ))
  have hν₀ : 0 < ν₀ := lt_min hν (lt_min hνaux (lt_min hμ hτ))
  have hν₀ν : ν₀ ≤ ν := min_le_left _ _
  have hν₀aux : ν₀ ≤ νaux := (min_le_right _ _).trans (min_le_left _ _)
  have hν₀rep : ν₀ ≤ μ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν₀τ : ν₀ ≤ τ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨εord,hεord,Nord,hRule⟩ := hOrdinary ν₀ hν₀ hν₀τ
  let ε := min εaux (min εrep (min (εord/2) (εext/4)))
  have hε : 0 < ε := lt_min hεaux (lt_min hεrep (lt_min (by positivity) (by positivity)))
  have hεa : ε ≤ εaux := min_le_left _ _
  have hεr : ε ≤ εrep := (min_le_right _ _).trans (min_le_left _ _)
  have hεo : ε ≤ εord/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεe : ε ≤ εext/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let N := max Naux (max Nrep (max Nord (4*Next)))
  refine ⟨ε,hε,N,?_⟩
  intro V _ _ G _ k a A B U Z hN hk hMax hK hNo P hBudget
  let n := Fintype.card V
  have hVn : 0 < n := Nat.zero_le k |>.trans_lt hK
  have hn : (0:ℝ) < n := by exact_mod_cast hVn
  have hD (v : V) : G.degree v ≤ k := (G.degree_le_maxDegree v).trans hMax
  have hAuxBudget : (a:ℝ)+Z.card+1 ≤ εaux*n :=
    hBudget.trans (mul_le_mul_of_nonneg_right hεa hn.le)
  obtain ⟨R,H,dH,hReg,hLeft,hRight,hRNo,hMinAux,hExpAux⟩ :=
    hAux G A B U Z k a ν η ((le_max_left _ _).trans hN) hk hK hD hNo P hAuxBudget
  letI : DecidableRel H.Adj := dH
  let left : V ↪ V ⊕ Fin n := ⟨Sum.inl,Sum.inl_injective⟩
  let right : Fin n ↪ V ⊕ Fin n := ⟨Sum.inr,Sum.inr_injective⟩
  let A' := A.map left
  let B' := B.map left
  let U' := U.map left
  let Z' := Z.map left
  let T := (univ : Finset (Fin n)).map right
  have hRL (x y : V) : R.Adj (left x) (left y) ↔ G.Adj x y := hLeft x y
  have hRR (x y : Fin n) : R.Adj (right x) (right y) ↔ H.Adj x y := hRight x y
  have hCardN : Fintype.card (V ⊕ Fin n) = 2*n := by simp [n,two_mul]
  have hCardNR : (Fintype.card (V ⊕ Fin n):ℝ) = 2*(n:ℝ) := by exact_mod_cast hCardN
  have hEven : Even (Fintype.card (V ⊕ Fin n)) := ⟨n,by omega⟩
  have hAB : A'.card = B'.card := by simpa [A',B'] using P.balanced
  have hAS : (n:ℝ)/4 ≤ A'.card := by simpa [A'] using P.shore_order
  have hDis : Disjoint A' B' := (disjoint_map left).mpr P.shores_disjoint
  have hA (v : V ⊕ Fin n) (hv : v ∈ A') :
      k-a ≤ neighboursIn R B' v ∧ (1/2+η)*(A'.card:ℝ) ≤ neighboursIn R B' v := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    simpa only [A',B',card_map,neighboursIn_map_induced G R left hRL] using P.left_degree x hx
  have hB (v : V ⊕ Fin n) (hv : v ∈ B') :
      k-a ≤ neighboursIn R A' v ∧ (1/2+η)*(A'.card:ℝ) ≤ neighboursIn R A' v := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    simpa only [A',card_map,neighboursIn_map_induced G R left hRL] using P.right_degree x hx
  let J := R.between (A' : Set (V ⊕ Fin n)) (B' : Set (V ⊕ Fin n))
  let E := R \ J
  obtain ⟨hDisE,hER,hE,hECore,hJMin⟩ := mixed_crossing_exterior_properties R A' B' k a
    hDis hReg (fun v hv => (hA v hv).1) (fun v hv => (hB v hv).1)
  let W := ↥(A' ∪ B')
  let e : W ↪ V ⊕ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  let Hcross := J.comap e
  have hMap : Hcross.map e = J := crossing_core_map R A' B'
  have hCrossDeg (w : W) : Hcross.degree w = J.degree (e w) := by
    have h := Hcross.degree_map_apply e w
    simp only [← ncard_neighborSet] at h ⊢
    rw [hMap] at h
    exact h.symm
  have hJMax (v : V ⊕ Fin n) : J.degree v ≤ k := by
    have h := (MaximumMatching.degree_sdiff_add_of_le R J between_le v).trans (hReg v)
    exact (Nat.le_add_left _ _).trans h.le
  have hSepE : Disjoint E (Hcross.map e) := by simpa only [hMap] using hDisE
  have hNoOld (S : Finset (V ⊕ Fin n)) : internalEdges (E ⊔ Hcross.map e) S ≤ k*(S.card/2) := by
    have hGraph : E ⊔ Hcross.map e = R := hMap ▸ hER
    have hMult : MultiGraph.ofSimpleGraph (E ⊔ Hcross.map e) = MultiGraph.ofSimpleGraph R := by
      apply MultiGraph.ext_mult
      intro f
      have hMem : f ∈ (E ⊔ Hcross.map e).edgeSet ↔ f ∈ R.edgeSet := by rw [hGraph]
      simp only [MultiGraph.ofSimpleGraph]
      by_cases hf : f ∈ R.edgeSet <;> simp only [hMem,hf,ite_true,ite_false]
    rw [internalEdges_eq_multigraph,hMult]
    by_contra! hh
    exact hRNo ⟨S,hh⟩
  have hNrep : Nrep ≤ Fintype.card (V ⊕ Fin n) := by
    rw [hCardN]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans hN)).trans (by omega)
  have hNord : Nord ≤ Fintype.card (V ⊕ Fin n) := by
    rw [hCardN]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))).trans (by omega)
  have hK' : (1/8:ℝ)*(Fintype.card (V ⊕ Fin n):ℝ) ≤ k := by rw [hCardNR]; linarith only [hk]
  have hM' : (1/8:ℝ)*(Fintype.card (V ⊕ Fin n):ℝ) ≤ A'.card := by
    rw [hCardNR]
    linarith only [hAS]
  have hWCard : Fintype.card W = 2*A'.card := by
    rw [Fintype.card_coe,card_union_of_disjoint hDis,← hAB,two_mul]
  have hRepBudget : (a:ℝ)+1 ≤ εrep*(Fintype.card (V ⊕ Fin n):ℝ) := by
    rw [hCardNR]
    nlinarith only [hBudget,mul_le_mul_of_nonneg_right hεr hn.le,
      mul_nonneg hεrep.le hn.le,Nat.cast_nonneg (α := ℝ) Z.card]
  have hCrossLo (w : W) : k-a ≤ Hcross.degree w := by
    rw [hCrossDeg]
    exact hJMin _ w.property
  have hCrossHi (w : W) : Hcross.degree w ≤ k := by
    rw [hCrossDeg]
    exact hJMax _
  have hExtCore (w : W) : E.degree (e w) ≤ a := by
    rw [show e w = w.val from rfl]
    simpa only [← ncard_neighborSet,E,J] using hECore w.val w.property
  have hExtAll (v : V ⊕ Fin n) : E.degree v ≤ k := by
    simpa only [← ncard_neighborSet] using hE v
  have hLocalReplacement := @hReplace (V ⊕ Fin n) W inferInstance inferInstance
    inferInstance inferInstance E (fun x y => Classical.propDecidable (E.Adj x y))
    e Hcross (fun x y => Classical.propDecidable (Hcross.Adj x y)) A'.card k a
  obtain ⟨Q,dQ,_,hQ,hExpQ,hQMax,hQNo⟩ := hLocalReplacement hNrep hK' hM' hWCard
    hRepBudget hCrossLo hCrossHi hSepE hExtAll hExtCore (fun S => by
      convert hNoOld S using 1
      exact comparison_internalEdges_decidable_eq _ S _ _)
  letI : DecidableRel Q.Adj := dQ
  let a₀ := a+Z.card+1
  let a' := 2*a+Z.card+2
  have hSizeT : T.card = n := by simp [T,n]
  have hSizes : (1/8:ℝ)*(Fintype.card (V ⊕ Fin n):ℝ) ≤ (A' ∪ B').card ∧
      (1/8:ℝ)*(Fintype.card (V ⊕ Fin n):ℝ) ≤ T.card ∧
      (U' = ∅ ∨ (1/8:ℝ)*(Fintype.card (V ⊕ Fin n):ℝ) ≤ U'.card) := by
    refine ⟨hM'.trans (by exact_mod_cast card_le_card (subset_union_left : A' ⊆ A' ∪ B')),?_,?_⟩
    · rw [hCardNR,hSizeT]
      linarith only [hn]
    · rcases P.ordinary_order with h | h
      · left
        simp [U',h]
      · right
        rw [hCardNR,show U'.card = U.card by simp [U']]
        linarith only [h]
  have hLT (D : Finset V) : Disjoint (D.map left) T := by
    apply Finset.disjoint_left.mpr
    intro v h₁ h₂
    obtain ⟨x,_,rfl⟩ := mem_map.mp h₁
    obtain ⟨y,_,h⟩ := mem_map.mp h₂
    cases h
  have hABMap : A' ∪ B' = (A ∪ B).map left := by simp [A',B',map_union]
  have hZDis : Disjoint (A' ∪ B') Z' ∧ Disjoint T Z' ∧ Disjoint U' Z' := by
    have hZCore : Disjoint (A ∪ B ∪ U) Z := by rw [P.exceptions]; exact disjoint_compl_right
    refine ⟨?_,(hLT Z).symm,?_⟩
    · rw [hABMap]
      exact (disjoint_map left).mpr (hZCore.mono_left subset_union_left)
    · exact (disjoint_map left).mpr (hZCore.mono_left subset_union_right)
  have hSep : Disjoint (A' ∪ B') T ∧ Disjoint (A' ∪ B') U' ∧ Disjoint T U' := by
    rw [hABMap]
    exact ⟨hLT _,(disjoint_map left).mpr P.ordinary_disjoint.symm,(hLT U).symm⟩
  have hCover (v : V ⊕ Fin n) : v ∈ A' ∪ B' ∨ v ∈ T ∨ v ∈ U' ∨ v ∈ Z' := by
    cases v with
    | inr x =>
      exact Or.inr (Or.inl (mem_map.mpr ⟨x,mem_univ _,rfl⟩))
    | inl x =>
      by_cases hx : x ∈ A ∪ B ∪ U
      · rcases mem_union.mp hx with hx | hx
        · exact Or.inl (hABMap ▸ mem_map.mpr ⟨x,hx,rfl⟩)
        · exact Or.inr (Or.inr (Or.inl (mem_map.mpr ⟨x,hx,rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (mem_map.mpr ⟨x,P.exceptions.symm ▸ mem_compl.mpr hx,rfl⟩)))
  have hU' (v : V ⊕ Fin n) (hv : v ∈ U') : k-a₀ ≤ neighboursIn R U' v := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    rw [show U' = U.map left from rfl,neighboursIn_map_induced G R left hRL]
    exact (Nat.sub_le_sub_left (show a ≤ a₀ by dsimp [a₀]; omega) k).trans (P.ordinary_degree _ hx)
  have hT (v : V ⊕ Fin n) (hv : v ∈ T) : k-a₀ ≤ neighboursIn R T v := by
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    rw [show T = (univ : Finset (Fin n)).map right from rfl,
      neighboursIn_map_induced H R right hRR,neighboursIn_eq_filter_card]
    have hEq : univ.filter (H.Adj x) = H.neighborFinset x := by ext y; simp
    rw [hEq,card_neighborFinset_eq_degree]
    exact hMinAux x
  have hUExp : ExpandsInside R ν₀ τ U' :=
    expandsInside_mono_margin R hν₀ν (expandsInside_induced_image G R left hRL P.ordinary_robust)
  have hTExp : ExpandsInside R ν₀ τ T :=
    expandsInside_mono_margin R hν₀aux (expandsInside_induced_image H R right hRR hExpAux)
  have hErr : (a':ℝ)+Z'.card+1 ≤ εord*(Fintype.card (V ⊕ Fin n):ℝ) := by
    rw [hCardNR,show Z'.card = Z.card by simp [Z']]
    simp only [a',Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hBudget,mul_le_mul_of_nonneg_right hεo hn.le,mul_nonneg hεord.le hn.le,
      Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) Z.card]
  have hECol : E.EdgeColorable k := exterior_colourable_from_mixed_comparison R A' B' U' T Z'
    k a₀ a' Nord (1/8) ν₀ τ εord hRule hNord hK' hSizes hSep hZDis hCover (by dsimp [a₀,a']; omega) hErr
    hU' hT hUExp hTExp Q (fun w => (Nat.sub_le_sub_left (show 2*a+1 ≤ a' by dsimp [a']; omega) k).trans
      (by simpa only [Nat.sub_sub] using hQ w)) (expandsInside_mono_margin Q hν₀rep hExpQ)
    (fun v => by simpa only [← ncard_neighborSet,E,J,e] using hQMax v)
    (fun S => by
      convert hQNo S using 1
      exact comparison_internalEdges_decidable_eq _ S _ _)
  have hm₀ : Next ≤ A'.card := by
    have hCut : 4*Next ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hCutR : (4:ℝ)*(Next:ℝ) ≤ n := by exact_mod_cast hCut
    exact_mod_cast (show (Next:ℝ) ≤ A'.card by linarith only [hCutR,hAS])
  have hFacBudget : (a:ℝ) ≤ εext*A'.card := by
    nlinarith only [hBudget,mul_le_mul_of_nonneg_right hεe hn.le,
      mul_le_mul_of_nonneg_left hAS hεext.le,Nat.cast_nonneg (α := ℝ) Z.card]
  have hRCol := hFactor R A' B' k a hm₀ hAB hDis hEven hReg hA hB hFacBudget hECol
  let f : G →g R := ⟨left,fun h => (hRL _ _).mpr h⟩
  exact Critical.colourable_of_copy (f.toCopy left.injective) hRCol

end OverfullWork.ChenShan
