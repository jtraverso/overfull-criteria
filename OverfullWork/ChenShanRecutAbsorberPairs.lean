module

public import OverfullWork.ChenShanRecutSpecialPaths
public import OverfullWork.ChenShanReserveHalfSplit
public import OverfullWork.ChenShanWalkOccurrenceMatchings
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe u v w

/-- The oriented absorber reserve has superregular consecutive pairs on
both actual path partitions. For the fine partition, use the retained
column profile tests on each pair of consecutive parent clusters. -/
theorem RecutPathsAbsorber.successor_pairs
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V)
    {D : Digraph W} {side : W → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (fine : Fin (Fintype.card T) × Fin (f*(2*ℓF)) → Finset V)
    (coarse : Fin 1 × Fin (7*(2*ℓC)) → Finset V)
    (reserve : Digraph V) (εFinal εFine d₀ : ℝ)
    (hf : 0 < f) (hε : 0 ≤ εFinal) (hDensity : 2*εFinal ≤ d₀)
    (hFine : max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine) (hFineOne : εFine ≤ 1)
    (hSetup : RecutPathsAbsorber (T := T) emb R fine coarse reserve εFinal d₀) :
    (∀ j i, IsLowerSuperregularPair reserve εFine d₀ (fine (j,i)) (fine (j,finRotate _ i))) ∧
    ∀ i, IsLowerSuperregularPair reserve εFinal d₀ (coarse (0,i)) (coarse (0,finRotate _ i)) := by
  rcases hSetup with ⟨hh,base,start,parts,m,F,G,hF,hC,hStart,hBase,_,hLift,_,hGeo,hFineEq,hCoarseEq⟩
  rcases hGeo with ⟨g,tail,walk,hg,hGeo⟩
  obtain ⟨_,_,_,hSuccessor,_,_,_,hColumns⟩ := hGeo
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let j₀ := Fintype.card I
  have hNext {a : ℕ} (ha : a = f*(j₀*3)) (i : Fin a) :
      cycleOrder base s (finCongr ha (finRotate a i)) = g (cycleOrder base s (finCongr ha i)) := by
    have hCast : finCongr ha (finRotate a i) = finRotate _ (finCongr ha i) := by
      cases ha
      rfl
    rw [hCast,cycleOrder_succ hh hf base s hBase,hg,hStart]
  constructor
  · intro t i
    rw [hFineEq,hFineEq,hLift]
    let b := cycleOrder base s (finCongr hF i)
    let c := cycleOrder base s (finCongr hF (finRotate _ i))
    let u := (Fintype.equivFin T).symm t
    have hc : c = g b := hNext hF i
    have hPair : IsLowerSuperregularPair G εFinal d₀ (parts b) (parts c) :=
      hc.symm ▸ (hSuccessor b).2
    exact lift_lowerSuperregularPair_on_maps _ _ _ _ _ _
      (IsLowerSuperregularPair.on_product_columns (F b) (F c) u u hPair
        (hColumns b u).2 (hColumns c u).1 hε hDensity hFine hFineOne)
  · intro i
    rw [hCoarseEq,hCoarseEq,hLift]
    let b := cycleOrder base s (finCongr hC i)
    let c := cycleOrder base s (finCongr hC (finRotate _ i))
    have hc : c = g b := hNext hC i
    have hPair : IsLowerSuperregularPair G εFinal d₀ (parts b) (parts c) :=
      hc.symm ▸ (hSuccessor b).2
    exact lift_lowerSuperregularPair_on_maps _ _ _ _ _ _ hPair

/-- The fine and coarse witnesses number the same physical clusters
in the same order. Each fine cell belongs to its stated coarse cluster. -/
theorem RecutPathsAbsorber.fine_le_coarse
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) {D : Digraph W} {side : W → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (fine : Fin (Fintype.card T) × Fin (f*(2*ℓF)) → Finset V)
    (coarse : Fin 1 × Fin (7*(2*ℓC)) → Finset V)
    (reserve : Digraph V) (εFinal d₀ : ℝ)
    (hSetup : RecutPathsAbsorber (T := T) emb R fine coarse reserve εFinal d₀) :
    ∃ h : f*(2*ℓF) = 7*(2*ℓC), ∀ j i, fine (j,i) ⊆ coarse (0,finCongr h i) := by
  classical
  rcases hSetup with ⟨_,base,_,parts,_,F,_,hF,hC,_,_,_,_,_,_,hFine,hCoarse⟩
  refine ⟨hF.trans hC.symm,fun j i => ?_⟩
  rw [hFine,hCoarse]
  have he : finCongr hC (finCongr (hF.trans hC.symm) i) = finCongr hF i := Fin.ext rfl
  simp only [he]
  apply map_subset_map.mpr
  letI : DecidableEq ↥(R.shore false ∪ R.shore true) := Classical.decEq _
  exact (subset_biUnion_of_mem _ (mem_univ ((Fintype.equivFin T).symm j))).trans_eq (F _).columns_cover

/-- Read the row partition of the same physical reserve in walk order.
Its union is the union of the coarse path clusters. This is the row
partition needed to build the walk part of the chord absorber. -/
theorem RecutPathsAbsorber.exists_walk_rows
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) {D : Digraph W} {side : W → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (fine : Fin (Fintype.card T) × Fin (f*(2*ℓF)) → Finset V)
    (coarse : Fin 1 × Fin (7*(2*ℓC)) → Finset V)
    (reserve : Digraph V) (εFinal d₀ : ℝ) (hf : 0 < f)
    (hSetup : RecutPathsAbsorber (T := T) emb R fine coarse reserve εFinal d₀) :
    ∃ (len mW : ℕ) (rows : Fin len → Finset V),
      len = Fintype.card (Copy (Fin f) I)*(2*(L+1)) ∧
      (∀ i, (rows i).card = mW) ∧
      (∀ i, (coarse i).card = (2*(L+1))*mW) ∧
      Pairwise (fun i j => Disjoint (rows i) (rows j)) ∧
      univ.biUnion rows = univ.biUnion coarse ∧
      (∀ i, IsLowerSuperregularPair reserve εFinal d₀ (rows i) (rows (finRotate len i))) ∧
      ∃ (parent : Fin len → Fin (7*(2*ℓC))) (colour : Fin len → Bool),
        (∀ i, rows i ⊆ coarse (0,parent i)) ∧
        (∀ j b, partDegree parent colour b j = L+1 ∧
          partDegree (parent ∘ finRotate len) colour b j = L+1) ∧
        ∃ layout : BiWalkOccurrenceLayout (finRotate _) parent colour (L+1),
          ∀ j, coarse (0,j) ⊆ if layout.shore j then (R.shore true).map emb else (R.shore false).map emb := by
  classical
  rcases hSetup with ⟨hh,base,start,parts,m,F,G,hF,hC,hStart,hBase,hApart,hLift,hSide,hGeo,hFine,hCoarse⟩
  rcases hGeo with ⟨g,tail,walk,hg,hGeo⟩
  obtain ⟨_,hAdj,_,hSuccessor,hRoute,_,hPairs,_⟩ := hGeo
  let core := R.shore false ∪ R.shore true
  letI : DecidableEq ↥core := Classical.decEq _
  let inc := (Function.Embedding.subtype (· ∈ core)).trans emb
  let rows (i : Fin walk.length) :=
    ((F (walk.visits i).1).row (walk.visits i).2).map inc
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let order := (finCongr hC).trans (cycleOrder base s)
  have hSub (b : Copy (Fin f) I) (j : Fin (2*(L+1))) : (F b).row j ⊆ parts b :=
    (subset_biUnion_of_mem (F b).row (mem_univ j)).trans_eq (F b).rows_cover
  refine ⟨walk.length,Fintype.card T*m,rows,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr walk.visits
  · intro i
    exact (card_map inc).trans ((F (walk.visits i).1).row_card (walk.visits i).2)
  · intro i
    rw [hCoarse,card_map,(F _).parent_card,Fintype.card_fin,Nat.mul_assoc]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,e⟩ := mem_map.mp hy
    have hab : b = a := inc.injective e
    subst b
    by_cases h₁ : (walk.visits i).1 = (walk.visits j).1
    · have h₂ : (walk.visits i).2 ≠ (walk.visits j).2 := fun he =>
        hij (walk.visits.injective (Prod.ext h₁ he))
      exact disjoint_left.mp ((F (walk.visits i).1).rows_disjoint h₂) ha (h₁.symm ▸ hb)
    · exact disjoint_left.mp (hApart h₁) (hSub _ _ ha) (hSub _ _ hb)
  · ext x
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      refine ⟨(0,order.symm (walk.visits i).1),?_⟩
      rw [hCoarse]
      change inc a ∈ (parts (order (order.symm (walk.visits i).1))).map inc
      rw [order.apply_symm_apply]
      exact mem_map.mpr ⟨a,hSub _ _ ha,rfl⟩
    · rintro ⟨i,hi⟩
      rw [hCoarse] at hi
      change x ∈ (parts (order i.2)).map inc at hi
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      rw [← (F (order i.2)).rows_cover] at ha
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp ha
      let j := walk.visits.symm (order i.2,r)
      refine ⟨j,mem_map.mpr ⟨a,?_,rfl⟩⟩
      change a ∈ (F (walk.visits j).1).row (walk.visits j).2
      rw [show walk.visits j = (order i.2,r) from walk.visits.apply_symm_apply _]
      exact hr
  · intro i
    rw [hLift]
    exact lift_lowerSuperregularPair_on_maps _ _ _ _ _ _ (hPairs i)
  · let parent (i : Fin walk.length) := order.symm (walk.visits i).1
    refine ⟨parent,walk.part,?_,?_,?_⟩
    · intro i x hx
      rw [hCoarse]
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      change inc a ∈ (parts (order (order.symm (walk.visits i).1))).map inc
      rw [order.apply_symm_apply]
      exact mem_map.mpr ⟨a,hSub _ _ ha,rfl⟩
    · intro j b
      have hIndex (endpt : Fin walk.length → Copy (Fin f) I) :
          partDegree (order.symm ∘ endpt) walk.part b j =
            partDegree endpt walk.part b (order j) := by
        unfold partDegree
        congr 1
        ext i
        simp only [mem_filter,mem_univ,true_and,Function.comp_apply,Equiv.symm_apply_eq]
      obtain ⟨hOut,hIn⟩ := walk.degrees b (order j)
      exact ⟨(hIndex (fun i => (walk.visits i).1)).trans hOut,
        (hIndex (fun i => (walk.visits (finRotate walk.length i)).1)).trans hIn⟩
    · have hNext (i : Fin (7*(2*ℓC))) : order (finRotate _ i) = g (order i) := by
        have hCast : finCongr hC (finRotate _ i) = finRotate _ (finCongr hC i) := by
          simp only [Fin.ext_iff,finCongr_apply,Fin.val_cast,finRotate_val_modulo,hC]
        change cycleOrder base s (finCongr hC (finRotate _ i)) = g (cycleOrder base s (finCongr hC i))
        rw [hCast,cycleOrder_succ hh hf base s hBase,hg,hStart]
      obtain ⟨layout,hShore⟩ := exists_occurrence_layout_of_refined_walk
        (fun a => R.side a.2.1) tail walk order (finRotate _) hNext
        (fun a b h => (hAdj a b h).1) (fun a => (hSuccessor a).1)
        (fun j => (hRoute j).1.2) (fun j => (hRoute j).2)
      refine ⟨layout,fun j => ?_⟩
      rw [hShore,hCoarse]
      exact hSide (order j)


/-- Split the actual oriented recut reserve once, keeping the fine and
coarse consecutive pairs superregular in both halves. -/
theorem exists_recut_absorber_half_split (C : ℕ) (hC : 0 < C)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (hδOne : δ ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type u} {V : Type v} {I : Type w} {T : Type}
      [Fintype W] [Fintype V] [Fintype I] [Fintype T]
      (emb : W ↪ V) {D : Digraph W} {side : W → Bool}
      {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC : ℕ}
      (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
      (fine : Fin (Fintype.card T) × Fin (f*(2*ℓF)) → Finset V)
      (coarse : Fin 1 × Fin (7*(2*ℓC)) → Finset V)
      (reserve : Digraph V) (εFinal εFine d₀ : ℝ),
      0 < f → 0 < ℓC → 0 ≤ εFinal → 2*εFinal ≤ d₀ →
      max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine →
      εFine ≤ δ/4 →
      (Fintype.card T)*(f*(2*ℓF))+7*(2*ℓC) ≤ C →
      N ≤ Fintype.card V →
      (∀ j, β*Fintype.card V ≤ ((fine j).card:ℝ)) →
      (∀ i, β*Fintype.card V ≤ ((coarse (0,i)).card:ℝ)) →
      RecutPathsAbsorber (T := T) emb R fine coarse reserve εFinal d₀ →
      ∃ H : Digraph V, H ⊔ (reserve \ H) = reserve ∧ Disjoint H (reserve \ H) ∧
        (∀ j i, IsLowerSuperregularPair H δ (d₀/2) (fine (j,i)) (fine (j,finRotate _ i)) ∧
          IsLowerSuperregularPair (reserve \ H) δ (d₀/2) (fine (j,i)) (fine (j,finRotate _ i))) ∧
        ∀ i, IsLowerSuperregularPair H δ (d₀/2) (coarse (0,i)) (coarse (0,finRotate _ i)) ∧
          IsLowerSuperregularPair (reserve \ H) δ (d₀/2) (coarse (0,i)) (coarse (0,finRotate _ i)) := by
  obtain ⟨N,hN⟩ := exists_half_split_of_superregular_pairs.{v,0} C hC β δ hβ hδ hδOne
  refine ⟨N,?_⟩
  intro W V I T _ _ _ _ emb D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀ ℓF ℓC
    R fine coarse reserve εFinal εFine d₀ hf hCoarse hε hDensity hRef hFineSmall hCount hn
    hFineSize hCoarseSize hSetup
  let J := (Fin (Fintype.card T) × Fin (f*(2*ℓF))) ⊕ Fin (7*(2*ℓC))
  let A : J → Finset V := Sum.elim fine (fun i => coarse (0,i))
  have : Nonempty J := ⟨.inr ⟨0,by omega⟩⟩
  have hCard : Fintype.card J ≤ C := by simpa [J] using hCount
  have hSize (j : J) : β*Fintype.card V ≤ ((A j).card:ℝ) := by
    cases j with
    | inl j => exact hFineSize j
    | inr j => exact hCoarseSize j
  have hFinLo : 0 ≤ εFine := (by linarith only [hε] : 0 ≤ 2*εFinal).trans
    ((le_max_left _ _).trans hRef)
  have hFineOne : εFine ≤ 1 := by linarith only [hFineSmall,hδOne]
  have hCoarseSmall : εFinal ≤ δ/4 := by
    linarith only [hε,(le_max_left _ _).trans hRef,hFineSmall]
  obtain ⟨hFinePairs,hCoarsePairs⟩ := hSetup.successor_pairs emb R fine coarse reserve
    εFinal εFine d₀ hf hε hDensity hRef hFineOne
  obtain ⟨H,_,hParts,hSep,hKeep⟩ := hN A reserve hCard hn hSize
  exact ⟨H,hParts,hSep,fun j i => hKeep (.inl (j,i)) (.inl (j,finRotate _ i))
    εFine d₀ hFinLo hFineSmall (hFinePairs j i),
    fun i => hKeep (.inr i) (.inr (finRotate _ i)) εFinal d₀ hε hCoarseSmall (hCoarsePairs i)⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
