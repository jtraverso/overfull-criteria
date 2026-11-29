module

public import OverfullWork.ChenShanCycleDestinationGeometry
public import OverfullWork.ChenShanCanonicalSpecialIntervals
public import OverfullWork.KuhnOsthusWindingIntervalGeometry
public import OverfullWork.OsthusStadenBridgesFromPrimarySlices
public import OverfullWork.MergeConnectedCycles
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

namespace ExpandedCycleVisit

/-- List the three steps over each base edge consecutively. The middle
step starts at the next base vertex and returns to the current one. -/
noncomputable def baseEdgeOrder {I : Type*} {h : ℕ} (base : Fin h ≃ I) (s : I ≃ I) :
    Fin h × Fin 3 ≃ I × ExpandedCycleVisit where
  toFun p :=
    if p.2 = 0 then (base p.1,.forward)
    else if p.2 = 1 then (s (base p.1),.betweenPredecessors)
    else (base p.1,.betweenSuccessors)
  invFun
    | (a,.forward) => (base.symm a,0)
    | (a,.betweenPredecessors) => (base.symm (s.symm a),1)
    | (a,.betweenSuccessors) => (base.symm a,2)
  left_inv := by
    rintro ⟨a,j⟩
    fin_cases j <;> simp
  right_inv := by
    rintro ⟨a,_ | _ | _⟩ <;> simp

/-- Index the physical copies in their Hamilton order, with one
contiguous interval for each copy of the expanded base traversal. -/
noncomputable def cycleOrder {I : Type*} {h f : ℕ} (base : Fin h ≃ I) (s : I ≃ I) :
    Fin (f*(h*3)) ≃ Copy (Fin f) I :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin f)).prodCongr
    (finProdFinEquiv.symm.trans (baseEdgeOrder base s)))

private theorem cycleOrder_position {I : Type*} {h f : ℕ}
    (hh : 0 < h) (hf : 0 < f) (base : Fin h ≃ I) (s : I ≃ I)
    (w : Fin f) (a : Fin h) (j : Fin 3) :
    cycleOrder base s
      (canonicalSpecialPosition hf (by omega : 0 < h*3) w (3*a.val+j.val)) =
      (w,baseEdgeOrder base s (a,j)) := by
  have hVal : (finProdFinEquiv (a,j) : Fin (h*3)).val = 3*a.val+j.val := by
    change j.val+3*a.val = 3*a.val+j.val
    exact Nat.add_comm _ _
  rw [← hVal,canonicalSpecialPosition_of_lt]
  simp [cycleOrder]

/-- The heads of the canonical intervals are exactly the forward
copies of the distinguished base cluster. -/
theorem cycleOrder_interval_head {I : Type*} {h f : ℕ}
    (hh : 0 < h) (hf : 0 < f) (base : Fin h ≃ I) (s : I ≃ I) (w : Fin f) :
    cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) w 0) =
      (w,base ⟨0,hh⟩,.forward) := by
  simpa [baseEdgeOrder] using cycleOrder_position hh hf base s w ⟨0,hh⟩ 0

/-- The cyclic order on all physical copies follows the expanded
successor. In particular the closing step of each interval enters
the forward copy of the base start in the next interval. -/
theorem cycleOrder_succ {I : Type*} {h f : ℕ}
    (hh : 0 < h) (hf : 0 < f) (base : Fin h ≃ I) (s : I ≃ I)
    (hBase : ∀ a, base (finRotate h a) = s (base a)) (i : Fin (f*(h*3))) :
    cycleOrder base s (finRotate _ i) =
      next s (finRotate f) (base ⟨0,hh⟩) (cycleOrder base s i) := by
  let ht : 0 < h*3 := by omega
  obtain ⟨⟨w,p⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective p
  have hIndex : canonicalSpecialPosition hf ht w (3*a.val+j.val) =
      finProdFinEquiv (w,finProdFinEquiv (a,j)) := by
    have hVal : (finProdFinEquiv (a,j) : Fin (h*3)).val = 3*a.val+j.val := by
      change j.val+3*a.val = _
      exact Nat.add_comm _ _
    rw [← hVal,canonicalSpecialPosition_of_lt]
  rw [← hIndex,← canonicalSpecialPosition_succ,cycleOrder_position hh hf]
  fin_cases j
  · change cycleOrder base s (canonicalSpecialPosition hf ht w (3*a.val+1)) = _
    rw [show (3*a.val+1) = 3*a.val+((1:Fin 3).val) from rfl,
      cycleOrder_position hh hf]
    simp [baseEdgeOrder,next]
  · change cycleOrder base s (canonicalSpecialPosition hf ht w (3*a.val+2)) = _
    rw [show (3*a.val+2) = 3*a.val+((2:Fin 3).val) from rfl,
      cycleOrder_position hh hf]
    simp [baseEdgeOrder,next]
  · change cycleOrder base s (canonicalSpecialPosition hf ht w (3*a.val+2+1)) =
      next s (finRotate f) (base ⟨0,hh⟩) (w,base a,.betweenSuccessors)
    have hRotateVal : (finRotate h a).val = (a.val+1)%h := finRotate_val_modulo a
    by_cases hLast : a.val+1 = h
    · have hRotate : finRotate h a = ⟨0,hh⟩ := by
        apply Fin.ext
        rw [hRotateVal,hLast,Nat.mod_self]
      have hStart : s (base a) = base ⟨0,hh⟩ := by rw [← hBase,hRotate]
      have hEnd : 3*a.val+2+1 = h*3 := by omega
      rw [hEnd,canonicalSpecialPosition_terminal hf ht,cycleOrder_interval_head hh hf]
      simp [next,hStart]
    · have hSmall : a.val+1 < h := by omega
      have hRotate : (finRotate h a).val = a.val+1 := by
        rw [hRotateVal,Nat.mod_eq_of_lt hSmall]
      have hStart : s (base a) ≠ base ⟨0,hh⟩ := by
        intro he
        have he' := congrArg Fin.val (base.injective ((hBase a).trans he))
        rw [hRotate] at he'
        change a.val+1 = 0 at he'
        omega
      rw [show 3*a.val+2+1 = 3*(finRotate h a).val+((0:Fin 3).val) by
        rw [hRotate]
        change 3*a.val+2+1 = 3*(a.val+1)+0
        omega,cycleOrder_position hh hf]
      simpa [next,baseEdgeOrder,hStart,finRotate_apply] using hBase a


/-- The interval ordering gives a spanning cycle on the physical
reduced graph obtained by blowing up the symmetric base graph. -/
theorem spanning_cycle_in_blowup {I : Type*} [Fintype I] {h f : ℕ}
    (hh : 0 < h) (hf : 0 < f) (base : Fin h ≃ I) (s : I ≃ I)
    (hBase : ∀ a, base (finRotate h a) = s (base a))
    (R : I → I → Prop) (hSym : ∀ a b, R a b → R b a) (hCycle : ∀ a, R a (s a)) :
    HasSpanningCycle (fun x y : Copy (Fin f) I => R x.2.1 y.2.1) := by
  let e := cycleOrder (f := f) base s
  let g := e.permCongr (finRotate (f*(h*3)))
  let x₀ := e ⟨0,by positivity⟩
  obtain ⟨T,x,hN,hCover,hHead,hChain⟩ :=
    spanning_cycle_of_single_orbit g x₀ (spanning_conjugate_finRotate e x₀)
  refine ⟨T,x,hN,hCover,hHead,hChain.imp ?_⟩
  intro a b hab
  obtain ⟨i,rfl⟩ := e.surjective a
  have he : b = e (finRotate _ i) := by
    simpa only [g,Equiv.permCongr_apply,Equiv.symm_apply_apply] using hab.symm
  rw [he]
  exact required_over_base_cycle s (finRotate f) (base ⟨0,hh⟩) R hSym hCycle
    (Or.inl (cycleOrder_succ hh hf base s hBase i))


/-- A spanning product partition over an alternating base cycle has
balanced sides and an empty exceptional set, as required in BST1. -/
theorem balanced_spanning_product_partition
    {V W I J T : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J] [Fintype T]
    (s : I ≃ I) (side : I → Bool) (hAlt : ∀ a, side (s a) = !(side a))
    (P : Copy W I → Finset V) (m : ℕ)
    (F : ∀ i, ProductRefinement (J := J) (K := T) (P i) m)
    (hDis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hCover : univ.biUnion P = univ) :
    ∃ A B : Finset V,
      Disjoint A B ∧ A ∪ B = univ ∧ A.card = B.card ∧
      ∀ i, (P i).card = Fintype.card J*Fintype.card T*m ∧
        (if side i.2.1 then P i ⊆ A else P i ⊆ B) := by
  let AIdx : Finset (Copy W I) := univ.filter (fun i => side i.2.1 = true)
  let BIdx : Finset (Copy W I) := univ.filter (fun i => side i.2.1 = false)
  let flip : Copy W I ≃ Copy W I := (Equiv.refl W).prodCongr (s.prodCongr (Equiv.refl _))
  have hFlip (i : Copy W I) : side (flip i).2.1 = !(side i.2.1) := hAlt _
  have hIdx : AIdx.map flip.toEmbedding = BIdx := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,by
        change side (flip j).2.1 = false
        rw [hFlip,(mem_filter.mp hj).2]
        rfl⟩
    · intro hi
      refine mem_map.mpr ⟨flip.symm i,?_ ,flip.apply_symm_apply i⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have h := hFlip (flip.symm i)
      rw [Equiv.apply_symm_apply,(mem_filter.mp hi).2] at h
      cases he : side (flip.symm i).2.1 <;> simp_all
  let A := AIdx.biUnion P
  let B := BIdx.biUnion P
  have hCards (S : Finset (Copy W I)) :
      (S.biUnion P).card = S.card*(Fintype.card J*Fintype.card T*m) := by
    rw [card_biUnion (fun i _ j _ h => hDis h)]
    simp only [fun i => (F i).parent_card, sum_const,Nat.nsmul_eq_mul]
  refine ⟨A,B,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hy
    have hne : i ≠ j := by
      intro h
      subst j
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      rw [hi'] at hj'
      contradiction
    exact disjoint_left.mp (hDis hne) hxi hxj
  · apply eq_univ_of_forall
    intro x
    have hx : x ∈ univ.biUnion P := by rw [hCover]; exact mem_univ _
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hx
    cases hi : side i.2.1
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hxi⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hxi⟩)
  · rw [hCards AIdx,hCards BIdx,← hIdx,card_map]
  · intro i
    refine ⟨(F i).parent_card,?_⟩
    cases h : side i.2.1
    · simp only [Bool.false_eq_true,ite_false]
      exact fun x hx => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hx⟩
    · simp only [ite_true]
      exact fun x hx => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hx⟩


end ExpandedCycleVisit

/-- Number the visits to each cluster in their order along the walk.
The refined walk then uses every pair of a cluster and a visit index
once, preserving the original cluster at both ends of every step. -/
theorem exists_ordered_walk_visits {K : Type*} {length visits : ℕ}
    (walk : Fin length → K)
    (hVisits : ∀ a, ((univ : Finset (Fin length)).filter (fun i => walk i = a)).card = visits) :
    ∃ refined : Fin length ≃ K × Fin visits,
      (∀ i, (refined i).1 = walk i) ∧
      ∀ i j, walk i = walk j → ((refined i).2 < (refined j).2 ↔ i < j) := by
  let S (a : K) := (univ : Finset (Fin length)).filter (fun i => walk i = a)
  have hMem (a : K) (i : Fin length) : i ∈ S a ↔ walk i = a := by simp [S]
  let iso (a : K) := (S a).orderIsoOfFin (hVisits a)
  let toFiber (a : K) : {i // walk i = a} ≃ Fin visits :=
    (⟨fun i => ⟨i.val,(hMem a i.val).mpr i.property⟩,
      fun i => ⟨i.val,(hMem a i.val).mp i.property⟩,fun _ => rfl,fun _ => rfl⟩ :
        {i // walk i = a} ≃ S a).trans (iso a).symm.toEquiv
  let refined : Fin length ≃ K × Fin visits :=
    (Equiv.sigmaFiberEquiv walk).symm.trans
      ((Equiv.sigmaCongrRight toFiber).trans (Equiv.sigmaEquivProd K (Fin visits)))
  refine ⟨refined,fun _ => rfl,?_⟩
  intro i j hij
  have hRank (k : Fin length) (hk : walk k = walk j) :
      (refined k).2 = (iso (walk j)).symm ⟨k,(hMem (walk j) k).mpr hk⟩ := by
    have hAux (a : K) (ha : walk k = a) :
        (refined k).2 = (iso a).symm ⟨k,(hMem a k).mpr ha⟩ := by
      subst a
      rfl
    exact hAux (walk j) hk
  rw [hRank i hij,hRank j rfl]
  exact (iso (walk j)).symm.lt_iff_lt

end OverfullWork.ChenShan
