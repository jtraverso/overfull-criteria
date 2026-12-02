module

public import OverfullWork.ChenShanCoreReplacementCounts
public import OverfullWork.ChenShanCoreReplacementCuts
public import OverfullWork.KLOSPartitionRestriction

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore OddCutDeficit RobustExpansion
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem comparison_internalEdges_map (K : SimpleGraph W) [DecidableRel K.Adj]
    (e : W ↪ V) (S : Finset V) :
    internalEdges (K.map e) S = internalEdges K (univ.filter fun w => e w ∈ S) := by
  let T := univ.filter fun w => e w ∈ S
  have hEmb (x y : W) : (K.map e).Adj (e x) (e y) ↔ K.Adj x y := by simp
  rw [← internalEdges_map_induced K (K.map e) e hEmb T]
  unfold internalEdges
  congr 1
  ext f
  simp only [mem_filter]
  refine and_congr_right fun h => ?_
  induction f using Sym2.inductionOn with
  | hf x y =>
    have hxy : (K.map e).Adj x y := mem_edgeFinset.mp h
    obtain ⟨x₀,y₀,_,rfl,rfl⟩ := (SimpleGraph.map_adj e K x y).mp hxy
    simp [T,Sym2.toFinset_mk_eq,Finset.insert_subset_iff]

private theorem comparison_internalEdges_sup (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hDis : Disjoint G H) (S : Finset V) :
    internalEdges (G ⊔ H) S = internalEdges G S+internalEdges H S := by
  have hRow (v : V) :
      neighboursIn (G ⊔ H) S v = neighboursIn G S v+neighboursIn H S v := by
    rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
    have hEq : S.filter ((G ⊔ H).Adj v) = S.filter (G.Adj v) ∪ S.filter (H.Adj v) := by
      ext x
      simp only [mem_filter,mem_union,sup_adj]
      tauto
    rw [hEq,card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx hy =>
      SimpleGraph.disjoint_left.mp hDis v x (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hSplit : incidences (G ⊔ H) S S = incidences G S S+incidences H S S := by
    simp only [incidences,hRow,sum_add_distrib]
  rw [incidences_self,incidences_self,incidences_self] at hSplit
  omega

/-- Preserve all (k)-overfull inequalities when the new graph has
the degree cap and the replacement core satisfies the cut margins.
The exterior graph is identical in the two edge counts. -/
theorem replacement_preserves_no_overfull
    (E : SimpleGraph V) [DecidableRel E.Adj] (e : W ↪ V)
    (H R Q : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj] [DecidableRel Q.Adj]
    (m r k a : ℕ) (μ τ : ℝ)
    (hOrder : Fintype.card W = 2*m) (hReg : ∀ w, R.degree w = r)
    (hMin : ∀ w, r+1 ≤ H.degree w) (hMax : ∀ w, H.degree w ≤ k)
    (hGap : k ≤ m+r) (hQR : Q ≤ R)
    (hμ : 0 < μ) (hk : 0 < k) (hτ : τ ≤ 1/2)
    (hRange : τ*(Fintype.card W:ℝ) ≤ (k:ℝ)/10)
    (hError : 2*(a:ℝ)+1 ≤ (k:ℝ)/5)
    (hLarge : (k:ℝ) < (μ*(Fintype.card W:ℝ))^2)
    (hDegree : ∀ w, (k:ℝ)-2*a-1 ≤ Q.degree w)
    (hExpand : ExpandsInside Q μ τ univ)
    (hEH : Disjoint E (H.map e)) (hEQ : Disjoint E (Q.map e))
    (hCap : ∀ v, (E ⊔ Q.map e).degree v ≤ k)
    (hNo : ∀ S : Finset V, internalEdges (E ⊔ H.map e) S ≤ k*(S.card/2)) :
    ∀ S : Finset V, internalEdges (E ⊔ Q.map e) S ≤ k*(S.card/2) := by
  intro S
  let T := univ.filter fun w => e w ∈ S
  have hTS : T.map e ⊆ S := fun _ h => by
    obtain ⟨w,hw,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hw).2
  have hTC : (Tᶜ : Finset W).map e ⊆ Sᶜ := fun _ h => by
    obtain ⟨w,hw,rfl⟩ := mem_map.mp h
    exact mem_compl.mpr (fun hs => (mem_compl.mp hw) (mem_filter.mpr ⟨mem_univ _,hs⟩))
  have hAdj (x y : W) : (Q.map e).Adj (e x) (e y) ↔ Q.Adj x y := by simp
  have hCut : cutEdges Q T ≤ cutEdges (E ⊔ Q.map e) S := by
    rw [← incidences_compl_self,← incidences_compl_self,
      ← incidences_map_induced Q (Q.map e) e hAdj]
    apply (incidences_mono (Q.map e) hTS hTC).trans
    unfold incidences
    apply sum_le_sum
    intro v _
    rw [neighboursIn_eq_filter_card,neighboursIn_eq_filter_card]
    apply card_le_card
    intro x hx
    obtain ⟨hxS,hxQ⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS,Or.inr hxQ⟩
  by_cases hOdd : Odd S.card
  · by_contra! hBad
    have hNot : cutEdges (E ⊔ Q.map e) S < k := by
      have h := odd_internal_bound_iff_cut_deficit (E ⊔ Q.map e) k hCap S hOdd
      omega
    have hNotT : cutEdges Q T < k := hCut.trans_lt hNot
    have hExtreme : T.card ≤ 1 ∨ Tᶜ.card ≤ 1 := by
      by_contra! hBoth
      have hTc := card_add_card_compl T
      by_cases hFirst : T.card ≤ Tᶜ.card
      · have ht : 2*T.card ≤ Fintype.card W := by omega
        have htR : (2:ℝ)*(T.card:ℝ) ≤ Fintype.card W := by exact_mod_cast ht
        have h := replacement_cut_gt_of_two_le Q μ τ k a hμ (by exact_mod_cast hk)
          hτ hRange hError hLarge hDegree hExpand T (by omega) (by linarith only [htR])
        exact (not_lt_of_ge (by exact_mod_cast hNotT.le : (cutEdges Q T:ℝ) ≤ k)) h
      · have ht : 2*Tᶜ.card ≤ Fintype.card W := by omega
        have htR : (2:ℝ)*(Tᶜ.card:ℝ) ≤ Fintype.card W := by exact_mod_cast ht
        have h := replacement_cut_gt_of_two_le Q μ τ k a hμ (by exact_mod_cast hk)
          hτ hRange hError hLarge hDegree hExpand Tᶜ (by omega) (by linarith only [htR])
        have hEq : cutEdges Q Tᶜ = cutEdges Q T := by
          rw [← incidences_compl_self,← incidences_compl_self,compl_compl,incidences_comm]
        rw [hEq] at h
        exact (not_lt_of_ge (by exact_mod_cast hNotT.le : (cutEdges Q T:ℝ) ≤ k)) h
    have hSmall : internalEdges Q T ≤ internalEdges H T := by
      rcases hExtreme with h₀ | h₁
      · have h : internalEdges Q T = 0 := by
          unfold internalEdges
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro f hf
          obtain ⟨hEdge,hSub⟩ := mem_filter.mp hf
          have hCard := (card_le_card hSub).trans h₀
          have hTwo : f.toFinset.card = 2 := by
            induction f using Sym2.inductionOn with
            | hf x y =>
              have hNe := Q.ne_of_adj (mem_edgeFinset.mp hEdge)
              simp [Sym2.toFinset_mk_eq,hNe]
          omega
        simp [h]
      · exact replacement_internalEdges_le_near_full H R Q m r k hOrder hReg hMin hMax
          hGap hQR T h₁
    have hCompare : internalEdges (E ⊔ Q.map e) S ≤ internalEdges (E ⊔ H.map e) S := by
      rw [comparison_internalEdges_sup E (Q.map e) hEQ,comparison_internalEdges_sup E (H.map e) hEH,
        comparison_internalEdges_map Q e S,comparison_internalEdges_map H e S]
      exact Nat.add_le_add_left hSmall _
    exact (not_le_of_gt hBad) (hCompare.trans (hNo S))
  · exact even_internal_bound (E ⊔ Q.map e) k hCap S (Nat.not_odd_iff_even.mp hOdd)

end OverfullWork.ChenShan
