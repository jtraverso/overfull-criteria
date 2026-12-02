module

public import OverfullWork.ChenShanPerfectMatchingMarginals
public import OverfullWork.ChenShanInducedTutte

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The positive support graph of a loopless fractional matching vector. -/
def FractionalPerfectMatching.supportGraph {x : Sym2 V → ℝ}
    (h : FractionalPerfectMatching x) : SimpleGraph V where
  Adj v w := 0 < x s(v,w)
  symm := ⟨fun _ _ hvw => Sym2.eq_swap ▸ hvw⟩
  loopless := ⟨fun v hv => (not_lt_of_ge (le_of_eq (h.loopless s(v,v) (by simp)))) hv⟩

/-- A feasible fractional vector has a perfect matching in its
positive support. The odd components of any vertex deletion each
send at least one unit to the deleted vertices, whose row sums are one. -/
theorem FractionalPerfectMatching.exists_perfect_matching_in_support
    {x : Sym2 V → ℝ} (h : FractionalPerfectMatching x) :
    ∃ M : h.supportGraph.Subgraph, M.IsPerfectMatching := by
  let G := h.supportGraph
  apply (tutte_induce_complement G).mpr
  intro Y
  let F := G.induce Yᶜ
  let Q := F.oddComponents.toFinset
  let emb : ↥Yᶜ ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let part (c : F.ConnectedComponent) := c.supp.toFinset.map emb
  have hMember (c : F.ConnectedComponent) (v : ↥Yᶜ) :
      v.val ∈ part c ↔ v ∈ c.supp := by
    simp only [part,mem_map,Set.mem_toFinset]
    exact ⟨fun ⟨w,hw,he⟩ => (emb.injective he) ▸ hw,fun hv => ⟨v,hv,rfl⟩⟩
  have hDisjoint : ∀ c ∈ Q, ∀ d ∈ Q, c ≠ d → Disjoint (part c) (part d) := by
    intro c _ d _ hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact hne (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hu) ((hMember d u).mp hw))
  have hPart (c : F.ConnectedComponent) : part c ⊆ Y.toFinsetᶜ := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact mem_compl.mpr (fun hy => w.property (Set.mem_toFinset.mp hy))
  have hLeave (c : F.ConnectedComponent) (v w : V) (hv : v ∈ part c)
      (hw : w ∉ part c) (hy : w ∉ Y) : x s(v,w) = 0 := by
    by_contra hn
    obtain ⟨v',hv',rfl⟩ := mem_map.mp hv
    let w' : ↥Yᶜ := ⟨w,hy⟩
    have ha : F.Adj v' w' := lt_of_le_of_ne (h.nonneg _) (Ne.symm hn)
    have hvC := (ConnectedComponent.mem_supp_iff c v').mp (Set.mem_toFinset.mp hv')
    have hwC := (ConnectedComponent.sound ha.reachable).symm.trans hvC
    exact hw ((hMember c w').mpr ((ConnectedComponent.mem_supp_iff c w').mpr hwC))
  have hLower (c : F.ConnectedComponent) (hc : c ∈ Q) :
      1 ≤ ∑ u ∈ part c, ∑ v ∈ Y.toFinset, x s(u,v) := by
    have hOdd : Odd (part c).card := by
      rw [card_map,← Set.ncard_eq_toFinset_card']
      have hc' : c ∈ F.oddComponents := Set.mem_toFinset.mp hc
      exact hc'
    have hCut := h.odd_cut (part c) hOdd
    apply hCut.trans_eq
    apply sum_congr rfl
    intro u hu
    symm
    apply sum_subset
    · intro v hv
      exact mem_compl.mpr (fun hvc => (mem_compl.mp (hPart c hvc)) hv)
    · intro v hv hy
      exact hLeave c u v hu (mem_compl.mp hv) (fun hY => hy (Set.mem_toFinset.mpr hY))
  have hTop : (∑ c ∈ Q, ∑ u ∈ part c, ∑ v ∈ Y.toFinset, x s(u,v)) ≤ (Y.toFinset.card:ℝ) := by
    rw [← sum_biUnion hDisjoint,sum_comm]
    calc
      _ ≤ ∑ v ∈ Y.toFinset, ∑ u : V, x s(u,v) := by
        exact sum_le_sum (fun v _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => h.nonneg _))
      _ = _ := by
        have hRow (v : V) : (∑ u, x s(u,v)) = 1 := by
          simpa only [Sym2.eq_swap] using h.degree v
        simp only [hRow,sum_const,nsmul_eq_mul,mul_one]
  have hCount := (sum_le_sum (s := Q) (fun c hc => hLower c hc)).trans hTop
  simp only [sum_const,nsmul_eq_mul,mul_one] at hCount
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  exact_mod_cast hCount

end OverfullWork.ChenShan
