module

public import OverfullWork.InducedEdgeExchange
public import OverfullWork.KLOSRobustComponents

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore OddCutDeficit RobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge comparison of (4.4), on the entire core or when a
single core vertex is missing. The replacement sits inside an
(r)-regular graph, while the old core has minimum degree (r+1). -/
theorem replacement_internalEdges_le_near_full
    (H R Q : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel R.Adj] [DecidableRel Q.Adj]
    (m r k : ℕ) (hOrder : Fintype.card V = 2*m) (hReg : ∀ v, R.degree v = r)
    (hMin : ∀ v, r+1 ≤ H.degree v) (hMax : ∀ v, H.degree v ≤ k)
    (hGap : k ≤ m+r) (hQR : Q ≤ R) (X : Finset V) (hX : Xᶜ.card ≤ 1) :
    internalEdges Q X ≤ internalEdges H X := by
  have hMono : internalEdges Q X ≤ internalEdges R X := by
    apply card_le_card
    intro e he
    obtain ⟨he,hS⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono hQR (mem_edgeFinset.mp he)),hS⟩
  have hAll (G : SimpleGraph V) [DecidableRel G.Adj] :
      2*internalEdges G univ = ∑ v, G.degree v := by
    have he := incidences_self G (univ : Finset V)
    rw [← he]
    unfold incidences
    apply sum_congr rfl
    intro v _
    rw [neighboursIn_eq_filter_card, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  have hR : internalEdges R (univ : Finset V) = m*r := by
    have h : 2*internalEdges R univ = 2*(m*r) := by
      calc
        _ = ∑ v, R.degree v := hAll R
        _ = Fintype.card V*r := by simp [hReg]
        _ = _ := by rw [hOrder,Nat.mul_assoc]
    omega
  have hH : m*(r+1) ≤ internalEdges H (univ : Finset V) := by
    have h : 2*(m*(r+1)) ≤ 2*internalEdges H univ := by
      calc
        _ = Fintype.card V*(r+1) := by rw [hOrder,Nat.mul_assoc]
        _ = ∑ _v : V, (r+1) := by simp
        _ ≤ ∑ v, H.degree v := sum_le_sum (fun v _ => hMin v)
        _ = _ := (hAll H).symm
    omega
  apply hMono.trans
  by_cases he : X = univ
  · rw [he,hR]
    exact (Nat.mul_le_mul_left m (Nat.le_succ r)).trans hH
  · have hComplement : Xᶜ.card = 1 := by
      have h : Xᶜ.card ≠ 0 := by
        intro hc
        apply he
        have h := card_add_card_compl X
        apply eq_univ_of_card
        omega
      omega
    obtain ⟨v,hv⟩ := card_eq_one.mp hComplement
    have hX' : X = (univ : Finset V).erase v := by
      ext w
      have h : w ∈ Xᶜ ↔ w = v := by simp [hv]
      simpa only [mem_erase,mem_univ,and_true,mem_compl,not_not] using (not_iff_not.mpr h)
    have hErase (G : SimpleGraph V) [DecidableRel G.Adj] :
        internalEdges G X + G.degree v = internalEdges G univ := by
      have hh := InducedEdgeExchange.internal_edges_erase_add G univ v (mem_univ v)
      rw [← hX'] at hh
      have hN : Plantholt.nbIn G univ v = G.neighborFinset v := by
        ext w
        simp [Plantholt.nbIn,mem_neighborFinset]
      simpa only [hN,card_neighborFinset_eq_degree] using hh
    have hR' := hErase R
    have hH' := hErase H
    rw [hReg,hR] at hR'
    have hMax' := hMax v
    rw [Nat.mul_succ] at hH
    omega

end OverfullWork.ChenShan
