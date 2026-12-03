module

public import OverfullWork.ChenShanBoundaryPatterns
public import OverfullWork.MultigraphCuts

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

private def hasEndpointsIn (A B : Finset V) (e : Sym2 V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, s(x,y) = e

private theorem hasEndpointsIn_compl (X : Finset V) (e : Sym2 V) :
    hasEndpointsIn X Xᶜ e ↔ boundaryCrosses X e := by
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨⟨x,by simp,hx⟩,⟨y,by simp,mem_compl.mp hy⟩⟩
  · rintro ⟨⟨x,hxe,hx⟩,⟨y,hye,hy⟩⟩
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    exact ⟨x,hx,y,mem_compl.mpr hy,((Sym2.mem_and_mem_iff hxy).mp ⟨hxe,hye⟩).symm⟩

private theorem sum_mult_between (G : MultiGraph V) (A B : Finset V) (hAB : Disjoint A B) :
    (∑ e ∈ univ.filter (hasEndpointsIn A B), G.mult e) =
      ∑ x ∈ A, ∑ y ∈ B, G.mult s(x,y) := by
  rw [← sum_product' A B (fun x y => G.mult s(x,y))]
  symm
  apply sum_bij (fun p _ => s(p.1,p.2))
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,p.1,hx,p.2,hy,rfl⟩
  · intro p hp q hq he
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hy'⟩ := mem_product.mp hq
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · have hxy : p.1 = q.2 := congrArg Prod.fst h
      exact (Finset.disjoint_left.mp hAB hx (hxy.symm ▸ hy')).elim
  · intro e he
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_filter.mp he).2
    exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  · intro p _
    rfl

private theorem edgeFinset_between_eq_filter (M : SimpleGraph V) (A B : Finset V) :
    (M.between (A : Set V) (B : Set V)).edgeFinset =
      M.edgeFinset.filter (hasEndpointsIn A B) := by
  ext e
  induction e using Sym2.inductionOn with
  | hf x y =>
    simp only [mem_edgeFinset,mem_edgeSet,between_adj,mem_coe,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro (h|h)
      · exact ⟨x,h.1,y,h.2,rfl⟩
      · exact ⟨y,h.2,x,h.1,Sym2.eq_swap⟩
    · rintro ⟨u,hu,v,hv,he⟩
      rcases Sym2.eq_iff.mp he with h | h
      · exact Or.inl ⟨h.1 ▸ hu,h.2 ▸ hv⟩
      · exact Or.inr ⟨h.2 ▸ hv,h.1 ▸ hu⟩

/-- Sum a scaled matching law over any family of edges. -/
theorem weighted_edge_count (M : I → SimpleGraph V) (weight : I → ℝ)
    (G : MultiGraph V)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (P : Sym2 V → Prop) :
    (∑ i, weight i * ((M i).edgeFinset.filter P).card) =
      ∑ e ∈ univ.filter P, (G.mult e:ℝ) := by
  have hCount (i : I) :
      weight i * (((M i).edgeFinset.filter P).card:ℝ) =
        ∑ e ∈ univ.filter P, if e ∈ (M i).edgeFinset then weight i else 0 := by
    rw [← sum_filter]
    have hEq : (univ.filter P).filter (fun e => e ∈ (M i).edgeFinset) = (M i).edgeFinset.filter P := by
      ext e
      simp [and_comm]
    rw [hEq,sum_const,nsmul_eq_mul,mul_comm]
  simp_rw [hCount]
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => hMarg e)

/-- Summing the edge marginals over a cut counts every crossing copy. -/
theorem matching_marginals_give_cut_sum
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (X : Finset V) :
    (∑ i, weight i * ((M i).edgeFinset.filter (boundaryCrosses X)).card) = (G.cutSize X:ℝ) := by
  rw [weighted_edge_count M weight G hMarg (boundaryCrosses X)]
  simp only [← hasEndpointsIn_compl,← Nat.cast_sum]
  rw [sum_mult_between G X Xᶜ (Finset.disjoint_left.mpr (fun _ hx hy => (mem_compl.mp hy) hx)),cutSize]

/-- The weighted number of original joins is the actual number of copies
between the cores. -/
theorem matching_marginals_give_joining_sum
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (A B : Finset V) (hAB : Disjoint A B) :
    (∑ i, weight i * (((M i).between (A : Set V) (B : Set V)).edgeFinset.card : ℝ)) =
      ((∑ x ∈ A, ∑ y ∈ B, G.mult s(x,y)) : ℝ) := by
  simp only [edgeFinset_between_eq_filter]
  rw [weighted_edge_count M weight G hMarg (hasEndpointsIn A B),← Nat.cast_sum,
    sum_mult_between G A B hAB]
  simp only [Nat.cast_sum]

/-- Retaining the parity bit of the joining count never spends more than
the original joining-copy budget. -/
theorem boundary_pattern_weighted_joining_le
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (A B : Finset V) (hAB : Disjoint A B) :
    let Z := (A ∪ B)ᶜ
    let pat := fun i => boundaryPatternOfMatching (M i) A B Z
    (∑ P, boundaryPatternWeight pat weight P * (if P.joiningOdd then 1 else 0)) ≤
      ((∑ x ∈ A, ∑ y ∈ B, G.mult s(x,y)) : ℝ) := by
  intro Z pat
  rw [sum_weighted_boundaryPattern_statistic, ← matching_marginals_give_joining_sum G M weight hMarg A B hAB]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hWeight i)
  split
  · rename_i hOdd
    have h := (boundaryPattern_joiningOdd (M i) A B Z).mp hOdd
    exact_mod_cast h.pos
  · positivity

set_option maxHeartbeats 650000 in
/-- Equation (5.18). A scaled decomposition with unit marginal mass
on each edge copy yields exactly the grouped cut count plus the
joining surplus when the two cores lie on opposite sides of the cut. -/
theorem boundary_pattern_weighted_cut_identity
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i x, ∃! y, (M i).Adj x y)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true) :
    let Z := (A ∪ B)ᶜ
    let T := (univ : Finset ↥Z).filter fun z => z.val ∈ X
    let pat := fun i => boundaryPatternOfMatching (M i) A B Z
    (G.cutSize X : ℝ) =
      (∑ P, boundaryPatternWeight pat weight P * (boundaryPatternCut P T a b:ℝ)) +
      (if a ≠ b then
        ((∑ x ∈ A, ∑ y ∈ B, G.mult s(x,y)):ℝ) -
          ∑ P, boundaryPatternWeight pat weight P * (if P.joiningOdd then 1 else 0)
       else 0) := by
  intro Z T pat
  let J := fun i => ((M i).between (A : Set V) (B : Set V)).edgeFinset
  have hChoose (i : I) : ∃ K ⊆ J i, K.card = (J i).card % 2 :=
    exists_subset_card_eq (Nat.mod_le _ _)
  choose K hSub hMod using hChoose
  have hEq := weighted_boundary_compression_cut_count a b hAB hA hB M weight
    (fun P => boundaryPatternCut P T a b) K hSub hMod
    (fun i => boundary_compressed_cut_is_pattern_statistic (M i) A B X a b hAB hA hB
      (hPerfect i) (K i) (hSub i) (hMod i))
  have hSum := matching_marginals_give_cut_sum G M weight hMarg X
  have hJoin := matching_marginals_give_joining_sum G M weight hMarg A B hAB
  change (∑ i, weight i * (J i).card) = _ at hJoin
  rw [hSum,hJoin] at hEq
  simpa only [pat,Z] using hEq

/-- The pattern contribution in (5.18) is dominated by the actual cut,
since compression discards only a nonnegative joining surplus. -/
theorem boundary_pattern_weighted_cut_le
    (G : MultiGraph V) (M : I → SimpleGraph V) (weight : I → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i x, ∃! y, (M i).Adj x y)
    (A B X : Finset V) (a b : Bool) (hAB : Disjoint A B)
    (hA : ∀ v ∈ A, v ∈ X ↔ a = true) (hB : ∀ v ∈ B, v ∈ X ↔ b = true) :
    let Z := (A ∪ B)ᶜ
    let T := (univ : Finset ↥Z).filter fun z => z.val ∈ X
    let pat := fun i => boundaryPatternOfMatching (M i) A B Z
    (∑ P, boundaryPatternWeight pat weight P * (boundaryPatternCut P T a b : ℝ)) ≤ G.cutSize X := by
  intro Z T pat
  rw [boundary_pattern_weighted_cut_identity G M weight hMarg hPerfect A B X a b hAB hA hB]
  apply le_add_of_nonneg_right
  split
  · exact sub_nonneg.mpr (boundary_pattern_weighted_joining_le G M weight hWeight hMarg A B hAB)
  · exact le_rfl

end OverfullWork.ChenShan
