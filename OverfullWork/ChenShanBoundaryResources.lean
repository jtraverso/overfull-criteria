module

public import OverfullWork.ChenShanBoundaryMatchingAssembly

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

/-- The two types of initial slots are an exceptional pair and the
optional joining copy. The remaining resources join an exceptional
vertex to its assigned core. -/
abbrev BoundaryResource (Z : Type*) :=
  Option {p : Sym2 Z // ¬ p.IsDiag} ⊕ (Z × Bool)

noncomputable def boundaryResourceUsed {Z : Type*} (j : BoundaryResource Z)
    (p : BoundaryPattern Z) : Bool :=
  match j with
  | .inl none => p.joiningOdd
  | .inl (some e) => decide (e ∈ p.internalPairs)
  | .inr (z,b) => decide ((¬ ∃ e ∈ p.internalPairs, z ∈ e.val) ∧ p.assignedSecond z = b)

theorem boundary_resource_uses_pair {Z : Type*} (p : BoundaryPattern Z)
    (e : {p : Sym2 Z // ¬ p.IsDiag}) :
    boundaryResourceUsed (.inl (some e)) p = true ↔ e ∈ p.internalPairs := by
  simp [boundaryResourceUsed]

theorem boundary_resource_uses_bundle {Z : Type*} (p : BoundaryPattern Z) (z : Z) (b : Bool) :
    boundaryResourceUsed (.inr (z,b)) p = true ↔
      (¬ ∃ e ∈ p.internalPairs, z ∈ e.val) ∧ p.assignedSecond z = b := by
  simp [boundaryResourceUsed]

/-- A selected color carries both its boundary pattern and its index
among the copies of that pattern requested by the selection. -/
abbrev BoundaryColor {Z : Type*} (count : BoundaryPattern Z → ℕ) :=
  Σ p : BoundaryPattern Z, Fin (count p)

noncomputable def boundaryResourceColors {Z : Type*} [Fintype Z]
    (count : BoundaryPattern Z → ℕ) (j : BoundaryResource Z) : Finset (BoundaryColor count) :=
  univ.filter (fun c => boundaryResourceUsed j c.1 = true)

theorem boundary_resource_colors_card {Z : Type*} [Fintype Z]
    (count : BoundaryPattern Z → ℕ) (j : BoundaryResource Z) :
    ((boundaryResourceColors count j).card : ℝ) =
      patternDemand boundaryResourceUsed (fun p => count p) j := by
  unfold boundaryResourceColors patternDemand
  rw [card_filter,Fintype.sum_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : boundaryResourceUsed j p = true <;> simp [h]

section Resources

variable {V : Type*} [Fintype V]

noncomputable def boundaryResourceEdges (A B : Finset V)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) : Finset (Sym2 V) :=
  match j with
  | .inl none => (A ×ˢ B).image (fun e => s(e.1,e.2))
  | .inl (some p) => {Sym2.map Subtype.val p.val}
  | .inr (z,b) => (if b then B else A).image (fun v => s(z.val,v))

noncomputable def boundaryResourceCopies (G : MultiGraph V) (A B : Finset V)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) : Finset (Copies G) :=
  univ.filter (fun e => e.1 ∈ boundaryResourceEdges A B j)

theorem boundary_resource_copy_count (G : MultiGraph V) (A B : Finset V)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V)) :
    (boundaryResourceCopies G A B j).card = ∑ e ∈ boundaryResourceEdges A B j, G.mult e := by
  rw [boundaryResourceCopies, ← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl (fun e _ => edge_fibre_card G e)

set_option maxHeartbeats 1000000 in
theorem boundary_resource_used_by_matching (M : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hMatch : ∀ x, ∃! y, M.Adj x y)
    (j : BoundaryResource ↥((A ∪ B)ᶜ : Finset V))
    (hUses : boundaryResourceUsed j (boundaryPatternOfMatching M A B (A ∪ B)ᶜ) = true) :
    ∃ e ∈ boundaryResourceEdges A B j, e ∈ M.edgeFinset := by
  let Z := (A ∪ B)ᶜ
  let P := boundaryPatternOfMatching M A B Z
  rcases j with (_ | ⟨z,b⟩)
  · rename_i j
    cases j with
    | none =>
      have hOdd := (boundaryPattern_joiningOdd M A B Z).mp hUses
      obtain ⟨e,he⟩ := card_pos.mp hOdd.pos
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hAdj : (M.between (A : Set V) (B : Set V)).Adj x y := by
          simpa only [mem_edgeFinset,mem_edgeSet] using he
        obtain ⟨hM,hAB'⟩ := between_adj.mp hAdj
        change (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) at hAB'
        refine ⟨s(x,y),?_,by simpa only [mem_edgeFinset,mem_edgeSet] using hM⟩
        change s(x,y) ∈ (A ×ˢ B).image _
        rcases hAB' with h | h
        · exact mem_image.mpr ⟨(x,y),mem_product.mpr h,rfl⟩
        · exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨h.2,h.1⟩,Sym2.eq_swap⟩
    | some p =>
      have hp : p ∈ P.internalPairs := by
        simpa only [boundaryResourceUsed,decide_eq_true_eq] using hUses
      rcases p with ⟨e,hDiag⟩
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hxy : x ≠ y := by simpa using hDiag
        have hAdj := (boundaryPattern_internalPair M A B Z x y hxy).mp hp
        exact ⟨s(x.val,y.val),by simp [boundaryResourceEdges,Sym2.map_mk],
          by simpa only [mem_edgeFinset,mem_edgeSet] using hAdj⟩
  · have hReq : (¬ ∃ p ∈ P.internalPairs, z ∈ p.val) ∧ P.assignedSecond z = b := by
      simpa only [boundaryResourceUsed,decide_eq_true_eq] using hUses
    have hNo (y : V) (hy : y ∈ Z) : ¬ M.Adj z.val y := by
      intro hAdj
      let w : ↥Z := ⟨y,hy⟩
      have hzw : z ≠ w := fun h => hAdj.ne (congrArg Subtype.val h)
      let pair : {p : Sym2 ↥Z // ¬ p.IsDiag} := ⟨s(z,w),by simpa using hzw⟩
      exact hReq.1 ⟨pair,(boundaryPattern_internalPair M A B Z z w hzw).mpr hAdj,
        Sym2.mem_iff.mpr (Or.inl rfl)⟩
    have hMate : ∃ y ∈ (if b then B else A), M.Adj z.val y := by
      cases b
      · exact (boundaryPattern_assignedFirst M A B Z (union_compl _) hAB hMatch z hNo).mp hReq.2
      · exact (boundaryPattern_assignedSecond M A B Z z).mp hReq.2
    obtain ⟨y,hy,hAdj⟩ := hMate
    exact ⟨s(z.val,y),mem_image.mpr ⟨y,hy,rfl⟩,
      by simpa only [mem_edgeFinset,mem_edgeSet] using hAdj⟩

set_option maxHeartbeats 1500000 in
/-- Concrete resource sets and requests supply the witness hypothesis
of the numerical selection theorem. -/
theorem select_boundary_patterns_with_copy_budgets
    {I : Type*} [Fintype I] (G : MultiGraph V) (M : I → SimpleGraph V)
    (weight : I → ℝ) (k a t : ℕ) (hWeight : ∀ i, 0 ≤ weight i)
    (hTotal : (∑ i, weight i) = k)
    (hMarg : ∀ e : Sym2 V, (∑ i, if e ∈ (M i).edgeFinset then weight i else 0) = G.mult e)
    (hPerfect : ∀ i v, ∃! u, (M i).Adj v u)
    (A B : Finset V) (hAB : Disjoint A B)
    (p₀ : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let Z := (A ∪ B)ᶜ
    let pWeight := boundaryPatternWeight (fun i => boundaryPatternOfMatching (M i) A B Z) weight
    let r₀ := ⌊pWeight p₀ / 2⌋₊
    ∃ count : BoundaryPattern ↥Z → ℕ,
      (∀ p, (count p : ℝ) ≤ (1 - η) * unreservedPatternWeight pWeight p₀ r₀ p) ∧
      (∀ j, patternDemand boundaryResourceUsed (fun p => count p) j ≤
        (1 - η) * (boundaryResourceCopies G A B j).card) ∧
      (∀ j, boundaryResourceUsed j p₀ = true →
        (r₀ : ℝ) + patternDemand boundaryResourceUsed (fun p => count p) j ≤
          (boundaryResourceCopies G A B j).card) ∧
      (∀ z b p, 0 < count p → boundaryResourceUsed (.inr (z,b)) p = true →
        ((t : ℝ) + 2) * a ≤ η * (boundaryResourceCopies G A B (.inr (z,b))).card) ∧
      (∀ x : BoundaryWholeCut ↥Z, Even (boundaryWholeShore A B x).card →
        (2 : ℝ) * a ≤ (G.cutSize (boundaryWholeShore A B x) : ℝ) -
          ∑ p, (count p : ℝ) * boundaryPatternCut p x.2.2 x.1 x.2.1 ∨
        ∀ p, 0 < count p → boundaryPatternCut p x.2.2 x.1 x.2.1 = 0) ∧
      r₀ + (∑ p, count p) ≤ k ∧
      (k : ℝ) - (∑ p, (count p : ℝ)) ≤
        r₀ + (η * k + boundaryPatternBound Z.card +
          (((2 * Z.card : ℕ) : ℝ) * (((t : ℝ) + 2) * a) + (2 : ℝ) ^ (Z.card + 2) * (2 * a)) / η) := by
  intro Z pWeight r₀
  let bundles : Finset (BoundaryResource ↥Z) :=
    (univ : Finset (↥Z × Bool)).map Function.Embedding.inr
  obtain ⟨m,hM,hDemand,hStay,hBundles,hTests,hK,hFinal⟩ :=
    select_boundary_patterns_in_multigraph G M weight k a t hWeight hTotal hMarg hPerfect
      A B hAB p₀ bundles (boundaryResourceEdges A B) boundaryResourceUsed
      (fun j i => boundary_resource_used_by_matching (M i) A B hAB (hPerfect i) j)
      η hη hη₁
  have hCap (j : BoundaryResource ↥Z) :
      ((boundaryResourceCopies G A B j).card : ℝ) = ∑ e ∈ boundaryResourceEdges A B j, (G.mult e : ℝ) := by
    rw [boundary_resource_copy_count, Nat.cast_sum]
  refine ⟨m,hM,?_,?_,?_,?_,hK,?_⟩
  · intro j
    rw [hCap]
    exact hDemand j
  · intro j hj
    rw [hCap]
    exact hStay j hj
  · intro z b p hp hu
    rw [hCap]
    exact hBundles (.inr (z,b)) (mem_map.mpr ⟨(z,b),mem_univ _,rfl⟩) p hp hu
  · intro x hx
    exact hTests x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  · have hCard : bundles.card = 2 * Z.card := by
      simp [bundles,Nat.mul_comm]
    simpa only [hCard] using hFinal

end Resources

end OverfullWork.ChenShan
