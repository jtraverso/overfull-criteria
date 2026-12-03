module

public import OverfullWork.ChenShanBoundaryResourceDisjoint

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph.GeneralCopies ShannonColouring
open scoped Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem boundary_copy_mem_iff_incident (G : MultiGraph V) (e : Copies G) (v : V) :
    v ∈ e.1 ↔ Incident (ends G) e v := by
  rw [← endpoints_eq e.1,Sym2.mem_iff]
  exact or_congr eq_comm eq_comm

theorem boundary_join_copy_in_core (G : MultiGraph V) (A B : Finset V) (e : Copies G)
    (he : e ∈ boundaryResourceCopies G A B (.inl none)) {v : V}
    (hv : Incident (ends G) e v) : v ∈ A ∪ B := by
  obtain ⟨⟨x,y⟩,hxy,heq⟩ := mem_image.mp (mem_filter.mp he).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have h := (boundary_copy_mem_iff_incident G e v).mpr hv
  rw [← heq,Sym2.mem_iff] at h
  exact h.elim (fun h => h ▸ mem_union_left B hx) (fun h => h ▸ mem_union_right A hy)

theorem boundary_pair_copy_membership (G : MultiGraph V) (A B : Finset V)
    (p : {p : Sym2 ↥((A ∪ B)ᶜ : Finset V) // ¬ p.IsDiag}) (e : Copies G)
    (he : e ∈ boundaryResourceCopies G A B (.inl (some p))) {v : V}
    (hv : Incident (ends G) e v) : ∃ z ∈ p.val, z.val = v := by
  have heq : e.1 = Sym2.map Subtype.val p.val := mem_singleton.mp (mem_filter.mp he).2
  exact Sym2.mem_map.mp (heq ▸ (boundary_copy_mem_iff_incident G e v).mpr hv)

private theorem matching_internal_edges_disjoint (M : SimpleGraph V) (A B Z : Finset V)
    (hPerfect : ∀ v, ∃! w, M.Adj v w)
    {p q : {p : Sym2 ↥Z // ¬ p.IsDiag}}
    (hp : p ∈ (boundaryPatternOfMatching M A B Z).internalPairs)
    (hq : q ∈ (boundaryPatternOfMatching M A B Z).internalPairs)
    {z : ↥Z} (hzp : z ∈ p.val) (hzq : z ∈ q.val) : p = q := by
  obtain ⟨x,hx⟩ := Sym2.mem_iff_exists.mp hzp
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hzq
  have hx' : z ≠ x := by simpa [hx] using p.property
  have hy' : z ≠ y := by simpa [hy] using q.property
  have hp' : (⟨s(z,x),by simpa using hx'⟩ : {p : Sym2 ↥Z // ¬ p.IsDiag}) = p :=
    Subtype.ext hx.symm
  have hq' : (⟨s(z,y),by simpa using hy'⟩ : {p : Sym2 ↥Z // ¬ p.IsDiag}) = q :=
    Subtype.ext hy.symm
  have ha := (boundaryPattern_internalPair M A B Z z x hx').mp (hp' ▸ hp)
  have hb := (boundaryPattern_internalPair M A B Z z y hy').mp (hq' ▸ hq)
  have he : x = y := Subtype.ext ((hPerfect z.val).unique ha hb)
  exact Subtype.ext (by rw [hx,hy,he])

/-- A selected pattern requesting an exceptional pair consumes its
two vertices. Two distinct pairs of this pattern cannot share one. -/
theorem boundary_seed_slots_separate {I : Type*} (G : MultiGraph V) (A B : Finset V)
    (M : I → SimpleGraph V) (hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
    (P : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V))
    (hRealized : ∃ i, boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ = P)
    {j j' : Option {p : Sym2 ↥((A ∪ B)ᶜ : Finset V) // ¬ p.IsDiag}} (hne : j ≠ j')
    (hj : boundaryResourceUsed (.inl j) P = true)
    (hj' : boundaryResourceUsed (.inl j') P = true)
    {e e' : Copies G} (he : e ∈ boundaryResourceCopies G A B (.inl j))
    (he' : e' ∈ boundaryResourceCopies G A B (.inl j')) (v : V)
    (hv : Incident (ends G) e v) (hv' : Incident (ends G) e' v) : False := by
  cases j with
  | none =>
    cases j' with
    | none => exact hne rfl
    | some q =>
      obtain ⟨z,_,rfl⟩ := boundary_pair_copy_membership G A B q e' he' hv'
      exact (mem_compl.mp z.property) (boundary_join_copy_in_core G A B e he hv)
  | some p =>
    cases j' with
    | none =>
      obtain ⟨z,_,rfl⟩ := boundary_pair_copy_membership G A B p e he hv
      exact (mem_compl.mp z.property) (boundary_join_copy_in_core G A B e' he' hv')
    | some q =>
      obtain ⟨z,hzp,hz⟩ := boundary_pair_copy_membership G A B p e he hv
      obtain ⟨w,hwq,hw⟩ := boundary_pair_copy_membership G A B q e' he' hv'
      have hzw : z = w := Subtype.ext (hz.trans hw.symm)
      obtain ⟨i,rfl⟩ := hRealized
      have hp : p ∈ (boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ).internalPairs :=
        (boundary_resource_uses_pair _ _).mp hj
      have hq : q ∈ (boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ).internalPairs :=
        (boundary_resource_uses_pair _ _).mp hj'
      exact hne (congrArg some (matching_internal_edges_disjoint (M i) A B (A ∪ B)ᶜ
        (hPerfect i) hp hq hzp (hzw.symm ▸ hwq)))

/-- Every color selected with positive count has a representative in
the original weighted family. -/
theorem boundary_pattern_realized_of_count {I Z : Type*} [Fintype I]
    (patterns : I → BoundaryPattern Z) (weight : I → ℝ)
    (p p₀ : BoundaryPattern Z) (r₀ m : ℕ) (η : ℝ) (hη : η ≤ 1)
    (hm : 0 < m)
    (hCount : (m : ℝ) ≤ (1 - η) * unreservedPatternWeight
      (boundaryPatternWeight patterns weight) p₀ r₀ p) :
    ∃ i, patterns i = p := by
  by_contra! h
  have hMass : boundaryPatternWeight patterns weight p = 0 := by
    simp [boundaryPatternWeight,h]
  have hNonpos : unreservedPatternWeight (boundaryPatternWeight patterns weight) p₀ r₀ p ≤ 0 := by
    simp only [unreservedPatternWeight,hMass,sub_nonpos]
    split <;> positivity
  exact (not_le_of_gt (by exact_mod_cast hm : (0 : ℝ) < m))
    (hCount.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hη) hNonpos))

noncomputable local instance (G : MultiGraph V) : DecidableEq (Copies G) := Classical.decEq _

set_option maxHeartbeats 1500000 in
/-- Choose all exceptional-pair and joining copies simultaneously.
The realization of the selected patterns certifies that the chosen
seed of each color is a matching, for any choices of actual copies. -/
theorem exists_concrete_boundary_seeds {I : Type*} (G : MultiGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (M : I → SimpleGraph V) (hPerfect : ∀ i v, ∃! w, (M i).Adj v w)
    (count : BoundaryPattern ↥((A ∪ B)ᶜ : Finset V) → ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hRealized : ∀ p, 0 < count p → ∃ i, boundaryPatternOfMatching (M i) A B (A ∪ B)ᶜ = p)
    (hBudget : ∀ j, patternDemand boundaryResourceUsed (fun p => count p) (.inl j) ≤
      (1 - η) * (boundaryResourceCopies G A B (.inl j)).card) :
    let copies := fun j => boundaryResourceCopies G A B (.inl j)
    ∃ A₀ : BoundaryColor count → Finset (Copies G),
      (∀ c e, e ∈ A₀ c → ∃ j, e ∈ copies j) ∧
      (∀ c v, (quotientIncidences (ends G) (A₀ c) v).card ≤ 1) ∧
      (∀ c c', c ≠ c' → Disjoint (A₀ c) (A₀ c')) ∧
      (∀ c j, ((A₀ c) ∩ copies j).card =
        if c ∈ boundaryResourceColors count (.inl j) then 1 else 0) := by
  intro copies
  let colors := fun j => boundaryResourceColors count (.inl j)
  obtain ⟨A₀,hSub,hMatch,hDis,hSlots⟩ := exists_boundary_seed_matchings univ colors copies (ends G)
    (fun j _ => by
      have h := hBudget j
      have hn : (0 : ℝ) ≤ (copies j).card := Nat.cast_nonneg _
      rw [← boundary_resource_colors_card] at h
      have h₁ := h.trans (mul_le_of_le_one_left hn (by linarith))
      exact_mod_cast h₁)
    (fun _ _ _ _ h => boundary_resource_copies_disjoint G A B hAB (fun h' => h (Sum.inl_injective h')))
    (fun j _ j' _ hne c hc hc' e he e' he' v hv hv' =>
      boundary_seed_slots_separate G A B M hPerfect c.1
        (hRealized c.1 (Nat.zero_lt_of_lt c.2.isLt)) hne
        (mem_filter.mp hc).2 (mem_filter.mp hc').2 he he' v hv hv')
  refine ⟨A₀,?_,hMatch,hDis,?_⟩
  · intro c e he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hSub c he)
    exact ⟨j,hj⟩
  · intro c j
    have h := hSlots c j (mem_univ j)
    by_cases hc : c ∈ colors j
    · rw [ite_eq_left hc] at h ⊢
      exact h
    · rw [ite_eq_right hc] at h ⊢
      exact h

end OverfullWork.ChenShan
