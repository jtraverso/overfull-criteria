module

public import OverfullWork.ChenShanPerfectMatchingPivot

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

universe u

private theorem adjacency_unique_of_degree_one {V : Type*} [Fintype V]
    (M : SimpleGraph V) (hM : ∀ v, M.degree v = 1) (u : V) : ∃! v, M.Adj u v := by
  have h := hM u
  rw [← card_neighborFinset_eq_degree,card_eq_one] at h
  obtain ⟨v,hv⟩ := h
  have hAdj (w : V) : M.Adj u w ↔ w = v := by
    rw [← mem_neighborFinset,hv,mem_singleton]
  exact ⟨v,(hAdj v).mpr rfl,fun w hw => (hAdj w).mp hw⟩

private theorem degree_one_of_unique_adjacency {V : Type*} [Fintype V] (M : SimpleGraph V)
    (h : ∀ u, ∃! v, M.Adj u v) (u : V) : M.degree u = 1 := by
  obtain ⟨v,hv,huniq⟩ := h u
  rw [← card_neighborFinset_eq_degree,card_eq_one]
  refine ⟨v,?_⟩
  ext w
  simp only [mem_neighborFinset,mem_singleton]
  exact ⟨huniq w,fun h => h.symm ▸ hv⟩

/-- Summing after splitting law entries over crossing labels preserves
any marginal that depends only on the original index. -/
private theorem sum_refined_matching_law {I E : Type*} [Fintype I] [Fintype E]
    (w : I → E → ℝ) (p : I → ℝ) (h : ∀ i, (∑ e, w i e) = p i) (P : I → Prop) :
    (∑ s : I × E, if P s.1 then w s.1 s.2 else 0) = ∑ i, if P i then p i else 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  split_ifs
  · exact h i
  · simp

private theorem refined_law_label_total {I E : Type*} [Fintype I] [Fintype E]
    (w : I → E → ℝ) (e : E) :
    (∑ s ∈ univ.filter (fun s : I × E => s.2 = e), w s.1 s.2) = ∑ i, w i e := by
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp

private theorem indicator_mul_eq_if {V : Type*} [Fintype V] (M : SimpleGraph V)
    (w : ℝ) (u v : V) :
    w * perfectMatchingIndicator M s(u,v) = if M.Adj u v then w else 0 := by
  simp only [perfectMatchingIndicator,mem_edgeSet]
  split_ifs <;> simp

/-- Decompositions on the two contractions of the same cut determine
a decomposition of the original fractional vector. -/
theorem perfectMatchingConvexLaw_of_contracted_laws {V : Type u} [Fintype V]
    (x : Sym2 V → ℝ) (hx : FractionalPerfectMatching x) (S : Finset V)
    (hLeft : PerfectMatchingConvexLaw (contractedMatchingVector x S))
    (hRight : PerfectMatchingConvexLaw (contractedMatchingVector x Sᶜ)) :
    PerfectMatchingConvexLaw x := by
  let A := ↥S
  let B := ↥(Sᶜ : Finset V)
  let E := A × B
  let mass (e : E) := x s(e.1.val,e.2.val)
  obtain ⟨L,p,hp,hL,hpSum,hpMarg⟩ := hLeft.restrict_support
  obtain ⟨R,q,hq,hR,hqSum,hqMarg⟩ := hRight.restrict_support
  have hpAdj (u v : Option A) : (∑ i, if (i : ↥L).val.Adj u v then p i else 0) =
      contractedMatchingVector x S s(u,v) := by
    simpa only [indicator_mul_eq_if] using hpMarg s(u,v)
  have hqAdj (u v : Option B) : (∑ i, if (i : ↥R).val.Adj u v then q i else 0) =
      contractedMatchingVector x Sᶜ s(u,v) := by
    simpa only [indicator_mul_eq_if] using hqMarg s(u,v)
  have hMassL (u : A) : (∑ e ∈ univ.filter (fun e : E => e.1 = u), mass e) =
      contractedMatchingVector x S s(none,some u) := by
    rw [sum_filter,Fintype.sum_prod_type,sum_eq_single u]
    · simp only [mass,contractedMatchingVector_none_some]
      exact (sum_subtype (Sᶜ : Finset V) (fun _ => Iff.rfl) (fun v => x s(u.val,v))).symm
    · intro v _ hne
      simp [hne]
    · simp
  have hMassR (v : B) : (∑ e ∈ univ.filter (fun e : E => e.2 = v), mass e) =
      contractedMatchingVector x Sᶜ s(none,some v) := by
    rw [sum_filter,Fintype.sum_prod_type,sum_comm,sum_eq_single v]
    · simp only [mass,contractedMatchingVector_none_some,compl_compl]
      rw [sum_subtype S (fun _ => Iff.rfl) (fun u => x s(v.val,u))]
      exact sum_congr rfl (fun u _ => congrArg x Sym2.eq_swap)
    · intro u _ hne
      simp [hne]
    · simp
  obtain ⟨p',hp',hpRow,hpCol,hpTag⟩ := refine_contracted_matching_cut_labels
    (fun i : ↥L => i.val) p mass Prod.fst (fun i => (hp i).le) (fun _ => hx.nonneg _)
    (fun i => adjacency_unique_of_degree_one i.val (hL i))
    (by intro u; convert (hpAdj none (some u)).trans (hMassL u).symm)
  obtain ⟨q',hq',hqRow,hqCol,hqTag⟩ := refine_contracted_matching_cut_labels
    (fun i : ↥R => i.val) q mass Prod.snd (fun i => (hq i).le) (fun _ => hx.nonneg _)
    (fun i => adjacency_unique_of_degree_one i.val (hR i))
    (by intro v; convert (hqAdj none (some v)).trans (hMassR v).symm)
  let I := ↥L × E
  let J := ↥R × E
  let p₀ (i : I) := p' i.1 i.2
  let q₀ (j : J) := q' j.1 j.2
  obtain ⟨hW,hPerfect,hSum,hAA,hBB,hAB⟩ := gluedCutMatching_marginals
    (fun i : I => i.1.val) (fun j : J => j.1.val)
    Prod.snd Prod.snd p₀ q₀ mass (fun i => hp' _ _) (fun j => hq' _ _)
    (by intro e; convert (refined_law_label_total p' e).trans (hpCol e))
    (by intro e; convert (refined_law_label_total q' e).trans (hqCol e))
    (fun i => adjacency_unique_of_degree_one i.1.val (hL i.1))
    (fun j => adjacency_unique_of_degree_one j.1.val (hR j.1))
    (fun i => hpTag i.1 i.2) (fun j => hqTag j.1 j.2)
    (fun u v => x s(u.val,v.val)) (fun u v => x s(u.val,v.val))
    (fun u v => (sum_refined_matching_law p' p hpRow _).trans (hpAdj (some u) (some v)))
    (fun u v => (sum_refined_matching_law q' q hqRow _).trans (hqAdj (some u) (some v)))
  let w (ij : I × J) := tightCutCoupledWeight Prod.snd Prod.snd p₀ q₀ mass ij.1 ij.2
  let M (ij : I × J) := gluedCutMatching ij.1.1.val ij.2.1.val ij.1.2.1 ij.1.2.2
  let f : B ≃ {v : V // v ∉ S} :=
    ⟨fun v => ⟨v.val,mem_compl.mp v.property⟩,fun v => ⟨v.val,mem_compl.mpr v.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let e : A ⊕ B ≃ V := (Equiv.sumCongr (Equiv.refl A) f).trans (Equiv.sumCompl (fun v => v ∈ S))
  have hw : (∑ ij, w ij) = 1 := by
    rw [Fintype.sum_prod_type]
    refine hSum.trans ?_
    change (∑ i : I, p' i.1 i.2) = 1
    rw [Fintype.sum_prod_type]
    simpa only [hpRow] using hpSum
  refine perfectMatchingConvexLaw_of_indexed x (fun ij => (M ij).map e.toEmbedding) w
    (fun ij => hW ij.1 ij.2) ?_ hw ?_
  · intro ij h v
    obtain ⟨u,rfl⟩ := e.surjective v
    have hDeg := ((M ij).degree_map_apply e.toEmbedding u).trans
      (degree_one_of_unique_adjacency (M ij) (hPerfect ij.1 ij.2 h) u)
    convert hDeg
  · intro f
    induction f using Sym2.inductionOn with
    | hf u v =>
      obtain ⟨a,rfl⟩ := e.surjective u
      obtain ⟨b,rfl⟩ := e.surjective v
      have hAdj (ij : I × J) :
          ((M ij).map e.toEmbedding).Adj (e a) (e b) ↔ (M ij).Adj a b :=
        @map_adj_apply _ _ (M ij) e.toEmbedding a b
      simp only [indicator_mul_eq_if,hAdj,Fintype.sum_prod_type]
      cases a with
      | inl a =>
        cases b with
        | inl b => exact hAA a b
        | inr b => exact hAB a b
      | inr a =>
        cases b with
        | inl b =>
          have hSym (ij : I × J) : (M ij).Adj (.inr a) (.inl b) ↔ (M ij).Adj (.inl b) (.inr a) :=
            (M ij).adj_comm _ _
          rw [show s(e (.inr a),e (.inl b)) = s(e (.inl b),e (.inr a)) from Sym2.eq_swap]
          simp only [hSym]
          convert hAB b a <;> rfl
        | inr b => exact hBB a b

/-- The perfect-matching face of Edmonds's polytope. Induct on the
order for tight contractions and on support for the other branch. -/
theorem fractionalPerfectMatching_convex_decomposition {V : Type u} [Fintype V]
    (x : Sym2 V → ℝ) (hx : FractionalPerfectMatching x) :
    PerfectMatchingConvexLaw x := by
  have hOrder (n : ℕ) :
      ∀ (W : Type u) [Fintype W], Fintype.card W = n →
        ∀ y : Sym2 W → ℝ, FractionalPerfectMatching y → PerfectMatchingConvexLaw y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ hn y hy
      apply fractionalPerfectMatching_convex_of_tight_cut_case _ y hy
      intro z hz ⟨S,hOdd,hA,hB,hTight⟩
      obtain ⟨hL,hR,hSizeL,hSizeR⟩ := hz.contract_both_sides S hOdd hTight hA hB
      rw [hn] at hSizeL hSizeR
      exact perfectMatchingConvexLaw_of_contracted_laws z hz S
        (ih _ hSizeL _ rfl _ hL) (ih _ hSizeR _ rfl _ hR)
  exact hOrder _ V rfl x hx

/-- The regular multigraph application of Theorem 3.8. Multiplicity
marginals are summed over copies with the same unordered endpoints. -/
theorem regular_multigraph_scaled_perfect_matching_law {V : Type u} [Fintype V]
    (G : SimpleGraph.MultiGraph V) (k : ℕ) (hk : 0 < k)
    (hReg : G.IsRegularOfDegree k) (hCut : ∀ S : Finset V, Odd S.card → k ≤ G.cutSize S) :
    ∃ (S : Finset (SimpleGraph V)) (w : ↥S → ℝ),
      (∀ M : ↥S, 0 < w M) ∧ (∀ M : ↥S, ∀ v, ∃! u, M.val.Adj v u) ∧
      (∑ M, w M) = k ∧
      ∀ e : Sym2 V, (∑ M : ↥S, if e ∈ M.val.edgeFinset then w M else 0) = G.mult e := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨S,p,hp,hPerfect,hSum,hMarg⟩ :=
    (fractionalPerfectMatching_convex_decomposition _ (uniform_fractionalPerfectMatching G k hk hReg hCut)).restrict_support
  let w (M : ↥S) := (k:ℝ)*p M
  refine ⟨S,w,fun M => mul_pos hk' (hp M),
    fun M => adjacency_unique_of_degree_one M.val (hPerfect M),?_,?_⟩
  · simp only [w,← mul_sum,hSum,mul_one]
  · intro e
    calc
      _ = (k:ℝ)*(∑ M : ↥S, p M * perfectMatchingIndicator M.val e) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro M _
        by_cases h : e ∈ M.val.edgeFinset
        · have h' : e ∈ M.val.edgeSet := by simpa only [mem_edgeFinset] using h
          simp [w,perfectMatchingIndicator,h,h']
        · have h' : e ∉ M.val.edgeSet := by simpa only [mem_edgeFinset] using h
          simp [w,perfectMatchingIndicator,h,h']
      _ = _ := by rw [hMarg]; exact mul_div_cancel₀ _ hk'.ne'

end OverfullWork.ChenShan
