module

public import OverfullWork.ChenShanBoundaryEvenCore
public import OverfullWork.ChenShanOrdinaryParameters

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Removing the simple ordinary support produces a colorable
exterior layer. The only possible exception to the exterior
degree bound is the contraction vertex. -/
theorem boundary_exterior_layer_colourable [DecidableEq V] (M : MultiGraph V) (k a d : ℕ)
    (hReg : M.IsRegularOfDegree k) (emb : W ↪ V)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hAdj : ∀ x y, H.Adj x y → M.supportGraph.Adj (emb x) (emb y))
    (hMin : ∀ w, k - a ≤ H.degree w) (ha : a ≤ d) (hSlack : 3 * d ≤ k)
    (hub : Option V)
    (hOutside : ∀ v ∉ (univ : Finset W).map emb, some v ≠ hub →
      M.degreeInto ((univ : Finset W).map emb)ᶜ v ≤ d) :
    ∃ E : MultiGraph V, E.addCopies (ofSimpleGraph (H.map emb)) = M ∧
      Nonempty (E.EdgeColoring k) := by
  let J := ofSimpleGraph (H.map emb)
  have hJ : ∀ e, J.mult e ≤ M.mult e := by
    intro e
    induction e using Sym2.inductionOn with
    | hf x y =>
      change (if (H.map emb).Adj x y then 1 else 0) ≤ M.mult s(x,y)
      split
      · rename_i hxy
        obtain ⟨u,v,huv,rfl,rfl⟩ := (SimpleGraph.map_adj emb H x y).mp hxy
        exact hAdj u v huv
      · exact Nat.zero_le _
  let E := M.subtractCopies J
  let S := (univ : Finset W).map emb
  have hSub (e) : E.mult e ≤ M.mult e := Nat.sub_le ..
  have hTotal (v : V) : E.degree v + J.degree v = k := by
    rw [← hReg v]
    exact degree_subtract_add M J hJ v
  have hDegree (v : V) : E.degree v ≤ k := by have h := hTotal v; omega
  have hInside (v : V) (hv : v ∈ S) : E.degree v ≤ d := by
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    have h := hTotal (emb w)
    change E.degree (emb w) + (ofSimpleGraph (H.map emb)).degree (emb w) = k at h
    rw [degree_ofSimpleGraph,H.degree_map_apply] at h
    have hW := hMin w
    omega
  have hBundle (x : V) (v : V) (hv : v ∈ S) : E.mult s(x,v) ≤ d := by
    rw [Sym2.eq_swap]
    exact (single_le_sum (f := fun y => E.mult s(v,y)) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans
      (by rw [← E.degree_eq_sum_mult]; exact hInside v hv)
  have hOut (v : V) (hv : v ∉ S) (hh : some v ≠ hub) : E.degreeInto Sᶜ v ≤ d :=
    (sum_le_sum (fun w _ => hSub s(v,w))).trans (hOutside v hv hh)
  have hEq : E.addCopies J = M := by
    apply ext_mult
    intro e
    change (M.mult e - J.mult e) + J.mult e = M.mult e
    exact Nat.sub_add_cancel (hJ e)
  refine ⟨E,hEq,?_⟩
  cases hub with
  | none =>
    exact boundary_residual_exterior_colourable E S k d hDegree hInside
      (fun v hv => hOut v hv (by simp)) (fun x _ v hv => hBundle x v hv) hSlack
  | some z =>
    exact boundary_residual_hub_exterior_colourable E S z k d hDegree hInside
      (fun v hv hs => hOut v hs (by simpa using hv))
      (fun x _ _ v hv => hBundle x v hv) hSlack

universe u v

/-- Lemma 5.15 applied to an even piece of the boundary residual.
The exterior coloring is supplied by the local degree budgets,
including for a contraction with a potentially high-degree hub. -/
theorem boundary_factor_even_piece (α : ℝ) (z : ℕ) (hα : 0 < α) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ τ₀ →
      ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
          (emb : W ↪ V) (H : SimpleGraph W) [DecidableRel H.Adj]
          (M : MultiGraph V) (k a d : ℕ) (hub : Option V),
          N ≤ Fintype.card W → Even (Fintype.card W) → Even (Fintype.card V) →
          α * (Fintype.card W : ℝ) ≤ k → (a : ℝ) ≤ ε * (Fintype.card W : ℝ) →
          Fintype.card V - Fintype.card W ≤ z →
          M.IsRegularOfDegree k →
          (∀ x y, H.Adj x y → M.supportGraph.Adj (emb x) (emb y)) →
          (∀ w, k - a ≤ H.degree w) → ExpandsInside H ν τ univ →
          a ≤ d → 3 * d ≤ k →
          (∀ x ∉ (univ : Finset W).map emb, some x ≠ hub →
            M.degreeInto ((univ : Finset W).map emb)ᶜ x ≤ d) →
          ∃ C : M.EdgeColoring k, C.IsFactorization := by
  obtain ⟨τ₀,hτ₀,hLemma⟩ := lemma515_ordinary_factorization_of_positive_density.{u,v} α z hα
  refine ⟨τ₀,hτ₀,?_⟩
  intro ν τ hν hντ hτ
  obtain ⟨ε,N,hε,hFactor⟩ := hLemma ν τ hν hντ hτ
  refine ⟨ε,N,hε,?_⟩
  intro W V _ _ _ _ emb H _ M k a d hub hN hEvenW hEvenV hDens hA hZ hReg hAdj hMin hExp hd hSlack hOut
  obtain ⟨m,hm⟩ := hEvenW
  obtain ⟨E,hEq,hColor⟩ := boundary_exterior_layer_colourable M k a d hReg emb H hAdj
    hMin hd hSlack hub hOut
  have hReg' : (E.addCopies (ofSimpleGraph (H.map emb))).IsRegularOfDegree k := hEq ▸ hReg
  obtain ⟨C,hC⟩ := hFactor emb H E m k a hN (by omega) hDens hA hZ hEvenV hReg' hMin hExp hColor
  exact hEq ▸ ⟨C,hC⟩

end OverfullWork.ChenShan
