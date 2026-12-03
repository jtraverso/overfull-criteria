module

public import OverfullWork.ChenShanBoundaryPieceAssembly
public import OverfullWork.ChenShanCriticalCore

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Away from any exempted vertex, the outside-degree and bundle
bounds force the degrees of a copy-critical exterior to be small. -/
theorem boundary_critical_exterior_degree (E M : MultiGraph V) (S : Finset V) (k d : ℕ)
    (hME : ∀ e, M.mult e ≤ E.mult e) (hCritical : M.IsCopyCritical k)
    (hMDegree : ∀ v, M.degree v ≤ k)
    (hInside : ∀ v ∈ S, E.degree v ≤ d) (hSlack : 3 * d ≤ k)
    (v : V) (hOutside : v ∉ S → E.degreeInto Sᶜ v ≤ d)
    (hBundles : v ∉ S → ∀ w ∈ S, E.mult s(v,w) ≤ d) : M.degree v ≤ d := by
  have hMSmall (w : V) (hw : w ∈ S) : M.degree w ≤ d :=
    (E.degree_le_of_mult_le M hME w).trans (hInside w hw)
  by_cases hv : v ∈ S
  · exact hMSmall v hv
  · have hMOutside : M.degreeInto Sᶜ v ≤ d := by
      exact (sum_le_sum (fun w _ => hME s(v,w))).trans (hOutside hv)
    have hNone := copyCritical_no_low_degree_neighbour hCritical hMDegree v S hv hMSmall
      (by omega) (fun w hw => by
        have h := (hME s(v,w)).trans (hBundles hv w hw)
        omega)
    have h0 : M.degreeInto S v = 0 := sum_eq_zero hNone
    have h := M.degreeInto_add_compl S v
    rw [h0,zero_add] at h
    exact h ▸ hMOutside

private theorem boundary_critical_impossible_of_small_degree (M : MultiGraph V) (k d : ℕ)
    (hCritical : M.IsCopyCritical k) (hMDegree : ∀ v, M.degree v ≤ k)
    (hMAll : ∀ v, M.degree v ≤ d) (hSlack : 2 * d ≤ k) : False := by
  have hZero (e : Sym2 V) : M.mult e = 0 := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      by_contra hh
      have h := copyCritical_endpoint_degree_sum hCritical hMDegree x y (by omega)
      have hx := hMAll x
      have hy := hMAll y
      omega
  exact hCritical.uncolourable ⟨{
    col := fun _ _ => 0
    sum_col := fun e => by simp [hZero e]
    proper := fun _ _ => by simp
  }⟩

/-- The exterior graph of an even residual piece is colorable
under the degree and bundle budgets of Step 4. A copy-critical
subgraph loses all edges from outside vertices to the ordinary
core, after which the endpoint-degree bound excludes every edge. -/
theorem boundary_residual_exterior_colourable (E : MultiGraph V) (S : Finset V) (k d : ℕ)
    (hDegree : ∀ v, E.degree v ≤ k)
    (hInside : ∀ v ∈ S, E.degree v ≤ d)
    (hOutside : ∀ v ∉ S, E.degreeInto Sᶜ v ≤ d)
    (hBundles : ∀ x ∉ S, ∀ v ∈ S, E.mult s(x,v) ≤ d)
    (hSlack : 3 * d ≤ k) :
    Nonempty (E.EdgeColoring k) := by
  by_contra hn
  obtain ⟨M,hME,hCritical⟩ := E.exists_copy_critical k hn
  have hMDegree (v : V) : M.degree v ≤ k :=
    (E.degree_le_of_mult_le M hME v).trans (hDegree v)
  exact boundary_critical_impossible_of_small_degree M k d hCritical hMDegree
    (fun v => boundary_critical_exterior_degree E M S k d hME hCritical hMDegree hInside hSlack v
      (hOutside v) (hBundles v)) (by omega)

/-- A contraction vertex may have full exterior degree. Once every
other vertex has small degree in a copy-critical subgraph, the same
low-degree-neighbor lemma excludes all edges at the contraction
vertex. This is the small-bundle case of Lemma 3.11. -/
theorem boundary_residual_hub_exterior_colourable (E : MultiGraph V) (S : Finset V)
    (z : V) (k d : ℕ)
    (hDegree : ∀ v, E.degree v ≤ k)
    (hInside : ∀ v ∈ S, E.degree v ≤ d)
    (hOutside : ∀ v ≠ z, v ∉ S → E.degreeInto Sᶜ v ≤ d)
    (hBundles : ∀ x ≠ z, x ∉ S → ∀ v ∈ S, E.mult s(x,v) ≤ d)
    (hSlack : 3 * d ≤ k) :
    Nonempty (E.EdgeColoring k) := by
  by_contra hn
  obtain ⟨M,hME,hCritical⟩ := E.exists_copy_critical k hn
  have hMDegree (v : V) : M.degree v ≤ k :=
    (E.degree_le_of_mult_le M hME v).trans (hDegree v)
  have hSmall (v : V) (hv : v ≠ z) : M.degree v ≤ d :=
    boundary_critical_exterior_degree E M S k d hME hCritical hMDegree hInside hSlack v
      (hOutside v hv) (hBundles v hv)
  let X := (univ : Finset V).erase z
  have hz : z ∉ X := by simp [X]
  have hX (v : V) (hv : v ∈ X) : M.degree v ≤ d := hSmall v (mem_erase.mp hv).1
  have hComp : Xᶜ = {z} := by ext v; simp [X]
  have hz0 : M.degreeInto Xᶜ z = 0 := by
    rw [hComp,MultiGraph.degreeInto,sum_singleton,M.loopless _ (by simp)]
  have hNone := copyCritical_no_low_degree_neighbour hCritical hMDegree z X hz hX
    (by omega) (fun v hv => by
      rw [hz0,zero_add,Sym2.eq_swap]
      have hBundle : M.mult s(v,z) ≤ M.degree v := by
        rw [M.degree_eq_sum_mult]
        exact single_le_sum (f := fun w => M.mult s(v,w)) (fun _ _ => Nat.zero_le _) (mem_univ z)
      have h := hX v hv
      omega)
  have hInto : M.degreeInto X z = 0 := sum_eq_zero hNone
  have hTotal := M.degreeInto_add_compl X z
  rw [hz0,hInto,zero_add] at hTotal
  exact boundary_critical_impossible_of_small_degree M k d hCritical hMDegree
    (fun v => by by_cases hv : v = z
                 · simp [hv,← hTotal]
                 · exact hSmall v hv) (by omega)

end OverfullWork.ChenShan
