module

public import OverfullWork.ChenShanTransferWeights
public import OverfullWork.ChenShanTransferCongestion
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

/-- Select distinct weighted movers from any fixed finite family of
departures at each source. -/
theorem exists_light_transfers_indexed_by_finsets {I E V : Type*} [Fintype I]
    (A : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (m c : ℕ) (hm : 0 < m) (hc : 4*c ≤ m)
    (L : I → Finset E) (hCap : ∀ i, (L i).card ≤ c)
    (B : ∀ i, ↥(L i) → Finset V)
    (hGood : ∀ i j, B i j ⊆ A i ∧ m ≤ 2*(B i j).card)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    ∃ f : (Σ i, (L i : Type _)) → V, Function.Injective f ∧
      (∀ i j, f ⟨i,j⟩ ∈ B i j) ∧
      (∑ i, ∑ j : L i, ω (f ⟨i,j⟩)) ≤
        (4*(c:ℝ)/(m:ℝ))*(∑ v ∈ univ.biUnion A, ω v) := by
  let e (i : I) : (L i : Type _) ≃ Fin ((L i).card) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let C (i : I) (j : Fin ((L i).card)) := B i ((e i).symm j)
  obtain ⟨g,hInj,hg,hW⟩ := exists_light_transfer_batch A hDis m c hm hc
    (fun i => (L i).card) hCap C
    (fun i j => (hGood i ((e i).symm j)).1)
    (fun i j => (hGood i ((e i).symm j)).2) ω hω
  let h := Equiv.sigmaCongrRight e
  let f : (Σ i, (L i : Type _)) → V := g ∘ h
  refine ⟨f,hInj.comp h.injective,?_,?_⟩
  · intro i j
    simpa [f,h,C] using hg i (e i j)
  · have hSum (i : I) : (∑ j : L i, ω (f ⟨i,j⟩)) =
        ∑ j : Fin ((L i).card), ω (g ⟨i,j⟩) :=
      Fintype.sum_equiv (e i) _ _ (fun _ => rfl)
    change (∑ i, ∑ j : L i, ω (f ⟨i,j⟩)) ≤ _
    exact (sum_congr rfl (fun i _ => hSum i)).le.trans hW


/-- Route all requests and select distinct eligible original vertices
for all departures, with the weight bound of (5.7). The eligibility
sets refer to the destination of a departure along the chosen paths,
including an optional sibling move at the end of a path. -/
theorem exists_weighted_transfer_schedule {I V : Type*} [Fintype I]
    (D : Digraph I) (r r' t z c q a b m : ℕ)
    (hRobust : IsRobustAt D r t) (hr' : 0 < r') (hBudget : z+r' ≤ r)
    (hOut : ∀ i, t+z ≤ outDegree D i) (hIn : ∀ i, t ≤ inDegree D i)
    (hCharge : q*(Fintype.card I/r'+3) < c*(z+1))
    (src dst : Fin q → I) (localMove : Fin q → Bool)
    (hSrc : ∀ i, ((univ : Finset (Fin q)).filter (fun j => src j = i)).card ≤ a)
    (hDst : ∀ i, ((univ : Finset (Fin q)).filter (fun j => dst j = i ∧ localMove j = true)).card ≤ b)
    (A : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hm : 0 < m) (hc : 4*(c+a+b) ≤ m)
    (B : (Fin q → List I) → Fin q → I → Finset V)
    (hGood : ∀ tails, (∀ j, Route D (src j) (dst j) (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ Fintype.card I/r'+3) →
      ∀ j i, transferDeparts src dst tails localMove j i →
        B tails j i ⊆ A i ∧ m ≤ 2*(B tails j i).card)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    ∃ tails : Fin q → List I,
      (∀ j, Route D (src j) (dst j) (tails j) ∧
        (src j :: tails j).Nodup ∧ (tails j).length ≤ Fintype.card I/r'+3) ∧
      let L (i : I) := (univ : Finset (Fin q)).filter
        (fun j => transferDeparts src dst tails localMove j i)
      ∃ f : (Σ i, (L i : Type)) → V, Function.Injective f ∧
        (∀ i (j : L i), f ⟨i,j⟩ ∈ B tails j.val i) ∧
        (∑ i, ∑ j : L i, ω (f ⟨i,j⟩)) ≤
          (4*((c+a+b : ℕ):ℝ)/(m:ℝ))*(∑ v ∈ univ.biUnion A, ω v) := by
  obtain ⟨tails,hPaths,hDep⟩ := exists_transfer_schedule_with_bounded_departures D
    r r' t z c q a b hRobust hr' hBudget hOut hIn hCharge src dst localMove hSrc hDst
  refine ⟨tails,hPaths,?_⟩
  let L (i : I) := (univ : Finset (Fin q)).filter (fun j => transferDeparts src dst tails localMove j i)
  exact exists_light_transfers_indexed_by_finsets A hDis m (c+a+b) hm hc L hDep
    (fun i j => B tails j.val i)
    (fun i j => hGood tails hPaths j.val i (mem_filter.mp j.property).2) ω hω

end OverfullWork.ChenShan
