module

public import OverfullWork.ChenShanSpanningBiSetup

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- Choose the boundary on the designated base side using the
unlabelled clusters and the fixed palette incidence weight. The
same choice minimizes the weight and pays the boundary tolerances. -/
theorem exists_minimum_boundary_before_labels {V I K D X : Type*}
    [Fintype K] [Nonempty K]
    (base : K ↪ I) (initial : I → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (initial i) (initial j)))
    (E : Bool → Finset D) (support : D → Finset V) (active : Finset X)
    (rows : X → Finset D) (rep : D → V)
    (hSupport : ∀ b e, e ∈ E b → (support e).card ≤ 2)
    (p₁ p₂ shift : ℝ)
    (hTolerance : (4+(active.card:ℝ))/Fintype.card K+shift*(4+active.card) ≤
      min (min (p₁^2/512) (p₂^2/1024)) (p₁/12)) :
    let ω := boundaryWeight E support active rows rep
    ∃ a : K,
      (∀ b : K, (∑ x ∈ initial (base a), ω x) ≤ ∑ x ∈ initial (base b), ω x) ∧
      (∑ x ∈ initial (base a), ω x) ≤ (4+(active.card:ℝ))/Fintype.card K ∧
      (∑ x ∈ initial (base a), ω x)+shift*(4+active.card) ≤
        min (min (p₁^2/512) (p₂^2/1024)) (p₁/12) := by
  intro ω
  obtain ⟨a,_,hMin⟩ := (univ : Finset K).exists_min_image
    (fun b => ∑ x ∈ initial (base b), ω x) univ_nonempty
  have hMass := boundaryWeight_total E support active rows rep (univ.biUnion (initial ∘ base)) hSupport
  obtain ⟨b,hb⟩ := exists_boundary_base_of_weight (initial ∘ base)
    (univ.biUnion (initial ∘ base)) ω (boundaryWeight_nonneg E support active rows rep)
    (fun _ _ h => hDis (fun he => h (base.injective he)))
    (fun i => subset_biUnion_of_mem _ (mem_univ i)) _ hMass
  have ha := (hMin b (mem_univ b)).trans hb
  exact ⟨a,fun j => hMin j (mem_univ j),ha,(add_le_add_left ha _).trans hTolerance⟩

end OverfullWork.ChenShan
