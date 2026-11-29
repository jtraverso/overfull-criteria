module

public import OverfullWork.ChenShanSpanningCycleOrder
public import OverfullWork.ChenShanTransferWeights
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

/-- The weight contributed by one family of edge copies. Each copy
charges the vertices in its specified core support. -/
noncomputable def boundaryIncidenceWeight {V D : Type*}
    (E : Finset D) (support : D → Finset V) (v : V) : ℝ :=
  ((E.filter (fun d => v ∈ support d)).card:ℝ)/E.card

theorem boundaryIncidenceWeight_nonneg {V D : Type*}
    (E : Finset D) (support : D → Finset V) (v : V) :
    0 ≤ boundaryIncidenceWeight E support v := by
  unfold boundaryIncidenceWeight
  positivity

private theorem boundary_incidence_sum {V D : Type*}
    (E : Finset D) (support : D → Finset V) (S : Finset V) :
    (∑ v ∈ S, boundaryIncidenceWeight E support v) =
      (∑ d ∈ E, (((support d) ∩ S).card:ℝ))/E.card := by
  unfold boundaryIncidenceWeight
  rw [← sum_div]
  congr 1
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [show support d ∩ S = S.filter (fun v => v ∈ support d) by ext v; simp [and_comm]]
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- Each family contributes at most its maximum support size to
the total normalized weight. -/
theorem boundary_incidence_mass_le {V D : Type*}
    (E : Finset D) (support : D → Finset V) (S : Finset V) (b : ℕ)
    (hSupport : ∀ d ∈ E, (support d).card ≤ b) :
    (∑ v ∈ S, boundaryIncidenceWeight E support v) ≤ b := by
  rw [boundary_incidence_sum]
  by_cases hE : E.Nonempty
  · have hPos : (0:ℝ) < E.card := by exact_mod_cast hE.card_pos
    apply (div_le_iff₀ hPos).mpr
    calc
      _ ≤ ∑ _d ∈ E, (b:ℝ) := sum_le_sum (fun d hd => by
        exact_mod_cast (card_le_card inter_subset_left).trans (hSupport d hd))
      _ = _ := by simp [mul_comm]
  · simp [not_nonempty_iff_eq_empty.mp hE]

/-- Every edge copy removed by excluding a boundary vertex is charged
at least once to that boundary. -/
theorem boundary_touched_edges_le {V D : Type*}
    (E : Finset D) (support : D → Finset V) (S : Finset V) :
    ((E.filter (fun d => ((support d) ∩ S).Nonempty)).card:ℝ) ≤
      (∑ v ∈ S, boundaryIncidenceWeight E support v)*E.card := by
  rw [boundary_incidence_sum]
  by_cases hE : E.Nonempty
  · have hPos : (0:ℝ) < E.card := by exact_mod_cast hE.card_pos
    rw [div_mul_cancel₀ _ hPos.ne']
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    refine sum_le_sum (fun d _ => ?_)
    split_ifs with hd
    · exact_mod_cast hd.card_pos
    · positivity
  · simp [not_nonempty_iff_eq_empty.mp hE]

/-- Section 5.1.3 charges large ordinary families and active special
rows separately. Ordinary edges have at most two core ends, and a
special-row copy has just its one core representative. -/
noncomputable def boundaryWeight {V D X : Type*}
    (E : Bool → Finset D) (support : D → Finset V) (active : Finset X)
    (rows : X → Finset D) (rep : D → V) (v : V) : ℝ :=
  (∑ s : Bool, boundaryIncidenceWeight (E s) support v) +
    ∑ x ∈ active, boundaryIncidenceWeight (rows x) (fun d => {rep d}) v

theorem boundaryWeight_nonneg {V D X : Type*}
    (E : Bool → Finset D) (support : D → Finset V) (active : Finset X)
    (rows : X → Finset D) (rep : D → V) (v : V) :
    0 ≤ boundaryWeight E support active rows rep v := by
  exact add_nonneg (sum_nonneg fun _ _ => boundaryIncidenceWeight_nonneg _ _ _)
    (sum_nonneg fun _ _ => boundaryIncidenceWeight_nonneg _ _ _)

theorem boundaryWeight_total {V D X : Type*}
    (E : Bool → Finset D) (support : D → Finset V) (active : Finset X)
    (rows : X → Finset D) (rep : D → V) (S : Finset V)
    (hSupport : ∀ s d, d ∈ E s → (support d).card ≤ 2) :
    (∑ v ∈ S, boundaryWeight E support active rows rep v) ≤ 4+active.card := by
  unfold boundaryWeight
  rw [sum_add_distrib,sum_comm (s := S),sum_comm (s := S)]
  refine add_le_add ?_ ?_
  · exact (sum_le_sum (fun s _ => boundary_incidence_mass_le (E s) support S 2
      (hSupport s))).trans_eq (by norm_num)
  · exact (sum_le_sum (fun x _ => boundary_incidence_mass_le (rows x) (fun d => {rep d}) S 1
      (fun d _ => by simp))).trans_eq (by simp)

/-- The minimum-weight base cluster can be chosen before the sampling
and before any of the cleaning or transfers. -/
theorem exists_boundary_base_of_weight {V I : Type*} [Fintype I] [Nonempty I]
    (C : I → Finset V) (core : Finset V) (ω : V → ℝ)
    (hω : ∀ v, 0 ≤ ω v) (hDis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCore : ∀ i, C i ⊆ core) (mass : ℝ) (hMass : (∑ v ∈ core, ω v) ≤ mass) :
    ∃ i, (∑ v ∈ C i, ω v) ≤ mass/Fintype.card I := by
  obtain ⟨i,_,hi⟩ := (univ : Finset I).exists_min_image (fun j => ∑ v ∈ C j, ω v) univ_nonempty
  have hBound : (∑ j, ∑ v ∈ C j, ω v) ≤ mass := by
    rw [← sum_biUnion (fun _ _ _ _ h => hDis h)]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hω v)).trans hMass
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    exact hCore j hj
  have hAvg := (sum_le_sum (s := (univ : Finset I)) (fun j hj => hi j hj)).trans hBound
  have hPos : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨i,(le_div_iff₀ hPos).mpr ?_⟩
  simpa [mul_comm] using hAvg

/-- For a cluster where initial insertion is forbidden, a final
vertex is either a retained original or an actual transfer arrival. -/
theorem boundary_subset_of_transfer_arrivals {V I E : Type*} [Fintype E]
    (B P : I → Finset V) (original : Finset V) (i : I) (moved : E → V)
    (hBefore : B i ⊆ original)
    (hArrives : ∀ v ∈ P i \ B i, ∃ e, moved e = v) :
    P i ⊆ original ∪ univ.image moved := by
  intro x hx
  by_cases hB : x ∈ B i
  · exact mem_union_left _ (hBefore hB)
  · obtain ⟨e,he⟩ := hArrives x (mem_sdiff.mpr ⟨hx,hB⟩)
    exact mem_union_right _ (mem_image.mpr ⟨e,mem_univ _,he⟩)

/-- Sum (5.7) across the batches on one side. The initial source
pools are disjoint across the labels and lie in the original core. -/
theorem final_boundary_weight_of_light_transfers {V J : Type*} [Fintype J]
    {E : J → Type*} [∀ j, Fintype (E j)]
    (original final core : Finset V) (sources : J → Finset V)
    (moved : ∀ j, E j → V) (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v)
    (hInj : ∀ j, Function.Injective (moved j))
    (hSources : ∀ j, sources j ⊆ core)
    (hDis : Pairwise (fun i j => Disjoint (sources i) (sources j)))
    (hFinal : final ⊆ original ∪ univ.biUnion (fun j => univ.image (moved j)))
    (mass share η : ℝ) (hη : 0 ≤ η)
    (hMass : (∑ v ∈ core, ω v) ≤ mass)
    (hOriginal : (∑ v ∈ original, ω v) ≤ share)
    (hLight : ∀ j, (∑ e, ω (moved j e)) ≤ η * ∑ v ∈ sources j, ω v) :
    (∑ v ∈ final, ω v) ≤ share+η*mass := by
  have hUnion (S T : Finset V) : (∑ x ∈ S ∪ T, ω x) ≤ (∑ x ∈ S, ω x)+(∑ x ∈ T, ω x) := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => hω x)
  have hImageSum (A : Finset J) :
      (∑ v ∈ A.biUnion (fun j => univ.image (moved j)), ω v) ≤
        ∑ j ∈ A, ∑ v ∈ univ.image (moved j), ω v := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j A hj ih =>
      rw [biUnion_insert,sum_insert hj]
      exact (hUnion _ _).trans (add_le_add le_rfl ih)
  have hImages : (∑ v ∈ univ.biUnion (fun j => univ.image (moved j)), ω v) ≤
      ∑ j, ∑ e, ω (moved j e) := by
    calc
      _ ≤ ∑ j, ∑ v ∈ univ.image (moved j), ω v :=
        hImageSum univ
      _ = _ := sum_congr rfl (fun j _ => sum_image (fun _ _ _ _ h => hInj j h))
  have hSourcesWeight : (∑ j, ∑ v ∈ sources j, ω v) ≤ mass := by
    rw [← sum_biUnion (fun _ _ _ _ h => hDis h)]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hω v)).trans hMass
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact hSources j hj
  calc
    _ ≤ (∑ v ∈ original ∪ univ.biUnion (fun j => univ.image (moved j)), ω v) :=
      sum_le_sum_of_subset_of_nonneg hFinal (fun v _ _ => hω v)
    _ ≤ (∑ v ∈ original, ω v)+(∑ v ∈ univ.biUnion (fun j => univ.image (moved j)), ω v) :=
      hUnion _ _
    _ ≤ share+(∑ j, η*∑ v ∈ sources j, ω v) :=
      add_le_add hOriginal (hImages.trans (sum_le_sum fun j _ => hLight j))
    _ ≤ _ := by rw [← mul_sum]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSourcesWeight hη)

/-- Both families of palette exclusions follow from one boundary
weight estimate. The size cap separately controls ordinary
representatives in Section 5.1.4. -/
theorem boundary_palette_exclusions_of_weight {V D X : Type*}
    (E : Bool → Finset D) (support : D → Finset V) (active : Finset X)
    (rows : X → Finset D) (rep : D → V) (S : Finset V) (p₁ p₂ : ℝ)
    (hOrdinary : (∑ v ∈ S, boundaryWeight E support active rows rep v) ≤ min (p₁^2/512) (p₂^2/1024))
    (hSpecial : (∑ v ∈ S, boundaryWeight E support active rows rep v) ≤ p₁/12) :
    (∀ s, ((E s).filter (fun d => (support d ∩ S).Nonempty)).card ≤
      min (p₁^2/512) (p₂^2/1024) * ((E s).card:ℝ)) ∧
    (∀ x ∈ active, ((rows x).filter (fun d => rep d ∈ S)).card ≤ (p₁/12) * ((rows x).card:ℝ)) := by
  constructor
  · intro s
    refine (boundary_touched_edges_le (E s) support S).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (sum_le_sum (fun v _ => ?_)).trans hOrdinary
    unfold boundaryWeight
    exact (single_le_sum (fun u _ => boundaryIncidenceWeight_nonneg (E u) support v) (mem_univ s)).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => boundaryIncidenceWeight_nonneg _ _ _))
  · intro x hx
    have hEq : (rows x).filter (fun d => ({rep d} ∩ S).Nonempty) =
        (rows x).filter (fun d => rep d ∈ S) := by
      ext d
      simp [Finset.Nonempty]
    have hTouch := boundary_touched_edges_le (rows x) (fun d => {rep d}) S
    rw [hEq] at hTouch
    refine hTouch.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (sum_le_sum (fun v _ => ?_)).trans hSpecial
    unfold boundaryWeight
    exact (single_le_sum (fun y _ => boundaryIncidenceWeight_nonneg (rows y) _ v) hx).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => boundaryIncidenceWeight_nonneg _ _ _))

/-- Choose the base before any labels or transfers. After cleaning and
light transfers, the same choice yields both families of exclusions.
The final subset condition expresses that no discarded vertex was
inserted in the chosen cluster. -/
theorem exists_boundary_base_with_palette_exclusions {V I D X J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] {M : J → Type*} [∀ j, Fintype (M j)]
    (C : I → Finset V) (core : Finset V)
    (hDis : Pairwise (fun a b => Disjoint (C a) (C b))) (hCore : ∀ a, C a ⊆ core)
    (E : Bool → Finset D) (support : D → Finset V)
    (active : Finset X) (rows : X → Finset D) (rep : D → V)
    (hSupport : ∀ s d, d ∈ E s → (support d).card ≤ 2)
    (p₁ p₂ η : ℝ) (hη : 0 ≤ η)
    (hTolerance : (4+(active.card:ℝ))/Fintype.card I+η*(4+active.card) ≤
      min (min (p₁^2/512) (p₂^2/1024)) (p₁/12)) :
    let ω := boundaryWeight E support active rows rep
    ∃ a, (∑ v ∈ C a, ω v) ≤ (4+(active.card:ℝ))/Fintype.card I ∧
      ∀ (S : Finset V) (sources : J → Finset V) (moved : ∀ j, M j → V),
        (∀ j, Function.Injective (moved j)) →
        (∀ j, sources j ⊆ core) →
        Pairwise (fun i j => Disjoint (sources i) (sources j)) →
        S ⊆ C a ∪ univ.biUnion (fun j => univ.image (moved j)) →
        (∀ j, (∑ e, ω (moved j e)) ≤ η * ∑ v ∈ sources j, ω v) →
        (∀ s, ((E s).filter (fun d => (support d ∩ S).Nonempty)).card ≤
          min (p₁^2/512) (p₂^2/1024) * ((E s).card:ℝ)) ∧
        (∀ x ∈ active, ((rows x).filter (fun d => rep d ∈ S)).card ≤ (p₁/12) * ((rows x).card:ℝ)) := by
  intro ω
  have hω : ∀ v, 0 ≤ ω v := boundaryWeight_nonneg E support active rows rep
  have hMass : (∑ v ∈ core, ω v) ≤ 4+active.card :=
    boundaryWeight_total E support active rows rep core hSupport
  obtain ⟨a,ha⟩ := exists_boundary_base_of_weight C core ω hω hDis hCore _ hMass
  refine ⟨a,ha,?_⟩
  intro S sources moved hInj hSources hSourcesDis hS hLight
  have h := (final_boundary_weight_of_light_transfers (C a) S core sources moved ω hω
    hInj hSources hSourcesDis hS _ _ η hη hMass ha hLight).trans hTolerance
  exact boundary_palette_exclusions_of_weight E support active rows rep S p₁ p₂
    (h.trans (min_le_left _ _)) (h.trans (min_le_right _ _))


namespace ExpandedCycleVisit

/-- There is one replaceable forward boundary cluster in each
canonical interval. Its union has exactly `f*mcl` vertices. -/
theorem forward_boundary_card {I V : Type*} {f : ℕ}
    (P : Copy (Fin f) I → Finset V) (a : I) (mcl : ℕ)
    (hDis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSize : ∀ i, (P i).card = mcl) :
    ((univ : Finset (Fin f)).biUnion (fun w => P (w,a,.forward))).card = f*mcl := by
  rw [card_biUnion (fun i _ j _ h => hDis (fun he => h (congrArg Prod.fst he)))]
  simp [hSize]

/-- The side-size identity gives the exact ratio for the union of the
canonical forward boundaries. -/
theorem forward_boundary_ratio {I V : Type*} {f : ℕ}
    (P : Copy (Fin f) I → Finset V) (a : I) (mcl h sideSize : ℕ)
    (hh : 0 < h) (hDis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSize : ∀ i, (P i).card = mcl) (hSide : sideSize = 3*f*h*mcl) :
    (((univ : Finset (Fin f)).biUnion (fun w => P (w,a,.forward))).card:ℝ) = sideSize/(3*h) := by
  rw [forward_boundary_card P a mcl hDis hSize,hSide]
  push_cast
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  field_simp [hhR.ne']

/-- Apply the cardinality estimate with the lower degree scale.
The ordinary representative budget then follows for every active row. -/
theorem forward_boundary_palette_size {I V : Type*} {f : ℕ}
    (P : Copy (Fin f) I → Finset V) (a : I) (mcl h sideSize k : ℕ)
    (α β p₁ θ : ℝ) (hα : 0 < α) (hh : 0 < h)
    (hDis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSize : ∀ i, (P i).card = mcl) (hSide : sideSize = 3*f*h*mcl)
    (hDegree : α*sideSize ≤ (k:ℝ)) (hOrder : 32 ≤ (3*h:ℝ)*α*β*p₁*θ) :
    (((univ : Finset (Fin f)).biUnion (fun w => P (w,a,.forward))).card:ℝ) ≤ β*p₁*θ*k/32 := by
  rw [forward_boundary_ratio P a mcl h sideSize hh hDis hSize hSide]
  have hhR : (0:ℝ) < 3*h := by
    have : (0:ℝ) < h := by exact_mod_cast hh
    positivity
  have hFactor : 0 ≤ β*p₁*θ := by
    by_contra! h
    have hNeg := mul_neg_of_pos_of_neg (mul_pos hhR hα) h
    nlinarith only [hOrder,hNeg]
  have h₁ := mul_le_mul_of_nonneg_right hDegree (mul_nonneg hhR.le hFactor)
  have h₂ := mul_le_mul_of_nonneg_right hOrder (show (0:ℝ) ≤ sideSize by positivity)
  apply (div_le_iff₀ hhR).mpr
  nlinarith only [h₁,h₂]

end ExpandedCycleVisit

end OverfullWork.ChenShan
