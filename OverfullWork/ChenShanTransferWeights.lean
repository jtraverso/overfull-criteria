module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

private theorem exists_light_available_vertex {V : Type*}
    (A B used : Finset V) (m : ℕ) (hm : 0 < m) (hB : B ⊆ A)
    (hGood : m ≤ 2*B.card) (hUsed : 4*used.card ≤ m)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    ∃ v ∈ B \ used, ω v ≤ (4/(m:ℝ))*(∑ w ∈ A, ω w) := by
  let S := B \ used
  have hDelete := card_le_card_sdiff_add_card (s := B) (t := used)
  have hSize : m ≤ 4*S.card := by dsimp [S]; omega
  have hNonempty : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,hMin⟩ := S.exists_min_image ω hNonempty
  have hSum : ((S.card:ℝ)*ω v) ≤ ∑ w ∈ A, ω w := by
    calc
      _ = ∑ _w ∈ S, ω v := by simp
      _ ≤ ∑ w ∈ S, ω w := sum_le_sum fun w hw => hMin w hw
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hB) (fun v _ _ => hω v)
  have hSizeR : (m:ℝ) ≤ 4*S.card := by exact_mod_cast hSize
  have hMul := mul_le_mul_of_nonneg_right hSizeR (hω v)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨v,hv,?_⟩
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hmR).mpr
  nlinarith only [hMul,hSum]

/-- Choose one original vertex for each prescribed transfer at a
source. With at least half a cell eligible for each transfer and
at most a quarter used, minimum-weight selection never repeats. -/
theorem exists_light_transfer_vertices {V : Type*}
    (A : Finset V) (m : ℕ) (hm : 0 < m)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    ∀ (q : ℕ), 4*q ≤ m → ∀ (B : Fin q → Finset V),
      (∀ j, B j ⊆ A) → (∀ j, m ≤ 2*(B j).card) →
      ∃ v : Fin q → V, Function.Injective v ∧
        ∀ j, v j ∈ B j ∧ ω (v j) ≤ (4/(m:ℝ))*(∑ w ∈ A, ω w) := by
  intro q
  induction q with
  | zero =>
    intro _ B _ _
    exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ q ih =>
    intro hq B hBA hGood
    obtain ⟨v,hInj,hv⟩ := ih (by omega) (fun j => B j.succ)
      (fun j => hBA j.succ) (fun j => hGood j.succ)
    let used := (univ : Finset (Fin q)).image v
    have hUsed : used.card = q := by simp [used,card_image_of_injective _ hInj]
    obtain ⟨x,hx,hLight⟩ := exists_light_available_vertex A (B 0) used m hm
      (hBA 0) (hGood 0) (by omega) ω hω
    let f : Fin (q+1) → V := Fin.cons x v
    refine ⟨f,?_,?_⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro h
        exact ((mem_sdiff.mp hx).2 (mem_image.mpr ⟨j,mem_univ _,by
          simpa only [f,Fin.cons_zero,Fin.cons_succ] using h.symm⟩)).elim
      · intro h
        exact ((mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,by
          simpa only [f,Fin.cons_zero,Fin.cons_succ] using h⟩)).elim
      · intro h
        exact congrArg Fin.succ (hInj (by simpa only [f,Fin.cons_succ] using h))
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [f,Fin.cons_zero] using And.intro (mem_sdiff.mp hx).1 hLight
      · simpa only [f,Fin.cons_succ] using hv k

/-- Equation (5.7) in terms of an exact bound on the number of
departures per source. The original source cells are disjoint. -/
theorem exists_light_transfer_batch {V I : Type*} [Fintype I]
    (A : I → Finset V) (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (m c : ℕ) (hm : 0 < m) (hc : 4*c ≤ m)
    (q : I → ℕ) (hQ : ∀ i, q i ≤ c)
    (B : ∀ i, Fin (q i) → Finset V)
    (hBA : ∀ i j, B i j ⊆ A i) (hGood : ∀ i j, m ≤ 2*(B i j).card)
    (ω : V → ℝ) (hω : ∀ v, 0 ≤ ω v) :
    ∃ f : (Σ i, Fin (q i)) → V, Function.Injective f ∧
      (∀ i j, f ⟨i,j⟩ ∈ B i j) ∧
      (∑ i, ∑ j, ω (f ⟨i,j⟩)) ≤ (4*(c:ℝ)/(m:ℝ))*(∑ v ∈ univ.biUnion A, ω v) := by
  have hLocal (i : I) := exists_light_transfer_vertices (A i) m hm ω hω
    (q i) (by have := hQ i; omega) (B i) (hBA i) (hGood i)
  choose v hInj hv using hLocal
  let f : (Σ i, Fin (q i)) → V := fun p => v p.1 p.2
  refine ⟨f,?_,fun i j => (hv i j).1,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    by_cases h : i = i'
    · subst i'
      have hj : j = j' := hInj i he
      subst j'
      rfl
    · have hx := hBA i j (hv i j).1
      have hy := hBA i' j' (hv i' j').1
      change v i j = v i' j' at he
      rw [← he] at hy
      exact (disjoint_left.mp (hDis h) hx hy).elim
  have hSource (i : I) : (∑ j, ω (f ⟨i,j⟩)) ≤
      (4*(c:ℝ)/(m:ℝ))*(∑ w ∈ A i, ω w) := by
    have hMass : 0 ≤ ∑ w ∈ A i, ω w := sum_nonneg fun w _ => hω w
    have hFactor : 0 ≤ (4/(m:ℝ))*(∑ w ∈ A i, ω w) := by positivity
    calc
      _ ≤ ∑ _j : Fin (q i), (4/(m:ℝ))*(∑ w ∈ A i, ω w) :=
        sum_le_sum fun j _ => (hv i j).2
      _ = (q i:ℝ)*((4/(m:ℝ))*(∑ w ∈ A i, ω w)) := by simp
      _ ≤ (c:ℝ)*((4/(m:ℝ))*(∑ w ∈ A i, ω w)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ i) hFactor
      _ = _ := by ring
  calc
    _ ≤ ∑ i, (4*(c:ℝ)/(m:ℝ))*(∑ w ∈ A i, ω w) := sum_le_sum fun i _ => hSource i
    _ = _ := by rw [← mul_sum,sum_biUnion (fun _ _ _ _ h => hDis h)]

end OverfullWork.ChenShan
