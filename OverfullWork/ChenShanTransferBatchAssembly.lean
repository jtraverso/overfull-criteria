module

public import OverfullWork.ChenShanRoutedDestinationTests

@[expose] public section

namespace OverfullWork.ChenShan

open Finset
open scoped Classical

namespace ExpandedCycleVisit

/-- Index all physical copies by interval, side, and transfer slot.
The split of the base clusters is independent of the interval. -/
noncomputable def transferBatchesEquiv {I W : Type*} {S : Bool → Type*}
    (base : (Σ b : Bool, S b) ≃ I) :
    (Σ a : W × Bool, S a.2 × Fin 3) ≃ Copy W I where
  toFun p := (p.1.1,base ⟨p.1.2,p.2.1⟩,transferVisitEquiv p.2.2)
  invFun a :=
    let p := base.symm a.2.1
    ⟨(a.1,p.1),(p.2,transferVisitEquiv.symm a.2.2)⟩
  left_inv := by
    rintro ⟨⟨w,b⟩,i,j⟩
    have h := congrArg
      (fun p : Σ b : Bool, S b => (⟨(w,p.1),(p.2,j)⟩ : Σ a : W × Bool, S a.2 × Fin 3))
      (base.symm_apply_apply ⟨b,i⟩)
    simpa only [Equiv.symm_apply_apply] using h
  right_inv := by
    rintro ⟨w,i,j⟩
    simp

end ExpandedCycleVisit

/-- Assemble independent interval and side batches into the arrays
used by the spanning partition. The global destination of a moved
vertex is the image of its local destination under the same indexing
equivalence used for its cell. -/
theorem assemble_labelled_transfer_batches
    {V K L T A : Type*} [Fintype K]
    {X : A → Type*} [∀ a, Fintype (X a)] (index : (Σ a, X a) ≃ K)
    (B : L → K × T → Finset V)
    (C : L → T → ∀ a : A, X a → Finset V)
    (m u : L → ℕ) (visits : ℕ) (cap : L → T → ℕ)
    (hBefore : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (hDisjoint : ∀ l t a, Pairwise (fun i j => Disjoint (C l t a i) (C l t a j)))
    (hCover : ∀ l t a, univ.biUnion (C l t a) =
      univ.biUnion (fun i => B l (index ⟨a,i⟩,t)))
    (hSize : ∀ l t a i, (C l t a i).card = visits*(m l+u l))
    (hDepart : ∀ l t a i, (B l (index ⟨a,i⟩,t) \ C l t a i).card ≤ cap l t)
    {M : L → T → A → Type*}
    (target : ∀ l t a, M l t a → X a) (moved : ∀ l t a, M l t a → V)
    (hArrive : ∀ l t a i x, x ∈ C l t a i \ B l (index ⟨a,i⟩,t) →
      ∃ e, target l t a e = i ∧ moved l t a e = x) :
    ∃ P : L → K × T → Finset V,
      (∀ l t a i, P l (index ⟨a,i⟩,t) = C l t a i) ∧
      (∀ l t, univ.biUnion (fun k => P l (k,t)) = univ.biUnion (fun k => B l (k,t))) ∧
      (∀ l t, Pairwise (fun a b => Disjoint (P l (a,t)) (P l (b,t)))) ∧
      (∀ l k t, (P l (k,t)).card = visits*(m l+u l)) ∧
      (∀ l k t, (B l (k,t) \ P l (k,t)).card ≤ cap l t) ∧
      (∀ l k t x, x ∈ P l (k,t) \ B l (k,t) →
        ∃ e : Σ a, M l t a, index ⟨e.1,target l t e.1 e.2⟩ = k ∧ moved l t e.1 e.2 = x) := by
  let P (l : L) (p : K × T) :=
    let i := index.symm p.1
    C l p.2 i.1 i.2
  have hCell (l t a i) : P l (index ⟨a,i⟩,t) = C l t a i := by
    exact congrArg (fun p : Σ a, X a => C l t p.1 p.2) (index.symm_apply_apply ⟨a,i⟩)
  have hBatchMember (l t a) {x : V} (hx : x ∈ univ.biUnion (C l t a)) :
      ∃ i, x ∈ B l (index ⟨a,i⟩,t) := by
    rw [hCover l t a] at hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact ⟨i,hi⟩
  refine ⟨P,hCell,?_,?_,?_,?_,?_⟩
  · intro l t
    ext x
    constructor
    · intro hx
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
      obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
      rw [hCell] at hk
      obtain ⟨j,hj⟩ := hBatchMember l t a (mem_biUnion.mpr ⟨i,mem_univ _,hk⟩)
      exact mem_biUnion.mpr ⟨index ⟨a,j⟩,mem_univ _,hj⟩
    · intro hx
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
      obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
      have hu : x ∈ univ.biUnion (fun j => B l (index ⟨a,j⟩,t)) :=
        mem_biUnion.mpr ⟨i,mem_univ _,hk⟩
      rw [← hCover l t a] at hu
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨index ⟨a,j⟩,mem_univ _,by rwa [hCell]⟩
  · intro l t k k' hne
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    obtain ⟨⟨b,j⟩,rfl⟩ := index.surjective k'
    rw [hCell,hCell]
    by_cases hab : a = b
    · subst b
      exact hDisjoint l t a (fun h => hne (by rw [h]))
    · apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i',hi'⟩ := hBatchMember l t a (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
      obtain ⟨j',hj'⟩ := hBatchMember l t b (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩)
      have hne' : (index ⟨a,i'⟩,t) ≠ (index ⟨b,j'⟩,t) := by
        intro h
        exact hab (congrArg Sigma.fst (index.injective (congrArg Prod.fst h)))
      exact disjoint_left.mp (hBefore l hne') hi' hj'
  · intro l k t
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    rw [hCell]
    exact hSize l t a i
  · intro l k t
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    rw [hCell]
    exact hDepart l t a i
  · intro l k t x hx
    obtain ⟨⟨a,i⟩,rfl⟩ := index.surjective k
    rw [hCell] at hx
    obtain ⟨e,he,hx'⟩ := hArrive l t a i x hx
    exact ⟨⟨a,e⟩,by rw [he],hx'⟩

/-- Sum the movement bounds over disjoint sources. The sum over the
disjoint union of move indices is the one attached to the assembled
label and refinement block. -/
theorem weight_bound_of_assembled_transfers {V A : Type*} [Fintype A]
    {M : A → Type*} [∀ a, Fintype (M a)]
    (moved : ∀ a, M a → V) (source : A → Finset V) (ω : V → ℝ) (factor : ℝ)
    (hDis : Pairwise (fun a b => Disjoint (source a) (source b)))
    (hBound : ∀ a, (∑ e, ω (moved a e)) ≤ factor*(∑ v ∈ source a, ω v)) :
    (∑ e : Σ a, M a, ω (moved e.1 e.2)) ≤ factor*(∑ v ∈ univ.biUnion source, ω v) := by
  rw [Fintype.sum_sigma,sum_biUnion (fun _ _ _ _ h => hDis h),mul_sum]
  exact sum_le_sum (fun a _ => hBound a)

end OverfullWork.ChenShan
