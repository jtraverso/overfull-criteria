module

public import OverfullWork.ChenShanAdjustedRefinementUniformity
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

private theorem profileCount_mono_set {V : Type*} {A B : Finset V} (Q : Finset V)
    (h : A ⊆ B) : profileCount A Q ≤ profileCount B Q := by
  unfold profileCount
  exact_mod_cast card_le_card (inter_subset_inter h Subset.rfl)

private theorem profileCount_nonneg_le_card {V : Type*} (A Q : Finset V) :
    0 ≤ profileCount A Q ∧ profileCount A Q ≤ A.card := by
  unfold profileCount
  exact ⟨by positivity,by exact_mod_cast card_le_card (inter_subset_left : A ∩ Q ⊆ A)⟩

/-- The local uniformity threshold can hide small neighborhoods.
Use an additive error bound for all profiles before summing labels. -/
theorem profile_error_of_uniform_label_piece {V X : Type*}
    (profiles : X → Finset V) (P A : Finset V) (hSub : A ⊆ P) (d : ℕ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 ≤ ε)
    (hUniform : UniformProfileCell profiles P A d ε) (x : X) :
    |profileCount A (profiles x)-profileCount P (profiles x)/d| ≤ ε*P.card := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hP₀,hP₁⟩ := profileCount_nonneg_le_card P (profiles x)
  have hA₀ := (profileCount_nonneg_le_card A (profiles x)).1
  have hAP := profileCount_mono_set (profiles x) hSub
  have hAvg₀ : 0 ≤ profileCount P (profiles x)/(d:ℝ) := by positivity
  have hAvg₁ := div_le_self hP₀ hdR
  by_cases hLarge : ε*(P.card:ℝ) ≤ profileCount P (profiles x)
  · exact (hUniform x hLarge).trans (mul_le_mul_of_nonneg_left (hAvg₁.trans hP₁) hε)
  · apply abs_le.mpr
    constructor <;> linarith only [hLarge,hA₀,hAP,hAvg₀,hAvg₁]

/-- Sum additive local profile errors first. A sufficiently large
profile in the whole cluster gives the multiplicative error required
by the common refinement. -/
theorem uniform_profile_of_label_pieces {V X L : Type*} [Fintype L]
    (profiles : X → Finset V) (labels P A : L → Finset V)
    (hLabels : Pairwise (fun i j => Disjoint (labels i) (labels j)))
    (hP : ∀ l, P l ⊆ labels l) (hA : ∀ l, A l ⊆ P l)
    (d : ℕ) (ε τ : ℝ) (hd : 0 < d) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hBudget : ε*(d:ℝ) ≤ τ^2)
    (hLocal : ∀ l, UniformProfileCell profiles (P l) (A l) d ε) :
    UniformProfileCell profiles (labelledCell (fun l (_ : Unit) => P l) ())
      (labelledCell (fun l (_ : Unit) => A l) ()) d τ := by
  intro x hx
  let whole := labelledCell (fun l (_ : Unit) => P l) ()
  let cell := labelledCell (fun l (_ : Unit) => A l) ()
  change |profileCount cell (profiles x)-profileCount whole (profiles x)/d| ≤
    τ*(profileCount whole (profiles x)/d)
  have hWhole := labelledCell_profileCount labels hLabels (fun l (_ : Unit) => P l)
    (fun l _ => hP l) () (profiles x)
  have hCell := labelledCell_profileCount labels hLabels (fun l (_ : Unit) => A l)
    (fun l _ => (hA l).trans (hP l)) () (profiles x)
  have hSum : |profileCount cell (profiles x)-profileCount whole (profiles x)/d| ≤ ε*whole.card := by
    change profileCount whole (profiles x) = _ at hWhole
    change profileCount cell (profiles x) = _ at hCell
    rw [hCell,hWhole,sum_div,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l, ε*((P l).card:ℝ) := sum_le_sum (fun l _ =>
        profile_error_of_uniform_label_piece profiles (P l) (A l) (hA l) d ε hd hε (hLocal l) x)
      _ = _ := by
        rw [←mul_sum,show whole.card = ∑ l, (P l).card from
          labelledCell_card labels hLabels _ (fun l _ => hP l) (),Nat.cast_sum]
  refine hSum.trans ?_
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hdR).mpr
  have h₁ := mul_le_mul_of_nonneg_right hBudget (Nat.cast_nonneg whole.card : (0:ℝ) ≤ _)
  have h₂ := mul_le_mul_of_nonneg_left hx hτ.le
  nlinarith only [h₁,h₂]

universe u v

/-- Construct the initial common refinement inside each retained label.
All profiles are tested simultaneously in each piece, and the pieces
are assembled into uniform cells in the whole cleaned cluster. -/
theorem exists_initial_labelled_joint_profiles {L K J T : Type*}
    [Fintype L] [Fintype J] [Fintype T] [Nonempty J] [Nonempty T]
    (scale τ : ℝ) (hScale : 0 < scale) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {V : Type u} {X : Type v} [Fintype X]
      (profiles : X → Finset V) (labels : L → Finset V) (B : L → K → Finset V) (m : L → ℕ),
      Pairwise (fun i j => Disjoint (labels i) (labels j)) →
      (∀ l a, B l a ⊆ labels l) →
      (∀ l, Pairwise (fun a b => Disjoint (B l a) (B l b))) →
      (∀ l a, N ≤ (B l a).card) →
      (∀ l a, (B l a).card = Fintype.card (J × T)*m l) →
      (∀ l a, (Fintype.card X:ℝ) ≤ scale*(B l a).card) →
      ∃ O : L → K × (J × T) → Finset V,
        (∀ l a, univ.biUnion (fun q => O l (a,q)) = B l a) ∧
        (∀ l a q, (O l (a,q)).card = m l ∧ O l (a,q) ⊆ B l a) ∧
        (∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j))) ∧
        (∀ l a q, UniformProfileCell profiles (B l a) (O l (a,q))
          (Fintype.card (J × T)) (τ^2/(Fintype.card (J × T):ℝ))) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (labelledCell B a) (∑ l, m l),
          (∀ a q, (F a).cells q = labelledCell O (a,q)) ∧
          ∀ a q, UniformProfileCell profiles (labelledCell B a) ((F a).cells q)
            (Fintype.card (J × T)) τ := by
  let d := Fintype.card (J × T)
  have hd : 0 < d := Fintype.card_pos
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  let ε := τ^2/(d:ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N,hN⟩ := exists_ambient_uniform_refinement.{u,v} scale ε hScale hε d hd
  refine ⟨N,?_⟩
  intro V X _ profiles labels B m hLabels hLabel hDis hLarge hSize hProfiles
  have hLocal (l : L) (a : K) :=
    hN profiles (B l a) (m l) (hLarge l a) (hSize l a) (hProfiles l a)
  let split (l : L) (a : K) := Classical.choice (hLocal l a)
  let e : J × T ≃ Fin d := Fintype.equivFin (J × T)
  let O (l : L) (i : K × (J × T)) := (split l i.1).cells (e i.2)
  have hSub (l : L) (a : K) (q : J × T) : O l (a,q) ⊆ B l a := (split l a).subset (e q)
  have hOwn (l : L) (a : K) :
      univ.biUnion (fun q : J × T => O l (a,q)) = B l a := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp hx
      exact hSub l a q hq
    · intro hx
      have hCov := (split l a).cover
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hCov.symm ▸ hx)
      refine mem_biUnion.mpr ⟨e.symm i,mem_univ _,?_⟩
      simpa only [O,e.apply_symm_apply] using hi
  have hODis (l : L) : Pairwise (fun i j => Disjoint (O l i) (O l j)) := by
    rintro ⟨a,q⟩ ⟨b,z⟩ hn
    by_cases hab : a = b
    · subst b
      exact (split l a).disjoint _ _ (fun he => hn (Prod.ext rfl (e.injective he)))
    · exact (hDis l hab).mono (hSub l a q) (hSub l b z)
  have hOS (l : L) (i : K × (J × T)) : (O l i).card = m l := (split l i.1).size (e i.2)
  have hCover (a : K) : univ.biUnion (fun q : J × T => labelledCell O (a,q)) =
      labelledCell B a := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp hx
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
      exact mem_biUnion.mpr ⟨l,mem_univ _,hSub l a q hl⟩
    · intro hx
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hx
      have hw : x ∈ univ.biUnion (fun q : J × T => O l (a,q)) := (hOwn l a).symm ▸ hl
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp hw
      exact mem_biUnion.mpr ⟨q,mem_univ _,mem_biUnion.mpr ⟨l,mem_univ _,hq⟩⟩
  let F := labelledProductRefinement labels hLabels O
    (fun l i => (hSub l i.1 i.2).trans (hLabel l i.1)) hODis (labelledCell B) m hOS hCover
  have hLocalProfiles (l : L) (a : K) (q : J × T) :
      UniformProfileCell profiles (B l a) (O l (a,q)) d ε := by
    simpa only [Fintype.card_fin] using (split l a).uniform (e q)
  refine ⟨O,hOwn,fun l a q => ⟨hOS l (a,q),hSub l a q⟩,hODis,hLocalProfiles,F,fun _ _ => rfl,?_⟩
  intro a q
  have hBudget : ε*(d:ℝ) ≤ τ^2 := by dsimp [ε]; exact (div_mul_cancel₀ _ hdR.ne').le
  exact uniform_profile_of_label_pieces profiles labels (fun l => B l a) (fun l => O l (a,q))
    hLabels (fun l => hLabel l a) (fun l => hSub l a q) d ε τ hd hε.le hτ hBudget
    (fun l => hLocalProfiles l a q)

/-- One choice of cells works for both neighborhood directions,
including queries from vertices outside the cleaned clusters. -/
theorem exists_initial_joint_neighbourhood_profiles {L K J T : Type*}
    [Fintype L] [Fintype J] [Fintype T] [Nonempty J] [Nonempty T]
    (scale τ : ℝ) (hScale : 0 < scale) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : Digraph V)
      (labels : L → Finset V) (B : L → K → Finset V) (m : L → ℕ),
      Pairwise (fun i j => Disjoint (labels i) (labels j)) →
      (∀ l a, B l a ⊆ labels l) →
      (∀ l, Pairwise (fun a b => Disjoint (B l a) (B l b))) →
      (∀ l a, N ≤ (B l a).card) →
      (∀ l a, (B l a).card = Fintype.card (J × T)*m l) →
      (∀ l a, 2*(Fintype.card V:ℝ) ≤ scale*(B l a).card) →
      ∃ O : L → K × (J × T) → Finset V,
        (∀ l a, univ.biUnion (fun q => O l (a,q)) = B l a) ∧
        (∀ l a q, (O l (a,q)).card = m l ∧ O l (a,q) ⊆ B l a) ∧
        (∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j))) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (labelledCell B a) (∑ l, m l),
          (∀ a q, (F a).cells q = labelledCell O (a,q)) ∧
          (∀ a q, UniformProfileCell (outProfile G) (labelledCell B a) ((F a).cells q)
            (Fintype.card (J × T)) τ ∧
            UniformProfileCell (inProfile G) (labelledCell B a) ((F a).cells q)
            (Fintype.card (J × T)) τ) ∧
          (∀ a j, UniformProfileCell (outProfile G) (labelledCell B a) ((F a).row j)
            (Fintype.card J) τ ∧ UniformProfileCell (inProfile G) (labelledCell B a) ((F a).row j)
            (Fintype.card J) τ) ∧
          (∀ a t, UniformProfileCell (outProfile G) (labelledCell B a) ((F a).column t)
            (Fintype.card T) τ ∧ UniformProfileCell (inProfile G) (labelledCell B a) ((F a).column t)
            (Fintype.card T) τ) := by
  obtain ⟨N,hN⟩ := exists_initial_labelled_joint_profiles
    (L := L) (K := K) (J := J) (T := T) scale τ hScale hτ
  refine ⟨N,?_⟩
  intro V _ G labels B m hLabels hLabel hDis hLarge hSize hCount
  let profiles (v : Bool × V) := if v.1 then inProfile G v.2 else outProfile G v.2
  obtain ⟨O,hCov,hO,hODis,_,F,hF,hUniform⟩ :=
    hN profiles labels B m hLabels hLabel hDis hLarge hSize
      (fun l a => by simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using hCount l a)
  have hOut (a : K) (q : J × T) :
      UniformProfileCell (outProfile G) (labelledCell B a) ((F a).cells q) (Fintype.card (J × T)) τ :=
    fun x hx => hUniform a q (false,x) hx
  have hIn (a : K) (q : J × T) :
      UniformProfileCell (inProfile G) (labelledCell B a) ((F a).cells q) (Fintype.card (J × T)) τ :=
    fun x hx => hUniform a q (true,x) hx
  have hout (a : K) := uniform_projections_of_product_cells (F a).cells (outProfile G) (F a).disjoint
    (fun q => by rw [(F a).cover]; exact hOut a q)
  have hin (a : K) := uniform_projections_of_product_cells (F a).cells (inProfile G) (F a).disjoint
    (fun q => by rw [(F a).cover]; exact hIn a q)
  refine ⟨O,hCov,hO,hODis,F,hF,fun a q => ⟨hOut a q,hIn a q⟩,?_,?_⟩
  · intro a j
    simpa only [(F a).cover,ProductRefinement.row] using And.intro ((hout a).1 j) ((hin a).1 j)
  · intro a t
    simpa only [(F a).cover,ProductRefinement.column] using And.intro ((hout a).2 t) ((hin a).2 t)

end OverfullWork.ChenShan
