module

public import OverfullWork.ChenShanCleanedWalkPairs
public import OverfullWork.ChenShanLabelledCleaning
public import OverfullWork.ChenShanPrelabelScales

@[expose] public section

/-! Apply the common cleaning budget to the actual refined walk, using
disjoint product cells fixed before the deletion. -/

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs DirectedClusterQuotient
open scoped Classical

/-- Build the cleaned cells on a concrete marked walk. The regularity
threshold is chosen before the walk and cells, and only the fixed
number of tests at a cluster enters the cleaning budget. -/
theorem exists_cleaned_labelled_expanded_walk
    (f L b : ℕ) (Q : Type*) [Fintype Q] [Nonempty Q] (κ tol εMax : ℝ)
    (hb : 0 < b) (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol) (hεMax : 0 < εMax) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧
    ∃ N : ℕ, ∀ {V I J : Type*} [Fintype V] [Fintype I]
      {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
      {src dst : J → Copy (Fin f) I} {part : J → Bool}
      (w : RefinedBiUniversalWalk R g L src dst part)
      (s : Equiv.Perm I) (start : I)
      (G : Digraph V) (A : Copy (Fin f) I → Q → Finset V) (n m : ℕ) (d : ℝ),
      (∀ a b, required s (finRotate f) start a b → R.Adj a b) →
      N ≤ n → n = Fintype.card Q*m →
      (∀ a q, (A a q).card = m) →
      Pairwise (fun x y : Copy (Fin f) I × Q => Disjoint (A x.1 x.2) (A y.1 y.2)) →
      let initial (a : Copy (Fin f) I) := univ.biUnion (A a)
      (∀ a b, R.Adj a b → IsUniform G ε (initial a) (initial b) ∧
        d+ε ≤ density G (initial a) (initial b)) →
      ∃ (C : Copy (Fin f) I → Q → Finset V) (lost : ℕ),
        lost ≤ m ∧ 0 < m-lost ∧ (lost:ℝ) ≤ tol*(m:ℝ) ∧
        (∀ a q, C a q ⊆ A a q ∧ (C a q).card = m-lost ∧ (A a q \ C a q).card = lost) ∧
        Pairwise (fun x y : Copy (Fin f) I × Q => Disjoint (C x.1 x.2) (C y.1 y.2)) ∧
        ∀ a b, (required s (finRotate f) start a b ∨ (walkPairs w).Adj a b) →
          IsSuperregularPair G κ (density G (initial a) (initial b))
            (univ.biUnion (C a)) (univ.biUnion (C b)) := by
  let Δ := 2*(2+3*f+2*L)
  obtain ⟨ε,hε,hεMax',hεOne,N,hBudget⟩ := exists_labelled_walk_cleaning_budget
    (Fintype.card Q) Δ b κ tol εMax Fintype.card_pos hκ hκOne htol hεMax
  refine ⟨ε,hε,hεMax',N,?_⟩
  intro V I J _ _ R g src dst part w s start G A n m d hRequired hN hCount hCell hDis initial hReg
  let owner := mapCells initial
  have hInitDis : Pairwise (fun a b => Disjoint (initial a) (initial b)) := by
    intro a b hab
    apply disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨q,_,ha⟩ := mem_biUnion.mp hxa
    obtain ⟨z,_,hb'⟩ := mem_biUnion.mp hxb
    exact disjoint_left.mp (hDis (show (a,q) ≠ (b,z) from fun h => hab (congrArg Prod.fst h))) ha hb'
  have hOwner a : cluster owner a = initial a := cluster_mapCells _ (fun _ _ h => hInitDis h) a
  have hCellDis a : Pairwise (fun q z => Disjoint (A a q) (A a z)) :=
    fun q z h => hDis (show (a,q) ≠ (a,z) from fun e => h (congrArg Prod.snd e))
  have hSize a : (cluster owner a).card = n := by
    rw [hOwner,show initial a = univ.biUnion (A a) from rfl,
      card_biUnion (fun _ _ _ _ h => hCellDis a h)]
    simp only [hCell,sum_const,card_univ,Nat.nsmul_eq_mul,hCount]
  let H : Digraph (Copy (Fin f) I) := ⟨fun a b =>
    required s (finRotate f) start a b ∨ (walkPairs w).Adj a b⟩
  obtain ⟨hHR,hDegree⟩ := expanded_walk_cleaning_graph w s start hRequired
  obtain ⟨lost,hm,hLoss,hMargin,hDrop,hPay⟩ := hBudget n m hN hCount
  obtain ⟨C,hC,hSuper⟩ := exists_cleaned_labelled_walk_pairs G owner R H A m lost n b Δ ε (κ/4) κ d
    (fun a => (hOwner a).symm) hCell hCellDis hm hHR hSize hb hε hεOne
    (by positivity) (by linarith only [hκOne]) hκOne (by linarith only [hκ]) hDegree hMargin hDrop hPay
    (fun a b hab => by simpa only [hOwner] using hReg a b hab)
  have hPositive : 0 < m-lost := by
    by_contra! h
    have hz : m-lost = 0 := Nat.eq_zero_of_le_zero h
    rw [hz,Nat.mul_zero,Nat.cast_zero,mul_zero] at hPay
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hLossPos : (0:ℝ) < lost := by
      have hn : 0 ≤ (Δ:ℝ)*(2*ε*n) := by positivity
      linarith only [hDrop,hb',hn]
    have hTerm : (0:ℝ) < ((Fintype.card Q*lost:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      exact mul_pos (by exact_mod_cast Fintype.card_pos (α := Q)) hLossPos
    linarith only [hPay,hTerm,show 0 ≤ (κ/4)*(n:ℝ) by positivity]
  refine ⟨C,lost,hm,hPositive,hLoss,hC,?_,?_⟩
  · intro x y hxy
    exact (hDis hxy).mono (hC x.1 x.2).1 (hC y.1 y.2).1
  · intro a b hab
    simpa only [hOwner] using hSuper a b hab

/-- The initial coarse cells inherit regularity from their base cells
when every coarse cell has the prescribed fraction of its parent. -/
theorem expanded_initial_pairs_of_base {V I : Type*} [Fintype V] {f : ℕ}
    (G : Digraph V) (R₀ : Digraph I) (R : Digraph (Copy (Fin f) I))
    (base : I → Finset V) (initial : Copy (Fin f) I → Finset V)
    (n : ℕ) (εbase ε dbase d : ℝ) (hεOne : ε ≤ 1)
    (hScale : (3*f:ℕ)*εbase ≤ ε) (hDouble : 2*εbase ≤ ε)
    (hDensity : d+ε ≤ dbase-εbase)
    (hSize : ∀ a, (base a).card = 3*f*n)
    (hCopy : ∀ a, initial a ⊆ base a.2.1 ∧ (initial a).card = n)
    (hGraph : ∀ a b, R.Adj a b → R₀.Adj a.2.1 b.2.1)
    (hReg : ∀ a b, R₀.Adj a b →
      IsUniform G εbase (base a) (base b) ∧ dbase ≤ density G (base a) (base b)) :
    ∀ a b, R.Adj a b → IsUniform G ε (initial a) (initial b) ∧
      d+ε ≤ density G (initial a) (initial b) := by
  intro a b hab
  have hScaled (z : Copy (Fin f) I) :
      ((base z.2.1).card:ℝ)*εbase ≤ ((initial z).card:ℝ)*ε := by
    rw [hSize,(hCopy z).2,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right hScale (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h]
  have hLarge (z : Copy (Fin f) I) : ((base z.2.1).card:ℝ)*εbase ≤ (initial z).card :=
    (hScaled z).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hεOne)
  obtain ⟨hU,hD⟩ := hReg _ _ (hGraph a b hab)
  exact ⟨uniform_on_subcells G hU (hCopy a).1 (hCopy b).1 (hLarge a) (hLarge b)
    (hScaled a) (hScaled b) hDouble,
    hDensity.trans (density_on_subcells G hU hD (hCopy a).1 (hCopy b).1 (hLarge a) (hLarge b)).le⟩

/-- The cleaned cells retain simultaneous profile estimates relative
to their cleaned coarse cluster. Both estimates pay for the same
number of deletions in each cell. -/
theorem marked_walk_profiles_after_cleaning {V X Q : Type*} [Fintype Q] [Nonempty Q]
    (profiles : X → Finset V) (parent : Finset V) (A C : Q → Finset V)
    (parts m lost : ℕ) (ε tol η : ℝ) (hε : 0 ≤ ε) (htol : tol ≤ 1/2) (hη : 0 ≤ η)
    (hPosParts : 0 < parts) (hParentSize : parent.card = parts*m) (hLost : lost ≤ m)
    (hRelative : (lost:ℝ) ≤ tol*(m:ℝ))
    (hThreshold : 2*ε*parts ≤ η*Fintype.card Q)
    (hPay : 4*(ε+tol) ≤ η^2)
    (hSub : ∀ q, A q ⊆ parent)
    (hClean : ∀ q, C q ⊆ A q ∧ (C q).card = m-lost ∧ (A q \ C q).card = lost)
    (hDis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hInitial : ∀ q, UniformProfileCell profiles parent (A q) parts ε) :
    ∀ q, UniformProfileCell profiles (univ.biUnion C) (C q) (Fintype.card Q) η := by
  have hHalf : (m:ℝ)/2 ≤ (m-lost:ℕ) := by
    rw [Nat.cast_sub hLost]
    have hm := mul_le_mul_of_nonneg_right htol (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hm,hRelative]
  have hCount : (univ.biUnion C).card = Fintype.card Q*(m-lost) := by
    rw [card_biUnion (fun _ _ _ _ h => hDis h)]
    simp only [fun j => (hClean j).2.1,sum_const,card_univ,Nat.nsmul_eq_mul]
  apply uniform_profiles_in_cleaned_labelled_parent profiles parent A C parts (m-lost) lost ε η
    hε hη hSub (fun q => (hClean q).1) hDis (fun q => (hClean q).2.1)
    (fun q => (hClean q).2.2.le) hInitial
  · rw [hParentSize,hCount,Nat.cast_mul,Nat.cast_mul]
    have h₁ := mul_le_mul_of_nonneg_right hThreshold (Nat.cast_nonneg m : (0:ℝ) ≤ _)
    have h₂ := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ η*(Fintype.card Q:ℝ) by positivity)
    linarith only [h₁,h₂]
  · have hMean : (parent.card:ℝ)/parts = m := by
      rw [hParentSize,Nat.cast_mul,mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    rw [hMean]
    have h₁ := mul_le_mul_of_nonneg_right hPay (Nat.cast_nonneg m : (0:ℝ) ≤ _)
    have h₂ := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ η^2 by positivity)
    linarith only [h₁,h₂,hRelative]

/-- Group the actual cleaned labelled cells into the product refinement
used by the sampler. Uniformity survives grouping by the label index
and then projecting to either the walk visits or the refinement blocks. -/
theorem cleaned_marked_walk_product_profiles
    {V X K L J T : Type*} [Fintype L] [Fintype J] [Fintype T]
    [Nonempty L] [Nonempty J] [Nonempty T]
    (profiles : X → Finset V) (labels : L → Finset V)
    (C : K → L × (J × T) → Finset V) (m : ℕ) (η : ℝ)
    (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    (hLabel : ∀ a l q, C a (l,q) ⊆ labels l)
    (hDis : Pairwise (fun x y : K × (L × (J × T)) => Disjoint (C x.1 x.2) (C y.1 y.2)))
    (hSize : ∀ a q, (C a q).card = m)
    (hUniform : ∀ a q, UniformProfileCell profiles (univ.biUnion (C a)) (C a q)
      (Fintype.card (L × (J × T))) η) :
    ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (univ.biUnion (C a)) (Fintype.card L*m),
      (∀ a q, (F a).cells q = univ.biUnion (fun l => C a (l,q))) ∧
      (∀ a q, UniformProfileCell profiles (univ.biUnion (C a)) ((F a).cells q)
        (Fintype.card (J × T)) η) ∧
      (∀ a j, UniformProfileCell profiles (univ.biUnion (C a)) ((F a).row j)
        (Fintype.card J) η) ∧
      ∀ a t, UniformProfileCell profiles (univ.biUnion (C a)) ((F a).column t)
        (Fintype.card T) η := by
  let cells (l : L) (p : K × (J × T)) := C p.1 (l,p.2)
  have hLabelDis (l : L) : Pairwise (fun p q => Disjoint (cells l p) (cells l q)) := by
    rintro ⟨a,p⟩ ⟨b,q⟩ hpq
    exact hDis (show (a,(l,p)) ≠ (b,(l,q)) from
      fun h => hpq (congrArg (fun x : K × (L × (J × T)) => (x.1,x.2.2)) h))
  have hCover (a : K) : univ.biUnion (fun p : J × T => labelledCell cells (a,p)) =
      univ.biUnion (C a) := by
    ext x
    simp only [labelledCell,cells,mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨p,l,h⟩ => ⟨(l,p),h⟩,fun ⟨⟨l,p⟩,h⟩ => ⟨p,l,h⟩⟩
  have hMass : (∑ _ : L,m) = Fintype.card L*m := by simp
  let F := labelledProductRefinement labels hLabels cells (fun l p => hLabel p.1 l p.2)
    hLabelDis (fun a => univ.biUnion (C a)) (fun _ => m) (fun l p => hSize p.1 (l,p.2)) hCover
  have hU (a : K) (p : J × T) :
      UniformProfileCell profiles (univ.biUnion (C a)) ((F a).cells p) (Fintype.card (J × T)) η :=
    (uniform_projections_of_product_cells (C a) profiles
      (fun q z h => hDis (show (a,q) ≠ (a,z) from fun he => h (congrArg Prod.snd he)))
      (hUniform a)).2 p
  have hMargins (a : K) := uniform_projections_of_product_cells (F a).cells profiles (F a).disjoint
    (fun p => by rw [(F a).cover]; exact hU a p)
  rw [←hMass]
  refine ⟨F,fun _ _ => rfl,hU,?_,?_⟩
  · intro a j
    simpa only [ProductRefinement.row,(F a).cover] using (hMargins a).1 j
  · intro a t
    simpa only [ProductRefinement.column,(F a).cover] using (hMargins a).2 t

end OverfullWork.ChenShan.ExpandedCycleVisit
