module

public import OverfullWork.ChenShanMarkedWalkLabelling

@[expose] public section

/-! A joint refinement of the recut shores supplies the physical cells
for the marked-walk cleaning. The label coordinates are preserved
through the reindexing and the trimming. -/

namespace OverfullWork.ChenShan.ExpandedCycleVisit
open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

universe u v

/-- Reindex an old cluster's sampled cells by label, interval and block. -/
noncomputable def recutLabelIndex (L T : Type*) [Fintype L] [Fintype T] (f : ℕ) :
    L × Fin f × T ≃ Fin (Fintype.card (L × Fin f × T)) :=
  Fintype.equivFin _

/-- The cleaning witnesses for a specified initial sample and its labels. -/
abbrev CleanedRecutWalkWithLabels
    {V X I L T : Type*} [Fintype V] [Fintype L] [Fintype T]
    {f walkHalf : ℕ} {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {D : Type*} {src dst : D → Copy (Fin f) I} {part : D → Bool}
    (w : RefinedBiUniversalWalk R g walkHalf src dst part)
    (s : Equiv.Perm I) (start : I) (G : Digraph V) (p : I → Bool)
    (shore : Bool → Finset V) (base : I → Finset V) (profiles : X → Finset V)
    (m e h : ℕ) (κ tol profileError : ℝ)
    (A : Copy (Fin f) I → L × (Fin (2*walkHalf) × T) → Finset V)
    (labels Elabel : Bool → Fin (Fintype.card (L × Fin f × T)) → Finset V)
    (ready : (Copy (Fin f) I → L × (Fin (2*walkHalf) × T) → Finset V) → ℕ → Prop :=
      fun _ _ => True) : Prop :=
    let q := Fintype.card (L × Fin f × T)
    let slots := q*(3*(2*walkHalf))
      ∃ (C : Copy (Fin f) I → L × (Fin (2*walkHalf) × T) → Finset V) (lost : ℕ),
        (∀ a z, (A a z).card = m ∧ A a z ⊆ base a.2.1 ∧
          UniformProfileCell profiles (base a.2.1) (A a z) slots profileError) ∧
        Pairwise (fun x y : Copy (Fin f) I × (L × (Fin (2*walkHalf) × T)) =>
          Disjoint (A x.1 x.2) (A y.1 y.2)) ∧
        (∀ a l j t, A a (l,j,t) ⊆ labels (p a.2.1) (recutLabelIndex L T f (l,a.1,t))) ∧
        (∀ side, univ.biUnion (labels side) = shore side) ∧
        Pairwise (fun x y : Bool × Fin q => Disjoint (labels x.1 x.2) (labels y.1 y.2)) ∧
        (∀ side l, Elabel side l ⊆ labels side l ∧ (Elabel side l).card = e/q) ∧
        (∀ side l, (labels side l).card = h*(3*(2*walkHalf))*m+e/q) ∧
        lost ≤ m ∧ 0 < m-lost ∧ (lost:ℝ) ≤ tol*m ∧
        (∀ a z, C a z ⊆ A a z ∧ (C a z).card = m-lost ∧ (A a z \ C a z).card = lost) ∧
        Pairwise (fun x y : Copy (Fin f) I × (L × (Fin (2*walkHalf) × T)) =>
          Disjoint (C x.1 x.2) (C y.1 y.2)) ∧
        (∀ a b', (required s (finRotate f) start a b' ∨ (walkPairs w).Adj a b') →
          IsSuperregularPair G κ (density G (univ.biUnion (A a)) (univ.biUnion (A b')))
            (univ.biUnion (C a)) (univ.biUnion (C b'))) ∧ ready C lost

/-- The physical data returned by the recut sampling and walk cleaning. -/
abbrev CleanedRecutWalk
    {V X I L T : Type*} [Fintype V] [Fintype L] [Fintype T]
    {f walkHalf : ℕ} {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {D : Type*} {src dst : D → Copy (Fin f) I} {part : D → Bool}
    (w : RefinedBiUniversalWalk R g walkHalf src dst part)
    (s : Equiv.Perm I) (start : I) (G : Digraph V) (p : I → Bool)
    (shore : Bool → Finset V) (base : I → Finset V) (profiles : X → Finset V)
    (m e h : ℕ) (κ tol profileError : ℝ) : Prop :=
    let q := Fintype.card (L × Fin f × T)
      ∃ (A : Copy (Fin f) I → L × (Fin (2*walkHalf) × T) → Finset V)
        (labels Elabel : Bool → Fin q → Finset V),
        CleanedRecutWalkWithLabels w s start G p shore base profiles m e h κ tol profileError
          A labels Elabel

/-- The same ordinary cells with the indices used by the expanded walk. -/
noncomputable def recutWalkCell {V I L T : Type*} [Fintype L] [Fintype T] {f visits : ℕ}
    (O : I → Fin (Fintype.card (L × Fin f × T)) × (ExpandedCycleVisit × Fin visits) → Finset V)
    (a : Copy (Fin f) I) (z : L × (Fin visits × T)) : Finset V :=
  O a.2.1 (recutLabelIndex L T f (z.1,a.1,z.2.2),(a.2.2,z.2.1))

/-- Clean specified recut cells while retaining the labels used to sample them. -/
theorem exists_cleaned_walk_from_labelled_recut
    (f walkHalf b : ℕ) (L T : Type*) [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
    (hf : 0 < f) (hw : 0 < walkHalf)
    (κ tol εMax profileError : ℝ)
    (hb : 0 < b) (hκ : 0 < κ) (hκOne : κ ≤ 1)
    (htol : 0 < tol) (hεMax : 0 < εMax) :
    let q := Fintype.card (L × Fin f × T)
    let slots := q*(3*(2*walkHalf))
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧
    ∃ Nclean : ℕ,
    ∀ {V : Type u} {X : Type v} {I D : Type*} [Fintype V] [Fintype X] [Fintype I]
      {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
      {src dst : D → Copy (Fin f) I} {part : D → Bool}
      (w : RefinedBiUniversalWalk R g walkHalf src dst part)
      (s : Equiv.Perm I) (start : I)
      (G : Digraph V) (R₀ : Digraph I) (p : I → Bool)
      (shore E : Bool → Finset V) (base : I → Finset V) (profiles : X → Finset V)
      (O : I → Fin q × (ExpandedCycleVisit × Fin (2*walkHalf)) → Finset V)
      (El labels : Bool → Fin q → Finset V)
      (m e h : ℕ) (εbase dbase d : ℝ),
      (∀ a b', R.Adj a b' → R₀.Adj a.2.1 b'.2.1) →
      (∀ a b', required s (finRotate f) start a b' → R.Adj a b') →
      ((3*f:ℕ):ℝ)*εbase ≤ ε → 2*εbase ≤ ε → d+ε ≤ dbase-εbase →
      (∀ a b', R₀.Adj a b' → IsUniform G εbase (base a) (base b') ∧
        dbase ≤ density G (base a) (base b')) →
      RecutLabelledCore profiles shore E base p q m e h profileError O El labels →
      (∀ i, (base i).card = slots*m) →
      Nclean ≤ Fintype.card (L × (Fin (2*walkHalf) × T))*m →
      CleanedRecutWalkWithLabels w s start G p shore base profiles m e h κ tol profileError
        (recutWalkCell O) labels El := by
  intro q slots
  let _ : Nonempty (Fin f) := ⟨⟨0,hf⟩⟩
  let _ : Nonempty (Fin (2*walkHalf)) := ⟨⟨0,by omega⟩⟩
  let J := ExpandedCycleVisit × Fin (2*walkHalf)
  let Q := L × (Fin (2*walkHalf) × T)
  let _ : Nonempty ExpandedCycleVisit := ⟨.forward⟩
  have hThree : Fintype.card ExpandedCycleVisit = 3 := by decide
  have hJ : Fintype.card (ExpandedCycleVisit × Fin (2*walkHalf)) = 3*(2*walkHalf) := by
    simp only [Fintype.card_prod,Fintype.card_fin,hThree]
  obtain ⟨ε,hε,hεMax',Nclean,hClean⟩ :=
    exists_cleaned_labelled_expanded_walk f walkHalf b Q κ tol (min εMax 1)
      hb hκ hκOne htol (lt_min hεMax (by norm_num))
  refine ⟨ε,hε,hεMax'.trans (min_le_left _ _),Nclean,?_⟩
  intro V X I D _ _ _ R g src dst part w s start G R₀ p shore E base profiles
    O El labels m e h εbase dbase d hGraph hReq hScale hDouble hDensity hReg hSample hSize hCleanN
  obtain ⟨_,hO,hDisO,hE,hLabel,hCover,hDisL,hCardL⟩ := hSample
  let key (a : Copy (Fin f) I) (z : Q) : Fin q × J :=
    (recutLabelIndex L T f (z.1,a.1,z.2.2),(a.2.2,z.2.1))
  let A : Copy (Fin f) I → Q → Finset V := recutWalkCell O
  have hKeys : Function.Injective (fun x : Copy (Fin f) I × Q => (x.1.2.1,key x.1 x.2)) := by
    rintro ⟨⟨i,a,z⟩,l,j,t⟩ ⟨⟨i',a',z'⟩,l',j',t'⟩ he
    have ha : a = a' := congrArg Prod.fst he
    have hl : (l,i,t) = (l',i',t') :=
      (recutLabelIndex L T f).injective (congrArg (fun x : I × (Fin q × J) => x.2.1) he)
    have hz : (z,j) = (z',j') := congrArg (fun x : I × (Fin q × J) => x.2.2) he
    exact Prod.ext (Prod.ext (congrArg (fun x : L × Fin f × T => x.2.1) hl)
      (Prod.ext ha (congrArg Prod.fst hz))) (Prod.ext (congrArg (fun x : L × Fin f × T => x.1) hl)
      (Prod.ext (congrArg Prod.snd hz) (congrArg (fun x : L × Fin f × T => x.2.2) hl)))
  have hSep : Pairwise (fun x y : Copy (Fin f) I × Q => Disjoint (A x.1 x.2) (A y.1 y.2)) :=
    fun x y hxy => hDisO (fun he => hxy (hKeys he))
  have hCell (a : Copy (Fin f) I) (z : Q) : (A a z).card = m ∧ A a z ⊆ base a.2.1 ∧
      UniformProfileCell profiles (base a.2.1) (A a z) slots profileError := by
    simpa only [A,recutWalkCell,slots,hJ,key] using hO a.2.1 (key a z).1 (key a z).2
  let initial (a : Copy (Fin f) I) := univ.biUnion (A a)
  let n := Fintype.card Q*m
  have hCopy (a : Copy (Fin f) I) : initial a ⊆ base a.2.1 ∧ (initial a).card = n := by
    constructor
    · intro v hv
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hv
      exact (hCell a z).2.1 hz
    · change (univ.biUnion (A a)).card = n
      rw [card_biUnion (fun z _ z' _ hz => hSep (show (a,z) ≠ (a,z') from
        fun he => hz (congrArg Prod.snd he)))]
      simp [fun z => (hCell a z).1,n]
  have hBaseSize (a : I) : (base a).card = 3*f*n := by
    rw [hSize]
    dsimp only [slots,q,n,Q]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  have hReg' := expanded_initial_pairs_of_base G R₀ R base initial n εbase ε dbase d
    (hεMax'.trans (min_le_right _ _)) hScale hDouble hDensity hBaseSize hCopy hGraph hReg
  obtain ⟨C,lost,hLost,hPos,hLoss,hSub,hDisC,hSuper⟩ :=
    hClean w s start G A n m d hReq hCleanN rfl (fun a z => (hCell a z).1) hSep hReg'
  have hAIn (a : Copy (Fin f) I) (l : L) (j : Fin (2*walkHalf)) (t : T) :
      A a (l,j,t) ⊆ labels (p a.2.1) (recutLabelIndex L T f (l,a.1,t)) := by
    intro x hx
    rw [hLabel]
    exact mem_union_right _ (mem_biUnion.mpr ⟨a.2.1,mem_filter.mpr ⟨mem_univ _,rfl⟩,
      mem_biUnion.mpr ⟨(a.2.2,j),mem_univ _,hx⟩⟩)
  refine ⟨C,lost,hCell,hSep,hAIn,hCover,hDisL,?_,?_,hLost,hPos,hLoss,hSub,hDisC,hSuper,trivial⟩
  · intro side l
    refine ⟨?_,((hE side).2.2 l).2⟩
    rw [hLabel]
    exact subset_union_left
  · simpa only [hJ] using hCardL

/-- Derive the old cells and the cleaned cells on the same recut shores.
The coarse regularity assumptions refer only to the base pairs. The
coarse cells for the marked walk are the unions of the actual sample. -/
theorem exists_cleaned_walk_from_recut_shores
    (f walkHalf b : ℕ) (L T : Type*) [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
    (hf : 0 < f) (hw : 0 < walkHalf)
    (κ tol εMax profileError : ℝ)
    (hb : 0 < b) (hκ : 0 < κ) (hκOne : κ ≤ 1)
    (htol : 0 < tol) (hεMax : 0 < εMax) (hProfile : 0 < profileError) :
    let q := Fintype.card (L × Fin f × T)
    let slots := q*(3*(2*walkHalf))
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧
    ∃ Nclean : ℕ, ∀ profileScale : ℝ, 0 < profileScale →
    ∃ Nsample : ℕ,
    ∀ {V : Type u} {X : Type v} {I D : Type*} [Fintype V] [Fintype X] [Fintype I]
      {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
      {src dst : D → Copy (Fin f) I} {part : D → Bool}
      (w : RefinedBiUniversalWalk R g walkHalf src dst part)
      (s : Equiv.Perm I) (start : I)
      (G : Digraph V) (R₀ : Digraph I) (p : I → Bool)
      (shore E : Bool → Finset V) (base : I → Finset V) (profiles : X → Finset V)
      (m e h : ℕ) (εbase dbase d : ℝ),
      (∀ a b', R.Adj a b' → R₀.Adj a.2.1 b'.2.1) →
      (∀ a b', required s (finRotate f) start a b' → R.Adj a b') →
      ((3*f:ℕ):ℝ)*εbase ≤ ε → 2*εbase ≤ ε → d+ε ≤ dbase-εbase →
      (∀ a b', R₀.Adj a b' → IsUniform G εbase (base a) (base b') ∧
        dbase ≤ density G (base a) (base b')) →
      Disjoint (shore false) (shore true) →
      Pairwise (fun i j => Disjoint (base i) (base j)) →
      (∀ side, let B := (univ : Finset I).filter (fun i => p i = side)
        B.card = h ∧ Disjoint (E side) (B.biUnion base) ∧
          E side ∪ B.biUnion base = shore side ∧ (E side).card = e) →
      q ∣ e →
      (∀ i, (base i).card = slots*m) →
      (∀ i, Nsample ≤ (base i).card) →
      (∀ i, (Fintype.card X:ℝ) ≤ profileScale*(base i).card) →
      Nclean ≤ Fintype.card (L × (Fin (2*walkHalf) × T))*m →
      CleanedRecutWalk (L := L) (T := T) w s start G p shore base profiles m e h κ tol profileError := by
  intro q slots
  let _ : Nonempty (Fin f) := ⟨⟨0,hf⟩⟩
  let _ : Nonempty (Fin (2*walkHalf)) := ⟨⟨0,by omega⟩⟩
  let J := ExpandedCycleVisit × Fin (2*walkHalf)
  let _ : Nonempty ExpandedCycleVisit := ⟨.forward⟩
  have hThree : Fintype.card ExpandedCycleVisit = 3 := by decide
  have hJ : Fintype.card J = 3*(2*walkHalf) := by
    simp only [J,Fintype.card_prod,Fintype.card_fin,hThree]
  have hq : 0 < q := Fintype.card_pos
  obtain ⟨ε,hε,hεMax',Nclean,hClean⟩ :=
    exists_cleaned_walk_from_labelled_recut.{u,v} f walkHalf b L T hf hw κ tol εMax profileError
      hb hκ hκOne htol hεMax
  refine ⟨ε,hε,hεMax',Nclean,?_⟩
  intro profileScale hProfileScale
  obtain ⟨Nsample,hSample⟩ := exists_recut_labelled_core.{u,v}
    profileScale profileError hProfileScale hProfile q hq J
  refine ⟨Nsample,?_⟩
  intro V X I D _ _ _ R g src dst part w s start G R₀ p shore E base profiles m e h
    εbase dbase d hGraph hReq hScale hDouble hDensity hReg hShore hDis hParts hDiv hSize hSampleN hCount hCleanN
  obtain ⟨O,El,labels,hLabels⟩ :=
    hSample profiles shore E base p m e h hShore hDis hParts hDiv
      (by simpa only [hJ] using hSize) hSampleN hCount
  exact ⟨recutWalkCell O,labels,El,
    hClean w s start G R₀ p shore E base profiles O El labels m e h εbase dbase d
      hGraph hReq hScale hDouble hDensity hReg hLabels hSize hCleanN⟩

/-- The residual set for one label, interval, and block is formed from
that very label and the corresponding cleaned cells. Its cardinality
is the insertion demand for the marked visits on that shore. -/
theorem cleaned_walk_label_quota {V I L T : Type*} [Fintype I] [Fintype L] [Fintype T]
    {f visits : ℕ} (labels : Bool → Fin (Fintype.card (L × Fin f × T)) → Finset V)
    (A C : Copy (Fin f) I → L × (Fin visits × T) → Finset V)
    (p : I → Bool) (side : Bool) (l : L) (w : Fin f) (t : T)
    (h n e target cell kept : ℕ)
    (hSide : ((univ : Finset I).filter (fun i => p i = side)).card = h)
    (hLabelSize : (labels side (recutLabelIndex L T f (l,w,t))).card =
      h*(3*visits)*cell+e/Fintype.card (L × Fin f × T))
    (hN : n = Fintype.card (L × Fin f × T)*(3*visits)*cell)
    (hMass : 3*h*Fintype.card (L × Fin f × T)*target = h*n+e)
    (hE : Fintype.card (L × Fin f × T) ∣ e)
    (hSub : ∀ a z, C a z ⊆ A a z ∧ (C a z).card = kept)
    (hLabel : ∀ a l j t, A a (l,j,t) ⊆ labels (p a.2.1) (recutLabelIndex L T f (l,a.1,t)))
    (hDis : Pairwise (fun x y : Copy (Fin f) I × (L × (Fin visits × T)) =>
      Disjoint (A x.1 x.2) (A y.1 y.2))) :
    let label := labels side (recutLabelIndex L T f (l,w,t))
    let retained := ((univ : Finset I).filter (fun i => p i = side)).biUnion
      (fun a => (univ : Finset (ExpandedCycleVisit × Fin visits)).biUnion
        (fun z => C (w,a,z.1) (l,z.2,t)))
    let removed := label \ retained
    retained ⊆ label ∧ Disjoint removed retained ∧ removed ∪ retained = label ∧
      removed.card = 3*h*(target-visits*kept) := by
  intro label retained removed
  let q := Fintype.card (L × Fin f × T)
  have hq : 0 < q := Fintype.card_pos_iff.mpr ⟨(l,w,t)⟩
  let B := (univ : Finset I).filter (fun i => p i = side)
  let J := ExpandedCycleVisit × Fin visits
  let old (a : I) (z : J) := A (w,a,z.1) (l,z.2,t)
  let clean (a : I) (z : J) := C (w,a,z.1) (l,z.2,t)
  have hThree : Fintype.card ExpandedCycleVisit = 3 := by decide
  have hCard : Fintype.card J = 3*visits := by
    simp only [J,Fintype.card_prod,Fintype.card_fin,hThree]
  have hS : Pairwise (fun x y : I × J => Disjoint (old x.1 x.2) (old y.1 y.2)) := by
    rintro ⟨a,z,j⟩ ⟨a',z',j'⟩ hn
    exact hDis (show ((w,a,z),(l,j,t)) ≠ ((w,a',z'),(l,j',t)) from fun he =>
      hn (congrArg (fun x : Copy (Fin f) I × (L × (Fin visits × T)) =>
        (x.1.2.1,x.1.2.2,x.2.2.1)) he))
  have hOut := labelled_cleaning_residual_quota B label old clean h q n e target cell kept
    hSide hq (by simpa only [hCard] using hLabelSize)
    (by simpa only [hCard] using hN) hMass hE (fun a _ z => hSub (w,a,z.1) (l,z.2,t))
    (fun a ha z => by
      have hp : p a = side := (mem_filter.mp ha).2
      simpa only [hp] using hLabel (w,a,z.1) l z.2 t) hS
  obtain ⟨hRet,hSep,hCov,hC⟩ := hOut
  refine ⟨hRet,hSep,hCov,?_⟩
  have hc : removed.card = 3*h*target - h*Fintype.card J*kept := hC
  rw [hc,hCard,show h*(3*visits)*kept = (3*h)*(visits*kept) by ring,
    Nat.mul_sub_left_distrib]

end OverfullWork.ChenShan.ExpandedCycleVisit
