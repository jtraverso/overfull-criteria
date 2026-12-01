module

public import OverfullWork.ChenShanHamiltonianRecutWalk

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

universe u v

/-- A marked walk and its cleaning on specified labelled cells. -/
abbrev AnchoredRecutWithLabels
    {V X I Label Block : Type*} [Fintype V] [Fintype I] [Fintype Label] [Fintype Block]
    {f L : ℕ} (R₀ : Digraph I) (p : I → Bool) (base : Fin (Fintype.card I) ≃ I) (start : I)
    (G : Digraph V) (shore : Bool → Finset V) (retained : I → Finset V) (profiles : X → Finset V)
    (O : I → Fin (Fintype.card (Label × Fin f × Block)) ×
      (ExpandedCycleVisit × Fin (2*(L+1))) → Finset V)
    (El labels : Bool → Fin (Fintype.card (Label × Fin f × Block)) → Finset V)
    (m e h : ℕ) (κ tol profileError : ℝ)
    (ready : (Copy (Fin f) I → Label × (Fin (2*(L+1)) × Block) → Finset V) → ℕ → Prop :=
      fun _ _ => True)
    (atMark : (Copy (Fin f) I → Fin (2*(L+1))) →
      (Copy (Fin f) I → Label × (Fin (2*(L+1)) × Block) → Finset V) → ℕ → Prop :=
        fun _ => ready) : Prop :=
    let visits := 2*(L+1)
    let proj (x : Copy (Fin f) I) := x.2.1
    let R := fibrePullback R₀ proj proj
    let s := base.permCongr (finRotate (Fintype.card I))
    ∃ (g : Equiv.Perm (Copy (Fin f) I))
      (tail : Copy (Fin f) I → List (Copy (Fin f) I))
      (w : RefinedBiUniversalWalk R g (L+1) (chordSource g tail) (chordTarget tail)
        (fun j => p (proj j.1))),
      (∀ x, R₀.Adj x (s x)) ∧
      (∀ x, p (s x) = !p x) ∧
      (∀ x y, R.Adj x y → p (proj y) = !p (proj x)) ∧
      (∀ x, ¬R.Adj x x) ∧
      (∀ x y, g.SameCycle x y) ∧
      (∀ x, g x = next s (finRotate f) start x) ∧
      (∀ x y, required s (finRotate f) start x y → R.Adj x y) ∧
      (∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
        (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ visits) ∧
      CleanedRecutWalkWithLabels w s start G p shore retained profiles m e h κ tol profileError
        (recutWalkCell O) labels El (atMark w.mark)

/-- Construct the marked walk at the specified boundary and clean the
supplied recut cells on this walk. The original cells and shore labels
in the conclusion are exactly the ones in the labelling certificate. -/
theorem exists_cleaned_walk_at_labelled_hamiltonian_boundary
    (f L b : ℕ) (Label Block : Type*) [Fintype Label] [Fintype Block]
    [Nonempty Label] [Nonempty Block] (hf : 0 < f)
    (κ tol εMax profileError : ℝ)
    (hb : 0 < b) (hκ : 0 < κ) (hκOne : κ ≤ 1)
    (htol : 0 < tol) (hεMax : 0 < εMax) :
    let q := Fintype.card (Label × Fin f × Block)
    let visits := 2*(L+1)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧ ∃ Nclean : ℕ,
    ∀ {V : Type u} {X : Type v} {I : Type*} [Fintype V] [Fintype X] [Fintype I]
      (R₀ : Digraph I) (p : I → Bool) (base : Fin (Fintype.card I) ≃ I) (start : I)
      (G : Digraph V) (shore E : Bool → Finset V) (retained : I → Finset V)
      (profiles : X → Finset V)
      (O : I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V)
      (El labels : Bool → Fin q → Finset V)
      (m e h r t : ℕ) (εbase dbase d : ℝ),
      (∀ bit, Fintype.card (Side p bit) = h) →
      (∀ x y, R₀.Adj x y → p y = !p x) → (∀ x y, R₀.Adj x y → R₀.Adj y x) →
      (∀ i, R₀.Adj (base i) (base (finRotate (Fintype.card I) i))) →
      0 < r → r ≤ t → 2*t ≤ h → 6*r ≤ h → 144*h^4 ≤ (2*L)*r^4 →
      BipartiteExpandsAt R₀ p r t →
      (∀ x, 2*t+r ≤ outDegree R₀ x) → (∀ x, 2*t ≤ inDegree R₀ x) →
      ((3*f:ℕ):ℝ)*εbase ≤ ε → 2*εbase ≤ ε → d+ε ≤ dbase-εbase →
      (∀ i j, R₀.Adj i j → IsUniform G εbase (retained i) (retained j) ∧
        dbase ≤ density G (retained i) (retained j)) →
      RecutLabelledCore profiles shore E retained p q m e h profileError O El labels →
      Nclean ≤ Fintype.card (Label × (Fin visits × Block))*m →
      AnchoredRecutWithLabels (L := L) (Label := Label) (Block := Block) R₀ p base start
        G shore retained profiles O El labels m e h κ tol profileError := by
  intro q visits
  obtain ⟨ε,hε,hMax,Nclean,hClean⟩ := exists_cleaned_walk_from_labelled_recut.{u,v}
    f (L+1) b Label Block hf (by omega) κ tol εMax profileError hb hκ hκOne htol hεMax
  refine ⟨ε,hε,hMax,Nclean,?_⟩
  intro V X I _ _ _ R₀ p base start G shore E retained profiles O El labels m e h r t εbase dbase d
    hSides hCross hSym hCycle hr hrt hWidth hSmall hScale hExp hOut hIn
    hRegScale hRegDouble hDensity hReg hLabels hN
  let proj (x : Copy (Fin f) I) := x.2.1
  let R := fibrePullback R₀ proj proj
  let s := base.permCongr (finRotate (Fintype.card I))
  obtain ⟨g,tail,hs,hOrbit,hg,hReq,hRoute,⟨w⟩⟩ := exists_marked_walk_at_hamiltonian_boundary
    R₀ p base start f h r t L hf hSides hCross hSym hCycle hr hrt hWidth hSmall hScale hExp hOut hIn
  have hSize (i : I) : (retained i).card = q*(3*visits)*m := by
    let J := Fin q × (ExpandedCycleVisit × Fin visits)
    have hDis : ∀ z ∈ (univ : Finset J), ∀ z' ∈ (univ : Finset J),
        z ≠ z' → Disjoint (O i z) (O i z') := by
      intro z _ z' _ hn
      exact hLabels.2.2.1 (show (i,z) ≠ (i,z') from fun he =>
        hn (congrArg (Prod.snd : I × J → J) he))
    rw [←hLabels.1 i,card_biUnion hDis]
    have hCell (z : Fin q × (ExpandedCycleVisit × Fin visits)) : (O i z).card = m :=
      (hLabels.2.1 i z.1 z.2).1
    have hThree : Fintype.card ExpandedCycleVisit = 3 := by decide
    simp only [hCell,J,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,hThree,Nat.nsmul_eq_mul]
  have hRBip (x y : Copy (Fin f) I) (he : R.Adj x y) : p (proj y) = !p (proj x) :=
    hCross (proj x) (proj y) he
  have hNoLoop (x : Copy (Fin f) I) : ¬R.Adj x x := by
    intro he
    have h := hRBip x x he
    exact (Bool.eq_not_self _).mp h
  exact ⟨g,tail,w,hs,fun x => hCross _ _ (hs x),hRBip,hNoLoop,hOrbit,hg,hReq,hRoute,
    hClean w s start G R₀ p shore E retained profiles O El labels m e h εbase dbase d
      (fun _ _ he => he) hReq hRegScale hRegDouble hDensity hReg hLabels hSize hN⟩

/-- The vertices available for insertion are the part of each sampled
label class left outside the cleaned cells. Every pool has the same
quota, set by the common growth of the cells. -/
abbrev RecutInsertionPools
    {V I Label Block : Type*} [Fintype I] [Fintype Label] [Fintype Block]
    {f visits : ℕ} (p : I → Bool) (m h target : ℕ)
    (labels : Bool → Fin (Fintype.card (Label × Fin f × Block)) → Finset V)
    (C : Copy (Fin f) I → Label × (Fin visits × Block) → Finset V) (lost : ℕ) : Prop :=
  ∃ growth : ℕ,
    target = visits*((m-lost)+growth) ∧
    ∀ side l i t,
      let label := labels side (recutLabelIndex Label Block f (l,i,t))
      let retained := ((univ : Finset I).filter (fun a => p a = side)).biUnion
        (fun a => (univ : Finset (ExpandedCycleVisit × Fin visits)).biUnion
          (fun z => C (i,a,z.1) (l,z.2,t)))
      let pool := label \ retained
      retained ⊆ label ∧ Disjoint pool retained ∧ pool ∪ retained = label ∧
        pool.card = 3*h*(visits*growth)

/-- Compute the insertion pools from specified cleaned cells. -/
theorem recut_insertion_pools_of_cells
    {V I Label Block : Type*} [Fintype I] [Fintype Label] [Fintype Block]
    {f visits : ℕ} (p : I → Bool) (m e h target lost : ℕ)
    (labels : Bool → Fin (Fintype.card (Label × Fin f × Block)) → Finset V)
    (A C : Copy (Fin f) I → Label × (Fin visits × Block) → Finset V)
    (hSide : ∀ bit, Fintype.card (Side p bit) = h) :
    let q := Fintype.card (Label × Fin f × Block)
    0 < q → 0 < h → 0 < visits → q ∣ e → visits ∣ target →
    h*(q*(3*visits)*m)+e = 3*h*q*target →
    (∀ side l, (labels side l).card = h*(3*visits)*m+e/q) →
    (∀ a z, C a z ⊆ A a z ∧ (C a z).card = m-lost) →
    (∀ a l j t, A a (l,j,t) ⊆ labels (p a.2.1) (recutLabelIndex Label Block f (l,a.1,t))) →
    Pairwise (fun x y : Copy (Fin f) I × (Label × (Fin visits × Block)) =>
      Disjoint (A x.1 x.2) (A y.1 y.2)) →
    RecutInsertionPools p m h target labels C lost := by
  intro q hq hh hv hDiv hDivTarget hMass hLabelSize hSub hIn hDis
  have hOrder : visits*m ≤ target := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*h*q by positivity)
    rw [←hMass,show 3*h*q*(visits*m) = h*(q*(3*visits)*m) by ring]
    exact Nat.le_add_right _ _
  obtain ⟨size,hSize⟩ := hDivTarget
  have hKept : m-lost ≤ size :=
    Nat.le_of_mul_le_mul_left (hSize ▸ (Nat.mul_le_mul_left visits (Nat.sub_le m lost)).trans hOrder) hv
  let growth := size-(m-lost)
  have hTarget : target = visits*((m-lost)+growth) := by rw [Nat.add_sub_of_le hKept,hSize]
  have hResidual : target-visits*(m-lost) = visits*growth := by
    rw [hTarget,Nat.mul_add,Nat.add_sub_cancel_left]
  refine ⟨growth,hTarget,?_⟩
  intro side l i t
  have hSideCount : ((univ : Finset I).filter (fun a => p a = side)).card = h := by
    let S := (univ : Finset I).filter (fun a => p a = side)
    let eq : ↥S ≃ Side p side := Equiv.subtypeEquivRight (by intro a; simp [S])
    exact ((Fintype.card_coe S).symm.trans (Fintype.card_congr eq)).trans (hSide side)
  rw [←hResidual]
  exact cleaned_walk_label_quota labels A C p side l i t h (q*(3*visits)*m) e target m (m-lost)
    hSideCount (hLabelSize side _) rfl hMass.symm hDiv hSub hIn hDis

/-- The physical insertion pools are obtained from the cleaned cells
and the original labels, simultaneously for every interval and block. -/
theorem exists_insertion_pools_of_cleaned_recut
    {V X I Label Block : Type*} [Fintype V] [Fintype I] [Fintype Label] [Fintype Block]
    {f walkHalf : ℕ} {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {D : Type*} {src dst : D → Copy (Fin f) I} {part : D → Bool}
    (w : RefinedBiUniversalWalk R g walkHalf src dst part)
    (s : Equiv.Perm I) (start : I) (G : Digraph V) (p : I → Bool)
    (shore : Bool → Finset V) (base : I → Finset V) (profiles : X → Finset V)
    (m e h target : ℕ) (κ tol profileError : ℝ)
    (A : Copy (Fin f) I → Label × (Fin (2*walkHalf) × Block) → Finset V)
    (labels El : Bool → Fin (Fintype.card (Label × Fin f × Block)) → Finset V)
    (hSide : ∀ bit, Fintype.card (Side p bit) = h) :
    let q := Fintype.card (Label × Fin f × Block)
    let visits := 2*walkHalf
    0 < q → 0 < h → 0 < visits → q ∣ e → visits ∣ target →
    h*(q*(3*visits)*m)+e = 3*h*q*target →
    CleanedRecutWalkWithLabels w s start G p shore base profiles m e h κ tol profileError A labels El →
    ∃ (C : Copy (Fin f) I → Label × (Fin visits × Block) → Finset V) (lost growth : ℕ),
      target = visits*((m-lost)+growth) ∧
      lost ≤ m ∧ 0 < m-lost ∧ (lost:ℝ) ≤ tol*m ∧
      (∀ a z, C a z ⊆ A a z ∧ (C a z).card = m-lost ∧ (A a z \ C a z).card = lost) ∧
      Pairwise (fun x y : Copy (Fin f) I × (Label × (Fin visits × Block)) =>
        Disjoint (C x.1 x.2) (C y.1 y.2)) ∧
      (∀ side, univ.biUnion (labels side) = shore side) ∧
      Pairwise (fun x y : Bool × Fin q => Disjoint (labels x.1 x.2) (labels y.1 y.2)) ∧
      (∀ a b', (required s (finRotate f) start a b' ∨ (walkPairs w).Adj a b') →
        IsSuperregularPair G κ (density G (univ.biUnion (A a)) (univ.biUnion (A b')))
          (univ.biUnion (C a)) (univ.biUnion (C b'))) ∧
      ∀ side l i t,
        let label := labels side (recutLabelIndex Label Block f (l,i,t))
        let retained := ((univ : Finset I).filter (fun a => p a = side)).biUnion
          (fun a => (univ : Finset (ExpandedCycleVisit × Fin visits)).biUnion
            (fun z => C (i,a,z.1) (l,z.2,t)))
        let pool := label \ retained
        retained ⊆ label ∧ Disjoint pool retained ∧ pool ∪ retained = label ∧
          pool.card = 3*h*(visits*growth) := by
  intro q visits hq hh hv hDiv hDivTarget hMass hClean
  obtain ⟨C,lost,_,hDis,hIn,hCover,hLabelDis,_,hLabelSize,hLost,hPos,hLoss,hSub,hCleanDis,hSuper,_⟩ := hClean
  obtain ⟨growth,hTarget,hPools⟩ := recut_insertion_pools_of_cells p m e h target lost
    labels A C hSide hq hh hv hDiv hDivTarget hMass hLabelSize
    (fun a z => ⟨(hSub a z).1,(hSub a z).2.1⟩) hIn hDis
  exact ⟨C,lost,growth,hTarget,hLost,hPos,hLoss,hSub,hCleanDis,hCover,hLabelDis,hSuper,hPools⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
