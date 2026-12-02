module

public import OverfullWork.ChenShanAnchoredRecutCleaning
public import OverfullWork.ChenShanRobustPurePartition
public import OverfullWork.ChenShanColourableCoreTrimming

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset DirectedClusterQuotient DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

universe u v

/-- The fixed-density recut before choosing exterior palettes or labels.
The retained pairs already meet the requested regularity tolerance. -/
structure FixedDensityRecut {V I : Type*} [Fintype V] [Fintype I]
    (D : Digraph V) (a : V → Bool) (ν τ α d ε θMax : ℝ)
    (kMin K f q L cellMin bOther m₀ : ℕ) where
  pure : Digraph V
  owner : V → Option I
  retained : V → Option I
  side : I → Bool
  order : Fin (Fintype.card I) ≃ I
  del : Bool → Finset V
  pool : Bool → Finset V
  oldSize : ℕ
  h : ℕ
  cell : ℕ
  extra : ℕ
  m : ℕ
  reg : ℝ
  densityFloor : ℝ
  cluster_lower : kMin ≤ Fintype.card I
  cluster_upper : Fintype.card I ≤ K
  h_pos : 0 < h
  side_card : ∀ bit, Fintype.card (Side side bit) = h
  old_size : ∀ i, (cluster owner i).card = oldSize
  old_exception : ∀ bit, (((exceptional owner).filter (fun x => a x = bit)).card:ℝ) ≤ 8*θMax*(m₀:ℝ)
  old_side : ∀ x i, owner x = some i → a x = side i
  cell_lower : cellMin ≤ cell
  order_le_cell : m₀ ≤ 4*K*(q*(3*(2*(L+1)))*cell)
  deleted : ∀ bit, del bit ⊆ (univ : Finset V).filter (fun x => a x = bit) ∧
    (del bit).card < bOther*(12*h*q*(2*(L+1)))
  deleted_balanced : (del false).card = (del true).card
  shore_card : ∀ bit, (((univ : Finset V).filter (fun x => a x = bit)) \ del bit).card = m
  modulus : bOther*(12*h*q*(2*(L+1))) ∣ m
  recut_size : ∀ i, (cluster retained i).card = q*(3*(2*(L+1)))*cell
  rounding_loss : oldSize-q*(3*(2*(L+1)))*cell <
    bOther*(12*h*q*(2*(L+1)))+6*q*(2*(L+1))
  exception_mass : ∀ bit, extra+(del bit).card =
    ((exceptional owner).filter (fun x => a x = bit)).card+h*(oldSize-q*(3*(2*(L+1)))*cell)
  retained_in_old : ∀ i, cluster retained i ⊆ cluster owner i \ del (side i)
  pool_cover : ∀ bit,
    let B := ((univ : Finset I).filter (fun i => side i = bit)).biUnion (cluster retained)
    Disjoint (pool bit) B ∧ pool bit ∪ B =
      ((univ : Finset V).filter (fun x => a x = bit)) \ del bit ∧ (pool bit).card = extra
  extra_div : q ∣ extra
  extra_size : extra = 0 ∨ 2*q ≤ extra
  recut_mass : m = h*(q*(3*(2*(L+1)))*cell)+extra
  target_mass : m = 3*h*q*(m/(3*h*q))
  target_div : 2*(L+1) ∣ m/(3*h*q)
  quotient_eq : quotient pure retained = quotient pure owner
  adj_cross : ∀ i j, (quotient pure retained).Adj i j → side j = !side i
  adj_symm : ∀ i j, (quotient pure retained).Adj i j → (quotient pure retained).Adj j i
  cycle : ∀ i, (quotient pure retained).Adj (order i) (order (finRotate (Fintype.card I) i))
  reduced :
    let r := ⌈(ν/4)*(h:ℝ)⌉₊
    let t := ⌈(2*τ)*(h:ℝ)⌉₊
    0 < r ∧ r ≤ t ∧ 2*t ≤ h ∧ 6*r ≤ h ∧ 144*h^4 ≤ (2*L)*r^4 ∧
    BipartiteExpandsAt (quotient pure retained) side r t ∧
    (∀ x, 2*t+r ≤ outDegree (quotient pure retained) x) ∧
    (∀ x, 2*t ≤ inDegree (quotient pure retained) x)
  reg_scale : ((3*f:ℕ):ℝ)*reg ≤ ε
  reg_double : 2*reg ≤ ε
  density_room : d+ε ≤ densityFloor-reg
  pairs : ∀ i j, (quotient pure retained).Adj i j →
    IsUniform D reg (cluster retained i) (cluster retained j) ∧
    densityFloor ≤ density D (cluster retained i) (cluster retained j)

/-- Uniform fixed-density recut, leaving the choice of labelling to
the exterior palette construction. -/
theorem exists_unlabelled_recut_with_cell_threshold
    (ν τ α densityCut θMax ε : ℝ) (kMin f refinement bOther : ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hf : 0 < f) (hRef : 0 < refinement) (hbOther : 0 < bOther)
    (hε : 0 < ε) (hεd : ε ≤ densityCut/4) :
    let L := ⌈72/(ν/4)^4⌉₊
    ∃ K : ℕ, 0 < K ∧ ∀ cellMin : ℕ, ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (m₀ : ℕ),
      N ≤ m₀ → (∀ bit, Fintype.card (Side a bit) = m₀) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        Nonempty (FixedDensityRecut (I := I) D a ν τ α (densityCut/2) ε θMax
          kMin K f (f*refinement) L cellMin bOther m₀) := by
  intro L
  let q := f*refinement
  let visits := 2*(L+1)
  have hq : 0 < q := Nat.mul_pos hf hRef
  have hv : 0 < visits := by dsimp [visits]; omega
  let regularity := min (ε/(12*f)) (min (ε/8) (densityCut/32))
  have hRegPos : 0 < regularity := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨θ,η,_,hθMax',hθHalf,hη,hηReg,_,Npart,Kpart,hPart⟩ :=
    exists_hamiltonian_partition_at_fixed_density.{u}
      ν τ α densityCut θMax regularity kMin hν hα hαOne hντ hτα hd hdν hdα hθMax hRegPos
  let K := max Kpart 1
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  intro cellMin
  let capMax := bOther*(12*K*q*visits)+6*q*visits
  let needed := q*(3*visits)*cellMin
  let Nrecut := 2*K*max (2*capMax) (max needed (3*f*0)+capMax)
  refine ⟨max Npart Nrecut,?_⟩
  intro V _ D a m₀ hN hSides hCross hSym hExp hDeg
  obtain ⟨I,hI,owner,p,H,M,h,base,_,hMin,hUpper,hSize,hMap,hSide,hExc,_,hHSym,_,
    hReduced,hReducedDeg,hCycle,hWalk,hPairs⟩ :=
    hPart D a m₀ ((le_max_left _ _).trans hN) hSides hCross hSym hExp hDeg
  let _ := hI
  obtain ⟨hr,hrt,hWidth,hSmall,hOut,hWalkSize⟩ := hWalk
  have hh : 0 < h := by omega
  have hCard := side_card_add p
  rw [hSide false,hSide true] at hCard
  have hIK := hUpper.trans (le_max_left Kpart 1)
  have hhK : h ≤ K := by omega
  let oldE := ((exceptional owner).filter (fun x => a x = false)).card
  have hMass : m₀ = h*M+oldE := by
    simpa only [hSides false,hSide false,add_comm,mul_comm,oldE] using
      (quotient_side_order_eq owner M a p hSize hMap false)
  have hOld : 2*oldE ≤ m₀ := by
    have hFrac := mul_le_mul_of_nonneg_right hθHalf (Nat.cast_nonneg (α := ℝ) m₀)
    have hBound := hExc false
    change (oldE:ℝ) ≤ _ at hBound
    exact_mod_cast (show (2:ℝ)*(oldE:ℝ) ≤ (m₀:ℝ) by linarith only [hFrac,hBound])
  obtain ⟨hb,_,hDiv,hRoom,_⟩ :=
    hamiltonian_recut_room K h M m₀ oldE q visits f bOther needed 0 0 0
      hK hh hq hv hbOther hhK hMass hOld le_rfl (by simp) ((le_max_right _ _).trans hN)
  let b := bOther*(12*h*q*visits)
  let cap := b+6*q*visits
  have hLarge : 2*(b+2*(3*q*visits)) ≤ M := by
    rw [show b+2*(3*q*visits) = cap by dsimp [cap]; ring]
    exact (le_max_left _ _).trans hRoom
  have hηd : η ≤ densityCut/32 := hηReg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη8 : η ≤ ε/8 := hηReg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηf : η ≤ ε/(12*f) := hηReg.trans (min_le_left _ _)
  obtain ⟨Del,E,retained,m,n,e,hDel,hDelEq,hB,_,hnDiv,hLoss,hNew,hMass',hE,hESize,hPools,hException,hQuot,hReg,hSizes⟩ :=
    exists_divisible_prelabel_quotient D H owner a p M h q visits f refinement b m₀ (2*η) (densityCut-η)
      hh hv hf hRef rfl hb hDiv hLarge hSides hSide hSize hMap (by positivity)
      (by linarith only [hηd,hd,hdα,hαOne]) (by linarith only [hηd,hd])
      (fun i j hij => (hPairs i j hij).2)
  obtain ⟨cell,hCell⟩ := hnDiv
  have hExact : n = q*(3*visits)*cell := by rw [hCell]; ring
  have hNeed : needed ≤ n := by
    have h := (le_max_right (2*cap) (max needed (3*f*0)+cap)).trans hRoom
    have hl := le_max_left needed (3*f*0)
    change M-n < cap at hLoss
    omega
  have hCellMin : cellMin ≤ cell := by
    apply Nat.le_of_mul_le_mul_left (hExact ▸ hNeed) (show 0 < q*(3*visits) by positivity)
  have hOrderCell : m₀ ≤ 4*K*(q*(3*visits)*cell) := by
    have hHM := Nat.mul_le_mul_right M hhK
    have hOrder : m₀ ≤ 2*(K*M) := by omega
    have hHalf : M ≤ 2*n := by
      have hCapRoom := (le_max_left _ _).trans hRoom
      change M-n < cap at hLoss
      omega
    have hScaled := Nat.mul_le_mul_left (2*K) hHalf
    rw [←hExact]
    nlinarith only [hOrder,hScaled]
  have hScale : ((3*f:ℕ):ℝ)*(2*(2*η)) ≤ ε := by
    have hp : (0:ℝ) < 12*(f:ℝ) := by positivity
    have hh' := (le_div_iff₀ hp).mp hηf
    push_cast
    nlinarith only [hh']
  have hDensity : densityCut/2+ε ≤ (densityCut-η-2*η)-2*(2*η) := by
    linarith only [hεd,hηd,hd]
  refine ⟨I,hI,⟨{
    pure := H
    owner := owner
    retained := retained
    side := p
    order := base
    del := Del
    pool := E
    oldSize := M
    h := h
    cell := cell
    extra := e
    m := m
    reg := 2*(2*η)
    densityFloor := densityCut-η-2*η
    cluster_lower := hMin
    cluster_upper := hIK
    h_pos := hh
    side_card := hSide
    old_size := hSize
    old_exception := fun bit => (hExc bit).trans (by gcongr)
    old_side := hMap
    cell_lower := hCellMin
    order_le_cell := hOrderCell
    deleted := fun bit => ⟨(hDel bit).1,(hDel bit).2.1⟩
    deleted_balanced := hDelEq
    shore_card := fun bit => (hDel bit).2.2
    modulus := hB
    recut_size := fun i => (hNew i).2.trans hExact
    rounding_loss := hExact ▸ hLoss
    exception_mass := hExact ▸ hException
    retained_in_old := fun i => (hNew i).1
    pool_cover := hPools
    extra_div := hE
    extra_size := hESize
    recut_mass := hExact ▸ hMass'
    target_mass := hSizes.1
    target_div := (dvd_mul_left visits 4).trans hSizes.2.2.2.1
    quotient_eq := hQuot
    adj_cross := by rw [hQuot]; exact fun i j hij => (hPairs i j hij).1
    adj_symm := quotient_symmetric H retained hHSym
    cycle := by rw [hQuot]; exact hCycle
    reduced := by
      rw [hQuot]
      exact ⟨hr,hrt,hWidth,hSmall,hWalkSize,hReduced,
        fun x => hOut.trans (hReducedDeg x).2,
        fun x => (by omega : 2*⌈(2*τ)*(h:ℝ)⌉₊ ≤ ⌈(α/2)*(h:ℝ)⌉₊).trans (hReducedDeg x).1⟩
    reg_scale := hScale
    reg_double := by linarith only [hη8]
    density_room := hDensity
    pairs := hReg
  }⟩⟩
/-- Specialize the recut to a previously fixed cell threshold. -/
theorem exists_unlabelled_recut_at_fixed_density
    (ν τ α densityCut θMax ε : ℝ) (kMin f refinement cellMin bOther : ℕ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hf : 0 < f) (hRef : 0 < refinement) (hbOther : 0 < bOther)
    (hε : 0 < ε) (hεd : ε ≤ densityCut/4) :
    let L := ⌈72/(ν/4)^4⌉₊
    ∃ N K : ℕ, 0 < K ∧ ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (m₀ : ℕ),
      N ≤ m₀ → (∀ bit, Fintype.card (Side a bit) = m₀) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        Nonempty (FixedDensityRecut (I := I) D a ν τ α (densityCut/2) ε θMax
          kMin K f (f*refinement) L cellMin bOther m₀) := by
  intro L
  obtain ⟨K,hK,hRecut⟩ := exists_unlabelled_recut_with_cell_threshold.{u}
    ν τ α densityCut θMax ε kMin f refinement bOther
    hν hα hαOne hντ hτα hd hdν hdα hθMax hf hRef hbOther hε hεd
  obtain ⟨N,hHost⟩ := hRecut cellMin
  exact ⟨N,K,hK,hHost⟩


/-- The physical shores of the recut. -/
noncomputable def FixedDensityRecut.shore
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (bit : Bool) : Finset V :=
  ((univ : Finset V).filter (fun x => a x = bit)) \ R.del bit

theorem FixedDensityRecut.shore_disjoint
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀) :
    Disjoint (R.shore false) (R.shore true) := by
  apply (show Disjoint ((univ : Finset V).filter (fun v => a v = false))
    (univ.filter (fun v => a v = true)) from Finset.disjoint_left.mpr ?_).mono sdiff_subset sdiff_subset
  intro v hf ht
  exact Bool.false_ne_true ((mem_filter.mp hf).2.symm.trans (mem_filter.mp ht).2)

theorem FixedDensityRecut.label_parts
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (bit : Bool) :
    let B := ((univ : Finset I).filter (fun i => R.side i = bit))
    B.card = R.h ∧ Disjoint (R.pool bit) (B.biUnion (cluster R.retained)) ∧
      R.pool bit ∪ B.biUnion (cluster R.retained) = R.shore bit ∧ (R.pool bit).card = R.extra := by
  intro B
  let eq : ↥B ≃ Side R.side bit := Equiv.subtypeEquivRight (by intro i; simp [B])
  exact ⟨((Fintype.card_coe B).symm.trans (Fintype.card_congr eq)).trans (R.side_card bit),
    R.pool_cover bit⟩

/-- A balanced recut of an even-order host leaves an even exterior. -/
theorem FixedDensityRecut.even_exterior
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (hEven : Even (Fintype.card V)) :
    Even ((R.shore false ∪ R.shore true)ᶜ.card) := by
  have hCard : (R.shore false ∪ R.shore true).card = R.m+R.m := by
    rw [card_union_of_disjoint R.shore_disjoint]
    exact congrArg₂ (· + ·) (R.shore_card false) (R.shore_card true)
  obtain ⟨j,hj⟩ := hEven
  have hTotal := card_compl_add_card (R.shore false ∪ R.shore true)
  rw [hCard,hj] at hTotal
  exact ⟨j-R.m,by omega⟩

/-- The enlarged exterior is colorable for the particular deletions
chosen by the fixed-density recut. The retained-core degree budget
uses the same deleted vertices. -/
theorem FixedDensityRecut.colourable_exterior
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (M : SimpleGraph.MultiGraph V) (H : SimpleGraph V) [DecidableRel H.Adj]
    (k exteriorCap : ℕ) :
    let A (bit : Bool) := (univ : Finset V).filter (fun x => a x = bit)
    let b := bOther*(12*R.h*q*(2*(L+1)))
    let removed := R.del false ∪ R.del true
    let N := M.addCopies (SimpleGraph.MultiGraph.ofSimpleGraph (restoredCoreEdges H removed))
    (∀ x y, H.Adj x y → a y = !a x) →
    (∀ v, (M.addCopies (SimpleGraph.MultiGraph.ofSimpleGraph H)).degree v = k) →
    (∀ v ∈ A false ∪ A true, M.degree v ≤ exteriorCap) →
    Nonempty (M.EdgeColoring k) → 3*(exteriorCap+2*b) ≤ k →
    Nonempty (N.EdgeColoring k) ∧
      (∀ v ∈ R.shore false ∪ R.shore true, N.degree v ≤ exteriorCap+removed.card) ∧
      (∀ v ∉ R.shore false ∪ R.shore true, N.degree v = k) ∧
      (∑ v ∈ R.shore false, N.degree v) = ∑ v ∈ R.shore true, N.degree v := by
  intro A b removed N hCross hRegular hCap hColour hSlack
  have hDis : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr
    intro v hf ht
    exact Bool.false_ne_true ((mem_filter.mp hf).2.symm.trans (mem_filter.mp ht).2)
  have hRemoved : removed.card < 2*b := by
    have hUnion := card_union_le (R.del false) (R.del true)
    have h₀ : (R.del false).card < b := (R.deleted false).2
    have h₁ : (R.del true).card < b := (R.deleted true).2
    dsimp only [removed]
    omega
  have hSub : removed ⊆ A false ∪ A true :=
    union_subset ((R.deleted false).1.trans subset_union_left)
      ((R.deleted true).1.trans subset_union_right)
  have hBip (v w : V) (hadj : H.Adj v w) :
      (v ∈ A false ∧ w ∈ A true) ∨ (v ∈ A true ∧ w ∈ A false) := by
    have hOpp := hCross v w hadj
    cases hv : a v
    · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,
        mem_filter.mpr ⟨mem_univ _,by simpa only [hv,Bool.not_false] using hOpp⟩⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,
        mem_filter.mpr ⟨mem_univ _,by simpa only [hv,Bool.not_true] using hOpp⟩⟩
  have hShore (bit : Bool) : A bit \ removed = R.shore bit := by
    ext v
    simp only [removed,FixedDensityRecut.shore,mem_sdiff,mem_union,not_or]
    change (v ∈ A bit ∧ v ∉ R.del false ∧ v ∉ R.del true) ↔
      (v ∈ A bit ∧ v ∉ R.del bit)
    constructor
    · cases bit <;> tauto
    · rintro ⟨hv,hvDel⟩
      cases bit
      · exact ⟨hv,hvDel,fun h => Finset.disjoint_left.mp hDis hv ((R.deleted true).1 h)⟩
      · exact ⟨hv,(fun h => Finset.disjoint_left.mp hDis ((R.deleted false).1 h) hv),hvDel⟩
  have hEq : (A false \ removed).card = (A true \ removed).card := by
    rw [hShore false,hShore true]
    exact (R.shore_card false).trans (R.shore_card true).symm
  obtain ⟨hC,_,hSat,hBalance,hCap⟩ :=
    exterior_palette_data_after_core_deletion M H (A false) (A true) removed hDis hSub
      hBip k exteriorCap hEq hRegular hCap hColour (by omega)
  rw [hShore false,hShore true] at hSat hBalance hCap
  exact ⟨hC,hCap,fun v hv => hSat v (mem_compl.mpr hv),hBalance⟩

/-- The lower cell scale for joint sampling is uniform in the actual
number of clusters. It uses the bound selected by regularity. -/
theorem FixedDensityRecut.cell_rate
    {V I : Type*} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (k : ℕ) (rate : ℝ) (hRate : 0 < rate) (hk : (k:ℝ) ≤ rate*m₀)
    (hK : 0 < K) (hq : 0 < q) :
    (1/(rate*(4*K*(q*(3*(2*(L+1)))))) : ℝ)*k ≤ R.cell := by
  have hOrder := R.order_le_cell
  have hReal : (m₀:ℝ) ≤ (4*(K:ℝ))*(q*(3*(2*(L+1))))*R.cell := by
    exact_mod_cast (show m₀ ≤ (4*K)*(q*(3*(2*(L+1))))*R.cell by
      simpa only [Nat.mul_assoc] using hOrder)
  let factor : ℝ := 4*K*(q*(3*(2*(L+1))))
  have hPos : 0 < rate*factor := by dsimp [factor]; positivity
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ hPos).mpr
  exact hk.trans (by
    have hm := mul_le_mul_of_nonneg_left hReal hRate.le
    calc
      rate*(m₀:ℝ) ≤ rate*(factor*R.cell) := hm
      _ = (R.cell:ℝ)*(rate*factor) := by ring)

/-- Bound the number of neighborhood tests before seeing the reduced
order. There is one test for each profile and ordinary visit cell. -/
theorem FixedDensityRecut.profile_test_count
    {V I X : Type*} [Fintype V] [Fintype I] [Fintype X]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (k : ℕ) (rate : ℝ) (hk : (Fintype.card X:ℝ) ≤ rate*k) :
    (Fintype.card (I × (Fin q × (ExpandedCycleVisit × Fin (2*(L+1)))) × X):ℝ) ≤
      ((K:ℝ)*(q*(3*(2*(L+1))))*rate)*k := by
  have hThree : Fintype.card ExpandedCycleVisit = 3 := by decide
  simp only [Fintype.card_prod,Fintype.card_fin,hThree,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  have hOrder : (Fintype.card I:ℝ) ≤ K := by exact_mod_cast R.cluster_upper
  let cells : ℝ := q*(3*(2*(L+1)))
  have hCells : 0 ≤ cells := by dsimp [cells]; positivity
  calc
    _ = ((Fintype.card I:ℝ)*cells)*(Fintype.card X:ℝ) := by dsimp [cells]; ring
    _ ≤ ((K:ℝ)*cells)*(rate*k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hOrder hCells) hk (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hCells)
    _ = _ := by dsimp [cells]; ring

/-- The regularity and size choices are made before the physical recut.
A labelling certificate on its retained shores can then be passed directly
to the anchored cleaner. The same certificate is returned with the walk. -/
theorem exists_labelled_cleaned_recut_with_cell_threshold
    (ν τ α densityCut θMax : ℝ) (kMin f bClean bOther : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ tol εMax profileError : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol) (hεMax : 0 < εMax) :
    let L := ⌈72/(ν/4)^4⌉₊
    let visits := 2*(L+1)
    let q := Fintype.card (Labels × Fin f × T)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧ ∃ K : ℕ, 0 < K ∧ ∀ cellMin : ℕ, ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (m₀ : ℕ),
      N ≤ m₀ → (∀ bit, Fintype.card (Side a bit) = m₀) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ minCell ≥ cellMin,
        ∃ R : FixedDensityRecut (I := I) D a ν τ α (densityCut/2) ε θMax
          kMin K f q L minCell bOther m₀,
        ∀ {X : Type v} [Fintype X] (profiles : X → Finset V)
          (ready : Side R.side false → (I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V) →
            (Bool → Fin q → Finset V) → (Bool → Fin q → Finset V) → Prop),
          (∃ (start : Side R.side false)
            (O : I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V)
            (El labels : Bool → Fin q → Finset V), ready start O El labels ∧
              RecutLabelledCore profiles R.shore R.pool (cluster R.retained) R.side q
                R.cell R.extra R.h profileError O El labels) →
          ∃ (start : Side R.side false)
            (O : I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V)
            (El labels : Bool → Fin q → Finset V), ready start O El labels ∧
              AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
                (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
                profiles O El labels R.cell R.extra R.h κ tol profileError := by
  intro L visits q
  obtain ⟨ε,hε,hUpper,Nclean,hClean⟩ := exists_cleaned_walk_at_labelled_hamiltonian_boundary.{u,v}
    f L bClean Labels T hf κ tol (min εMax (densityCut/4)) profileError
    hbClean hκ hκOne htol (lt_min hεMax (by positivity))
  let refinement := Fintype.card Labels*Fintype.card T
  have hRef : 0 < refinement := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hq : f*refinement = q := by
    dsimp only [q,refinement]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  obtain ⟨K,hK,hRecut⟩ := exists_unlabelled_recut_with_cell_threshold.{u}
    ν τ α densityCut θMax ε kMin f refinement bOther
    hν hα hαOne hντ hτα hd hdν hdα hθMax hf hRef hbOther hε (hUpper.trans (min_le_right _ _))
  refine ⟨ε,hε,hUpper.trans (min_le_left _ _),K,hK,?_⟩
  intro cellMin
  let minCell := max cellMin Nclean
  obtain ⟨N,hHost⟩ := hRecut minCell
  refine ⟨N,?_⟩
  intro V _ D a m₀ hn hSides hCross hSym hExp hDeg
  obtain ⟨I,hI,⟨R₀⟩⟩ := hHost D a m₀ hn hSides hCross hSym hExp hDeg
  let _ := hI
  let R : FixedDensityRecut (I := I) D a ν τ α (densityCut/2) ε θMax
      kMin K f q L minCell bOther m₀ := hq ▸ R₀
  refine ⟨I,hI,minCell,le_max_left _ _,R,?_⟩
  intro X _ profiles ready hLabelling
  obtain ⟨start,O,El,labels,hReady,hLabels⟩ := hLabelling
  obtain ⟨hr,hrt,hWidth,hSmall,hScale,hExpand,hOut,hIn⟩ := R.reduced
  let _ : Nonempty (Fin visits) := ⟨⟨0,by dsimp [visits]; omega⟩⟩
  have hc : Nclean ≤ Fintype.card (Labels × (Fin visits × T))*R.cell :=
    ((le_max_right _ _).trans R.cell_lower).trans
      (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  exact ⟨start,O,El,labels,hReady,hClean (quotient R.pure R.retained) R.side R.order start
    D R.shore R.pool (cluster R.retained) profiles O El labels R.cell R.extra R.h
    ⌈(ν/4)*(R.h:ℝ)⌉₊ ⌈(2*τ)*(R.h:ℝ)⌉₊ R.reg R.densityFloor (densityCut/2)
    R.side_card R.adj_cross R.adj_symm R.cycle hr hrt hWidth hSmall hScale hExpand hOut hIn
    R.reg_scale R.reg_double R.density_room R.pairs hLabels hc⟩

/-- Specialize the labelled recut to a previously fixed cell threshold. -/
theorem exists_labelled_cleaned_recut_at_fixed_density
    (ν τ α densityCut θMax : ℝ) (kMin f cellMin bClean bOther : ℕ)
    (Labels T : Type*) [Fintype Labels] [Fintype T] [Nonempty Labels] [Nonempty T]
    (κ tol εMax profileError : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hθMax : 0 < θMax) (hf : 0 < f) (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hκ : 0 < κ) (hκOne : κ ≤ 1) (htol : 0 < tol) (hεMax : 0 < εMax) :
    let L := ⌈72/(ν/4)^4⌉₊
    let visits := 2*(L+1)
    let q := Fintype.card (Labels × Fin f × T)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧ ∃ N K : ℕ, 0 < K ∧
    ∀ {V : Type u} [Fintype V] (D : Digraph V) (a : V → Bool) (m₀ : ℕ),
      N ≤ m₀ → (∀ bit, Fintype.card (Side a bit) = m₀) →
      (∀ x y, D.Adj x y → a y = !a x) → (∀ x y, D.Adj x y → D.Adj y x) →
      BipartiteExpandsAt D a ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
      (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
      ∃ (I : Type u) (hI : Fintype I), letI := hI
        ∃ minCell ≥ cellMin,
        ∃ R : FixedDensityRecut (I := I) D a ν τ α (densityCut/2) ε θMax
          kMin K f q L minCell bOther m₀,
        ∀ {X : Type v} [Fintype X] (profiles : X → Finset V)
          (ready : Side R.side false → (I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V) →
            (Bool → Fin q → Finset V) → (Bool → Fin q → Finset V) → Prop),
          (∃ (start : Side R.side false)
            (O : I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V)
            (El labels : Bool → Fin q → Finset V), ready start O El labels ∧
              RecutLabelledCore profiles R.shore R.pool (cluster R.retained) R.side q
                R.cell R.extra R.h profileError O El labels) →
          ∃ (start : Side R.side false)
            (O : I → Fin q × (ExpandedCycleVisit × Fin visits) → Finset V)
            (El labels : Bool → Fin q → Finset V), ready start O El labels ∧
              AnchoredRecutWithLabels (L := L) (Label := Labels) (Block := T)
                (quotient R.pure R.retained) R.side R.order start D R.shore (cluster R.retained)
                profiles O El labels R.cell R.extra R.h κ tol profileError := by
  intro L visits q
  obtain ⟨ε,hε,hεMax,K,hK,hRecut⟩ := exists_labelled_cleaned_recut_with_cell_threshold.{u,v}
    ν τ α densityCut θMax kMin f bClean bOther Labels T κ tol εMax profileError
    hν hα hαOne hντ hτα hd hdν hdα hθMax hf hbClean hbOther hκ hκOne htol hεMax
  obtain ⟨N,hHost⟩ := hRecut cellMin
  exact ⟨ε,hε,hεMax,N,K,hK,hHost⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
