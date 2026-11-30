module

public import OverfullWork.ChenShanRecutWalkCleaning

@[expose] public section

/-! Instantiate the marked expanded walk on the Hamiltonian quotient
and preserve its support when the physical clusters are recut. -/

namespace OverfullWork.ChenShan.ExpandedCycleVisit
open Finset DirectedClusterQuotient DirectedRobustExpansion DirectedRegularPairs
  BiUniversalWalkPadding
open scoped Classical

/-- Rotate the cyclic order without changing its successor pairs. -/
theorem reroot_hamiltonian_order {I : Type*} [Fintype I]
    (R : Digraph I) (base : Fin (Fintype.card I) ≃ I) (start : I)
    (hCycle : ∀ i, R.Adj (base i) (base (finRotate (Fintype.card I) i))) :
    ∃ order : Fin (Fintype.card I) ≃ I,
      (∀ i, i.val = 0 → order i = start) ∧
      (∀ i, R.Adj (order i) (order (finRotate (Fintype.card I) i))) ∧
      order.permCongr (finRotate (Fintype.card I)) =
        base.permCongr (finRotate (Fintype.card I)) := by
  let j := base.symm start
  let : NeZero (Fintype.card I) := j.neZero
  let shift : Equiv.Perm (Fin (Fintype.card I)) := Equiv.addRight j
  have hRotate (i : Fin (Fintype.card I)) :
      shift (finRotate (Fintype.card I) i) = finRotate (Fintype.card I) (shift i) := by
    change finRotate (Fintype.card I) i+j = finRotate (Fintype.card I) (i+j)
    rw [finRotate_apply, finRotate_apply]
    ac_rfl
  refine ⟨shift.trans base, ?_, ?_, ?_⟩
  · intro i hi
    have hZero : i = 0 := Fin.ext (by simpa using hi)
    change base (i+j) = start
    rw [hZero, zero_add]
    exact base.apply_symm_apply start
  · intro i
    change R.Adj (base (shift i)) (base (shift (finRotate (Fintype.card I) i)))
    rw [hRotate]
    exact hCycle (shift i)
  · let order := shift.trans base
    ext x
    obtain ⟨i,rfl⟩ := order.surjective x
    change order (finRotate _ (order.symm (order i))) = base (finRotate _ (base.symm (order i)))
    rw [order.symm_apply_apply]
    change base (shift (finRotate _ i)) = base (finRotate _ (base.symm (base (shift i))))
    rw [base.symm_apply_apply, hRotate]


/-- The alternating base cycle supplies the actual marked walk and
every required pair on its expanded quotient. -/
theorem exists_marked_walk_from_hamiltonian_quotient {I : Type*} [Fintype I]
    (R₀ : Digraph I) (p : I → Bool) (base : Fin (Fintype.card I) ≃ I)
    (f h r t L : ℕ) (hf : 0 < f)
    (hSide : ∀ bit, Fintype.card (Side p bit) = h)
    (hCross : ∀ x y, R₀.Adj x y → p y = !p x)
    (hSym : ∀ x y, R₀.Adj x y → R₀.Adj y x)
    (hCycle : ∀ i, R₀.Adj (base i) (base (finRotate (Fintype.card I) i)))
    (hr : 0 < r) (hrt : r ≤ t) (hWidth : 2*t ≤ h) (hSmall : 6*r ≤ h)
    (hScale : 144*h^4 ≤ (2*L)*r^4) (hExp : BipartiteExpandsAt R₀ p r t)
    (hOut : ∀ x, 2*t+r ≤ outDegree R₀ x) (hIn : ∀ x, 2*t ≤ inDegree R₀ x) :
    let proj (x : Copy (Fin f) I) := x.2.1
    let R := fibrePullback R₀ proj proj
    let s := base.permCongr (finRotate (Fintype.card I))
    ∃ (start : I) (g : Equiv.Perm (Copy (Fin f) I))
      (tail : Copy (Fin f) I → List (Copy (Fin f) I)),
      (∀ i, i.val = 0 → start = base i) ∧
      (∀ x, R₀.Adj x (s x)) ∧
      (∀ x y, g.SameCycle x y) ∧
      (∀ x, g x = next s (finRotate f) start x) ∧
      (∀ x y, required s (finRotate f) start x y → R.Adj x y) ∧
      (∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
        (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ 2*(L+1)) ∧
      Nonempty (RefinedBiUniversalWalk R g (L+1) (chordSource g tail) (chordTarget tail)
        (fun j => p (proj j.1))) := by
  intro proj R s
  have hCard := side_card_add p
  rw [hSide false,hSide true] at hCard
  have hPos : 0 < Fintype.card I := by omega
  let start := base ⟨0,hPos⟩
  have hBase (i : Fin (Fintype.card I)) : base (finRotate (Fintype.card I) i) = s (base i) := by
    simp only [s,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  have hs (x : I) : R₀.Adj x (s x) := by
    obtain ⟨i,rfl⟩ := base.surjective x
    rw [←hBase]
    exact hCycle i
  let order := cycleOrder (f := f) base s
  let g := order.permCongr (finRotate (f*(Fintype.card I*3)))
  obtain ⟨tail,hRoute,hWalk⟩ := exists_refined_expanded_bi_universal_walk
    hPos hf base s R₀ p hCross hSym hBase hs h r t L hSide
    hr hrt hWidth hSmall hScale hExp hOut hIn
  refine ⟨start,g,tail,?_,hs,spanning_conjugate_finRotate order,?_,?_,hRoute,hWalk⟩
  · intro i hi
    exact congrArg base (Fin.ext hi.symm)
  · intro x
    obtain ⟨i,rfl⟩ := order.surjective x
    change (order.permCongr (finRotate _)) (order i) = _
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact cycleOrder_succ hPos hf base s hBase i
  · intro x y h
    exact required_over_base_cycle s (finRotate f) start R₀.Adj hSym hs h

/-- Start at the chosen boundary without changing the base successor
used by the transfer graph. -/
theorem exists_marked_walk_at_hamiltonian_boundary {I : Type*} [Fintype I]
    (R₀ : Digraph I) (p : I → Bool) (base : Fin (Fintype.card I) ≃ I)
    (start : I) (f h r t L : ℕ) (hf : 0 < f)
    (hSide : ∀ bit, Fintype.card (Side p bit) = h)
    (hCross : ∀ x y, R₀.Adj x y → p y = !p x)
    (hSym : ∀ x y, R₀.Adj x y → R₀.Adj y x)
    (hCycle : ∀ i, R₀.Adj (base i) (base (finRotate (Fintype.card I) i)))
    (hr : 0 < r) (hrt : r ≤ t) (hWidth : 2*t ≤ h) (hSmall : 6*r ≤ h)
    (hScale : 144*h^4 ≤ (2*L)*r^4) (hExp : BipartiteExpandsAt R₀ p r t)
    (hOut : ∀ x, 2*t+r ≤ outDegree R₀ x) (hIn : ∀ x, 2*t ≤ inDegree R₀ x) :
    let proj (x : Copy (Fin f) I) := x.2.1
    let R := fibrePullback R₀ proj proj
    let s := base.permCongr (finRotate (Fintype.card I))
    ∃ (g : Equiv.Perm (Copy (Fin f) I))
      (tail : Copy (Fin f) I → List (Copy (Fin f) I)),
      (∀ x, R₀.Adj x (s x)) ∧
      (∀ x y, g.SameCycle x y) ∧
      (∀ x, g x = next s (finRotate f) start x) ∧
      (∀ x y, required s (finRotate f) start x y → R.Adj x y) ∧
      (∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
        (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ 2*(L+1)) ∧
      Nonempty (RefinedBiUniversalWalk R g (L+1) (chordSource g tail) (chordTarget tail)
        (fun j => p (proj j.1))) := by
  intro proj R s
  obtain ⟨order,hOrderStart,hCycle',hSucc⟩ := reroot_hamiltonian_order R₀ base start hCycle
  obtain ⟨first,g,tail,hFirst,hs,hOrbit,hg,hReq,hRoute,hw⟩ := exists_marked_walk_from_hamiltonian_quotient
    R₀ p order f h r t L hf hSide hCross hSym hCycle' hr hrt hWidth hSmall hScale hExp hOut hIn
  rw [hSucc] at hs hg hReq
  have hPos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨start⟩
  have he : first = start := (hFirst ⟨0,hPos⟩ rfl).trans (hOrderStart ⟨0,hPos⟩ rfl)
  exact ⟨g,tail,hs,hOrbit,fun x => he ▸ hg x,fun x y h => hReq x y (he.symm ▸ h),hRoute,hw⟩

universe u v

/-- The boundary choice may use the actual shore deletions and retained clusters. -/
abbrev RecutBoundaryChoice {V I : Type*} [Fintype V]
    (owner : V → Option I) (a : V → Bool) (p : I → Bool) (b : ℕ)
    (ready : (Bool → Finset V) → (V → Option I) → I → Prop) : Prop :=
  let A (bit : Bool) := (univ : Finset V).filter (fun x => a x = bit)
  ∀ (Del : Bool → Finset V) (owner' : V → Option I),
    (∀ bit, Del bit ⊆ A bit ∧ (Del bit).card < b) →
    (∀ i, cluster owner' i ⊆ cluster owner i \ Del (p i)) →
    ∃ start, ready Del owner' start

/-- The physical recut, marked walk and cleaned profile witnesses on one quotient. -/
abbrev HamiltonianRecutWalkOutput
    {V X I Labels T : Type*} [Fintype V] [Fintype X] [Fintype I]
    [Fintype Labels] [Fintype T]
    (D H : Digraph V) (owner : V → Option I) (a : V → Bool) (p : I → Bool)
    (base : Fin (Fintype.card I) ≃ I) (profiles : X → Finset V)
    (f L M h b : ℕ) (κ tol profileError : ℝ)
    (ready : (Bool → Finset V) → (V → Option I) → I → Prop) : Prop :=
      let q := Fintype.card (Labels × Fin f × T)
      let visits := 2*(L+1)
      let R₀ := quotient H owner
      let proj (x : Copy (Fin f) I) := x.2.1
      let R := fibrePullback R₀ proj proj
      let s := base.permCongr (finRotate (Fintype.card I))
      let cap := b+6*q*visits
      let A (bit : Bool) := (univ : Finset V).filter (fun x => a x = bit)
      ∃ (Del E : Bool → Finset V) (owner' : V → Option I) (m n e cell : ℕ)
        (start : I) (g : Equiv.Perm (Copy (Fin f) I)) (tail : Copy (Fin f) I → List (Copy (Fin f) I))
        (w : RefinedBiUniversalWalk R g (L+1) (chordSource g tail) (chordTarget tail)
          (fun j => p (proj j.1))),
        (∀ bit, Del bit ⊆ A bit ∧ (Del bit).card < b ∧ (A bit \ Del bit).card = m) ∧
        (Del false).card = (Del true).card ∧ b ∣ m ∧ m = h*n+e ∧ q ∣ e ∧ (e = 0 ∨ 2*q ≤ e) ∧
        n = q*(3*visits)*cell ∧ M-n < cap ∧
        m = 3*h*q*(m/(3*h*q)) ∧ visits ∣ m/(3*h*q) ∧
        (∀ bit, e+(Del bit).card =
          ((exceptional owner).filter (fun x => a x = bit)).card+h*(M-n)) ∧
        (∀ bit, let B := ((univ : Finset I).filter (fun i => p i = bit)).biUnion (cluster owner')
          Disjoint (E bit) B ∧ E bit ∪ B = A bit \ Del bit ∧ (E bit).card = e) ∧
        (∀ i, cluster owner' i ⊆ cluster owner i \ Del (p i) ∧ (cluster owner' i).card = n) ∧
        quotient H owner' = R₀ ∧
        ready Del owner' start ∧
        (∀ x, R₀.Adj x (s x)) ∧ (∀ x, g x = next s (finRotate f) start x) ∧
        (∀ x y, required s (finRotate f) start x y → R.Adj x y) ∧
        (∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
          (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ visits) ∧
        CleanedRecutWalk (L := Labels) (T := T) w s start D p (fun bit => A bit \ Del bit)
          (cluster owner') profiles cell e h κ tol profileError

/-- On a Hamiltonian quotient, the divisible recut and the cleaned
marked walk can be constructed together. The recut leaves the
quotient intact, and the cleaning uses only cells of that recut. -/
theorem exists_cleaned_recut_walk_on_hamiltonian_quotient
    (f L bClean : ℕ) (Labels T : Type*) [Fintype Labels] [Fintype T]
    [Nonempty Labels] [Nonempty T] (hf : 0 < f)
    (κ tol εMax profileError : ℝ)
    (hbClean : 0 < bClean) (hκ : 0 < κ) (hκOne : κ ≤ 1)
    (htol : 0 < tol) (hεMax : 0 < εMax) (hProfile : 0 < profileError) :
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ εMax ∧
    ∃ Nclean : ℕ, ∀ profileScale : ℝ, 0 < profileScale →
    ∃ Nsample : ℕ,
    ∀ {V : Type u} {X : Type v} {I : Type*} [Fintype V] [Fintype X] [Fintype I]
      (D H : Digraph V) (owner : V → Option I) (a : V → Bool) (p : I → Bool)
      (base : Fin (Fintype.card I) ≃ I) (profiles : X → Finset V)
      (M h m₀ b r t : ℕ) (εbase dbase d : ℝ)
      (ready : (Bool → Finset V) → (V → Option I) → I → Prop),
      let R₀ := quotient H owner
      let cap := b+6*q*visits
      (∀ bit, Fintype.card (Side a bit) = m₀) →
      (∀ bit, Fintype.card (Side p bit) = h) →
      (∀ i, (cluster owner i).card = M) →
      (∀ x i, owner x = some i → a x = p i) →
      (∀ x y, R₀.Adj x y → p y = !p x) →
      (∀ x y, R₀.Adj x y → R₀.Adj y x) →
      (∀ i, R₀.Adj (base i) (base (finRotate (Fintype.card I) i))) →
      0 < r → r ≤ t → 2*t ≤ h → 6*r ≤ h → 144*h^4 ≤ (2*L)*r^4 →
      BipartiteExpandsAt R₀ p r t →
      (∀ x, 2*t+r ≤ outDegree R₀ x) → (∀ x, 2*t ≤ inDegree R₀ x) →
      0 < b → 12*h*q*visits ∣ b →
      max (2*cap) (max Nsample (3*f*Nclean)+cap) ≤ M →
      (Fintype.card X:ℝ) ≤ profileScale*((M-cap:ℕ):ℝ) →
      0 ≤ εbase → εbase ≤ 1/2 → εbase < dbase →
      ((3*f:ℕ):ℝ)*(2*εbase) ≤ ε → 4*εbase ≤ ε → d+ε ≤ dbase-3*εbase →
      (∀ i j, R₀.Adj i j → IsUniform D εbase (cluster owner i) (cluster owner j) ∧
        dbase ≤ density D (cluster owner i) (cluster owner j) ∧
        ∀ x ∈ cluster owner i, ∀ y ∈ cluster owner j, H.Adj x y ↔ D.Adj x y) →
      RecutBoundaryChoice owner a p b ready →
      HamiltonianRecutWalkOutput (Labels := Labels) (T := T) D H owner a p base profiles
        f L M h b κ tol profileError ready := by
  intro q visits
  have hv : 0 < visits := by dsimp [visits]; omega
  obtain ⟨ε,hε,hεMax',Nclean,hClean⟩ := exists_cleaned_walk_from_recut_shores.{u,v}
    f (L+1) bClean Labels T hf (by omega) κ tol εMax profileError
    hbClean hκ hκOne htol hεMax hProfile
  refine ⟨ε,hε,hεMax',Nclean,?_⟩
  intro profileScale hProfileScale
  obtain ⟨Nsample,hClean⟩ := hClean profileScale hProfileScale
  refine ⟨Nsample,?_⟩
  intro V X I _ _ _ D H owner a p base profiles M h m₀ b r t εbase dbase d ready R₀ cap
    hA hI hSize hSide hBip hSym hCycle hr hrt hWidth hSmall hScale hExp hOut hIn
    hb hDiv hRoom hCount hεbase hεHalf hd hScale' hDouble hDensity hPairs hBoundary
  let s := base.permCongr (finRotate (Fintype.card I))
  let A (bit : Bool) := (univ : Finset V).filter (fun x => a x = bit)
  have hh : 0 < h := by omega
  let refinement := Fintype.card Labels*Fintype.card T
  have hRef : 0 < refinement := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hq : q = f*refinement := by
    dsimp only [q,refinement]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  have hCap : b+2*(3*q*visits) = cap := by dsimp only [cap]; ring
  have hLarge : 2*(b+2*(3*q*visits)) ≤ M := by
    rw [hCap]
    exact (le_max_left _ _).trans hRoom
  obtain ⟨Del,E,owner',m,n,e,hDel,hDelEq,hB,_,hnDiv,hLoss,hNew,hMass,hE,hESize,hPools,hException,hQuot,hReg,hSizes⟩ :=
    exists_divisible_prelabel_quotient D H owner a p M h q visits f refinement b m₀ εbase dbase
      hh hv hf hRef hq hb hDiv hLarge hA hI hSize hSide hεbase hεHalf hd hPairs
  have hLoss' : M-n < cap := hLoss
  have hMin : max Nsample (3*f*Nclean)+cap ≤ M := (le_max_right _ _).trans hRoom
  have hNs : Nsample ≤ n := by have h := le_max_left Nsample (3*f*Nclean); omega
  have hNc : 3*f*Nclean ≤ n := by have h := le_max_right Nsample (3*f*Nclean); omega
  have hSmall' : M-cap ≤ n := by omega
  obtain ⟨cell,hCell⟩ := hnDiv
  have hCell' : n = q*(3*visits)*cell := by rw [hCell]; ring
  have hSizeCleaner : n = 3*f*(Fintype.card (Labels × (Fin (2*(L+1)) × T))*cell) := by
    rw [hCell']
    dsimp only [q,visits]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  obtain ⟨chosen,hChosen⟩ := hBoundary Del owner'
    (fun bit => ⟨(hDel bit).1,(hDel bit).2.1⟩) (fun i => (hNew i).1)
  obtain ⟨g,tail,hs,_,hg,hReq,hRoute,⟨w⟩⟩ := exists_marked_walk_at_hamiltonian_boundary
    R₀ p base chosen f h r t L hf hI hBip hSym hCycle hr hrt hWidth hSmall hScale hExp hOut hIn
  have hAB : Disjoint (A false \ Del false) (A true \ Del true) := by
    apply (show Disjoint (A false) (A true) from disjoint_left.mpr ?_).mono sdiff_subset sdiff_subset
    intro x hx hy
    exact Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hSideCount (bit : Bool) : ((univ : Finset I).filter (fun i => p i = bit)).card = h := by
    let B := (univ : Finset I).filter (fun i => p i = bit)
    let e : ↥B ≃ Side p bit := Equiv.subtypeEquivRight (by intro i; simp [B])
    exact ((Fintype.card_coe B).symm.trans (Fintype.card_congr e)).trans (hI bit)
  have hOutput := hClean w s chosen D R₀ p (fun bit => A bit \ Del bit) E (cluster owner') profiles
    cell e h (2*εbase) (dbase-εbase) d (fun _ _ he => he) hReq hScale' (by linarith only [hDouble])
    (by linarith only [hDensity])
    (fun i j hij => hReg i j (hQuot.symm ▸ hij)) hAB
    (fun _ _ hij => clusters_disjoint owner' hij)
    (fun bit => ⟨hSideCount bit,hPools bit⟩) hE
    (fun i => (hNew i).2.trans hCell') (fun i => (hNew i).2 ▸ hNs)
    (fun i => (hNew i).2 ▸ hCount.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hSmall') hProfileScale.le))
    (Nat.le_of_mul_le_mul_left (hSizeCleaner ▸ hNc) (by positivity : 0 < 3*f))
  exact ⟨Del,E,owner',m,n,e,cell,chosen,g,tail,w,hDel,hDelEq,hB,hMass,hE,hESize,hCell',hLoss',hSizes.1,
    (dvd_mul_left visits 4).trans hSizes.2.2.2.1,hException,hPools,hNew,hQuot,
    hChosen,hs,hg,hReq,hRoute,hOutput⟩

/-- A bound on the number of reduced clusters gives a single
sufficient shore order for the recut and both sampling thresholds.
The recut modulus incorporates any earlier divisibility requirement. -/
theorem hamiltonian_recut_room
    (K h M m₀ oldE q visits f bOther Nsample Nclean profiles : ℕ) (a : ℝ)
    (hK : 0 < K) (hh : 0 < h) (hq : 0 < q) (hv : 0 < visits) (hb : 0 < bOther)
    (hCount : h ≤ K) (hMass : m₀ = h*M+oldE) (hE : 2*oldE ≤ m₀)
    (ha : 0 ≤ a) (hProfiles : (profiles:ℝ) ≤ a*(m₀:ℝ)) :
    let capMax := bOther*(12*K*q*visits)+6*q*visits
    let b := bOther*(12*h*q*visits)
    let cap := b+6*q*visits
    2*K*max (2*capMax) (max Nsample (3*f*Nclean)+capMax) ≤ m₀ →
    0 < b ∧ bOther ∣ b ∧ 12*h*q*visits ∣ b ∧
      max (2*cap) (max Nsample (3*f*Nclean)+cap) ≤ M ∧
      (profiles:ℝ) ≤ (4*a*(K:ℝ))*((M-cap:ℕ):ℝ) := by
  intro capMax b cap hLarge
  have hSingle : max (2*capMax) (max Nsample (3*f*Nclean)+capMax) ≤ M := by
    have hHM := Nat.mul_le_mul_right M hCount
    apply Nat.le_of_mul_le_mul_left (hLarge.trans ?_) (by omega : 0 < 2*K)
    rw [show 2*K*M = 2*(K*M) by ring]
    omega
  have hB : b ≤ bOther*(12*K*q*visits) := by
    dsimp only [b]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCount)))
  have hCap : cap ≤ capMax := by dsimp only [cap,capMax]; omega
  have hM : max (2*cap) (max Nsample (3*f*Nclean)+cap) ≤ M :=
    (max_le_max (Nat.mul_le_mul_left _ hCap) (Nat.add_le_add_left hCap _)).trans hSingle
  have hRoom : 2*cap ≤ M := (le_max_left _ _).trans hM
  have hOld : (m₀:ℝ) = (h:ℝ)*(M:ℝ)+oldE := by exact_mod_cast hMass
  have hValue : (m₀:ℝ) ≤ 2*(K:ℝ)*(M:ℝ) := by
    have hEX : (2:ℝ)*(oldE:ℝ) ≤ m₀ := by exact_mod_cast hE
    have hhR : (h:ℝ) ≤ K := by exact_mod_cast hCount
    have hMul := mul_le_mul_of_nonneg_right hhR (Nat.cast_nonneg (α := ℝ) M)
    linarith only [hEX,hOld,hMul]
  have hHalf : (M:ℝ) ≤ 2*((M-cap:ℕ):ℝ) := by
    exact_mod_cast (show M ≤ 2*(M-cap) by omega)
  refine ⟨by dsimp only [b]; positivity,dvd_mul_right _ _,dvd_mul_left _ _,hM,?_⟩
  have hV := mul_le_mul_of_nonneg_left hValue ha
  have hP := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 2*a*(K:ℝ) by positivity)
  linarith only [hV,hP,hProfiles]

end OverfullWork.ChenShan.ExpandedCycleVisit
