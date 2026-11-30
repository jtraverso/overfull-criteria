module

public import OverfullWork.ChenShanBalancedCoreDeletion
public import OverfullWork.ChenShanRobustPurePartition

@[expose] public section

/-! Bounded recuts before the random labels in Chen–Shan §5.1.3.
Keep the shore size fixed during cluster rounding and put all remaining
vertices on that shore into its exceptional pool. -/

namespace OverfullWork.ChenShan
open Finset
open scoped Classical

/-- A shore multiple of `12*h*q*ell` gives the exact target size of a
labelled visit and the exact final cluster size. Here `q = f*refinement`. -/
theorem core_target_divisibilities (m h q ell f refinement : ℕ)
    (hh : 0 < h) (hf : 0 < f) (hRef : 0 < refinement) (hq : q = f*refinement)
    (hDiv : 12*h*q*ell ∣ m) :
    let target := m/(3*h*q)
    let mcl := m/(3*f*h)
    m = 3*h*q*target ∧ m = 3*f*h*mcl ∧ mcl = refinement*target ∧
      4*ell ∣ target ∧ 4*ell*refinement ∣ mcl := by
  intro target mcl
  have hqPos : 0 < q := hq ▸ Nat.mul_pos hf hRef
  obtain ⟨u,hu⟩ := hDiv
  have hTarget : target = 4*ell*u := by
    change m/(3*h*q) = _
    rw [hu,show 12*h*q*ell*u = (4*ell*u)*(3*h*q) by ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hMcl : mcl = 4*ell*refinement*u := by
    change m/(3*f*h) = _
    rw [hu,hq,show 12*h*(f*refinement)*ell*u = (4*ell*refinement*u)*(3*f*h) by ring,
      Nat.mul_div_cancel _ (by positivity)]
  rw [hTarget,hMcl]
  refine ⟨?_,?_,by ring,⟨u,rfl⟩,⟨u,rfl⟩⟩
  · rw [hu]
    ring
  · rw [hu,hq]
    ring

/-- Round down to a common cluster multiple. When the remaining
exceptional pool is nonempty but too short to sample, move one more
multiple from each cluster to the pool. The rounding costs fewer than
two multiples per cluster. The modulus may include the visit count
when the full product refinement is sampled jointly. -/
theorem exists_rounded_core_cluster_size (m h q step available : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hStep : 2*q ≤ step) (hDivStep : q ∣ step)
    (hLarge : 2*step ≤ available) (hVol : h*available ≤ m) (hDiv : q ∣ m) :
    ∃ n e : ℕ, 0 < n ∧ n ≤ available ∧ available - n < 2*step ∧ step ∣ n ∧
      m = h*n+e ∧ q ∣ e ∧ (e = 0 ∨ 2*q ≤ e) := by
  let n₀ := available - available % step
  have hStepPos : 0 < step := by omega
  have hMod := Nat.mod_lt available hStepPos
  have hRound := Nat.mod_add_div available step
  have hn₀ : n₀ = step*(available/step) := by dsimp only [n₀]; omega
  have hN₀ : n₀ ≤ available := Nat.sub_le _ _
  have hN₀Large : step < n₀ := by dsimp only [n₀]; omega
  have hVol₀ := (Nat.mul_le_mul_left h hN₀).trans hVol
  let e₀ := m-h*n₀
  have hEq₀ : m = h*n₀+e₀ := by dsimp only [e₀]; omega
  have hDiv₀ : step ∣ n₀ := ⟨available/step,hn₀⟩
  have heDiv₀ : q ∣ e₀ := Nat.dvd_sub hDiv (dvd_mul_of_dvd_right (hDivStep.trans hDiv₀) h)
  by_cases he : e₀ = 0 ∨ 2*q ≤ e₀
  · exact ⟨n₀,e₀,by omega,hN₀,by dsimp only [n₀]; omega,hDiv₀,hEq₀,heDiv₀,he⟩
  let n := n₀-step
  have hN : 0 < n := by dsimp only [n]; omega
  have hNle : n ≤ available := (Nat.sub_le _ _).trans hN₀
  have hNDiv : step ∣ n := Nat.dvd_sub hDiv₀ (dvd_refl _)
  have hBudget : available-n < 2*step := by dsimp only [n,n₀]; omega
  let e := m-h*n
  have hVol' := (Nat.mul_le_mul_left h hNle).trans hVol
  have hEq : m = h*n+e := by dsimp only [e]; omega
  have heDiv : q ∣ e := Nat.dvd_sub hDiv (dvd_mul_of_dvd_right (hDivStep.trans hNDiv) h)
  have hAdded : h*n₀ = h*n+h*step := by
    rw [←Nat.mul_add,show n+step = n₀ by dsimp only [n]; omega]
  have hESize : 2*q ≤ e := by
    have hFirst := Nat.le_mul_of_pos_left step hh
    omega
  exact ⟨n,e,hN,hNle,hBudget,hNDiv,hEq,heDiv,Or.inr hESize⟩

/-- Recut the two shores, equalize the old clusters, and return the
actual exceptional pool on each shore. The cluster loss is bounded even
if every deleted vertex of a shore lay in the same old cluster. -/
theorem exists_balanced_prelabel_recut {V I : Type*} [Fintype I]
    (A : Bool → Finset V) (C : I → Finset V) (p : I → Bool)
    (M h q step b : ℕ) (hh : 0 < h) (hq : 0 < q) (hb : 0 < b)
    (hStep : 2*q ≤ step) (hDivStep : q ∣ step) (hDivB : q ∣ b)
    (hLarge : b+2*step ≤ M)
    (hA : (A false).card = (A true).card)
    (hSize : ∀ i, (C i).card = M) (hSub : ∀ i, C i ⊆ A (p i))
    (hDis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCount : ∀ c, ((univ : Finset I).filter (fun i => p i = c)).card = h) :
    ∃ (Del : Bool → Finset V) (C' : I → Finset V) (E : Bool → Finset V) (m n e : ℕ),
      (∀ c, Del c ⊆ A c ∧ (Del c).card < b ∧ (A c \ Del c).card = m) ∧
      (Del false).card = (Del true).card ∧ b ∣ m ∧
      0 < n ∧ step ∣ n ∧ M-n < b+2*step ∧
      (∀ i, C' i ⊆ C i \ Del (p i) ∧ (C' i).card = n) ∧
      Pairwise (fun i j => Disjoint (C' i) (C' j)) ∧
      m = h*n+e ∧ q ∣ e ∧ (e = 0 ∨ 2*q ≤ e) ∧
      ∀ c, let U := ((univ : Finset I).filter (fun i => p i = c)).biUnion C'
        Disjoint (E c) U ∧ E c ∪ U = A c \ Del c ∧ (E c).card = e := by
  obtain ⟨D,F,hD,hF,hDF,hDel,hSide,hMul⟩ := exists_balanced_divisible_core_deletion
    (A false) (A true) hA b hb
  let Del (c : Bool) := if c then F else D
  let m := (A false \ D).card
  let available := M-D.card
  have hDelCard (c : Bool) : (Del c).card = D.card := by
    cases c
    · rfl
    · exact hDF.symm
  have hDelInfo (c : Bool) : Del c ⊆ A c ∧ (Del c).card < b ∧ (A c \ Del c).card = m := by
    cases c
    · exact ⟨hD,hDel,rfl⟩
    · exact ⟨hF,hDF ▸ hDel,hSide.symm⟩
  have hAvailable (i : I) : available ≤ (C i \ Del (p i)).card := by
    have hi := card_le_card_sdiff_add_card (s := C i) (t := Del (p i))
    rw [hDelCard,hSize] at hi
    change M-D.card ≤ _
    omega
  have hVol : h*available ≤ m := by
    let B := (univ : Finset I).filter (fun i => p i = false)
    let S (i : I) := C i \ Del (p i)
    have hSum : (∑ i ∈ B, available) ≤ ∑ i ∈ B, (S i).card :=
      sum_le_sum (fun i _ => hAvailable i)
    simp only [sum_const,Nat.nsmul_eq_mul] at hSum
    rw [show B.card = h from hCount false,←card_biUnion (fun i _ j _ hij =>
      (hDis hij).mono sdiff_subset sdiff_subset)] at hSum
    have hPack : B.biUnion S ⊆ A false \ D := by
      intro v hv
      obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
      have hi' : p i = false := (mem_filter.mp hi).2
      have hvA := hSub i (mem_sdiff.mp hvi).1
      rw [hi'] at hvA
      have hvD := (mem_sdiff.mp hvi).2
      rw [hi'] at hvD
      exact mem_sdiff.mpr ⟨hvA,hvD⟩
    exact hSum.trans (card_le_card hPack)
  obtain ⟨n,e,hn,hnLe,hnLoss,hnDiv,hmEq,heDiv,he⟩ := exists_rounded_core_cluster_size
    m h q step available hh hq hStep hDivStep (by dsimp only [available]; omega) hVol (hDivB.trans hMul)
  choose C' hC' hCsize using fun i =>
    exists_subset_card_eq (s := C i \ Del (p i)) (hnLe.trans (hAvailable i))
  let U (c : Bool) := ((univ : Finset I).filter (fun i => p i = c)).biUnion C'
  let E (c : Bool) := (A c \ Del c) \ U c
  have hDis' : Pairwise (fun i j => Disjoint (C' i) (C' j)) := fun i j hij =>
    (hDis hij).mono ((hC' i).trans sdiff_subset) ((hC' j).trans sdiff_subset)
  refine ⟨Del,C',E,m,n,e,hDelInfo,hDF,hMul,hn,hnDiv,?_,fun i => ⟨hC' i,hCsize i⟩,
    hDis',hmEq,heDiv,he,?_⟩
  · dsimp only [available] at hnLe hnLoss
    omega
  · intro c
    have hU : U c ⊆ A c \ Del c := by
      intro v hv
      obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
      have hi' : p i = c := (mem_filter.mp hi).2
      have hvA := hSub i (mem_sdiff.mp (hC' i hvi)).1
      have hvDel := (mem_sdiff.mp (hC' i hvi)).2
      rw [hi'] at hvA hvDel
      exact mem_sdiff.mpr ⟨hvA,hvDel⟩
    have hUsize : (U c).card = h*n := by
      dsimp only [U]
      rw [card_biUnion (fun i _ j _ hij => hDis' hij)]
      simp only [hCsize,sum_const,Nat.nsmul_eq_mul,hCount c]
    have hE := card_sdiff_add_card_eq_card hU
    change (E c).card + (U c).card = (A c \ Del c).card at hE
    rw [(hDelInfo c).2.2,hUsize] at hE
    exact ⟨disjoint_sdiff_self_left,sdiff_union_of_subset hU,by omega⟩

/-- The exceptional vertices in a single label account for the exact
difference between the target and the pre-cleaning visit size.
The cleaned visit size and its deletions can then be accounted for
without another division or rounding step. -/
theorem core_label_size_ledger (m h q n e target clean : ℕ)
    (hq : 0 < q) (hh : 0 < h) (hTotal : m = h*n+e)
    (hTarget : m = 3*h*q*target) (hOld : 3*q ∣ n)
    (hClean : clean ≤ n/(3*q)) :
    let before := n/(3*q)
    before ≤ target ∧ e = q*(3*h*(target-before)) ∧
      e/q + 3*h*(before-clean) = 3*h*(target-clean) := by
  intro before
  obtain ⟨w,hw⟩ := hOld
  have hBefore : before = w := by
    change n/(3*q) = w
    rw [hw,Nat.mul_comm (3*q),Nat.mul_div_cancel _ (by positivity)]
  rw [←hBefore] at hw
  have hMass : (3*h*q)*before ≤ (3*h*q)*target := by
    rw [hw] at hTotal
    nlinarith only [hTotal,hTarget,Nat.zero_le e]
  have hLe : before ≤ target := Nat.le_of_mul_le_mul_left hMass (by positivity)
  have he : e = q*(3*h*(target-before)) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    rw [hw] at hTotal
    have hOrder := Nat.mul_le_mul_left (3*h*q) hLe
    have hMassBefore : h*(3*q*before) = q*(3*h*before) := by ring
    have hMassTarget : 3*h*q*target = q*(3*h*target) := by ring
    have hMassLe := hOrder
    rw [hMassTarget,show (3*h*q)*before = q*(3*h*before) by ring] at hMassLe
    omega
  have hClean' : clean ≤ before := hClean
  have hDelta : target-clean = (target-before)+(before-clean) := by omega
  refine ⟨hLe,he,?_⟩
  rw [he,Nat.mul_comm q,Nat.mul_div_cancel _ hq,hDelta,Nat.mul_add]

open DirectedClusterQuotient DirectedRegularPairs in
/-- Trimming every old cell within the regularity margin leaves the
same reduced graph. Density stays positive on each retained pair, so
each former reduced edge still has an actual arc witnessing it. -/
theorem quotient_unchanged_after_prelabel_trimming {V I : Type*} [Fintype V] [Fintype I]
    (D H : Digraph V) (g g' : V → Option I) (M n : ℕ) (ε d : ℝ)
    (hSize : ∀ i, (cluster g i).card = M) (hNew : ∀ i, (cluster g' i).card = n)
    (hSub : ∀ i, cluster g' i ⊆ cluster g i)
    (hHalf : M ≤ 2*n) (hε : 0 ≤ ε) (hεHalf : ε ≤ 1/2) (hd : ε < d)
    (hPairs : ∀ i j, (quotient H g).Adj i j →
      IsUniform D ε (cluster g i) (cluster g j) ∧
        d ≤ density D (cluster g i) (cluster g j) ∧
        ∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y) :
    quotient H g' = quotient H g ∧
    ∀ i j, (quotient H g').Adj i j →
      IsUniform D (2*ε) (cluster g' i) (cluster g' j) ∧
      d-ε ≤ density D (cluster g' i) (cluster g' j) := by
  have hForward : quotient H g' ≤ quotient H g := by
    rintro i j ⟨x,y,hx,hy,hxy⟩
    exact ⟨x,y,(mem_cluster g i x).mp (hSub i ((mem_cluster g' i x).mpr hx)),
      (mem_cluster g j y).mp (hSub j ((mem_cluster g' j y).mpr hy)),hxy⟩
  have hRegular (i j) (hij : (quotient H g).Adj i j) :=
    regular_equal_fibres D g g' n M (fun i => (hSize i).le) hNew hSub hHalf i j ε d
      hε hεHalf (hPairs i j hij).1 (hPairs i j hij).2.1
  refine ⟨le_antisymm hForward ?_,fun i j h => hRegular i j (hForward h)⟩
  intro i j hij
  have hPos : 0 < density D (cluster g' i) (cluster g' j) :=
    (sub_pos.mpr hd).trans_le (hRegular i j hij).2
  obtain ⟨x,hx,y,hy,hxy⟩ := arc_of_positive_density D _ _ hPos
  exact ⟨x,y,(mem_cluster g' i x).mp hx,(mem_cluster g' j y).mp hy,
    ((hPairs i j hij).2.2 x (hSub i hx) y (hSub j hy)).mpr hxy⟩

/-- A bounded reduced order makes the room for the recut and for
sampling uniform in the core order. The loss budget can depend on
the reduced order, provided it is bounded by the chosen modulus cap. -/
theorem prelabel_room_from_core_order (m₀ h M e K b step cap N : ℕ)
    (hK : 0 < K) (hSize : m₀ = h*M+e) (hExc : 2*e ≤ m₀) (hCount : h ≤ K)
    (hCap : b+2*step ≤ cap) (hCore : 2*K*max (2*cap) (N+cap) ≤ m₀) :
    2*(b+2*step) ≤ M ∧ N+(b+2*step) ≤ M := by
  let required := max (2*cap) (N+cap)
  have hMass : m₀ ≤ 2*K*M := by
    have hBound := Nat.mul_le_mul_right M hCount
    have hSplit : 2*K*M = 2*(K*M) := by ring
    rw [hSplit]
    omega
  have hReq : required ≤ M :=
    Nat.le_of_mul_le_mul_left (hCore.trans hMass) (by omega : 0 < 2*K)
  exact ⟨(Nat.mul_le_mul_left 2 hCap).trans ((le_max_left _ _).trans hReq),
    (Nat.add_le_add_left hCap N).trans ((le_max_right _ _).trans hReq)⟩

open DirectedClusterQuotient DirectedRegularPairs BiUniversalWalkPadding in
/-- Apply the balanced recut to the pure partition of the core.
Round the old cluster size to a multiple of `3*q*ell` so that the
joint label, visit and walk refinement can use equal cells. -/
theorem exists_divisible_prelabel_quotient {V I : Type*} [Fintype V] [Fintype I]
    (D H : Digraph V) (g : V → Option I) (a : V → Bool) (p : I → Bool)
    (M h q ell f refinement b m₀ : ℕ) (ε d : ℝ)
    (hh : 0 < h) (hell : 0 < ell) (hf : 0 < f) (hRef : 0 < refinement)
    (hq : q = f*refinement) (hb : 0 < b) (hDivB : 12*h*q*ell ∣ b)
    (hLarge : 2*(b+2*(3*q*ell)) ≤ M)
    (hA : ∀ c, Fintype.card (Side a c) = m₀)
    (hI : ∀ c, Fintype.card (Side p c) = h)
    (hSize : ∀ i, (cluster g i).card = M)
    (hSide : ∀ v i, g v = some i → a v = p i)
    (hε : 0 ≤ ε) (hεHalf : ε ≤ 1/2) (hd : ε < d)
    (hPairs : ∀ i j, (quotient H g).Adj i j →
      IsUniform D ε (cluster g i) (cluster g j) ∧
        d ≤ density D (cluster g i) (cluster g j) ∧
        ∀ x ∈ cluster g i, ∀ y ∈ cluster g j, H.Adj x y ↔ D.Adj x y) :
    let A (c : Bool) := (univ : Finset V).filter (fun v => a v = c)
    ∃ (Del E : Bool → Finset V) (g' : V → Option I) (m n e : ℕ),
      (∀ c, Del c ⊆ A c ∧ (Del c).card < b ∧ (A c \ Del c).card = m) ∧
      (Del false).card = (Del true).card ∧ b ∣ m ∧
      0 < n ∧ 3*q*ell ∣ n ∧ M-n < b+6*q*ell ∧
      (∀ i, cluster g' i ⊆ cluster g i \ Del (p i) ∧ (cluster g' i).card = n) ∧
      m = h*n+e ∧ q ∣ e ∧ (e = 0 ∨ 2*q ≤ e) ∧
      (∀ c, let U := ((univ : Finset I).filter (fun i => p i = c)).biUnion (cluster g')
        Disjoint (E c) U ∧ E c ∪ U = A c \ Del c ∧ (E c).card = e) ∧
      (∀ c, e+(Del c).card =
        ((exceptional g).filter (fun v => a v = c)).card + h*(M-n)) ∧
      quotient H g' = quotient H g ∧
      (∀ i j, (quotient H g').Adj i j →
        IsUniform D (2*ε) (cluster g' i) (cluster g' j) ∧
          d-ε ≤ density D (cluster g' i) (cluster g' j)) ∧
      let target := m/(3*h*q)
      let mcl := m/(3*f*h)
      m = 3*h*q*target ∧ m = 3*f*h*mcl ∧ mcl = refinement*target ∧
        4*ell ∣ target ∧ 4*ell*refinement ∣ mcl ∧
        let before := n/(3*q)
        ell ∣ before ∧ before ≤ target ∧ e = q*(3*h*(target-before)) ∧
        ∀ clean ≤ before, e/q + 3*h*(before-clean) = 3*h*(target-clean) := by
  intro A
  have hqPos : 0 < q := hq ▸ Nat.mul_pos hf hRef
  have hA' (c : Bool) : (A c).card = m₀ := by
    let eqv : ↥(A c) ≃ Side a c := Equiv.subtypeEquivRight (by intro x; simp [A])
    exact ((Fintype.card_coe _).symm.trans (Fintype.card_congr eqv)).trans (hA c)
  have hI' (c : Bool) : ((univ : Finset I).filter (fun i => p i = c)).card = h := by
    let eqv : ↥((univ : Finset I).filter (fun i => p i = c)) ≃ Side p c :=
      Equiv.subtypeEquivRight (by intro i; simp)
    exact ((Fintype.card_coe _).symm.trans (Fintype.card_congr eqv)).trans (hI c)
  have hStep : 2*q ≤ 3*q*ell := by
    have h := Nat.le_mul_of_pos_right (3*q) hell
    omega
  have hStepDiv : q ∣ 3*q*ell := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hBq : q ∣ b := (dvd_mul_of_dvd_left (dvd_mul_left q (12*h)) ell).trans hDivB
  obtain ⟨Del,C',E,m,n,e,hDel,hDelEq,hBm,hn,hnDiv,hLoss,hC,hDis,hm,he,heMin,hPools⟩ :=
    exists_balanced_prelabel_recut A (cluster g) p M h q (3*q*ell) b hh hqPos hb
      hStep hStepDiv hBq (by omega) ((hA' false).trans (hA' true).symm) hSize
      (fun i x hx => mem_filter.mpr ⟨mem_univ _,hSide x i ((mem_cluster g i x).mp hx)⟩)
      (fun _ _ hij => clusters_disjoint g hij) hI'
  let g' := mapCells C'
  have hNew (i : I) : cluster g' i = C' i := cluster_mapCells _ (fun _ _ hij => hDis hij) i
  have hOldHalf : M ≤ 2*n := by omega
  have hNewSize (i : I) : (cluster g' i).card = n := (congrArg card (hNew i)).trans (hC i).2
  obtain ⟨hQuot,hReg⟩ := quotient_unchanged_after_prelabel_trimming D H g g' M n ε d hSize
    hNewSize (fun i => (hNew i).le.trans ((hC i).1.trans sdiff_subset)) hOldHalf hε hεHalf hd hPairs
  obtain ⟨hTarget,hMcl,hRefSize,hTargetDiv,hMclDiv⟩ :=
    core_target_divisibilities m h q ell f refinement hh hf hRef hq (hDivB.trans hBm)
  have hOldDiv : 3*q ∣ n := (dvd_mul_right (3*q) ell).trans hnDiv
  have hBeforeDiv : ell ∣ n/(3*q) :=
    (Nat.dvd_div_iff_mul_dvd hOldDiv).mpr (by simpa only [Nat.mul_comm ell (3*q)] using hnDiv)
  have hLedger := core_label_size_ledger m h q n e (m/(3*h*q)) 0 hqPos hh
    hm hTarget hOldDiv (Nat.zero_le _)
  refine ⟨Del,E,g',m,n,e,hDel,hDelEq,hBm,hn,hnDiv,?_,fun i => ⟨?_,hNewSize i⟩,
    hm,he,heMin,?_,?_,hQuot,hReg,hTarget,hMcl,hRefSize,hTargetDiv,hMclDiv,
    hBeforeDiv,hLedger.1,hLedger.2.1,?_⟩
  · simpa only [show 2*(3*q*ell) = 6*q*ell by ring] using hLoss
  · rw [hNew]
    exact (hC i).1
  · intro c
    rw [show cluster g' = C' from funext hNew]
    exact hPools c
  · intro c
    have hDelCount := card_sdiff_add_card_eq_card (hDel c).1
    rw [(hDel c).2.2,hA' c] at hDelCount
    have hOld := quotient_side_order_eq g M a p hSize hSide c
    rw [hA c,hI c,Nat.mul_comm M h] at hOld
    obtain ⟨i,hi⟩ := card_pos.mp ((hI' c).symm ▸ hh)
    have hnM : n ≤ M := by
      rw [←(hC i).2,←hSize i]
      exact card_le_card ((hC i).1.trans sdiff_subset)
    have hSplit : h*M = h*n+h*(M-n) := by
      rw [←Nat.mul_add,Nat.add_sub_of_le hnM]
    omega
  · intro clean hclean
    exact (core_label_size_ledger m h q n e (m/(3*h*q)) clean hqPos hh
      hm hTarget hOldDiv hclean).2.2

/-- Assign equal label counts to an exceptional pool, including an
empty pool. Ordinary cells use the profile refinement, while an
exceptional pool only requires this cardinality partition. -/
theorem exists_equal_exceptional_labels {V : Type*} [Fintype V]
    (E : Finset V) (q : ℕ) (hq : 0 < q) (hDiv : q ∣ E.card) :
    ∃ parts : Fin q → Finset V,
      (∀ i, parts i ⊆ E ∧ (parts i).card = E.card/q) ∧
      Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧ univ.biUnion parts = E := by
  obtain ⟨m,hm⟩ := hDiv
  have hSize : E.card/q = m := by rw [hm,Nat.mul_comm q,Nat.mul_div_cancel _ hq]
  by_cases hm0 : m = 0
  · have hEmpty : E = ∅ := card_eq_zero.mp (by simp [hm,hm0])
    subst E
    exact ⟨fun _ => ∅,by simp,by simp [Pairwise],by ext x; simp⟩
  have hp : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨P,hSub,hCard,hDis,_⟩ := DirectedClusterQuotient.exists_uniform_chunks E m hp
  have hIndex : E.card/m = q := by rw [hm,Nat.mul_div_cancel _ hp]
  let parts (i : Fin q) := P (Fin.cast hIndex.symm i)
  have hParts (i : Fin q) : (parts i).card = m := hCard _
  have hDis' : Pairwise (fun i j => Disjoint (parts i) (parts j)) :=
    fun i j hij => hDis _ _ (fun h => hij ((finCongr hIndex.symm).injective h))
  refine ⟨parts,fun i => ⟨hSub _,(hParts i).trans hSize.symm⟩,hDis',?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hSub _ hi
  · rw [card_biUnion (fun i _ j _ hij => hDis' hij)]
    simp only [hParts,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,hm,le_rfl]

end OverfullWork.ChenShan
