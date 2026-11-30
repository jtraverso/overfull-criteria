module

public import OverfullWork.ChenShanCoreDivisibility
public import OverfullWork.OsthusStadenNestedRefinement

@[expose] public section

/-! Form the physical label classes of the recut core. Sample the
ordinary product cells together and partition the old exceptional
sets into equal labelled pieces. -/

namespace OverfullWork.ChenShan
open Finset DirectedRobustExpansion
open scoped Classical
universe u v

/-- The labelled cells and shores of a recut, with their exact counts. -/
abbrev RecutLabelledCore {V X I J : Type*} [Fintype I] [Fintype J]
    (profile : X → Finset V) (shore E : Bool → Finset V) (base : I → Finset V)
    (p : I → Bool) (q c e h : ℕ) (ε : ℝ)
    (O : I → Fin q × J → Finset V) (Elabel labels : Bool → Fin q → Finset V) : Prop :=
  (∀ i, univ.biUnion (O i) = base i) ∧
  (∀ i l j, (O i (l,j)).card = c ∧ O i (l,j) ⊆ base i ∧
    UniformProfileCell profile (base i) (O i (l,j)) (q*Fintype.card J) ε) ∧
  Pairwise (fun x y : I × (Fin q × J) => Disjoint (O x.1 x.2) (O y.1 y.2)) ∧
  (∀ b, Pairwise (fun l l' => Disjoint (Elabel b l) (Elabel b l')) ∧
    univ.biUnion (Elabel b) = E b ∧
    ∀ l, Elabel b l ⊆ E b ∧ (Elabel b l).card = e/q) ∧
  (∀ b l, labels b l = Elabel b l ∪
    ((univ : Finset I).filter (fun i => p i = b)).biUnion
      (fun i => univ.biUnion (fun j : J => O i (l,j)))) ∧
  (∀ b, univ.biUnion (labels b) = shore b) ∧
  Pairwise (fun x y : Bool × Fin q => Disjoint (labels x.1 x.2) (labels y.1 y.2)) ∧
  ∀ b l, (labels b l).card = h*Fintype.card J*c+e/q

/-- Read the shore labels from supplied ordinary and exceptional cells. -/
theorem recut_labels_of_cells {V X I J : Type*} [Fintype I] [Fintype J]
    (profile : X → Finset V) (shore E : Bool → Finset V) (base : I → Finset V)
    (p : I → Bool) (q c e h : ℕ) (ε : ℝ)
    (O : I → Fin q × J → Finset V) (Elabel : Bool → Fin q → Finset V)
    (hShore : Disjoint (shore false) (shore true))
    (hBase : Pairwise (fun i j => Disjoint (base i) (base j)))
    (hPart : ∀ b, let B := (univ : Finset I).filter (fun i => p i = b)
      B.card = h ∧ Disjoint (E b) (B.biUnion base) ∧
        E b ∪ B.biUnion base = shore b ∧ (E b).card = e)
    (hCover : ∀ i, univ.biUnion (O i) = base i)
    (hO : ∀ i l j, (O i (l,j)).card = c ∧ O i (l,j) ⊆ base i ∧
      UniformProfileCell profile (base i) (O i (l,j)) (q*Fintype.card J) ε)
    (hSep : Pairwise (fun x y : I × (Fin q × J) => Disjoint (O x.1 x.2) (O y.1 y.2)))
    (hE : ∀ b, Pairwise (fun l l' => Disjoint (Elabel b l) (Elabel b l')) ∧
      univ.biUnion (Elabel b) = E b ∧ ∀ l, Elabel b l ⊆ E b ∧ (Elabel b l).card = e/q) :
    ∃ labels, RecutLabelledCore profile shore E base p q c e h ε O Elabel labels := by
  let B (b : Bool) := (univ : Finset I).filter (fun i => p i = b)
  have hOsub i (j : Fin q × J) := (hO i j.1 j.2).2.1
  have hOsize i l j := (hO i l j).1
  have hEsize b l := (hE b).2.2 l
  have hEsep b := (hE b).1
  have hEcover b := (hE b).2.1
  let visits (i : I) (l : Fin q) := univ.biUnion (fun j : J => O i (l,j))
  let ordinary (b : Bool) (l : Fin q) := (B b).biUnion (fun i => visits i l)
  let labels (b : Bool) (l : Fin q) := Elabel b l ∪ ordinary b l
  have hVisit i l : visits i l ⊆ base i := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact hOsub i (l,j) hj
  have hOrdSub b l : ordinary b l ⊆ (B b).biUnion base := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,hVisit i l hx⟩
  have hLabel b l : labels b l ⊆ shore b := by
    rw [←(hPart b).2.2.1]
    exact union_subset_union (hEsize b l).1 (hOrdSub b l)
  have hOrdCover b : univ.biUnion (ordinary b) = (B b).biUnion base := by
    ext x
    simp only [ordinary,visits,mem_biUnion,mem_univ,true_and,←hCover]
    constructor
    · rintro ⟨l,i,hi,j,hj⟩
      exact ⟨i,hi,(l,j),hj⟩
    · rintro ⟨i,hi,⟨l,j⟩,hj⟩
      exact ⟨l,i,hi,j,hj⟩
  have hLabelCover b : univ.biUnion (labels b) = shore b := by
    rw [←(hPart b).2.2.1,←hEcover b,←hOrdCover b]
    ext x
    simp only [labels,mem_biUnion,mem_union,mem_univ,true_and,exists_or]
  refine ⟨labels,hCover,hO,hSep,hE,fun _ _ => rfl,hLabelCover,?_,?_⟩
  · rintro ⟨b,l⟩ ⟨b',l'⟩ h
    by_cases hb : b = b'
    · subst b'
      have hl : l ≠ l' := fun he => h (congrArg (Prod.mk b) he)
      have hCross i j : Disjoint (Elabel b i) (ordinary b j) :=
        (hPart b).2.1.mono (hEsize b i).1 (hOrdSub b j)
      simp only [labels,disjoint_union_left,disjoint_union_right]
      refine ⟨⟨hEsep b hl,(hCross l' l).symm⟩,⟨hCross l l',?_⟩⟩
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i',_,hy⟩ := mem_biUnion.mp hy
      obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
      obtain ⟨j',_,hy⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (hSep (show (i,(l,j)) ≠ (i',(l',j')) from
        fun he => hl (congrArg (fun z : I × (Fin q × J) => z.2.1) he))) hx hy
    · have hSh : Disjoint (shore b) (shore b') := by
        cases b <;> cases b' <;> simp_all [hShore.symm]
      exact hSh.mono (hLabel b l) (hLabel b' l')
  · intro b l
    have hVisitCard i : (visits i l).card = Fintype.card J*c := by
      rw [show visits i l = univ.biUnion (fun j : J => O i (l,j)) from rfl,
        card_biUnion (fun j _ j' _ hj => hSep (show (i,(l,j)) ≠ (i,(l,j')) from
          fun he => hj (congrArg (fun z : I × (Fin q × J) => z.2.2) he)))]
      simp only [hOsize,sum_const,card_univ,Nat.nsmul_eq_mul]
    have hOrd : (ordinary b l).card = h*Fintype.card J*c := by
      change ((B b).biUnion (fun i => visits i l)).card = _
      rw [card_biUnion (fun i _ i' _ hi => (hBase hi).mono (hVisit i l) (hVisit i' l))]
      simp only [hVisitCard,sum_const,Nat.nsmul_eq_mul,show (B b).card = h from (hPart b).1]
      ring
    rw [show labels b l = Elabel b l ∪ ordinary b l from rfl,
      card_union_of_disjoint ((hPart b).2.1.mono (hEsize b l).1 (hOrdSub b l)),
      hOrd,(hEsize b l).2,Nat.add_comm]

/-- The ordinary cells and the exceptional labels live on the same
recut shores. A single profile refinement of each ordinary cluster
tests every prescribed profile in every label and visit cell. -/
theorem exists_recut_labelled_core
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (q : ℕ) (hq : 0 < q)
    (J : Type*) [Fintype J] [Nonempty J] :
    ∃ N : ℕ, ∀ {V : Type u} {X : Type v} {I : Type*} [Fintype V] [Fintype X] [Fintype I]
      (profile : X → Finset V) (shore E : Bool → Finset V)
      (base : I → Finset V) (p : I → Bool) (c e h : ℕ),
      Disjoint (shore false) (shore true) →
      Pairwise (fun i j => Disjoint (base i) (base j)) →
      (∀ b, let B := (univ : Finset I).filter (fun i => p i = b)
        B.card = h ∧ Disjoint (E b) (B.biUnion base) ∧
          E b ∪ B.biUnion base = shore b ∧ (E b).card = e) →
      q ∣ e →
      (∀ i, (base i).card = q*Fintype.card J*c) →
      (∀ i, N ≤ (base i).card) →
      (∀ i, (Fintype.card X:ℝ) ≤ C*(base i).card) →
      ∃ (O : I → Fin q × J → Finset V) (Elabel labels : Bool → Fin q → Finset V),
        RecutLabelledCore profile shore E base p q c e h ε O Elabel labels := by
  let k := q*Fintype.card J
  have hk : 0 < k := Nat.mul_pos hq Fintype.card_pos
  obtain ⟨N,hRefine⟩ := exists_ambient_uniform_refinement.{u,v} C ε hC hε k hk
  refine ⟨N,?_⟩
  intro V X I _ _ _ profile shore E base p c e h hShore hBase hPart hDvd hSize hN hCount
  let slot : Fin q × J ≃ Fin k := Fintype.equivOfCardEq (by simp [k])
  let S (i : I) := Classical.choice (hRefine profile (base i) c (hN i) (hSize i) (hCount i))
  let O (i : I) (j : Fin q × J) := (S i).cells (slot j)
  have hOsub i j : O i j ⊆ base i := (S i).subset _
  have hOsize i j : (O i j).card = c := (S i).size _
  have hCover i : univ.biUnion (O i) = base i := by
    ext x
    rw [←(S i).cover]
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨j,hj⟩ => ⟨slot j,hj⟩,fun ⟨j,hj⟩ => ⟨slot.symm j,by simpa [O] using hj⟩⟩
  have hSep : Pairwise (fun x y : I × (Fin q × J) => Disjoint (O x.1 x.2) (O y.1 y.2)) := by
    rintro ⟨i,z⟩ ⟨i',z'⟩ hh
    by_cases hi : i = i'
    · subst i'
      exact (S i).disjoint _ _ (fun hz => hh (congrArg (Prod.mk i) (slot.injective hz)))
    · exact (hBase hi).mono (hOsub i z) (hOsub i' z')
  have hE (b : Bool) := exists_equal_exceptional_labels (E b) q hq (by rw [(hPart b).2.2.2]; exact hDvd)
  choose Elabel hEsize hEsep hEcover using hE
  obtain ⟨labels,hLabels⟩ := recut_labels_of_cells profile shore E base p q c e h ε O Elabel
    hShore hBase hPart hCover (fun i l j => ⟨hOsize i (l,j),hOsub i (l,j),
      by simpa only [Fintype.card_fin] using (S i).uniform (slot (l,j))⟩) hSep
    (fun b => ⟨hEsep b,hEcover b, fun l => ⟨(hEsize b l).1,
      (hEsize b l).2.trans (congrArg (· / q) (hPart b).2.2.2)⟩⟩)
  exact ⟨O,Elabel,labels,hLabels⟩

/-- The same recut gives the two ratios needed for sampling and transfer.
The bound on profiles is uniform over the number of clusters, and the
exceptional fraction is measured against the retained ordinary mass. -/
theorem prelabel_sampling_and_exception_bounds
    (m₀ h M n oldE newE deleted K profiles : ℕ) (a ε : ℝ)
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hCount : h ≤ K)
    (hMass : m₀ = h*M+oldE) (hHalf : M ≤ 2*n)
    (hOldHalf : 2*oldE ≤ m₀)
    (hExc : (oldE:ℝ) ≤ ε*(m₀:ℝ)/8)
    (hTrim : ((M-n:ℕ):ℝ) ≤ ε*(M:ℝ)/4)
    (hNewE : newE+deleted = oldE+h*(M-n))
    (hProfiles : (profiles:ℝ) ≤ a*(m₀:ℝ)) :
    (profiles:ℝ) ≤ (4*a*(K:ℝ))*(n:ℝ) ∧ (newE:ℝ) ≤ ε*(h:ℝ)*(n:ℝ) := by
  have hM : (m₀:ℝ) ≤ 2*((h:ℝ)*(M:ℝ)) := by
    have hMassR : (m₀:ℝ) = (h:ℝ)*(M:ℝ)+oldE := by exact_mod_cast hMass
    have hExcR : (2:ℝ)*(oldE:ℝ) ≤ m₀ := by exact_mod_cast hOldHalf
    linarith only [hMassR,hExcR]
  have hh : (h:ℝ) ≤ K := by exact_mod_cast hCount
  have hN : (M:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hHalf
  have hMassN : (m₀:ℝ) ≤ 4*((h:ℝ)*(n:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg h)
    linarith only [hM,h]
  have hDisc : (newE:ℝ) ≤ (oldE:ℝ)+(h:ℝ)*((M-n:ℕ):ℝ) := by
    have h : newE ≤ oldE+h*(M-n) := by omega
    exact_mod_cast h
  refine ⟨?_,?_⟩
  · have hScale := mul_le_mul_of_nonneg_left hMassN ha
    have hOrder := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ 4*a*(n:ℝ) by positivity)
    linarith only [hScale,hOrder,hProfiles]
  · have hE := mul_le_mul_of_nonneg_left hMassN hε
    have hLoss := mul_le_mul_of_nonneg_left hTrim (Nat.cast_nonneg h)
    have hSide := mul_le_mul_of_nonneg_left hN (show 0 ≤ ε*(h:ℝ) by positivity)
    linarith only [hExc,hE,hLoss,hSide,hDisc]

/-- Dividing the exceptional pool and the ordinary mass by the same
number of labels preserves the relative exception budget. -/
theorem prelabel_transfer_exception_fraction (n e q h : ℕ) (ε : ℝ)
    (hq : 0 < q) (hn : 3*q ∣ n) (he : q ∣ e)
    (hE : (e:ℝ) ≤ ε*(h:ℝ)*(n:ℝ)) :
    ((e/q:ℕ):ℝ) ≤ ε*((3*h:ℕ):ℝ)*((n/(3*q):ℕ):ℝ) := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨w,hw⟩ := hn
  have heq : e/q = u := by rw [hu,Nat.mul_comm q,Nat.mul_div_cancel _ hq]
  have hnq : n/(3*q) = w := by rw [hw,Nat.mul_comm (3*q),Nat.mul_div_cancel _ (by positivity)]
  rw [heq,hnq]
  rw [hu,hw] at hE
  push_cast at hE ⊢
  apply (mul_le_mul_iff_right₀ (show 0 < (q:ℝ) by exact_mod_cast hq)).mp
  linarith only [hE]

/-- For a fixed label and shore, the actual vertices outside the
cleaned cells have exactly the quota used for insertion. The count
uses the labelled shore itself, so it keeps the original labels. -/
theorem labelled_cleaning_residual_quota {V I J : Type*} [Fintype J]
    (B : Finset I) (label : Finset V) (O K : I → J → Finset V)
    (h q n e target cell kept : ℕ)
    (hB : B.card = h) (hq : 0 < q)
    (hSize : label.card = h*Fintype.card J*cell+e/q)
    (hOld : n = q*Fintype.card J*cell)
    (hMass : 3*h*q*target = h*n+e)
    (he : q ∣ e)
    (hK : ∀ i ∈ B, ∀ j, K i j ⊆ O i j ∧ (K i j).card = kept)
    (hLabel : ∀ i ∈ B, ∀ j, O i j ⊆ label)
    (hDis : Pairwise (fun x y : I × J => Disjoint (O x.1 x.2) (O y.1 y.2))) :
    let retained := B.biUnion (fun i => univ.biUnion (K i))
    let removed := label \ retained
    retained ⊆ label ∧ Disjoint removed retained ∧ removed ∪ retained = label ∧
      removed.card = 3*h*target - h*Fintype.card J*kept := by
  intro retained removed
  have hSub : retained ⊆ label := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    obtain ⟨j,_,hv⟩ := mem_biUnion.mp hv
    exact hLabel i hi j ((hK i hi j).1 hv)
  have hBlock : ∀ i ∈ B, (univ.biUnion (K i)).card = Fintype.card J*kept := by
    intro i hi
    rw [card_biUnion (fun j _ j' _ hj => (hDis (show (i,j) ≠ (i,j') from
      fun he => hj (congrArg Prod.snd he))).mono (hK i hi j).1 (hK i hi j').1)]
    simp only [hK i hi, sum_const,Nat.nsmul_eq_mul,card_univ]
  have hRet : retained.card = h*Fintype.card J*kept := by
    change (B.biUnion (fun i => univ.biUnion (K i))).card = _
    rw [card_biUnion]
    · rw [sum_congr rfl hBlock]
      simp only [sum_const,Nat.nsmul_eq_mul,hB]
      ring
    · intro i hi i' hi' hn
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      obtain ⟨j',_,hj'⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (hDis (show (i,j) ≠ (i',j') from
        fun h => hn (congrArg Prod.fst h))) ((hK i hi j).1 hj) ((hK i' hi' j').1 hj')
  obtain ⟨z,hz⟩ := he
  have hDiv : e/q = z := by rw [hz,Nat.mul_comm q,Nat.mul_div_cancel _ hq]
  have hTarget : h*Fintype.card J*cell+e/q = 3*h*target := by
    rw [hDiv]
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [show q*(h*Fintype.card J*cell+z) = h*n+e by rw [hOld,hz]; ring,
      show q*(3*h*target) = 3*h*q*target by ring]
    exact hMass.symm
  refine ⟨hSub,disjoint_sdiff_self_left,sdiff_union_of_subset hSub,?_⟩
  change (label \ retained).card = _
  rw [card_sdiff_of_subset hSub,hRet,hSize,hTarget]

end OverfullWork.ChenShan
