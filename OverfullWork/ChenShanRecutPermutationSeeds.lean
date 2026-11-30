module

public import OverfullWork.ChenShanPrelabelSampling
public import OverfullWork.ChenShanJointProfileTests

@[expose] public section

namespace OverfullWork.ChenShan

open Finset UniformSubsetSampling DirectedRobustExpansion
open scoped Classical

/-- The parts permuted independently are the retained clusters and the
two physical exceptional pools. -/
def recutPart {V I : Type*} (base : I → Finset V) (E : Bool → Finset V)
    (i : I ⊕ Bool) : Finset V :=
  Sum.elim base E i

/-- Exceptional labels use only the `none` slot. They need divisibility
by the number of labels, independently of the number of walk visits. -/
def recutSlotSize {I J : Type*} (q c e : ℕ)
    (z : Fin q × Option J) (i : I ⊕ Bool) : ℕ :=
  match i, z.2 with
  | .inl _, some _ => c
  | .inr _, none => e/q
  | _, _ => 0

theorem exists_recut_permutation_seeds {V I J : Type*} [Fintype J]
    (base : I → Finset V) (E : Bool → Finset V) (q c e : ℕ) (hDiv : q ∣ e)
    (hBase : ∀ i, (base i).card = q*Fintype.card J*c) (hE : ∀ b, (E b).card = e) :
    ∃ seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i),
      (∀ i, Pairwise (fun z z' => Disjoint (seed z i) (seed z' i))) ∧
      (∀ i, univ.biUnion (fun z => seed z i) = univ) ∧
      ∀ z i, (seed z i).card = recutSlotSize q c e z i := by
  let T := Fin q × Option J
  have hSum (i : I ⊕ Bool) :
      (∑ z : T, recutSlotSize q c e z i) = Fintype.card (recutPart base E i) := by
    rw [Fintype.card_coe, Fintype.sum_prod_type]
    cases i with
    | inl i =>
      simp [recutSlotSize, recutPart, Fintype.sum_option, hBase, mul_assoc]
    | inr b =>
      simp [recutSlotSize, recutPart, Fintype.sum_option, hE, Nat.mul_comm q,
        Nat.div_mul_cancel hDiv]
  have hSeeds (i : I ⊕ Bool) := exists_disjoint_palette_seeds (W := ↥(recutPart base E i))
    (fun z : T => recutSlotSize q c e z i) (hSum i).le
  choose B hCard hDis using hSeeds
  refine ⟨fun z i => B i z,hDis,?_,fun z i => hCard i z⟩
  intro i
  apply eq_univ_of_card
  rw [card_biUnion (fun _ _ _ _ hn => hDis i hn)]
  simpa only [hCard] using hSum i

/-- Group the visit seeds by fine label to obtain the palette seeds. -/
theorem recut_fine_seed_partition {V I J : Type*} [Fintype J]
    {base : I → Finset V} {E : Bool → Finset V} {q : ℕ} (c e : ℕ)
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (hDis : ∀ i, Pairwise (fun z z' => Disjoint (seed z i) (seed z' i)))
    (hCover : ∀ i, univ.biUnion (fun z => seed z i) = univ)
    (hSize : ∀ z i, (seed z i).card = recutSlotSize q c e z i) :
    let fine (l : Fin q) (i : I ⊕ Bool) := univ.biUnion (fun j : Option J => seed (l,j) i)
    (∀ i, Pairwise (fun l l' => Disjoint (fine l i) (fine l' i))) ∧
    (∀ i, univ.biUnion (fun l => fine l i) = univ) ∧
    ∀ l i, (fine l i).card = Sum.elim (fun _ => Fintype.card J*c) (fun _ => e/q) i := by
  intro fine
  refine ⟨?_,?_,?_⟩
  · intro i l l' hn
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    obtain ⟨j',_,hj'⟩ := mem_biUnion.mp hv'
    exact Finset.disjoint_left.mp (hDis i (fun he => hn (congrArg Prod.fst he))) hj hj'
  · intro i
    ext v
    simp only [fine,mem_biUnion,mem_univ,true_and,iff_true]
    have hv : v ∈ univ.biUnion (fun z => seed z i) := hCover i ▸ mem_univ v
    obtain ⟨⟨l,j⟩,_,hj⟩ := mem_biUnion.mp hv
    exact ⟨l,j,hj⟩
  · intro l i
    change ((univ : Finset (Option J)).biUnion (fun j => seed (l,j) i)).card = _
    rw [card_biUnion (fun j _ j' _ hn => hDis i (fun he => hn (congrArg Prod.snd he)))]
    cases i <;> simp [hSize,recutSlotSize,Fintype.sum_option]

/-- One permutation of each physical part produces all its labels
and visit cells. This definition embeds the result back in the host. -/
noncomputable def recutPermutedCell {V I J : Type*}
    {base : I → Finset V} {E : Bool → Finset V} {q : ℕ}
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (π : ∀ i : I ⊕ Bool, Equiv.Perm (recutPart base E i))
    (z : Fin q × Option J) (i : I ⊕ Bool) : Finset V :=
  ((seed z i).map (π i).toEmbedding).map (Function.Embedding.subtype (· ∈ recutPart base E i))

/-- Fine seeds are precisely the unions of their visit slots. After
permutation the fine palette block is the union of the same images. -/
theorem recut_fine_seed_image {V I J : Type*} [Fintype J]
    {base : I → Finset V} {E : Bool → Finset V} {q : ℕ}
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (π : ∀ i : I ⊕ Bool, Equiv.Perm (recutPart base E i))
    (l : Fin q) (i : I ⊕ Bool) :
    (permutationImage (univ.biUnion (fun j : Option J => seed (l,j) i)) (π i)).map
      (Function.Embedding.subtype (· ∈ recutPart base E i)) =
      univ.biUnion (fun j : Option J => recutPermutedCell seed π (l,j) i) := by
  ext v
  simp only [permutationImage,recutPermutedCell,mem_map,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨x,⟨y,⟨j,hj⟩,rfl⟩,rfl⟩
    exact ⟨j,π i y,⟨y,hj,rfl⟩,rfl⟩
  · rintro ⟨j,x,⟨y,hj,rfl⟩,rfl⟩
    exact ⟨π i y,⟨y,⟨j,hj⟩,rfl⟩,rfl⟩

/-- The extra event used by the palette sampler: some ordinary visit
cell fails its neighborhood test. Both tests use the same part permutations. -/
noncomputable def recutProfileFailure {V I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
    {base : I → Finset V} {E : Bool → Finset V} {q : ℕ}
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (profile : X → Finset V) (ε : ℝ)
    (π : ∀ i : I ⊕ Bool, Equiv.Perm (recutPart base E i)) : Prop :=
  jointProfileFailure (V := fun i => ↥(recutPart base E i))
    (fun t : I × (Fin q × J) × X => Sum.inl t.1)
    (fun t => seed (t.2.1.1,some t.2.1.2) (.inl t.1))
    (fun t => univ.filter (fun v => v.val ∈ profile t.2.2)) (ε^2) π

/-- The ambient profile failure probability on the physical pieces. -/
theorem recut_profile_failure_risk {V I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
    {base : I → Finset V} {E : Bool → Finset V} {q : ℕ}
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (profile : X → Finset V) (ε : ℝ) (hε : 0 ≤ ε) (hεOne : ε ≤ 1) :
    blockMean (partProductMass (fun i => @uniformPermutationMass ↥(recutPart base E i) _))
      (fun (π : ∀ i : I ⊕ Bool, Equiv.Perm (recutPart base E i)) =>
        eventIndicator (recutProfileFailure seed profile ε π)) ≤
      ∑ t : I × (Fin q × J) × X,
        2*Real.exp (-((ε^2)^2*(seed (t.2.1.1,some t.2.1.2) (.inl t.1)).card)/4) := by
  unfold recutProfileFailure
  have hh := joint_profile_tests_risk (V := fun i => ↥(recutPart base E i))
    (fun t : I × (Fin q × J) × X => Sum.inl t.1)
    (fun t => seed (t.2.1.1,some t.2.1.2) (.inl t.1))
    (fun t => univ.filter (fun v => v.val ∈ profile t.2.2)) (ε^2) (sq_nonneg ε)
    (by nlinarith only [hεOne,mul_nonneg hε (sub_nonneg.mpr hεOne)])

  exact blockMean_le_of_fintype hh

/-- Passing the extra tests gives the ambient uniform profile estimates
needed by the walk cleaner. -/
theorem recut_profiles_of_no_failure {V I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
    {base : I → Finset V} {E : Bool → Finset V} {q : ℕ} (c e : ℕ)
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (π : ∀ i : I ⊕ Bool, Equiv.Perm (recutPart base E i))
    (profile : X → Finset V) (ε : ℝ) (hε : 0 ≤ ε)
    (hBase : ∀ i, (base i).card = q*Fintype.card J*c)
    (hSize : ∀ z i, (seed z i).card = recutSlotSize q c e z i)
    (hGood : ¬recutProfileFailure seed profile ε π) :
    ∀ i l j, UniformProfileCell profile (base i)
      (recutPermutedCell seed π (l,some j) (.inl i)) (q*Fintype.card J) ε := by
  classical
  intro i l j x hx
  let k : I ⊕ Bool := .inl i
  let S := seed (l,some j) k
  let U := permutationImage S (π k)
  let : DecidableEq ↥(recutPart base E k) := fun a b => Classical.propDecidable (a = b)
  let P : Finset (recutPart base E k) := univ.filter (fun v => v.val ∈ profile x)
  let emb := Function.Embedding.subtype (· ∈ recutPart base E k)
  have hCard : Fintype.card (recutPart base E k) = (base i).card := Fintype.card_coe _
  have hP : P.map emb = base i ∩ profile x := by
    ext v
    constructor
    · rintro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      exact mem_inter.mpr ⟨w.property,(mem_filter.mp hw).2⟩
    · intro hv
      exact mem_map.mpr ⟨⟨v,(mem_inter.mp hv).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hv).2⟩,rfl⟩
  have hU : (P ∩ U).map emb = U.map emb ∩ profile x := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      exact mem_inter.mpr ⟨mem_map.mpr ⟨w,(mem_inter.mp hw).2,rfl⟩,
        (mem_filter.mp (mem_inter.mp hw).1).2⟩
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp (mem_inter.mp hv).1
      exact mem_map.mpr ⟨w,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hv).2⟩,hw⟩,rfl⟩
  have hs : S.card = c := hSize _ _
  have hTest : |((P ∩ U).card:ℝ)-((S.card:ℝ)/Fintype.card (recutPart base E k))*P.card| ≤
      ε^2*S.card := (lt_of_not_ge (fun h => hGood ⟨(i,(l,j),x),h⟩)).le
  have hLocal := uniform_profile_of_joint_test P S U (q*Fintype.card J) ε hε
    (by rw [hCard,hBase,hs])
    (by rw [hCard,←card_map emb, hP]; exact hx) hTest
  rw [←card_map emb (s := P ∩ U), hU, ←card_map emb (s := P), hP] at hLocal
  exact hLocal

/-- Read the physical shore labels and walk cells from the same
permutations used by the palette block sampler. -/
theorem recut_labels_of_part_permutations {V I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
    (profile : X → Finset V) (shore E : Bool → Finset V) (base : I → Finset V) (p : I → Bool)
    (q c e h : ℕ) (ε : ℝ)
    (seed : (Fin q × Option J) → ∀ i : I ⊕ Bool, Finset (recutPart base E i))
    (π : ∀ i : I ⊕ Bool, Equiv.Perm (recutPart base E i))
    (hShore : Disjoint (shore false) (shore true))
    (hBase : Pairwise (fun i j => Disjoint (base i) (base j)))
    (hPart : ∀ b, let B := (univ : Finset I).filter (fun i => p i = b)
      B.card = h ∧ Disjoint (E b) (B.biUnion base) ∧
        E b ∪ B.biUnion base = shore b ∧ (E b).card = e)
    (hDis : ∀ i, Pairwise (fun z z' => Disjoint (seed z i) (seed z' i)))
    (hCover : ∀ i, univ.biUnion (fun z => seed z i) = univ)
    (hSize : ∀ z i, (seed z i).card = recutSlotSize q c e z i)
    (hε : 0 ≤ ε) (hBaseSize : ∀ i, (base i).card = q*Fintype.card J*c)
    (hGood : ¬recutProfileFailure seed profile ε π) :
    ∃ labels, RecutLabelledCore profile shore E base p q c e h ε
      (fun i z => recutPermutedCell seed π (z.1,some z.2) (.inl i))
      (fun b l => recutPermutedCell seed π (l,none) (.inr b)) labels := by
  let cell := recutPermutedCell seed π
  have hCard (z : Fin q × Option J) (i : I ⊕ Bool) :
      (cell z i).card = recutSlotSize q c e z i := by simpa only [cell,recutPermutedCell,card_map] using hSize z i
  have hSub (z : Fin q × Option J) (i : I ⊕ Bool) : cell z i ⊆ recutPart base E i := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact x.property
  have hSep (i : I ⊕ Bool) : Pairwise (fun z z' => Disjoint (cell z i) (cell z' i)) := by
    intro z z' hn
    exact (disjoint_map _).mpr ((disjoint_map _).mpr (hDis i hn))
  have hAll (i : I ⊕ Bool) : univ.biUnion (fun z => cell z i) = recutPart base E i := by
    ext v
    refine ⟨fun hv => by obtain ⟨z,_,hz⟩ := mem_biUnion.mp hv; exact hSub z i hz,?_⟩
    intro hv
    let x : recutPart base E i := ⟨v,hv⟩
    have hx : (π i).symm x ∈ univ.biUnion (fun z => seed z i) := by rw [hCover]; exact mem_univ _
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_map.mpr
      ⟨x,mem_map.mpr ⟨(π i).symm x,hz,(π i).apply_symm_apply x⟩,rfl⟩⟩
  apply recut_labels_of_cells profile shore E base p q c e h ε _ _ hShore hBase hPart
  · intro i
    ext v
    refine ⟨fun hv => by obtain ⟨z,_,hz⟩ := mem_biUnion.mp hv; exact hSub _ (.inl i) hz,?_⟩
    intro hv
    have hv' : v ∈ univ.biUnion (fun z => cell z (.inl i)) := (hAll (.inl i)).symm ▸ hv
    obtain ⟨⟨l,t⟩,_,ht⟩ := mem_biUnion.mp hv'
    cases t with
    | none =>
      have hz : (cell (l,none) (.inl i)).card = 0 := hCard _ _
      rw [card_eq_zero.mp hz] at ht
      exact (notMem_empty v ht).elim
    | some j => exact mem_biUnion.mpr ⟨(l,j),mem_univ _,ht⟩
  · intro i l j
    exact ⟨hCard _ _,hSub _ _,
      recut_profiles_of_no_failure c e seed π profile ε hε hBaseSize hSize hGood i l j⟩
  · rintro ⟨i,l,j⟩ ⟨i',l',j'⟩ hn
    by_cases hi : i = i'
    · subst i'
      apply hSep (.inl i)
      intro he
      exact hn (Prod.ext rfl (Prod.ext (congrArg (fun z : Fin q × Option J => z.1) he)
        (Option.some.inj (congrArg (fun z : Fin q × Option J => z.2) he))))
    · exact (hBase hi).mono (hSub _ (.inl i)) (hSub _ (.inl i'))
  · intro b
    refine ⟨fun l l' hn => hSep (.inr b) (fun he => hn (congrArg Prod.fst he)),?_,?_⟩
    · ext v
      refine ⟨fun hv => by obtain ⟨l,_,hl⟩ := mem_biUnion.mp hv; exact hSub _ (.inr b) hl,?_⟩
      intro hv
      have hv' : v ∈ univ.biUnion (fun z => cell z (.inr b)) := (hAll (.inr b)).symm ▸ hv
      obtain ⟨⟨l,t⟩,_,ht⟩ := mem_biUnion.mp hv'
      cases t with
      | none => exact mem_biUnion.mpr ⟨l,mem_univ _,ht⟩
      | some j =>
        have hz : (cell (l,some j) (.inr b)).card = 0 := hCard _ _
        rw [card_eq_zero.mp hz] at ht
        exact (notMem_empty v ht).elim
    · intro l
      exact ⟨hSub _ _,hCard _ _⟩

end OverfullWork.ChenShan
