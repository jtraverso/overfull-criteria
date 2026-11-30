module

public import OverfullWork.ChenShanRecutJointPaletteSampling
public import OverfullWork.ChenShanRextBlockInputs

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph
open scoped Classical

/-- The sampler's disjoint union of nonempty parts is exactly the
physical core left by the recut, including the regularity exceptions. -/
theorem exists_recut_palette_core_embedding {V I : Type*} [Fintype I]
    (shore E : Bool → Finset V) (base : I → Finset V) (p : I → Bool)
    (hShore : Disjoint (shore false) (shore true))
    (hBase : Pairwise (fun i j => Disjoint (base i) (base j)))
    (hPart : ∀ b, let B := (univ : Finset I).filter (fun i => p i = b)
      Disjoint (E b) (B.biUnion base) ∧ E b ∪ B.biUnion base = shore b) :
    let P := RecutPalettePart base E
    let W (i : P) := ↥(recutPart base E i.1)
    ∃ core : (Σ i : P, W i) ↪ V,
      (∀ w, core w = w.2.val) ∧ univ.map core = shore false ∪ shore true := by
  intro P W
  let side : I ⊕ Bool → Bool := Sum.elim p id
  have hOn (i : I ⊕ Bool) : recutPart base E i ⊆ shore (side i) := by
    cases i with
    | inl i =>
      intro v hv
      change v ∈ shore (p i)
      rw [← (hPart (p i)).2]
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hv⟩)
    | inr b =>
      intro v hv
      change v ∈ shore b
      rw [← (hPart b).2]
      exact mem_union_left _ hv
  have hDis : Pairwise (fun i j => Disjoint (recutPart base E i) (recutPart base E j)) := by
    intro i j hij
    by_cases hside : side i = side j
    · cases i with
      | inl i =>
        cases j with
        | inl j => exact hBase (fun h => hij (congrArg Sum.inl h))
        | inr b =>
          have hs : p i = b := hside
          apply ((hPart b).1.symm).mono_left
          exact subset_biUnion_of_mem base (mem_filter.mpr ⟨mem_univ i,hs⟩)
      | inr b =>
        cases j with
        | inl j =>
          have hs : p j = b := hside.symm
          apply ((hPart b).1).mono_right
          exact subset_biUnion_of_mem base (mem_filter.mpr ⟨mem_univ j,hs⟩)
        | inr b' => exact (hij (congrArg Sum.inr hside)).elim
    · have hs : Disjoint (shore (side i)) (shore (side j)) := by
        cases hi : side i <;> cases hj : side j
        · exact (hside (hi.trans hj.symm)).elim
        · exact hShore
        · exact hShore.symm
        · exact (hside (hi.trans hj.symm)).elim
      exact hs.mono (hOn i) (hOn j)
  let core : (Σ i : P, W i) ↪ V :=
    ⟨fun w => w.2.val, by
      rintro ⟨i,x⟩ ⟨j,y⟩ hxy
      by_cases h : i = j
      · subst j
        exact congrArg (Sigma.mk i) (Subtype.ext hxy)
      · change x.val = y.val at hxy
        have hij : i.1 ≠ j.1 := fun he => h (Subtype.ext he)
        exact (Finset.disjoint_left.mp (hDis hij) x.property (hxy.symm ▸ y.property)).elim⟩
  refine ⟨core,fun _ => rfl,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    have hw := hOn w.1.1 w.2.property
    cases hs : side w.1.1
    · exact mem_union_left _ (hs ▸ hw)
    · exact mem_union_right _ (hs ▸ hw)
  · intro hv
    have hExists : ∃ b, v ∈ shore b := (mem_union.mp hv).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨b,hb⟩ := hExists
    rw [← (hPart b).2] at hb
    obtain ⟨i,hi⟩ : ∃ i : I ⊕ Bool, v ∈ recutPart base E i := by
      rcases mem_union.mp hb with h | h
      · exact ⟨.inr b,h⟩
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact ⟨.inl i,hi⟩
    exact mem_map.mpr ⟨⟨⟨i,⟨v,hi⟩⟩,⟨v,hi⟩⟩,mem_univ _,rfl⟩

/-- Pull the two physical shores back into the sampler coordinates. -/
noncomputable def rextSamplerShore {V W : Type*} [Fintype W]
    (core : W ↪ V) (shore : Bool → Finset V) (b : Bool) : Finset W :=
  univ.filter (fun w => core w ∈ shore b)

theorem rextSamplerShore_map {V W : Type*} [Fintype W] [DecidableEq V]
    (core : W ↪ V) (shore : Bool → Finset V) (b : Bool)
    (hCore : univ.map core = shore false ∪ shore true) :
    (rextSamplerShore core shore b).map core = shore b := by
  ext v
  simp only [rextSamplerShore,mem_map,mem_filter,mem_univ,true_and]
  refine ⟨fun ⟨w,hw,he⟩ => he ▸ hw,fun hv => ?_⟩
  have hv' : v ∈ univ.map core := by
    rw [hCore]
    cases b
    · exact mem_union_left _ hv
    · exact mem_union_right _ hv
  obtain ⟨w,_,rfl⟩ := mem_map.mp hv'
  exact ⟨w,hv,rfl⟩

section Exterior

variable {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
  {V : I → Type*} [∀ i, Fintype (V i)]

/-- The preferred side used for the exceptional rows can be shared
with the representative construction for ordinary vertices. -/
theorem rext_ordinary_preferred_input_of_side
    (M : MultiGraph U) (core : (Σ i, V i) ↪ U) (shore : Bool → Finset U)
    (hCore : univ.map core = shore false ∪ shore true)
    (x : U) (b : Bool) (k a : ℕ) (β : ℝ) (hβ : 0 < β) (hβOne : β ≤ 1)
    (hDegree : M.degree x ≤ k) :
    let C := shore false ∪ shore true
    let c := M.degreeInto C x
    c ≤ 2*M.degreeInto (shore b) x →
    β*k ≤ (c:ℝ) → (a:ℝ) ≤ β*k/10 →
    (c - (M.neighboursInto C x).card ≤ a ∨
      β*k ≤ min ((M.neighboursInto (shore false) x).card:ℝ)
        ((M.neighboursInto (shore true) x).card:ℝ)) →
    β*(c:ℝ)/4 ≤ ∑ i, ((rextPreferredEnds core (M.neighboursInto (shore b) x) i).card:ℝ) := by
  intro C c hPref hDensity hSlack hOrd
  have hSide : shore b = shore false ∨ shore b = shore true := by cases b <;> simp
  have hRep := preferred_side_neighbours_lower_bound M (shore false) (shore true) (shore b) x
    k a β hβ hβOne hDegree hSide hPref hDensity hSlack hOrd
  have hSub : M.neighboursInto (shore b) x ⊆ univ.map core := by
    rw [hCore]
    intro y hy
    have hm := (mem_filter.mp hy).1
    cases b
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  have hCount := rextPreferredEnds_card core (M.neighboursInto (shore b) x) hSub
  have hReal : (∑ i, ((rextPreferredEnds core (M.neighboursInto (shore b) x) i).card:ℝ)) =
      ((M.neighboursInto (shore b) x).card:ℝ) := by exact_mod_cast hCount
  rw [hReal]
  exact hRep

/-- The special rows use all copies into the preferred shore. Their
pointwise cap is the exterior degree cap on physical core vertices. -/
theorem rext_special_preferred_input_of_side
    (M : MultiGraph U) (core : (Σ i, V i) ↪ U) (shore : Bool → Finset U)
    (hCore : univ.map core = shore false ∪ shore true)
    (x : U) (b : Bool) (a : ℝ) (ha : 0 ≤ a)
    (hDegree : ∀ v ∈ shore false ∪ shore true, (M.degree v:ℝ) ≤ a)
    (hPref : (M.degreeInto (shore false ∪ shore true) x:ℝ)/2 ≤ M.degreeInto (shore b) x) :
    let w := rextPreferredWeight M core (rextSamplerShore core shore b) x
    (M.degreeInto (shore false ∪ shore true) x:ℝ)/2 ≤ ∑ i, ∑ v, w i v ∧
      ∀ i v, 0 ≤ w i v ∧ w i v ≤ a := by
  intro w
  constructor
  · rw [rextPreferredWeight_sum,rextSamplerShore_map _ _ _ hCore]
    exact hPref
  · intro i v
    dsimp only [w,rextPreferredWeight]
    split
    · have hc : core ⟨i,v⟩ ∈ shore false ∪ shore true :=
        hCore ▸ mem_map.mpr ⟨⟨i,v⟩,mem_univ _,rfl⟩
      have hMul : M.mult s(x,core ⟨i,v⟩) ≤ M.degree (core ⟨i,v⟩) := by
        rw [Sym2.eq_swap,← M.degreeInto_add_compl ({x} : Finset U) (core ⟨i,v⟩)]
        simp only [MultiGraph.degreeInto,sum_singleton]
        exact Nat.le_add_right _ _
      exact ⟨Nat.cast_nonneg _, (by exact_mod_cast hMul : (M.mult s(x,core ⟨i,v⟩):ℝ) ≤
        M.degree (core ⟨i,v⟩)).trans (hDegree _ hc)⟩
    · exact ⟨le_rfl,ha⟩

/-- Admissibility of the physical capacity rows, with the smallness
and palette floor inequalities derived from the scalar budgets. -/
theorem rext_recut_capacity_admissible
    (M : MultiGraph U) (core : (Σ i, V i) ↪ U) (shore : Bool → Finset U)
    (hCore : univ.map core = shore false ∪ shore true)
    (b : Bool) (Z : Finset U) (hDis : Disjoint (shore b) Z)
    (k p fraction a θ δ lambdaMin : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hθ : 0 < θ) (hδ : 0 < δ) (hLambda : 0 < lambdaMin)
    (hp : δ ≤ p) (hf : lambdaMin ≤ fraction)
    (hLarge : 64/(lambdaMin*θ) ≤ k) (hSmall : a ≤ (δ*θ/4096)*k)
    (hDegree : ∀ v ∈ shore false ∪ shore true, (M.degree v:ℝ) ≤ a)
    (hActive : ∀ z ∈ Z, θ*k ≤ (M.degreeInto (shore false ∪ shore true) z:ℝ))
    (hOpp : ∀ z ∈ Z, (M.degreeInto (shore b) z:ℝ) ≤
      (M.degreeInto (shore false ∪ shore true) z:ℝ)/2) :
    (rextPaletteCapacityInput M core (rextSamplerShore core shore b) Z).Admissible p fraction a
      (fun z => (M.degreeInto (shore false ∪ shore true) z:ℝ)) := by
  have hMap := rextSamplerShore_map core shore b hCore
  have hRound (z : U) (hz : z ∈ Z) :=
    palette_block_rounding_and_incidence hk hθ hδ hLambda (hActive z hz) hp hf hLarge hSmall
  apply rextPaletteCapacityInput_admissible M core _ Z p fraction a _ ha (hMap.symm ▸ hDis)
  · intro w hw
    rw [hMap]
    have hCore' : core w ∈ shore false ∪ shore true := hCore ▸ mem_map.mpr ⟨w,mem_univ _,rfl⟩
    have hD : M.degreeInto (shore b ∪ Z) (core w) ≤ M.degree (core w) := by
      rw [← M.degreeInto_add_compl (shore b ∪ Z) (core w)]
      exact Nat.le_add_right _ _
    exact (by exact_mod_cast hD : (M.degreeInto (shore b ∪ Z) (core w):ℝ) ≤
      M.degree (core w)).trans (hDegree _ hCore')
  · rw [hMap]
    exact hOpp
  · exact fun z hz => (hRound z hz).1
  · exact fun z hz => (hRound z hz).2

/-- Choose the same majority-degree side for representatives, special
rows, and the opposite-side correction families. -/
def rextPreferredSide (M : MultiGraph U) (shore : Bool → Finset U) (z : U) : Bool :=
  if M.degreeInto (shore true) z ≤ M.degreeInto (shore false) z then false else true

omit [Fintype U] in
theorem rext_preferred_side_degree_bounds (M : MultiGraph U) (shore : Bool → Finset U)
    (hShore : Disjoint (shore false) (shore true)) (z : U) :
    let b := rextPreferredSide M shore z
    let c := M.degreeInto (shore false ∪ shore true) z
    c ≤ 2*M.degreeInto (shore b) z ∧
      (M.degreeInto (shore (!b)) z:ℝ) ≤ (c:ℝ)/2 := by
  intro b c
  have hSum : c = M.degreeInto (shore false) z + M.degreeInto (shore true) z := by
    simp only [c,MultiGraph.degreeInto,sum_union hShore]
  have hHalf : c ≤ 2*M.degreeInto (shore b) z ∧ 2*M.degreeInto (shore (!b)) z ≤ c := by
    by_cases h : M.degreeInto (shore true) z ≤ M.degreeInto (shore false) z
    · simp only [b,rextPreferredSide,ite_eq_left h,Bool.not_false]
      omega
    · simp only [b,rextPreferredSide,ite_eq_right h,Bool.not_true]
      omega
  refine ⟨hHalf.1,?_⟩
  have hR : (2:ℝ)*M.degreeInto (shore (!b)) z ≤ c := by exact_mod_cast hHalf.2
  linarith only [hR]

/-- The ordinary representative bound for the sampler on the physical
recut exterior, using the same preferred side as the special rows. -/
theorem rext_ordinary_preferred_input_after_recut
    (M : MultiGraph U) (H : SimpleGraph U) [DecidableRel H.Adj]
    (A B Y special : Finset U) (hAB : Disjoint A B)
    (hSupport : ∀ x y, H.Adj x y → x ∈ A ∪ B ∧ y ∈ A ∪ B)
    (k a : ℕ) (β : ℝ) (hβ : 0 < β) (hβOne : β ≤ 1)
    (hRegular : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k)
    (hSmall : ∀ v ∈ A ∪ B, M.degree v ≤ a)
    (hLost : (a:ℝ) + Y.card ≤ β*k/2)
    (hSlack : (a:ℝ) ≤ (β/2)*k/10)
    (hOld : ∀ x ∉ A ∪ B, x ∉ special →
      β*(k:ℝ) ≤ M.degreeInto (A ∪ B) x ∧
      (M.degreeInto (A ∪ B) x - (M.neighboursInto (A ∪ B) x).card ≤ a ∨
        β*(k:ℝ) ≤ min ((M.neighboursInto A x).card : ℝ) ((M.neighboursInto B x).card : ℝ)))
    (core : (Σ i, V i) ↪ U) :
    let N := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y))
    let shore : Bool → Finset U := fun b => if b then B \ Y else A \ Y
    let C := shore false ∪ shore true
    let pref := rextPreferredSide N shore
    univ.map core = C → Nonempty (N.EdgeColoring k) →
    ∀ x ∉ C, x ∉ special →
      (β/2)*(N.degreeInto C x:ℝ)/4 ≤
        ∑ i, ((rextPreferredEnds core (N.neighboursInto (shore (pref x)) x) i).card:ℝ) := by
  intro N shore C pref hCore hColour x hx hs
  have hDis : Disjoint (shore false) (shore true) := by
    change Disjoint (A \ Y) (B \ Y)
    exact hAB.mono sdiff_subset sdiff_subset
  have hRows := ordinary_neighborhoods_after_recut M H A B Y special hSupport
    k a β hβOne hRegular hSmall hLost hOld x hx hs
  obtain ⟨colour⟩ := hColour
  exact rext_ordinary_preferred_input_of_side N core shore hCore x (pref x)
    k a (β/2) (by linarith only [hβ]) (by linarith only [hβOne]) (colour.degree_le_palette x)
    (rext_preferred_side_degree_bounds N shore hDis x).1 hRows.1 hSlack hRows.2

/-- Build every geometric input of the joint sampler from the same
exterior graph and majority-side assignment. The input signs list
the large correction families that need to be tested. -/
theorem rext_joint_sampler_inputs {O Q L B : Type*}
    (M : MultiGraph U) (core : (Σ i, V i) ↪ U) (shore : Bool → Finset U)
    (hCore : univ.map core = shore false ∪ shore true)
    (hShore : Disjoint (shore false) (shore true))
    (ordinary : O → U) (special : Q → U) (active : Finset U) (sign : L → Bool)
    (k a : ℕ) (β θ δ lambdaMin ζ : ℝ) (prop fraction : B → ℝ)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ) (hθβ : θ ≤ β) (hδ : 0 < δ)
    (hLambda : 0 < lambdaMin)
    (hp : ∀ b, δ ≤ prop b) (hf : ∀ b, lambdaMin ≤ fraction b)
    (hk : 64/(lambdaMin*θ) ≤ (k:ℝ)) (hSlack : (a:ℝ) ≤ β*k/10)
    (hSmall : (a:ℝ) ≤ (δ*θ/4096)*k)
    (hDegree : ∀ v ∈ shore false ∪ shore true, M.degree v ≤ a)
    (hOrdDegree : ∀ o, M.degree (ordinary o) ≤ k)
    (hOutside : Disjoint (shore false ∪ shore true) active) :
    let C := shore false ∪ shore true
    let c (z : U) := M.degreeInto C z
    let pref := rextPreferredSide M shore
    let Z (b : Bool) := active.filter (fun z => pref z = !b)
    let A (l : L) := rextPaletteCapacityInput M core (rextSamplerShore core shore (sign l)) (Z (sign l))
    let AO (o : O) := rextPreferredEnds core (M.neighboursInto (shore (pref (ordinary o))) (ordinary o))
    let wQ (x : Q) := rextPreferredWeight M core (rextSamplerShore core shore (pref (special x))) (special x)
    (∀ o, β*k ≤ (c (ordinary o):ℝ)) →
    (∀ o, c (ordinary o) - (M.neighboursInto C (ordinary o)).card ≤ a ∨
      β*k ≤ min ((M.neighboursInto (shore false) (ordinary o)).card:ℝ)
        ((M.neighboursInto (shore true) (ordinary o)).card:ℝ)) →
    (∀ x, special x ∈ active) →
    (∀ z ∈ active, θ*k ≤ (c z:ℝ)) →
    (∀ l, ζ*k ≤ (M.edgesWithin (shore (sign l)):ℝ) +
      ∑ z ∈ Z (sign l), (M.degreeInto (shore (sign l)) z:ℝ)) →
    (∀ o, θ*k ≤ (c (ordinary o):ℝ)) ∧
    (∀ o, β*(c (ordinary o):ℝ)/4 ≤ ∑ i, ((AO o i).card:ℝ)) ∧
    (∀ x, θ*k ≤ (c (special x):ℝ)) ∧
    (∀ x, (c (special x):ℝ)/2 ≤ ∑ i, ∑ v, wQ x i v) ∧
    (∀ x i v, 0 ≤ wQ x i v ∧ wQ x i v ≤ (a:ℝ)) ∧
    (∀ l, ζ*k ≤ (A l).edgeCount) ∧
    ∀ b l, (A l).Admissible (prop b) (fraction b) (a:ℝ) (fun x => (c x:ℝ)) := by
  intro C c pref Z A AO wQ hDensity hOrd hSpecial hActive hLarge
  have hd (v : U) (hv : v ∈ C) : (M.degree v:ℝ) ≤ a := by exact_mod_cast hDegree v hv
  have hOrd' (o : O) := rext_ordinary_preferred_input_of_side M core shore hCore
    (ordinary o) (pref (ordinary o)) k a β hβ hβOne (hOrdDegree o)
    (rext_preferred_side_degree_bounds M shore hShore _).1 (hDensity o) hSlack (hOrd o)
  have hQ (x : Q) :=
    rext_special_preferred_input_of_side M core shore hCore (special x) (pref (special x)) a
      (Nat.cast_nonneg _) hd (by
        have h : (c (special x):ℝ) ≤ 2*(M.degreeInto (shore (pref (special x))) (special x):ℝ) := by
          exact_mod_cast (rext_preferred_side_degree_bounds M shore hShore (special x)).1
        linarith only [h])
  refine ⟨fun o => (mul_le_mul_of_nonneg_right hθβ (Nat.cast_nonneg _)).trans (hDensity o),
    hOrd',fun x => hActive _ (hSpecial x),fun x => (hQ x).1,fun x => (hQ x).2,?_,?_⟩
  · intro l
    change ζ*k ≤ (rextPaletteCapacityInput M core (rextSamplerShore core shore (sign l)) (Z (sign l))).edgeCount
    rw [rextPaletteCapacityInput_edgeCount,rextSamplerShore_map _ _ _ hCore]
    exact hLarge l
  · intro b l
    have hSide : shore (sign l) ⊆ C := by
      cases sign l
      · exact subset_union_left
      · exact subset_union_right
    apply rext_recut_capacity_admissible M core shore hCore (sign l) (Z (sign l))
      (hOutside.mono hSide (filter_subset _ _))
      k (prop b) (fraction b) a θ δ lambdaMin (Nat.cast_nonneg _) (Nat.cast_nonneg _) hθ hδ hLambda
      (hp b) (hf b) hk hSmall hd
    · intro z hz
      exact hActive z (mem_filter.mp hz).1
    · intro z hz
      have hpref := (mem_filter.mp hz).2
      change pref z = !(sign l) at hpref
      have hopp := (rext_preferred_side_degree_bounds M shore hShore z).2
      change (M.degreeInto (shore (!(pref z))) z:ℝ) ≤ _ at hopp
      simpa only [hpref,Bool.not_not] using hopp

end Exterior

end OverfullWork.ChenShan
