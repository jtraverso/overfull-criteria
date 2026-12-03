module

public import OverfullWork.ChenShanExceptionalDegreeBands

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Neighbors of an exceptional vertex in cores other than its assigned one. -/
noncomputable def otherCoreNeighbours (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (v : V) : Finset V :=
  (G.neighborFinset v ∩ univ.biUnion U) \ U (assign v)

/-- Absorb the chosen exceptional vertices into their assigned cores. -/
noncomputable def absorbAssignedCores (U : I → Finset V) (B : Finset V)
    (assign : V → I) (i : I) : Finset V :=
  U i ∪ B.filter (fun v => assign v = i)

omit [Fintype V] [Fintype I] in
theorem absorb_assigned_cores_subset (U : I → Finset V) (B : Finset V) (assign : V → I) (i : I) :
    U i ⊆ absorbAssignedCores U B assign i := subset_union_left

/-- Absorption keeps the cores disjoint and removes exactly the selected
vertices from the exceptional set. No core gains more than the number selected. -/
theorem absorb_assigned_cores_partition (U : I → Finset V) (B : Finset V) (assign : V → I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hB : B ⊆ (univ.biUnion U)ᶜ) :
    (Pairwise fun i j => Disjoint (absorbAssignedCores U B assign i) (absorbAssignedCores U B assign j)) ∧
      ((univ.biUnion (absorbAssignedCores U B assign))ᶜ : Finset V) = (univ.biUnion U)ᶜ \ B ∧
      ∀ i, (absorbAssignedCores U B assign i \ U i).card ≤ B.card := by
  have hOut (i : I) (v : V) (hv : v ∈ B) : v ∉ U i :=
    fun hi => (mem_compl.mp (hB hv)) (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    rcases mem_union.mp hvi with hi | hi <;> rcases mem_union.mp hvj with hj | hj
    · exact Finset.disjoint_left.mp (hDis hij) hi hj
    · exact hOut i v (mem_filter.mp hj).1 hi
    · exact hOut j v (mem_filter.mp hi).1 hj
    · exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · have hUnion : univ.biUnion (absorbAssignedCores U B assign) = univ.biUnion U ∪ B := by
      ext v
      constructor
      · rintro hv
        obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
        exact (mem_union.mp hv).elim (fun hu => mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hu⟩))
          (fun hb => mem_union_right _ (mem_filter.mp hb).1)
      · rintro hv
        rcases mem_union.mp hv with hv | hv
        · obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hv
          exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ hu⟩
        · exact mem_biUnion.mpr ⟨assign v,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨hv,rfl⟩)⟩
    rw [hUnion]
    ext v
    simp
  · intro i
    apply card_le_card
    intro v hv
    obtain ⟨hvw,hvu⟩ := mem_sdiff.mp hv
    exact (mem_filter.mp ((mem_union.mp hvw).resolve_left hvu)).1

/-- For any vertex, the neighbors outside its assigned core are charged
to its other-core neighbors and its neighbors in the exceptional set. -/
theorem exterior_degree_le_other_cores_add_exceptional (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (v : V) :
    (G.neighborFinset v \ U (assign v)).card ≤
      (otherCoreNeighbours G U assign v).card + ((univ.biUnion U)ᶜ : Finset V).card := by
  have hSub : G.neighborFinset v \ U (assign v) ⊆
      otherCoreNeighbours G U assign v ∪ (univ.biUnion U)ᶜ := by
    intro w hw
    obtain ⟨hAdj,hOut⟩ := mem_sdiff.mp hw
    by_cases hu : w ∈ univ.biUnion U
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hAdj,hu⟩,hOut⟩)
    · exact mem_union_right _ (mem_compl.mpr hu)
  exact (card_le_card hSub).trans (card_union_le _ _)

omit [Fintype I] in
/-- The enlarged cores inherit the exterior degree bound at old
vertices and the assigned-core degree bound at absorbed vertices. -/
theorem absorb_assigned_cores_exterior (G : SimpleGraph V) (U : I → Finset V)
    (B : Finset V) (assign : V → I) (a b : ℕ)
    (hOld : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a)
    (hNew : ∀ v ∈ B, (G.neighborFinset v \ U (assign v)).card ≤ b) :
    ∀ i v, v ∈ absorbAssignedCores U B assign i →
      (G.neighborFinset v \ absorbAssignedCores U B assign i).card ≤ max a b := by
  intro i v hv
  have he : (G.neighborFinset v \ absorbAssignedCores U B assign i).card ≤
      (G.neighborFinset v \ U i).card :=
    card_le_card (sdiff_subset_sdiff_right (G.neighborFinset v) (absorb_assigned_cores_subset U B assign i))
  rcases mem_union.mp hv with hCore | hAbs
  · exact he.trans ((hOld i v hCore).trans (le_max_left _ _))
  · obtain ⟨hB,hi⟩ := mem_filter.mp hAbs
    exact he.trans ((hi ▸ hNew v hB).trans (le_max_right _ _))

/-- A small absorption preserves a uniform robust expansion surplus. -/
theorem absorb_assigned_cores_expansion (G : SimpleGraph V) (U : I → Finset V)
    (B : Finset V) (assign : V → I) (i : I) (ν τ : ℝ)
    (hν : 0 ≤ ν) (hνOne : ν ≤ 1) (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hB : B ⊆ (univ.biUnion U)ᶜ)
    (hExp : ExpandsInside (G.induce (U i : Set V)) ν τ univ)
    (hWindow : 4 * (B.card : ℝ) ≤ τ * (U i).card)
    (hSurplus : 8 * (B.card : ℝ) ≤ ν * (U i).card) :
    ExpandsInside (G.induce (absorbAssignedCores U B assign i : Set V)) (ν / 2) (2 * τ) univ := by
  apply cluster_edited_core_expansion G _ _ ν τ B.card hν hνOne hτ hτHalf hExp _ hWindow hSurplus
  rw [sdiff_eq_empty_iff_subset.mpr (absorb_assigned_cores_subset U B assign i),card_empty,Nat.cast_zero,zero_add]
  exact_mod_cast (absorb_assigned_cores_partition U B assign hDis hB).2.2 i

/-- The star used in the deletion phase consists of the edges whose
other endpoint is outside the enlarged assigned core. -/
def outsideAssignedStar (U : I → Finset V) (assign : V → I) (v : V) (e : Sym2 V) : Prop :=
  ∃ w ∉ U (assign v), e = s(v,w)

omit [Fintype I] in
theorem outside_assigned_star_card (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (v : V) :
    (G.edgeFinset.filter (outsideAssignedStar U assign v)).card =
      (G.neighborFinset v \ U (assign v)).card := by
  rw [← card_map (f := Sym2.mkEmbedding v) (s := G.neighborFinset v \ U (assign v))]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨he,w,hw,rfl⟩ := mem_filter.mp h
    exact mem_map.mpr ⟨w,mem_sdiff.mpr ⟨(mem_neighborFinset G v w).mpr
      ((mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)),hw⟩,rfl⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_map.mp h
    obtain ⟨he,hw⟩ := mem_sdiff.mp hw
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr ((mem_edgeSet (G := G)).mpr
      ((mem_neighborFinset G v w).mp he)),w,hw,rfl⟩

/-- Each unassigned edge has one exceptional endpoint, so the sum of the
other-core degrees equals the edge count from Proposition 5.24. -/
theorem other_core_degree_sum_eq_unassigned_edges (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (hDis : Pairwise fun i j => Disjoint (U i) (U j)) :
    (∑ v ∈ (univ.biUnion U)ᶜ, (otherCoreNeighbours G U assign v).card) =
      (clusterUnassignedEdges G U (fun v => assign v.val)).card := by
  let Z : Finset V := (univ.biUnion U)ᶜ
  let C (v : V) := (otherCoreNeighbours G U assign v).map (Sym2.mkEmbedding v)
  have hDisC : ∀ v ∈ Z, ∀ w ∈ Z, v ≠ w → Disjoint (C v) (C w) := by
    intro v hv w _ hNe
    apply Finset.disjoint_left.mpr
    intro e heV heW
    obtain ⟨x,_,hx⟩ := mem_map.mp heV
    obtain ⟨y,hy,hy'⟩ := mem_map.mp heW
    change s(v,x) = e at hx
    change s(w,y) = e at hy'
    rcases Sym2.eq_iff.mp (hx.trans hy'.symm) with ⟨he,_⟩ | ⟨he,_⟩
    · exact hNe he
    · exact (mem_compl.mp hv) (he.symm ▸ (mem_inter.mp (mem_sdiff.mp hy).1).2)
  have hEq : Z.biUnion C = clusterUnassignedEdges G U (fun v => assign v.val) := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
      obtain ⟨w,hw,rfl⟩ := mem_map.mp he
      obtain ⟨hw,hOut⟩ := mem_sdiff.mp hw
      obtain ⟨he,hw⟩ := mem_inter.mp hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      have hDiff : i ≠ assign v := fun h => hOut (h ▸ hi)
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr ((mem_edgeSet (G := G)).mpr
        ((mem_neighborFinset _ _ _).mp he)),⟨v,hv⟩,i,hDiff,w,hi,rfl⟩
    · intro he
      obtain ⟨he,v,i,hi,w,hw,rfl⟩ := mem_filter.mp he
      have hAdj := (mem_neighborFinset G v.val w).mpr ((mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he))
      have hOut : w ∉ U (assign v.val) := fun ha => Finset.disjoint_left.mp (hDis hi) hw ha
      have hu : w ∈ univ.biUnion U := mem_biUnion.mpr ⟨i,mem_univ _,hw⟩
      exact mem_biUnion.mpr ⟨v.val,v.property,mem_map.mpr
        ⟨w,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hAdj,hu⟩,hOut⟩,rfl⟩⟩
  change (∑ v ∈ Z, (otherCoreNeighbours G U assign v).card) = _
  calc
    _ = ∑ v ∈ Z, (C v).card := sum_congr rfl (fun _ _ => by simp [C])
    _ = (Z.biUnion C).card := (card_biUnion hDisC).symm
    _ = _ := congrArg card hEq

/-- Absorbing the low-degree vertices can increase each target star's
size by at most the size of the original exceptional set. -/
theorem absorbed_star_mass_le_band_add (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (A B : Finset V) :
    exceptionalStarMass B (outsideAssignedStar (absorbAssignedCores U A assign) assign) G ≤
      (∑ v ∈ B, (otherCoreNeighbours G U assign v).card) +
        B.card * ((univ.biUnion U)ᶜ : Finset V).card := by
  unfold exceptionalStarMass
  calc
    _ ≤ ∑ v ∈ B, ((otherCoreNeighbours G U assign v).card +
        ((univ.biUnion U)ᶜ : Finset V).card) := by
      apply sum_le_sum
      intro v _
      rw [outside_assigned_star_card]
      exact (card_le_card (sdiff_subset_sdiff_right (G.neighborFinset v)
        (absorb_assigned_cores_subset U A assign (assign v)))).trans
        (exterior_degree_le_other_cores_add_exceptional G U assign v)
    _ = _ := by simp [sum_add_distrib]

/-- With a light degree band, the first absorption bounds the number
of exceptional vertices and leaves a deletion budget of one quarter
of the degree. Absorbing the whole band then leaves the smaller cap. -/
theorem exceptional_absorption_band_budgets (G : SimpleGraph V) (U : I → Finset V)
    (assign : V → I) (c h a : ℕ) (ρlo ρhi : ℝ)
    (hlo : 0 < ρlo) (hρ : ρlo ≤ ρhi) (hh : 0 < h)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hCore : ∀ i v, v ∈ U i → (G.neighborFinset v \ U i).card ≤ a) :
    let Z : Finset V := (univ.biUnion U)ᶜ
    let degree := fun v => (otherCoreNeighbours G U assign v).card
    let low := Z.filter (fun v => (degree v : ℝ) < ρlo * h)
    let band := Z.filter (fun v => ρlo * h ≤ degree v ∧ (degree v : ℝ) < ρhi * h)
    let W := absorbAssignedCores U low assign
    (∑ v ∈ Z, degree v) ≤ c * h →
    8 * (∑ v ∈ band, degree v) ≤ h →
    8 * (⌈(c : ℝ) / ρlo⌉₊ * Z.card) ≤ h →
    ((univ.biUnion W)ᶜ : Finset V).card ≤ ⌈(c : ℝ) / ρlo⌉₊ ∧
    band ⊆ (univ.biUnion W)ᶜ ∧
    ((univ.biUnion (absorbAssignedCores W band assign))ᶜ : Finset V).card ≤ ⌈(c : ℝ) / ρhi⌉₊ ∧
    4 * exceptionalStarMass band (outsideAssignedStar W assign) G ≤ h ∧
    ∀ i v, v ∈ W i → (G.neighborFinset v \ W i).card ≤ max a (⌈ρlo * h⌉₊ + Z.card) := by
  intro Z degree low band W hTotal hLight hSmall
  have hLow : low ⊆ Z := filter_subset _ _
  have hW := absorb_assigned_cores_partition U low assign hDis hLow
  have hRemain : ((univ.biUnion W)ᶜ : Finset V) = Z.filter (fun v => ρlo * h ≤ degree v) := by
    change ((univ.biUnion (absorbAssignedCores U low assign))ᶜ : Finset V) = _
    rw [hW.2.1]
    change Z \ low = _
    ext v
    simp only [low,mem_sdiff,mem_filter]
    exact ⟨fun ⟨hv,hn⟩ => ⟨hv,le_of_not_gt (fun hl => hn ⟨hv,hl⟩)⟩,
      fun ⟨hv,hl⟩ => ⟨hv,fun hn => hn.2.not_ge hl⟩⟩
  have hBand : band ⊆ (univ.biUnion W)ᶜ := by
    rw [hRemain]
    intro v hv
    obtain ⟨hZ,hlo,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hZ,hlo⟩
  have hFinal := absorb_assigned_cores_partition W band assign hW.1 hBand
  have hHigh : ((univ.biUnion (absorbAssignedCores W band assign))ᶜ : Finset V) =
      Z.filter (fun v => ρhi * h ≤ degree v) := by
    rw [hFinal.2.1,hRemain]
    ext v
    simp only [band,mem_sdiff,mem_filter]
    have he := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) h)
    constructor
    · rintro ⟨⟨hv,hvLo⟩,hNot⟩
      exact ⟨hv,le_of_not_gt (fun hvHi => hNot ⟨hv,hvLo,hvHi⟩)⟩
    · rintro ⟨hv,hvHi⟩
      exact ⟨⟨hv,he.trans hvHi⟩,fun hn => hn.2.2.not_ge hvHi⟩
  have hCap (ρ : ℝ) (hPos : 0 < ρ) :
      (Z.filter (fun v => ρ * h ≤ degree v)).card ≤ ⌈(c : ℝ) / ρ⌉₊ := by
    have he := (exceptional_degree_high_card Z degree ρ c h hPos hh hTotal).trans (Nat.le_ceil _)
    exact_mod_cast he
  have hCapLo := hCap ρlo hlo
  have hBcard := (card_le_card hBand).trans (hRemain.symm ▸ hCapLo)
  have hProd := (Nat.mul_le_mul_right Z.card hBcard)
  have hMass := absorbed_star_mass_le_band_add G U assign low band
  have hMass' : exceptionalStarMass band (outsideAssignedStar W assign) G ≤
      (∑ v ∈ band, degree v) + ⌈(c : ℝ) / ρlo⌉₊ * Z.card := by
    exact hMass.trans (Nat.add_le_add_left hProd _)
  refine ⟨hRemain.symm ▸ hCapLo,hBand,hHigh.symm ▸ hCap ρhi (hlo.trans_le hρ),by omega,?_⟩
  apply absorb_assigned_cores_exterior G U low assign a (⌈ρlo * h⌉₊ + Z.card) hCore
  intro v hv
  have he : (degree v : ℝ) < ρlo * h := (mem_filter.mp hv).2
  have hd : degree v ≤ ⌈ρlo * h⌉₊ := by exact_mod_cast he.le.trans (Nat.le_ceil _)
  exact (exterior_degree_le_other_cores_add_exceptional G U assign v).trans (Nat.add_le_add_right hd _)

end OverfullWork.ChenShan
