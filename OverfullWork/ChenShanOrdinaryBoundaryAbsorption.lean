module

public import OverfullWork.ChenShanOrdinaryBoundaryCompletion
public import OverfullWork.ChenShanExceptionalAbsorption

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph MultiGraph KLOS ShannonColouring
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] [Nonempty I]

noncomputable local instance (priority := high) ordinaryAbsorptionLabelDecidableEq (A B : Type*) :
    DecidableEq (Sym2 (A ⊕ B)) := Classical.decEq _

theorem CompressedOrdinaryMatching.pattern_core_eq_absorbed
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (i : I) :
    C.patternCore i = absorbAssignedCores U ((univ.biUnion U)ᶜ : Finset V) C.patternPart i := by
  ext v
  simp only [CompressedOrdinaryMatching.patternCore,absorbAssignedCores,mem_filter,mem_univ,true_and,mem_union]
  constructor
  · intro hv
    by_cases hOut : v ∈ ((univ.biUnion U)ᶜ : Finset V)
    · exact Or.inr ⟨hOut,hv⟩
    · have hIn : v ∈ univ.biUnion U := by simpa using hOut
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hIn
      exact Or.inl (((C.pattern_part_of_core hDis j v hj).symm.trans hv) ▸ hj)
  · rintro (h | ⟨_,h⟩)
    · exact C.pattern_part_of_core hDis i v h
    · exact h

private theorem support_degree_eq_of_regular_of_simple (R : MultiGraph V) (h : ℕ)
    (hReg : R.IsRegularOfDegree h) (hSimple : ∀ e, R.mult e ≤ 1) (v : V) :
    R.supportGraph.degree v = h := by
  rw [← degree_ofSimpleGraph,of_supportGraph R hSimple]
  exact hReg v

private theorem degree_induce_eq_neighbor_inter (G : SimpleGraph V) (S : Finset V) (v : ↥S) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  rw [← card_neighborFinset_eq_degree]
  apply card_bij (fun w _ => w.val)
  · intro w hw
    exact mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.induce (S : Set V)) v w).mp hw),w.property⟩
  · intro w _ w' _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hAdj,hS⟩ := mem_inter.mp hw
    exact ⟨⟨w,hS⟩,(mem_neighborFinset (G.induce (S : Set V)) v ⟨w,hS⟩).mpr
      ((mem_neighborFinset G _ _).mp hAdj),rfl⟩

/-- Absorb the exceptional vertices into the parts prescribed by the
frequent pattern. The reserved exceptional-to-core bundles guarantee
the degree bound at every newly absorbed vertex. -/
theorem ordinary_boundary_absorb_reserved_exceptions
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j))
    (hEmpty : C.pattern.internalPairs = ∅)
    (R : MultiGraph V) (h a r₀ : ℕ) (hReg : R.IsRegularOfDegree h) (hSimple : ∀ e, R.mult e ≤ 1)
    (hMin : ∀ i (v : ↥(U i)), h - a ≤ (R.supportGraph.induce (U i : Set V)).degree v)
    (hReserved : ∀ b, ordinaryPatternUses b C.pattern = true →
      r₀ ≤ (ordinaryPatternBundleEdges R.supportGraph U b).card)
    (ν τ : ℝ) (hν : 0 ≤ ν) (hνOne : ν ≤ 1) (hτ : 0 ≤ τ) (hτHalf : τ ≤ 1 / 2)
    (hExp : ∀ i, ExpandsInside (R.supportGraph.induce (U i : Set V)) ν τ univ)
    (hWindow : ∀ i, 4 * (((univ.biUnion U)ᶜ : Finset V).card : ℝ) ≤ τ * (U i).card)
    (hSurplus : ∀ i, 8 * (((univ.biUnion U)ᶜ : Finset V).card : ℝ) ≤ ν * (U i).card) :
    (Pairwise fun i j => Disjoint (C.patternCore i) (C.patternCore j)) ∧
    univ.biUnion C.patternCore = univ ∧
    (∀ i, U i ⊆ C.patternCore i) ∧
    (∀ i (v : ↥(C.patternCore i)),
      h - max a (h-r₀) ≤ (R.supportGraph.induce (C.patternCore i : Set V)).degree v) ∧
    ∀ i, ExpandsInside (R.supportGraph.induce (C.patternCore i : Set V)) (ν/2) (2*τ) univ := by
  let Z : Finset V := (univ.biUnion U)ᶜ
  have hEq : C.patternCore = absorbAssignedCores U Z C.patternPart :=
    funext (C.pattern_core_eq_absorbed hDis)
  rw [hEq]
  obtain ⟨hPart,hCompl,_⟩ := absorb_assigned_cores_partition U Z C.patternPart hDis Subset.rfl
  have hPartition : univ.biUnion (absorbAssignedCores U Z C.patternPart) = univ := by
    have he : ((univ.biUnion (absorbAssignedCores U Z C.patternPart))ᶜ : Finset V) = ∅ := by
      rw [hCompl]
      exact sdiff_self
    simpa using congrArg (fun P : Finset V => Pᶜ) he
  have hOld (i : I) (v : V) (hv : v ∈ U i) :
      (R.supportGraph.neighborFinset v \ U i).card ≤ a := by
    have hDeg := degree_induce_eq_neighbor_inter R.supportGraph (U i) ⟨v,hv⟩
    have hPart := card_sdiff_add_card_inter (R.supportGraph.neighborFinset v) (U i)
    rw [card_neighborFinset_eq_degree,support_degree_eq_of_regular_of_simple R h hReg hSimple] at hPart
    have hm := hMin i ⟨v,hv⟩
    rw [hDeg] at hm
    change h - a ≤ (R.supportGraph.neighborFinset v ∩ U i).card at hm
    omega
  have hNew (v : V) (hv : v ∈ Z) :
      (R.supportGraph.neighborFinset v \ U (C.patternPart v)).card ≤ h-r₀ := by
    let z : ↥Z := ⟨v,hv⟩
    let b : OrdinaryPatternBundle I ↥Z := .inl (z,C.pattern.assignedCore z)
    have hUse : ordinaryPatternUses b C.pattern = true := by
      simp [ordinaryPatternUses,b,OrdinaryBoundaryPattern.paired,hEmpty]
    have hCap := hReserved b hUse
    rw [show C.patternPart v = C.pattern.assignedCore z from dite_eq_left hv]
    change r₀ ≤ ((R.supportGraph.neighborFinset v ∩ U (C.pattern.assignedCore z)).map
      (Sym2.mkEmbedding v)).card at hCap
    rw [card_map] at hCap
    have hPart := card_sdiff_add_card_inter (R.supportGraph.neighborFinset v) (U (C.pattern.assignedCore z))
    rw [card_neighborFinset_eq_degree,support_degree_eq_of_regular_of_simple R h hReg hSimple] at hPart
    omega
  have hExt := absorb_assigned_cores_exterior R.supportGraph U Z C.patternPart a (h-r₀) hOld hNew
  refine ⟨hPart,hPartition,absorb_assigned_cores_subset U Z C.patternPart,?_,?_⟩
  · intro i v
    rw [degree_induce_eq_neighbor_inter]
    have hD := card_sdiff_add_card_inter (R.supportGraph.neighborFinset v.val)
      (absorbAssignedCores U Z C.patternPart i)
    rw [card_neighborFinset_eq_degree,support_degree_eq_of_regular_of_simple R h hReg hSimple] at hD
    have he := hExt i v.val v.property
    omega
  · intro i
    exact absorb_assigned_cores_expansion R.supportGraph U Z C.patternPart i ν τ hν hνOne hτ hτHalf
      hDis Subset.rfl (hExp i) (hWindow i) (hSurplus i)

/-- A union of enlarged parts is a whole cut of the original cores,
with each exceptional singleton placed on its assigned side. -/
theorem CompressedOrdinaryMatching.enlarged_union_eq_whole_cut
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)
    (A : Finset I) :
    let S := A.image Sum.inl ∪
      ((univ : Finset ↥((univ.biUnion U)ᶜ : Finset V)).filter
        (fun z => C.pattern.assignedCore z ∈ A)).image Sum.inr
    ordinaryPatternWholeCut U S = A.biUnion C.patternCore := by
  intro S
  ext v
  have hV : v ∈ A.biUnion C.patternCore ↔ C.patternPart v ∈ A := by
    simp [mem_biUnion,CompressedOrdinaryMatching.patternCore]
  rw [hV]
  by_cases hv : v ∈ ((univ.biUnion U)ᶜ : Finset V)
  · simp [ordinaryPatternWholeCut,S,ordinary_cut_label_of_exception U hv,
      CompressedOrdinaryMatching.patternPart,hv]
    refine ⟨fun h => h.choose_spec,?_⟩
    intro h
    exact ⟨fun j hj => (mem_compl.mp hv) (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩),h⟩
  · have he : ordinaryCutLabel U v = Sum.inl ((ordinaryQuotient U).part v) := dite_eq_right hv
    simp [ordinaryPatternWholeCut,S,he,CompressedOrdinaryMatching.patternPart,hv]

/-- The reserved pattern counts every crossing of its joining graph
when exceptional vertices are placed on their assigned sides. -/
theorem CompressedOrdinaryMatching.enlarged_union_joining_cut_le
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)
    (R : MultiGraph V) (r₀ : ℕ)
    (hReserve : ∀ S, r₀ * C.pattern.cutCrossings S ≤ R.cutSize (ordinaryPatternWholeCut U S))
    (A : Finset I) :
    r₀ * OddCutDeficit.cutEdges C.pattern.joinGraph A ≤ R.cutSize (A.biUnion C.patternCore) := by
  let S := A.image Sum.inl ∪
    ((univ : Finset ↥((univ.biUnion U)ᶜ : Finset V)).filter
      (fun z => C.pattern.assignedCore z ∈ A)).image Sum.inr
  have hCross : OddCutDeficit.cutEdges C.pattern.joinGraph A ≤ C.pattern.cutCrossings S := by
    rw [OddCutDeficit.cutEdges_eq_multigraph,← boundary_matching_cut_eq]
    apply card_le_card_of_injOn (Sym2.map Sum.inl) ?_ (fun _ _ _ _ h =>
      Sym2.map.injective Sum.inl_injective h)
    intro e he
    obtain ⟨he,hCut⟩ := mem_filter.mp (show e ∈ C.pattern.joinGraph.edgeFinset.filter (boundaryCrosses A) from he)
    have he' := mem_edgeFinset.mp he
    change e ∈ (fromEdgeSet (Subtype.val '' (C.pattern.joiningPairs :
      Set {e : Sym2 I // ¬e.IsDiag}))).edgeSet at he'
    rw [edgeSet_fromEdgeSet] at he'
    obtain ⟨b,hb,rfl⟩ := he'.1
    apply mem_filter.mpr
    refine ⟨mem_union_right _ (mem_image.mpr ⟨b,hb,rfl⟩),?_⟩
    have hLabel (i : I) : Sum.inl i ∈ S ↔ i ∈ A := by simp [S]
    generalize hb' : b.val = e at hCut ⊢
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [Sym2.map_mk,boundary_crosses_mk]
      rw [boundary_crosses_mk] at hCut
      simpa only [CopyCrosses,hLabel] using hCut
  have h := (Nat.mul_le_mul_left r₀ hCross).trans (hReserve S)
  change r₀ * OddCutDeficit.cutEdges C.pattern.joinGraph A ≤ R.cutSize (ordinaryPatternWholeCut U S)
    at h
  rwa [C.enlarged_union_eq_whole_cut A] at h

/-- Joining edges of the old cores continue to join the corresponding
parts after every exceptional vertex is absorbed. -/
theorem CompressedOrdinaryMatching.joining_bundle_le_enlarged
    {M : SimpleGraph V} {U : I → Finset V} (C : CompressedOrdinaryMatching M U)
    (G : SimpleGraph V) (b : Sym2 I) :
    ordinaryJoiningBundle G U b ⊆ ordinaryJoiningBundle G C.patternCore b := by
  have hDis' : Pairwise fun i j => Disjoint (C.patternCore i) (C.patternCore j) := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hne (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2)
  have hPart (v : V) : v ∈ C.patternCore (C.patternPart v) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hLabel (v : V) (hv : v ∈ univ.biUnion U) :
      (ordinaryQuotient C.patternCore).part v = (ordinaryQuotient U).part v := by
    have hOut : v ∉ ((univ.biUnion U)ᶜ : Finset V) := fun hn => (mem_compl.mp hn) hv
    rw [ordinaryQuotient_part C.patternCore hDis' (C.patternPart v) (hPart v)]
    exact dite_eq_right hOut
  intro e he
  obtain ⟨heG,heU,heB⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨heG,fun v _ => mem_biUnion.mpr ⟨_,mem_univ _,hPart v⟩,?_⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    rw [Sym2.map_mk,hLabel x (heU x (by simp)),hLabel y (heU y (by simp)),← Sym2.map_mk]
    exact heB

end OverfullWork.ChenShan
