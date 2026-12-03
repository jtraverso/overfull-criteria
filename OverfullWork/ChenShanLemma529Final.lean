module

public import OverfullWork.ChenShanLemma529Restore

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring MultiGraph.GeneralCopies
open scoped Classical

variable {V I : Type*}

private theorem lemma529_refine_partition {X Y E : Type*} (F : Finset E)
    (A : X → Finset E) (B : Y → Finset E) (group : Y → X)
    (hA : ∀ e ∈ F, ∃! i, e ∈ A i)
    (hSub : ∀ j, B j ⊆ A (group j))
    (hB : ∀ i e, e ∈ A i → ∃! j, group j = i ∧ e ∈ B j) :
    ∀ e ∈ F, ∃! j, e ∈ B j := by
  intro e he
  obtain ⟨i,hi,hiU⟩ := hA e he
  obtain ⟨j,hj,hjU⟩ := hB i e hi
  exact ⟨j,hj.2,fun k hk => hjU k ⟨hiU (group k) (hSub k hk),hk⟩⟩

private theorem lemma529_group_partition {J : Type*} [Fintype J] [DecidableEq J]
    (P Q : Finset J) (f : ↥(P \ Q) ≃ ↥(Q \ P)) :
    let T := P ∩ Q
    let Z := (P ∪ Q)ᶜ
    let A := P \ Q
    let group : ↥T ⊕ ↥Z ⊕ ↥A → Finset J :=
      Sum.elim (fun i => {i.val}) (Sum.elim (fun i => {i.val}) (fun i => {i.val,(f i).val}))
    ∀ i, ∃! j, i ∈ group j := by
  intro T Z A group i
  have hT (j : ↥T) : i ∈ group (.inl j) ↔ i = j.val := mem_singleton
  have hZ (j : ↥Z) : i ∈ group (.inr (.inl j)) ↔ i = j.val := mem_singleton
  have hA (j : ↥A) : i ∈ group (.inr (.inr j)) ↔ i = j.val ∨ i = (f j).val := by
    change i ∈ ({j.val,(f j).val} : Finset J) ↔ _
    simp only [mem_insert,mem_singleton]
  by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q
  · let j : ↥T := ⟨i,mem_inter.mpr ⟨hp,hq⟩⟩
    refine ⟨.inl j,(hT j).mpr rfl,?_⟩
    rintro (k | k | k) hk
    · exact congrArg Sum.inl (Subtype.ext ((hT k).mp hk).symm)
    · exact (mem_compl.mp k.property (mem_union_left _ (((hZ k).mp hk) ▸ hp))).elim
    · rcases (hA k).mp hk with he | he
      · exact ((mem_sdiff.mp k.property).2 (he ▸ hq)).elim
      · exact ((mem_sdiff.mp (f k).property).2 (he ▸ hp)).elim
  · let j : ↥A := ⟨i,mem_sdiff.mpr ⟨hp,hq⟩⟩
    refine ⟨.inr (.inr j),(hA j).mpr (Or.inl rfl),?_⟩
    rintro (k | k | k) hk
    · exact (hq (((hT k).mp hk).symm ▸ (mem_inter.mp k.property).2)).elim
    · exact (mem_compl.mp k.property (mem_union_left _ (((hZ k).mp hk) ▸ hp))).elim
    · rcases (hA k).mp hk with he | he
      · exact congrArg (fun j => Sum.inr (Sum.inr j)) (Subtype.ext he.symm)
      · exact ((mem_sdiff.mp (f k).property).2 (he ▸ hp)).elim
  · let j : ↥(Q \ P) := ⟨i,mem_sdiff.mpr ⟨hq,hp⟩⟩
    let k := f.symm j
    have he : (f k).val = i := congrArg Subtype.val (f.apply_symm_apply j)
    refine ⟨.inr (.inr k),(hA k).mpr (Or.inr he.symm),?_⟩
    rintro (l | l | l) hl
    · exact (hp (((hT l).mp hl).symm ▸ (mem_inter.mp l.property).1)).elim
    · exact (mem_compl.mp l.property (mem_union_right _ (((hZ l).mp hl) ▸ hq))).elim
    · rcases (hA l).mp hl with hl | hl
      · exact ((mem_sdiff.mp l.property).2 (hl ▸ hq)).elim
      · exact congrArg (fun j => Sum.inr (Sum.inr j))
          (f.injective (Subtype.ext (hl.symm.trans he.symm)))
  · let j : ↥Z := ⟨i,mem_compl.mpr (fun hi => (mem_union.mp hi).elim hp hq)⟩
    refine ⟨.inr (.inl j),(hZ j).mpr rfl,?_⟩
    rintro (k | k | k) hk
    · exact (hp (((hT k).mp hk).symm ▸ (mem_inter.mp k.property).1)).elim
    · exact congrArg (fun j => Sum.inr (Sum.inl j)) (Subtype.ext ((hZ k).mp hk).symm)
    · rcases (hA k).mp hk with he | he
      · exact (hp (he.symm ▸ (mem_sdiff.mp k.property).1)).elim
      · exact (hq (he.symm ▸ (mem_sdiff.mp (f k).property).1)).elim

private theorem lemma529_biUnion_partition {J X E : Type*} [DecidableEq E] (F : Finset E)
    (C : J → Finset E) (g : X → Finset J)
    (hC : ∀ x ∈ F, ∃! i, x ∈ C i)
    (hG : ∀ i, ∃! j, i ∈ g j) :
    ∀ x ∈ F, ∃! j, x ∈ (g j).biUnion C := by
  intro x hx
  obtain ⟨i,hi,hiU⟩ := hC x hx
  obtain ⟨j,hj,hjU⟩ := hG i
  refine ⟨j,mem_biUnion.mpr ⟨i,hj,hi⟩,?_⟩
  intro k hk
  obtain ⟨l,hl,hxl⟩ := mem_biUnion.mp hk
  exact hjU k ((hiU l hxl) ▸ hl)

private theorem lemma529_phys_union_matching (A B : Finset (Sym2 V))
    (hA : ∀ v : V, (A.filter (fun x => v ∈ x)).card ≤ 1)
    (hB : ∀ v : V, (B.filter (fun x => v ∈ x)).card ≤ 1)
    (hDis : Disjoint (A.biUnion Sym2.toFinset) (B.biUnion Sym2.toFinset)) :
    ∀ v : V, ((A ∪ B).filter (fun x => v ∈ x)).card ≤ 1 := by
  intro v
  by_cases hv : v ∈ A.biUnion Sym2.toFinset
  · have hz : B.filter (fun x => v ∈ x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hvx⟩ := mem_filter.mp hx
      exact Finset.disjoint_left.mp hDis hv (mem_biUnion.mpr ⟨x,hx,Sym2.mem_toFinset.mpr hvx⟩)
    rw [filter_union,hz,union_empty]
    exact hA v
  · have hz : A.filter (fun x => v ∈ x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hvx⟩ := mem_filter.mp hx
      exact hv (mem_biUnion.mpr ⟨x,hx,Sym2.mem_toFinset.mpr hvx⟩)
    rw [filter_union,hz,empty_union]
    exact hB v

private theorem lemma529_phys_disjoint (A B : Finset (Sym2 V))
    (hDis : Disjoint (A.biUnion Sym2.toFinset) (B.biUnion Sym2.toFinset)) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  let v := (endpoints x).1
  have hv : v ∈ x.toFinset := by
    rw [Sym2.mem_toFinset]
    have ht : v ∈ s((endpoints x).1,(endpoints x).2) := Sym2.mem_iff.mpr (Or.inl rfl)
    rwa [endpoints_eq] at ht
  exact Finset.disjoint_left.mp hDis (mem_biUnion.mpr ⟨x,hx,hv⟩) (mem_biUnion.mpr ⟨x,hy,hv⟩)


private theorem lemma529_strip_physical_circuit (part : V → I) (virt : Bool → I × I)
    {h : ℕ} (C : Finset (Lemma529Edge V h)) (hZero : C.toRight = ∅)
    (hCirc : IsQuotientCircuit (lemma529AugmentedEnds part virt) C) :
    IsQuotientCircuit (fun x : Sym2 V => (part (endpoints x).1,part (endpoints x).2)) C.toLeft := by
  let e := Function.Embedding.inl (α := Sym2 V) (β := Bool × Fin h)
  let ends := @lemma529AugmentedEnds V I part virt h
  let E := fun x : Sym2 V => (part (endpoints x).1,part (endpoints x).2)
  have hC : C = C.toLeft.map e := by
    ext x
    cases x with
    | inl x =>
      exact ⟨fun hx => mem_map.mpr ⟨x,mem_toLeft.mpr hx,rfl⟩,fun hx => by
        obtain ⟨y,hy,he⟩ := mem_map.mp hx
        have hEq : y = x := Sum.inl.inj he
        exact hEq ▸ mem_toLeft.mp hy⟩
    | inr x =>
      constructor
      · intro hx
        have hn := mem_toRight.mpr hx
        rw [hZero] at hn
        exact (notMem_empty _ hn).elim
      · intro hx
        obtain ⟨y,_,hy⟩ := mem_map.mp hx
        exact (Sum.inl_ne_inr hy).elim
  have hInc (q : I) :
      quotientIncidences ends C q = (quotientIncidences E C.toLeft q).map e := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxC,hxI⟩ := mem_filter.mp hx
      rw [hC] at hxC
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hxC
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,hxI⟩,rfl⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_toLeft.mp (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have hSupport : quotientCopySupport ends C = quotientCopySupport E C.toLeft := by
    ext q r
    simp only [quotientCopySupport,fromEdgeSet_adj,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x,hx,he⟩,hn⟩
      rw [hC] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact ⟨⟨y,hy,he⟩,hn⟩
    · rintro ⟨⟨y,hy,he⟩,hn⟩
      exact ⟨⟨Sum.inl y,mem_toLeft.mp hy,he⟩,hn⟩
  refine ⟨?_,?_,?_⟩
  · have h := hCirc.1
    rwa [hC,map_nonempty] at h
  · intro q hq
    have h := hCirc.2.1 q (by rw [hInc,map_nonempty]; exact hq)
    rwa [hInc,card_map] at h
  · intro q r hq hr
    rw [← hSupport]
    exact hCirc.2.2 q r (by rw [hInc,map_nonempty]; exact hq) (by rw [hInc,map_nonempty]; exact hr)

private theorem lemma529_simple_perfect_projection [Fintype I] {E : Type*}
    (ends : E → I × I) (M : Finset E) (hLoop : ∀ x ∈ M, (ends x).1 ≠ (ends x).2)
    (hDegree : ∀ i, (quotientIncidences ends M i).card = 1) :
    Set.InjOn (fun x => s((ends x).1,(ends x).2)) M ∧
      ∀ i, ∃! j, (quotientCopySupport ends M).Adj i j := by
  have hInj : Set.InjOn (fun x => s((ends x).1,(ends x).2)) M := by
    intro x hx y hy he
    have hyI : Incident ends y (ends x).1 := by
      rcases (Sym2.mk_eq_mk_iff (p := ends x) (q := ends y)).mp he with h | h
      · exact Or.inl (congrArg Prod.fst h).symm
      · exact Or.inr (congrArg Prod.fst h).symm
    exact card_le_one.mp (hDegree (ends x).1).le x (mem_filter.mpr ⟨hx,Or.inl rfl⟩)
      y (mem_filter.mpr ⟨hy,hyI⟩)
  refine ⟨hInj,fun q => degree_eq_one_iff_existsUnique_adj.mp ?_⟩
  rw [quotient_copy_support_degree_eq_incidence ends M hLoop hInj,hDegree]


/-- The conclusion of Lemma 5.29 on physical edges. The first h classes
project injectively to matchings or stars. The surplus classes project
to circuits, with the original edge copies retained. -/
def HasLemma529Partition (G : SimpleGraph V) [Fintype V] (part : V → I) (h : ℕ) : Prop :=
  let ends := fun x : Sym2 V => (part (endpoints x).1,part (endpoints x).2)
  let joining := G.edgeFinset.filter (fun x => (ends x).1 ≠ (ends x).2)
  ∃ (l : ℕ) (M : Fin h → Finset (Sym2 V)) (S : Fin l → Finset (Sym2 V)),
    (∀ i, M i ⊆ joining ∧ (∀ v, ((M i).filter (fun x => v ∈ x)).card ≤ 1) ∧
      Set.InjOn (fun x => s((ends x).1,(ends x).2)) (M i) ∧
      ((∀ q, ∃! r, (quotientCopySupport ends (M i)).Adj q r) ∨
        ∃ c, ∀ q r, (quotientCopySupport ends (M i)).Adj q r ↔ q ≠ r ∧ (q = c ∨ r = c))) ∧
    (∀ i, S i ⊆ joining ∧ (∀ v, ((S i).filter (fun x => v ∈ x)).card ≤ 1) ∧
      IsQuotientCircuit ends (S i) ∧ (S i).card ≤ 4) ∧
    (∀ x ∈ joining, ∃! i : Fin h ⊕ Fin l, x ∈ Sum.elim M S i)

set_option maxHeartbeats 850000 in
/-- Assemble the restored circuits and the Hall pairing into the full
partition, including all surplus circuits and the exact count h. -/
theorem lemma529_partition_of_restored_circuits [Fintype V] [Fintype I] [Nonempty I]
    {s h m : ℕ} (G : SimpleGraph V) (U : I → Finset V) (e : Fin 4 ≃ I)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (a : ℕ) (ha : 12*a ≤ s)
    (hExterior : ∀ i v, v ∈ U i → crossingIncidence (MultiGraph.ofSimpleGraph G) (U i) v ≤ a)
    (C : Fin m ⊕ (Fin s × Bool) → Finset (Lemma529Edge V h))
    (hC : let part := (ordinaryQuotient U).part
      let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
      ∀ i, C i ⊆ lemma529AugmentedEdges part G.edgeFinset h ∧
        IsQuotientCircuit (lemma529AugmentedEnds part virt) (C i) ∧
        RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) (C i))
    (hUnique : ∀ x ∈ lemma529AugmentedEdges (ordinaryQuotient U).part G.edgeFinset h, ∃! i, x ∈ C i)
    (j : Fin s ↪ Fin h) (hR : ∀ c b, (C (.inr (c,b))).toRight = {(b,j c)}) :
    HasLemma529Partition G (ordinaryQuotient U).part h := by
  let part := (ordinaryQuotient U).part
  let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
  let ends := fun x : Sym2 V => (part (endpoints x).1,part (endpoints x).2)
  let joining := G.edgeFinset.filter (fun x => (ends x).1 ≠ (ends x).2)
  let J := Fin m ⊕ (Fin s × Bool)
  let P := lemma529VirtualCircuitIndices C false
  let Q := lemma529VirtualCircuitIndices C true
  let A := P \ Q
  let T := P ∩ Q
  let Z := (P ∪ Q)ᶜ
  let X := ↥T ⊕ ↥Z ⊕ ↥A
  let phys (i : J) := (C i).toLeft
  have hFour : Fintype.card I = 4 := by simpa using (Fintype.card_congr e).symm
  have hCounts := lemma529_restored_virtual_family_counts part virt G.edgeFinset C
    (fun i => ⟨(hC i).1,(hC i).2.2⟩) hUnique j hR
  have hCardP : P.card = h := hCounts.1 false
  obtain ⟨f,hf⟩ := exists_lemma529_restored_path_pairing G U e hDis hCover a ha hExterior C hC hUnique j hR
  change ↥A ≃ ↥(Q \ P) at f
  have hPhysSub (i : J) : phys i ⊆ joining :=
    fun _ hx => inl_mem_disjSum.mp ((hC i).1 (mem_toLeft.mp hx))
  have hPhysMatch (i : J) : ∀ v : V, ((phys i).filter (fun x => v ∈ x)).card ≤ 1 :=
    (lemma529_compatible_circuit_lifts part virt G.edgeFinset h (C i) (hC i).1 (hC i).2.2).1
  have hPhysUnique : ∀ x ∈ joining, ∃! i, x ∈ phys i := by
    intro x hx
    obtain ⟨i,hi,hu⟩ := hUnique (.inl x) (inl_mem_disjSum.mpr hx)
    exact ⟨i,mem_toLeft.mpr hi,fun k hk => hu k (mem_toLeft.mp hk)⟩
  let pairEdges (i : ↥A) := phys i.val ∪ phys (f i).val
  have hPairSub (i : ↥A) : pairEdges i ⊆ joining :=
    union_subset (hPhysSub i.val) (hPhysSub (f i).val)
  have hPairMatch (i : ↥A) : ∀ v : V, ((pairEdges i).filter (fun x => v ∈ x)).card ≤ 1 :=
    lemma529_phys_union_matching _ _ (hPhysMatch i.val) (hPhysMatch (f i).val) (hf i)
  have hSingle (b : Bool) (i : J) (hi : i ∈ lemma529VirtualCircuitIndices C b)
      (hn : i ∉ lemma529VirtualCircuitIndices C (!b)) : ∃ j : Fin h, (C i).toRight = {(b,j)} :=
    lemma529_single_virtual_of_index part virt G.edgeFinset C i b (hC i).1 (hC i).2.2
      ((@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mpr ⟨hi,hn⟩)
  have hPairOdd (i : ↥A) : ∀ q, Odd (quotientIncidences ends (pairEdges i) q).card := by
    obtain ⟨j₀,h₀⟩ := hSingle false i.val (mem_sdiff.mp i.property).1 (mem_sdiff.mp i.property).2
    obtain ⟨j₁,h₁⟩ := hSingle true (f i).val (mem_sdiff.mp (f i).property).1 (mem_sdiff.mp (f i).property).2
    apply lemma529_paired_paths_odd_degrees part e G.edgeFinset (C i.val) (C (f i).val) j₀ j₁
      h₀ h₁ (lemma529_phys_disjoint _ _ (hf i))
    dsimp only
    intro L hL
    simp only [mem_insert,mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact hC i.val
    · exact hC (f i).val
  have hExtract (i : ↥A) := exists_lemma529_odd_quotient_forest ends (pairEdges i) hFour
    (fun x hx => (mem_filter.mp (hPairSub i hx)).2) (hPairOdd i)
  choose D hD hShape hInj hSD using hExtract
  choose l S hS hSCover using hSD
  have hSMem (i : ↥A) (k : Fin (l i)) (x : Sym2 V) (hx : x ∈ S i k) :
      x ∈ pairEdges i ∧ x ∉ D i :=
    (@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mp ((hS i k).1 hx)
  have hSCover' (i : ↥A) (x : Sym2 V) (hx : x ∈ pairEdges i) (hd : x ∉ D i) :
      ∃! k, x ∈ S i k :=
    hSCover i x ((@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mpr ⟨hx,hd⟩)
  have hBoth (i : ↥T) :
      Set.InjOn (fun x => s((ends x).1,(ends x).2)) (phys i.val) ∧
      ∀ q, ∃! r, (quotientCopySupport ends (phys i.val)).Adj q r := by
    refine lemma529_simple_perfect_projection ends (phys i.val)
      (fun x hx => (mem_filter.mp (hPhysSub i.val hx)).2) ?_
    apply lemma529_two_virtual_leave_perfect_matching part e G.edgeFinset h (C i.val)
      (hC i.val).1 (hC i.val).2.1 (hC i.val).2.2
    intro b
    have hi := mem_inter.mp i.property
    cases b
    · exact (mem_filter.mp hi.1).2
    · exact (mem_filter.mp hi.2).2
  have hNone (i : ↥Z) : IsQuotientCircuit ends (phys i.val) := by
    apply lemma529_strip_physical_circuit part virt (C i.val) _ (hC i.val).2.1
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hi := mem_compl.mp i.property
    apply hi
    cases hb : x.1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,⟨x.2,by simpa only [← hb,Prod.eta] using hx⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨x.2,by simpa only [← hb,Prod.eta] using hx⟩⟩)
  let Y := ↥T ⊕ ↥A
  let W := ↥Z ⊕ (Σ i : ↥A, Fin (l i))
  let M : Y → Finset (Sym2 V) := Sum.elim (fun i => phys i.val) D
  let R : W → Finset (Sym2 V) := Sum.elim (fun i => phys i.val) (fun i => S i.1 i.2)
  let group : X → Finset J :=
    Sum.elim (fun i => {i.val}) (Sum.elim (fun i => {i.val}) (fun i => {i.val,(f i).val}))
  let P₀ (i : X) := (group i).biUnion phys
  let owner : Y ⊕ W → X :=
    Sum.elim (Sum.elim Sum.inl (fun i => .inr (.inr i)))
      (Sum.elim (fun i => .inr (.inl i)) (fun i => .inr (.inr i.1)))
  let out := Sum.elim M R
  have hGroupT (i : ↥T) : P₀ (.inl i) = phys i.val := singleton_biUnion
  have hGroupZ (i : ↥Z) : P₀ (.inr (.inl i)) = phys i.val := singleton_biUnion
  have hGroupA (i : ↥A) : P₀ (.inr (.inr i)) = pairEdges i := by
    change ({i.val,(f i).val} : Finset J).biUnion phys = _
    rw [biUnion_insert,singleton_biUnion]
  have hSplitSub (i : Y ⊕ W) : out i ⊆ P₀ (owner i) := by
    rcases i with (i | i) | (i | ⟨i,k⟩)
    · change phys i.val ⊆ P₀ (.inl i)
      rw [hGroupT]
    · change D i ⊆ P₀ (.inr (.inr i))
      rw [hGroupA]
      exact hD i
    · change phys i.val ⊆ P₀ (.inr (.inl i))
      rw [hGroupZ]
    · change S i k ⊆ P₀ (.inr (.inr i))
      rw [hGroupA]
      exact fun x hx => (hSMem i k x hx).1
  have hSplitCover (i : X) (x : Sym2 V) (hx : x ∈ P₀ i) :
      ∃! k, owner k = i ∧ x ∈ out k := by
    rcases i with i | i | i
    · rw [hGroupT] at hx
      refine ⟨.inl (.inl i),⟨rfl,hx⟩,?_⟩
      rintro ((p | p) | (p | ⟨p,k⟩)) ⟨he,_⟩ <;> dsimp [owner] at he
      · exact congrArg (fun p => Sum.inl (Sum.inl p)) (Sum.inl.inj he)
      · contradiction
      · contradiction
      · contradiction
    · rw [hGroupZ] at hx
      refine ⟨.inr (.inl i),⟨rfl,hx⟩,?_⟩
      rintro ((p | p) | (p | ⟨p,k⟩)) ⟨he,_⟩ <;> dsimp [owner] at he
      · contradiction
      · exact (Sum.inr_ne_inl (Sum.inr.inj he)).elim
      · exact congrArg (fun p => Sum.inr (Sum.inl p)) (Sum.inl.inj (Sum.inr.inj he))
      · exact (Sum.inr_ne_inl (Sum.inr.inj he)).elim
    · rw [hGroupA] at hx
      by_cases hd : x ∈ D i
      · refine ⟨.inl (.inr i),⟨rfl,hd⟩,?_⟩
        rintro ((p | p) | (p | ⟨p,k⟩)) ⟨he,hxk⟩ <;> dsimp [owner] at he
        · contradiction
        · exact congrArg (fun p => Sum.inl (Sum.inr p)) (Sum.inr.inj (Sum.inr.inj he))
        · exact (Sum.inl_ne_inr (Sum.inr.inj he)).elim
        · have hp : p = i := Sum.inr.inj (Sum.inr.inj he)
          subst p
          exact ((hSMem i k x hxk).2 hd).elim
      · obtain ⟨k,hk,hku⟩ := hSCover' i x hx hd
        refine ⟨.inr (.inr ⟨i,k⟩),⟨rfl,hk⟩,?_⟩
        rintro ((p | p) | (p | ⟨p,t⟩)) ⟨he,hxk⟩ <;> dsimp [owner] at he
        · contradiction
        · have hp : p = i := Sum.inr.inj (Sum.inr.inj he)
          subst p
          exact (hd hxk).elim
        · exact (Sum.inl_ne_inr (Sum.inr.inj he)).elim
        · have hp : p = i := Sum.inr.inj (Sum.inr.inj he)
          subst p
          exact congrArg (fun k => Sum.inr (Sum.inr (Sigma.mk i k))) (hku t hxk)
  have hOut : ∀ x ∈ joining, ∃! i, x ∈ out i :=
    lemma529_refine_partition joining P₀ out owner
      (lemma529_biUnion_partition joining phys group hPhysUnique (lemma529_group_partition P Q f))
      hSplitSub hSplitCover
  have hM (i : Y) : M i ⊆ joining ∧ (∀ v : V, ((M i).filter (fun x => v ∈ x)).card ≤ 1) ∧
      Set.InjOn (fun x => s((ends x).1,(ends x).2)) (M i) ∧
      ((∀ q, ∃! r, (quotientCopySupport ends (M i)).Adj q r) ∨
        ∃ c, ∀ q r, (quotientCopySupport ends (M i)).Adj q r ↔ q ≠ r ∧ (q = c ∨ r = c)) := by
    cases i with
    | inl i => exact ⟨hPhysSub i.val,hPhysMatch i.val,(hBoth i).1,Or.inl (hBoth i).2⟩
    | inr i => exact ⟨(hD i).trans (hPairSub i),fun v =>
        (card_le_card (filter_subset_filter _ (hD i))).trans (hPairMatch i v), hInj i,hShape i⟩
  have hSurplus (i : W) : R i ⊆ joining ∧ (∀ v : V, ((R i).filter (fun x => v ∈ x)).card ≤ 1) ∧
      IsQuotientCircuit ends (R i) ∧ (R i).card ≤ 4 := by
    have hR' : R i ⊆ joining ∧ (∀ v : V, ((R i).filter (fun x => v ∈ x)).card ≤ 1) ∧
        IsQuotientCircuit ends (R i) := by
      rcases i with i | ⟨i,k⟩
      · exact ⟨hPhysSub i.val,hPhysMatch i.val,hNone i⟩
      · have hSub : S i k ⊆ pairEdges i := fun x hx => (hSMem i k x hx).1
        exact ⟨hSub.trans (hPairSub i),fun v =>
          (card_le_card (filter_subset_filter _ hSub)).trans (hPairMatch i v),(hS i k).2.1⟩
    exact ⟨hR'.1,hR'.2.1,hR'.2.2,
      (quotient_circuit_card_le_order ends (R i) (fun x hx => (mem_filter.mp (hR'.1 hx)).2)
        hR'.2.2).trans hFour.le⟩
  have hY : Fintype.card Y = h := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    have hc := card_sdiff_add_card_inter P Q
    change A.card + T.card = P.card at hc
    omega
  let eM := (Fintype.equivFinOfCardEq hY).symm
  let eS := (Fintype.equivFin W).symm
  let eOut := eM.sumCongr eS
  refine ⟨Fintype.card W,M ∘ eM,R ∘ eS,fun i => hM (eM i),fun i => hSurplus (eS i),?_⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := hOut x hx
  have hMap (p : Fin h ⊕ Fin (Fintype.card W)) :
      Sum.elim (M ∘ eM) (R ∘ eS) p = out (eOut p) := by cases p <;> rfl
  refine ⟨eOut.symm i,by
    change x ∈ Sum.elim (M ∘ eM) (R ∘ eS) (eOut.symm i)
    rwa [hMap,eOut.apply_symm_apply],?_⟩
  intro p hp
  apply eOut.injective
  rw [eOut.apply_symm_apply]
  change x ∈ Sum.elim (M ∘ eM) (R ∘ eS) p at hp
  rw [hMap] at hp
  exact hu (eOut p) hp


/-- Chen--Shan Lemma 5.29 with explicit sufficient ratios. The h primary
classes have matching-or-star projections on the four odd parts. -/
theorem chen_shan_lemma529 [Fintype V] [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (F : SimpleGraph I) (hI : Fintype.card I = 4)
    (hShape : (∀ i, ∃! j, F.Adj i j) ∨
      ∃ center, ∀ x y, F.Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center))
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (hPartsOdd : ∀ i, Odd (U i).card) (h a r₀ : ℕ)
    (hReg : (MultiGraph.ofSimpleGraph G).IsRegularOfDegree h)
    (hNo : (MultiGraph.ofSimpleGraph G).NoOddOverfull h)
    (hExterior : ∀ i v, v ∈ U i → crossingIncidence (MultiGraph.ofSimpleGraph G) (U i) v ≤ a)
    (hReserve : ∀ S : Finset I,
      r₀ * OddCutDeficit.cutEdges F S ≤ (MultiGraph.ofSimpleGraph G).cutSize (S.biUnion U))
    (hBundle : ∀ b ∈ F.edgeFinset, r₀ ≤ (ordinaryJoiningBundle G U b).card)
    (hSmall : 2600*a ≤ h) (hMass : 4*h ≤ 5*r₀) :
    HasLemma529Partition G (ordinaryQuotient U).part h := by
  let g := MultiGraph.ofSimpleGraph G
  have hOdd (X : Finset V) (hX : Odd X.card) : h ≤ g.cutSize X :=
    le_of_not_gt fun hc => (not_lt_of_ge (hNo X hX)) ((g.odd_overfull_iff_small_cut hReg X hX).mpr hc)
  by_cases hz : h = 0
  · subst h
    have hEmpty : G.edgeFinset = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      induction x using Sym2.inductionOn with
      | _ v w =>
        have hAdj : G.Adj v w := mem_edgeFinset.mp hx
        have hp := (G.degree_pos_iff_exists_adj v).mpr ⟨w,hAdj⟩
        have hZero := hReg v
        rw [MultiGraph.degree_ofSimpleGraph] at hZero
        omega
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
    intro x hx
    exact (notMem_empty _ (hEmpty ▸ (mem_filter.mp hx).1)).elim
  have ha : 1 ≤ a := by
    by_contra hn
    have ha : a = 0 := by omega
    let i : I := Classical.choice inferInstance
    let X := U i
    have hCut : g.cutSize X = ∑ v ∈ X, crossingIncidence g X v := by
      unfold MultiGraph.cutSize
      apply sum_congr rfl
      intro v hv
      rw [crossingIncidence,ite_eq_left hv]
    rw [sum_eq_zero (fun v hv => Nat.eq_zero_of_le_zero (ha ▸ hExterior i v hv))] at hCut
    exact hz (Nat.eq_zero_of_le_zero (hCut ▸ hOdd X (hPartsOdd i)))
  have hb : 2400*a + 200 ≤ h := by omega
  have hMargins := lemma529_initial_selection_margins h a r₀ hb hMass
  obtain ⟨e,star,H,hF,hG,hMatch,hPair,hProj,hUsed,hDecomp⟩ :=
    exists_lemma529_circuit_selection G U F hI hShape hDis hCover hPartsOdd h a r₀ hReg hOdd
      hExterior hReserve hBundle hb hMass
  obtain ⟨m,C,hC,hUnique,j,hJ⟩ :=
    exists_lemma529_restored_circuit_decomposition G U F e star (h/100) h hMargins.1 H
      hCover hF hG hMatch hPair hProj hUsed hDecomp
  exact lemma529_partition_of_restored_circuits G U e hDis hCover a (le_of_lt hMargins.2.1)
    hExterior C hC hUnique j hJ

end OverfullWork.ChenShan
