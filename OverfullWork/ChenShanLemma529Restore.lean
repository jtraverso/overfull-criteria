module

public import OverfullWork.ChenShanLemma529
public import OverfullWork.ChenShanEqualTriangle
public import OverfullWork.ChenShanParityForest

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring MultiGraph.GeneralCopies
open scoped Classical

variable {V I : Type*}

private theorem lemma529_physical_projection_parallel (part : V → I) (virt : Bool → I × I)
    {k : ℕ} {D : Finset (Lemma529Edge V k)} {x : Sym2 V} {a b : I}
    (hx : Sum.inl x ∈ D) (h : Sym2.map part x = s(a,b)) :
    Sum.inl x ∈ parallelBundle (lemma529AugmentedEnds part virt) D a b := by
  rw [mem_parallelBundle]
  refine ⟨hx,?_⟩
  have h' : s(part (endpoints x).1,part (endpoints x).2) = s(a,b) := by
    rw [← Sym2.map_mk,endpoints_eq]
    exact h
  exact (Sym2.mk_eq_mk_iff (p := (part (endpoints x).1,part (endpoints x).2)) (q := (a,b))).mp h'

/-- A physical edge and its parallel virtual copy give a compatible digon. -/
theorem lemma529_reserved_digon (part : V → I) (virt : Bool → I × I) {k : ℕ}
    (b : Bool) (j : Fin k) (x : Sym2 V) (hLoop : (virt b).1 ≠ (virt b).2)
    (hx : Sym2.map part x = s((virt b).1,(virt b).2)) :
    let C : Finset (Lemma529Edge V k) := {Sum.inl x,Sum.inr (b,j)}
    IsQuotientCircuit (lemma529AugmentedEnds part virt) C ∧
      RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) C := by
  intro C
  let ends := @lemma529AugmentedEnds V I part virt k
  let label := @lemma529IncidenceLabel V I part k
  have hX : Sum.inl x ∈ parallelBundle ends C (virt b).1 (virt b).2 :=
    lemma529_physical_projection_parallel part virt (by simp [C]) hx
  have hJ : Sum.inr (b,j) ∈ parallelBundle ends C (virt b).1 (virt b).2 :=
    (mem_parallelBundle _ _ _ _ _).mpr ⟨by simp [C],Or.inl (Prod.eta _)⟩
  have hC := parallel_pair_is_compatible_circuit ends label C _ _ _ _ hLoop hX hJ
    Sum.inl_ne_inr Sum.inl_ne_inr
  convert hC using 2 <;> ext z <;> simp [C,mem_insert,mem_singleton]

/-- The two physical arms of a reserved star and the opposite virtual
copy give a compatible triangle. -/
theorem lemma529_reserved_triangle (part : V → I) (virt : Bool → I × I) {k : ℕ}
    (b : Bool) (j : Fin k) (a : I) (x y : Sym2 V)
    (ha₁ : a ≠ (virt b).1) (ha₂ : a ≠ (virt b).2) (hLoop : (virt b).1 ≠ (virt b).2)
    (hx : Sym2.map part x = s(a,(virt b).1)) (hy : Sym2.map part y = s(a,(virt b).2))
    (hDis : Disjoint x.toFinset y.toFinset) :
    let C : Finset (Lemma529Edge V k) := {Sum.inl x,Sum.inl y,Sum.inr (b,j)}
    IsQuotientCircuit (lemma529AugmentedEnds part virt) C ∧
      RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) C := by
  intro C
  let ends := @lemma529AugmentedEnds V I part virt k
  let label := @lemma529IncidenceLabel V I part k
  have hX : Sum.inl x ∈ parallelBundle ends C a (virt b).1 :=
    lemma529_physical_projection_parallel part virt (by simp [C]) hx
  have hY : Sum.inl y ∈ parallelBundle ends C a (virt b).2 :=
    lemma529_physical_projection_parallel part virt (by simp [C]) hy
  have hJ : Sum.inr (b,j) ∈ parallelBundle ends C (virt b).1 (virt b).2 :=
    (mem_parallelBundle _ _ _ _ _).mpr ⟨by simp [C],Or.inl (Prod.eta _)⟩
  have hLabel (z : Sym2 V) : ∃ v ∈ z.toFinset, label a (.inl z) = .inl v := by
    change ∃ v ∈ z.toFinset, Sum.inl (if part (endpoints z).1 = a then (endpoints z).1 else (endpoints z).2) = Sum.inl v
    by_cases hz : part (endpoints z).1 = a
    · refine ⟨(endpoints z).1,?_,by simp [hz]⟩
      rw [Sym2.mem_toFinset]
      have hm : (endpoints z).1 ∈ s((endpoints z).1,(endpoints z).2) :=
        Sym2.mem_iff.mpr (Or.inl rfl)
      rwa [endpoints_eq] at hm
    · refine ⟨(endpoints z).2,?_,by simp [hz]⟩
      rw [Sym2.mem_toFinset]
      have hm : (endpoints z).2 ∈ s((endpoints z).1,(endpoints z).2) :=
        Sym2.mem_iff.mpr (Or.inr rfl)
      rwa [endpoints_eq] at hm
  obtain ⟨v,hv,hvx⟩ := hLabel x
  obtain ⟨w,hw,hwy⟩ := hLabel y
  have hLabels : label a (.inl x) ≠ label a (.inl y) := by
    rw [hvx,hwy]
    exact fun he => Finset.disjoint_left.mp hDis hv ((Sum.inl.inj he).symm ▸ hw)
  have hC := triangle_is_compatible_circuit ends label C _ _ _ ha₁ ha₂ hLoop _ _ _ hX hY hJ
    hLabels Sum.inl_ne_inr Sum.inl_ne_inr
  convert hC using 2 <;> ext z <;> simp [C,mem_insert,mem_singleton]


/-- Each reserved physical matching supplies one compatible circuit for
each virtual family. The two circuits partition the physical matching. -/
theorem exists_lemma529_reserved_circuit_pair [Fintype V] [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (e : Fin 4 ≃ I) (star : Bool)
    (H : Finset (Sym2 V)) (hCover : univ.biUnion U = univ) (hG : H ⊆ G.edgeFinset)
    (hMatch : ∀ x y, x ∈ H → y ∈ H → x ≠ y → Disjoint x.toFinset y.toFinset)
    (hProj : H.image (Sym2.map (ordinaryQuotient U).part) =
      (lemma529ReservedPairs star).image (fun p => s(e p.1,e p.2)))
    (hOne : ∀ p ∈ H.image (Sym2.map (ordinaryQuotient U).part),
      (H ∩ ordinaryJoiningBundle G U p).card = 1)
    {k : ℕ} (j : Fin k) :
    let part := (ordinaryQuotient U).part
    let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
    ∃ C : Bool → Finset (Lemma529Edge V k),
      (∀ b, IsQuotientCircuit (lemma529AugmentedEnds part virt) (C b) ∧
        RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) (C b) ∧
        (C b).toRight = {(b,j)}) ∧
      Disjoint (C false) (C true) ∧ (C false).toLeft ∪ (C true).toLeft = H := by
  intro part virt
  let project := Sym2.map part
  have h01 : s(e 0,e 1) ∈ H.image project := by
    rw [hProj]
    exact mem_image.mpr ⟨(0,1),by cases star <;> decide,rfl⟩
  obtain ⟨x,hx,hxProj,hRest⟩ := lemma529_reserved_matching_split G U e star H hCover hG hProj (hOne _ h01)
  change (H.erase x).image project = _ at hRest
  have hInj : Set.InjOn project H := by
    intro y hy z hz he
    have hMem : project y ∈ H.image project := mem_image_of_mem _ hy
    have hCard := hOne _ hMem
    have hBelongs (w : Sym2 V) (hw : w ∈ H) (heq : project w = project y) :
        w ∈ H ∩ ordinaryJoiningBundle G U (project y) := by
      exact mem_inter.mpr ⟨hw,mem_filter.mpr ⟨hG hw,by simp [hCover,heq,project,part]⟩⟩
    exact card_le_one.mp hCard.le y (hBelongs y hy rfl) z (hBelongs z hz he.symm)
  let A : Finset (Lemma529Edge V k) := {Sum.inl x,Sum.inr (false,j)}
  have hLabelNe (a b : Fin 4) (hn : a ≠ b) : e a ≠ e b := fun he => hn (e.injective he)
  have hA := lemma529_reserved_digon part virt false j x (hLabelNe 0 1 (by decide)) hxProj
  suffices ∃ B : Finset (Lemma529Edge V k),
      IsQuotientCircuit (lemma529AugmentedEnds part virt) B ∧
      RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) B ∧
      B.toLeft = H.erase x ∧ B.toRight = {(true,j)} by
    obtain ⟨B,hB,hBC,hBL,hBR⟩ := this
    refine ⟨fun b => if b then B else A,?_,?_,?_⟩
    · intro b
      cases b
      · exact ⟨hA.1,hA.2,by change A.toRight = _; ext w; simp only [A,mem_toRight,mem_insert,mem_singleton,reduceCtorEq,false_or,Sum.inr.injEq]⟩
      · exact ⟨hB,hBC,hBR⟩
    · change Disjoint A B
      apply Finset.disjoint_left.mpr
      intro u hu huB
      rcases mem_insert.mp hu with h | h
      · subst u
        have hh := mem_toLeft.mpr huB
        rw [hBL] at hh
        exact notMem_erase x H hh
      · have huEq : u = Sum.inr (false,j) := mem_singleton.mp h
        subst u
        have hh := mem_toRight.mpr huB
        rw [hBR] at hh
        simp at hh
    · change A.toLeft ∪ B.toLeft = _
      rw [hBL]
      have hAL : A.toLeft = {x} := by ext w; simp only [A,mem_toLeft,mem_insert,mem_singleton,reduceCtorEq,or_false,Sum.inl.injEq]
      rw [hAL,singleton_union,insert_erase hx]
  cases star
  · have hI : s(e 2,e 3) ∈ (H.erase x).image project := by rw [hRest]; simp
    obtain ⟨y,hy,hyProj⟩ := mem_image.mp hI
    have hR : H.erase x = {y} := by
      ext z
      constructor
      · intro hz
        have hP : project z = project y := by
          have hh := mem_image_of_mem project hz
          rw [hRest] at hh
          exact (mem_singleton.mp hh).trans hyProj.symm
        exact mem_singleton.mpr (hInj (mem_of_mem_erase hz) (mem_of_mem_erase hy) hP)
      · intro hz
        simpa only [mem_singleton.mp hz] using hy
    have hB := lemma529_reserved_digon part virt true j y (hLabelNe 2 3 (by decide)) hyProj
    exact ⟨{Sum.inl y,Sum.inr (true,j)},hB.1,hB.2,by ext w; simp only [hR,mem_toLeft,mem_insert,mem_singleton,reduceCtorEq,or_false,Sum.inl.injEq],by ext w; simp only [mem_toRight,mem_insert,mem_singleton,reduceCtorEq,false_or,Sum.inr.injEq]⟩
  · have hI₂ : s(e 0,e 2) ∈ (H.erase x).image project := by rw [hRest]; simp
    have hI₃ : s(e 0,e 3) ∈ (H.erase x).image project := by rw [hRest]; simp
    obtain ⟨y,hy,hyProj⟩ := mem_image.mp hI₂
    obtain ⟨z,hz,hzProj⟩ := mem_image.mp hI₃
    have hR : H.erase x = {y,z} := by
      ext w
      constructor
      · intro hw
        have hP := mem_image_of_mem project hw
        rw [hRest] at hP
        simp only [ite_true,mem_insert,mem_singleton] at hP
        rcases hP with h | h
        · exact mem_insert.mpr (.inl (hInj (mem_of_mem_erase hw) (mem_of_mem_erase hy) (h.trans hyProj.symm)))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr
            (hInj (mem_of_mem_erase hw) (mem_of_mem_erase hz) (h.trans hzProj.symm))))
      · intro hw
        simp only [mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hy
        · exact hz
    have hyz : y ≠ z := by
      intro h
      have he := hyProj.symm.trans ((congrArg project h).trans hzProj)
      rcases Sym2.eq_iff.mp he with h' | h'
      · exact hLabelNe 2 3 (by decide) h'.2
      · exact hLabelNe 0 3 (by decide) h'.1
    have hDis := hMatch y z (mem_of_mem_erase hy) (mem_of_mem_erase hz) hyz
    have hB := lemma529_reserved_triangle part virt true j (e 0) y z
      (hLabelNe 0 2 (by decide)) (hLabelNe 0 3 (by decide)) (hLabelNe 2 3 (by decide))
      hyProj hzProj hDis
    exact ⟨{Sum.inl y,Sum.inl z,Sum.inr (true,j)},hB.1,hB.2,by ext w; simp only [hR,mem_toLeft,mem_insert,mem_singleton,reduceCtorEq,or_false,Sum.inl.injEq],by ext w; simp only [mem_toRight,mem_insert,mem_singleton,reduceCtorEq,false_or,Sum.inr.injEq]⟩


/-- An injection of edge copies preserving endpoints and labels preserves
compatible circuits and their decomposition. -/
theorem compatible_decomposition_map_copies {E E' Q L : Type*}
    (ι : E ↪ E') (ends : E → Q × Q) (ends' : E' → Q × Q)
    (label : Q → E → L) (label' : Q → E' → L) (F : Finset E)
    (hEnds : ∀ x, ends' (ι x) = ends x) (hLabel : ∀ q x, label' q (ι x) = label q x)
    (hD : HasCompatibleCircuitDecomposition ends label F) :
    HasCompatibleCircuitDecomposition ends' label' (F.map ι) := by
  obtain ⟨m,C,hC,hCover⟩ := hD
  have hIncident (q : Q) (x : E) : Incident ends' (ι x) q ↔ Incident ends x q := by
    unfold Incident
    rw [hEnds]
  refine ⟨m,fun i => (C i).map ι,?_,?_⟩
  · intro i
    obtain ⟨hSub,hCirc,hComp⟩ := hC i
    have hInc (q : Q) : quotientIncidences ends' ((C i).map ι) q =
        (quotientIncidences ends (C i) q).map ι := by
      ext y
      constructor
      · intro hy
        obtain ⟨hY,hq⟩ := mem_filter.mp hy
        obtain ⟨x,hX,rfl⟩ := mem_map.mp hY
        exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hX,(hIncident q x).mp hq⟩,rfl⟩
      · intro hy
        obtain ⟨x,hX,rfl⟩ := mem_map.mp hy
        obtain ⟨hx,hq⟩ := mem_filter.mp hX
        exact mem_filter.mpr ⟨mem_map.mpr ⟨x,hx,rfl⟩,(hIncident q x).mpr hq⟩
    have hSupport : quotientCopySupport ends' ((C i).map ι) = quotientCopySupport ends (C i) := by
      ext q r
      simp only [quotientCopySupport,fromEdgeSet_adj,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y,hy,hEq⟩,hqr⟩
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact ⟨⟨x,hx,by simpa only [hEnds] using hEq⟩,hqr⟩
      · rintro ⟨⟨x,hx,hEq⟩,hqr⟩
        exact ⟨⟨ι x,mem_map.mpr ⟨x,hx,rfl⟩,by simpa only [hEnds] using hEq⟩,hqr⟩
    refine ⟨map_subset_map.mpr hSub,⟨hCirc.1.map,?_,?_⟩,?_⟩
    · intro q hq
      rw [hInc,card_map]
      rw [hInc, map_nonempty] at hq
      exact hCirc.2.1 q hq
    · intro q r hq hr
      rw [hInc,map_nonempty] at hq hr
      rw [hSupport]
      exact hCirc.2.2 q r hq hr
    · intro q y z hy hz hEq
      rw [hInc] at hy hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      rw [hLabel,hLabel] at hEq
      exact congrArg ι (hComp q x w hx hw hEq)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨i,hi,hUnique⟩ := hCover x hx
    exact ⟨i,mem_map.mpr ⟨x,hi,rfl⟩,fun j hj => hUnique j (mem_map.mp hj |>.elim
      fun w ⟨hw,he⟩ => ι.injective he ▸ hw)⟩


/-- The reserve circuits partition the reserved physical edges and the
selected virtual copies. Keeping their indices records one circuit of
each virtual family for every reserve color. -/
theorem lemma529_reserved_circuit_partition {s k : ℕ} (j : Fin s ↪ Fin k)
    (H : Fin s → Finset (Sym2 V))
    (R : Fin s → Bool → Finset (Lemma529Edge V k))
    (hPair : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hSplit : ∀ c, Disjoint (R c false) (R c true) ∧
      (R c false).toLeft ∪ (R c true).toLeft = H c)
    (hRight : ∀ c b, (R c b).toRight = {(b,j c)}) :
    let B := (univ.biUnion H).disjSum
      ((univ : Finset (Bool × Fin s)).map (Function.Embedding.prodMap (Function.Embedding.refl Bool) j))
    (∀ p : Fin s × Bool, R p.1 p.2 ⊆ B) ∧
      ∀ x ∈ B, ∃! p : Fin s × Bool, x ∈ R p.1 p.2 := by
  intro B
  have hLeft (c : Fin s) (b : Bool) : (R c b).toLeft ⊆ H c := by
    rw [← (hSplit c).2]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  constructor
  · intro p x hx
    rcases p with ⟨c,b⟩
    cases x with
    | inl x =>
      exact inl_mem_disjSum.mpr (mem_biUnion.mpr ⟨c,mem_univ _,hLeft c b (mem_toLeft.mpr hx)⟩)
    | inr x =>
      have hr := mem_toRight.mpr hx
      rw [hRight] at hr
      exact inr_mem_disjSum.mpr (mem_map.mpr ⟨(b,c),mem_univ _,(mem_singleton.mp hr).symm⟩)
  · intro x hx
    cases x with
    | inl x =>
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hx)
      have hUnique (b : Bool) (hb : Sum.inl x ∈ R c b) (p : Fin s × Bool)
          (hp : Sum.inl x ∈ R p.1 p.2) : p = (c,b) := by
        have hpC := hLeft p.1 p.2 (mem_toLeft.mpr hp)
        have hEq : p.1 = c := by
          by_contra hne
          exact Finset.disjoint_left.mp (hPair hne) hpC hc
        rcases p with ⟨c',b'⟩
        change c' = c at hEq
        subst c'
        cases b <;> cases b' <;> first | rfl |
          exact (Finset.disjoint_left.mp (hSplit c).1 hb hp).elim |
          exact (Finset.disjoint_left.mp (hSplit c).1 hp hb).elim
      rw [← (hSplit c).2] at hc
      rcases mem_union.mp hc with h | h
      · exact ⟨(c,false),mem_toLeft.mp h,hUnique false (mem_toLeft.mp h)⟩
      · exact ⟨(c,true),mem_toLeft.mp h,hUnique true (mem_toLeft.mp h)⟩
    | inr x =>
      obtain ⟨⟨b,c⟩,_,rfl⟩ := mem_map.mp (inr_mem_disjSum.mp hx)
      refine ⟨(c,b),mem_toRight.mp (by rw [hRight]; exact mem_singleton_self _),?_⟩
      intro p hp
      have he := mem_toRight.mpr hp
      rw [hRight] at he
      have heq : (b,j c) = (p.2,j p.1) := mem_singleton.mp he
      exact Prod.ext (j.injective (congrArg Prod.snd heq).symm) (congrArg Prod.fst heq).symm


/-- Restore all reserved circuits to the decomposition on the remaining
edges. The sum index retains the two reserved families for the count in
the last part of Lemma 5.29. -/
theorem exists_lemma529_restored_circuit_decomposition [Fintype V] [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (U : I → Finset V) (F : SimpleGraph I)
    (e : Fin 4 ≃ I) (star : Bool) (s h : ℕ) (hs : s ≤ h)
    (H : Fin s → Finset (Sym2 V)) (hCover : univ.biUnion U = univ)
    (hF : F.edgeFinset = (lemma529ReservedPairs star).image (fun p => s(e p.1,e p.2)))
    (hG : ∀ c, H c ⊆ G.edgeFinset)
    (hMatch : ∀ c x y, x ∈ H c → y ∈ H c → x ≠ y → Disjoint x.toFinset y.toFinset)
    (hPair : Pairwise fun c c' => Disjoint (H c) (H c'))
    (hProj : ∀ c, (H c).image (Sym2.map (ordinaryQuotient U).part) = F.edgeFinset)
    (hUsed : ∀ c p, p ∈ F.edgeFinset → (H c ∩ ordinaryJoiningBundle G U p).card = 1)
    (hDecomp : let part := (ordinaryQuotient U).part
      let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
      HasCompatibleCircuitDecomposition (lemma529AugmentedEnds part virt)
        (lemma529IncidenceLabel part) (lemma529AugmentedEdges part (G.edgeFinset \ univ.biUnion H) (h-s))) :
    let part := (ordinaryQuotient U).part
    let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
    let full := lemma529AugmentedEdges part G.edgeFinset h
    ∃ (m : ℕ) (C : Fin m ⊕ (Fin s × Bool) → Finset (Lemma529Edge V h)),
      (∀ i, C i ⊆ full ∧ IsQuotientCircuit (lemma529AugmentedEnds part virt) (C i) ∧
        RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) (C i)) ∧
      (∀ x ∈ full, ∃! i, x ∈ C i) ∧
      ∃ j : Fin s ↪ Fin h, ∀ c b, (C (.inr (c,b))).toRight = {(b,j c)} := by
  intro part virt full
  let palette : Fin (h-s) ⊕ Fin s ≃ Fin h :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hs))
  let j₀ : Fin (h-s) ↪ Fin h := Function.Embedding.inl.trans palette.toEmbedding
  let j₁ : Fin s ↪ Fin h := Function.Embedding.inr.trans palette.toEmbedding
  let J₀ := Function.Embedding.prodMap (Function.Embedding.refl Bool) j₀
  let J₁ := Function.Embedding.prodMap (Function.Embedding.refl Bool) j₁
  let edgeMap : Lemma529Edge V (h-s) ↪ Lemma529Edge V h :=
    Function.Embedding.sumMap (Function.Embedding.refl _) J₀
  let old := lemma529AugmentedEdges part (G.edgeFinset \ univ.biUnion H) (h-s)
  let A := old.map edgeMap
  let B := (univ.biUnion H).disjSum ((univ : Finset (Bool × Fin s)).map J₁)
  have hA := compatible_decomposition_map_copies edgeMap (lemma529AugmentedEnds part virt)
    (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) (lemma529IncidenceLabel part)
    old (fun x => by cases x <;> rfl) (fun q x => by cases x <;> rfl) hDecomp
  have hData (c : Fin s) := exists_lemma529_reserved_circuit_pair G U e star (H c) hCover
    (hG c) (hMatch c) ((hProj c).trans hF) (fun p hp => hUsed c p ((hProj c) ▸ hp)) (j₁ c)
  choose R hR hSplit using hData
  have hB := lemma529_reserved_circuit_partition j₁ H R hPair hSplit (fun c b => (hR c b).2.2)
  have hReserve (x : Sym2 V) (hx : x ∈ univ.biUnion H) :
      x ∈ G.edgeFinset ∧ part (endpoints x).1 ≠ part (endpoints x).2 := by
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
    have hp : Sym2.map part x ∈ F.edgeFinset := by
      rw [← hProj c]
      exact mem_image_of_mem _ hc
    have hn := not_isDiag_of_mem_edgeFinset hp
    conv at hn => rw [← endpoints_eq x,Sym2.map_mk]
    exact ⟨hG c hc,fun he => hn (Sym2.mk_isDiag_iff.mpr he)⟩
  have hLeft (x : Sym2 V) :
      Sum.inl x ∈ A ↔ x ∈ G.edgeFinset ∧ x ∉ univ.biUnion H ∧
        part (endpoints x).1 ≠ part (endpoints x).2 := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := mem_map.mp hx
      cases y with
      | inl y =>
        have heq : y = x := Sum.inl.inj he
        subst y
        obtain ⟨h₁,h₂⟩ := mem_filter.mp (inl_mem_disjSum.mp hy)
        exact ⟨(mem_sdiff.mp h₁).1,(mem_sdiff.mp h₁).2,h₂⟩
      | inr y => exact (Sum.inr_ne_inl he).elim
    · rintro ⟨h₁,h₂,h₃⟩
      exact mem_map.mpr ⟨Sum.inl x,inl_mem_disjSum.mpr (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨h₁,h₂⟩,h₃⟩),rfl⟩
  have hRight (b : Bool) (j : Fin h) : Sum.inr (b,j) ∈ A ↔ ∃ i : Fin (h-s), j₀ i = j := by
    constructor
    · intro hx
      obtain ⟨y,_,he⟩ := mem_map.mp hx
      cases y with
      | inl y => exact (Sum.inl_ne_inr he).elim
      | inr y => exact ⟨y.2,congrArg Prod.snd (Sum.inr.inj he)⟩
    · rintro ⟨i,rfl⟩
      exact mem_map.mpr ⟨Sum.inr (b,i),inr_mem_disjSum.mpr (mem_univ _),rfl⟩
  have hRightB (b : Bool) (j : Fin h) : Sum.inr (b,j) ∈ B ↔ ∃ i : Fin s, j₁ i = j := by
    constructor
    · intro hx
      obtain ⟨y,_,he⟩ := mem_map.mp (inr_mem_disjSum.mp hx)
      exact ⟨y.2,congrArg Prod.snd he⟩
    · rintro ⟨i,rfl⟩
      exact inr_mem_disjSum.mpr (mem_map.mpr ⟨(b,i),mem_univ _,rfl⟩)
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    cases x with
    | inl x => exact ((hLeft x).mp hx).2.1 (inl_mem_disjSum.mp hy)
    | inr p =>
      obtain ⟨i,hi⟩ := (hRight p.1 p.2).mp hx
      obtain ⟨j,hj⟩ := (hRightB p.1 p.2).mp hy
      exact Sum.inl_ne_inr (palette.injective (hi.trans hj.symm))
  have hFull : A ∪ B = full := by
    dsimp only [full,lemma529AugmentedEdges]
    ext x
    rw [mem_union]
    cases x with
    | inl x =>
      rw [hLeft,inl_mem_disjSum,inl_mem_disjSum,mem_filter]
      constructor
      · rintro (⟨hG,_,hn⟩ | hB)
        · exact ⟨hG,hn⟩
        · exact hReserve x hB
      · rintro ⟨hG,hn⟩
        by_cases hx : x ∈ univ.biUnion H
        · exact Or.inr hx
        · exact Or.inl ⟨hG,hx,hn⟩
    | inr p =>
      rw [hRight,hRightB,inr_mem_disjSum]
      refine iff_of_true ?_ (mem_univ _)
      obtain ⟨i,hi⟩ := palette.surjective p.2
      cases i with
      | inl i => exact Or.inl ⟨i,hi⟩
      | inr i => exact Or.inr ⟨i,hi⟩
  obtain ⟨m,D,hD,hCoverD⟩ := hA
  let C := Sum.elim D (fun p : Fin s × Bool => R p.1 p.2)
  refine ⟨m,C,?_,?_,j₁,fun c b => (hR c b).2.2⟩
  · intro i
    cases i with
    | inl i => exact ⟨(hD i).1.trans (hFull ▸ subset_union_left),(hD i).2⟩
    | inr i => exact ⟨(hB.1 i).trans (hFull ▸ subset_union_right),(hR i.1 i.2).1,(hR i.1 i.2).2.1⟩
  · intro x hx
    rw [← hFull,mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨i,hi,hu⟩ := hCoverD x hx
      refine ⟨.inl i,hi,?_⟩
      intro p hp
      cases p with
      | inl p => exact congrArg Sum.inl (hu p hp)
      | inr p => exact (Finset.disjoint_left.mp hDis hx (hB.1 p hp)).elim
    · obtain ⟨i,hi,hu⟩ := hB.2 x hx
      refine ⟨.inr i,hi,?_⟩
      intro p hp
      cases p with
      | inl p => exact (Finset.disjoint_left.mp hDis ((hD p).1 hp) hx).elim
      | inr p => exact congrArg Sum.inr (hu p hp)


/-- Circuit indices meeting a given virtual family. -/
noncomputable def lemma529VirtualCircuitIndices {J : Type*} [Fintype J]
    {h : ℕ} (C : J → Finset (Lemma529Edge V h)) (b : Bool) : Finset J :=
  univ.filter (fun i => ∃ j : Fin h, (b,j) ∈ (C i).toRight)

/-- There are h circuits using a specified family, and the two families
of circuits with just one virtual copy each have h-r members, where
r counts the circuits using both. The restored circuits give at least
s members of each family. -/
theorem lemma529_restored_virtual_family_counts {s h m : ℕ}
    (part : V → I) (virt : Bool → I × I) (left : Finset (Sym2 V))
    (C : Fin m ⊕ (Fin s × Bool) → Finset (Lemma529Edge V h))
    (hC : ∀ i, C i ⊆ lemma529AugmentedEdges part left h ∧
      RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) (C i))
    (hCover : ∀ x ∈ lemma529AugmentedEdges part left h, ∃! i, x ∈ C i)
    (j : Fin s ↪ Fin h)
    (hR : ∀ c b, (C (.inr (c,b))).toRight = {(b,j c)}) :
    let members := lemma529VirtualCircuitIndices C
    let both := members false ∩ members true
    (∀ b, (members b).card = h) ∧
      ∀ b, (members b \ members (!b)).card = h-both.card ∧
        s ≤ (members b \ members (!b)).card := by
  intro members both
  have hFamily (b : Bool) (i : Fin m ⊕ (Fin s × Bool)) :
      ((C i).toRight.filter (fun x => x.1 = b)).card ≤ 1 :=
    (lemma529_compatible_circuit_lifts part virt left h _ (hC i).1 (hC i).2).2 b
  have hMem (b : Bool) (i : Fin m ⊕ (Fin s × Bool)) :
      i ∈ members b ↔ ∃ t : Fin h, Sum.inr (b,t) ∈ C i := by
    simp only [members,lemma529VirtualCircuitIndices,mem_filter,mem_univ,true_and,mem_toRight]
  have hCount (b : Bool) : (members b).card = h := by
    have hEach (t : Fin h) : ∃! i, Sum.inr (b,t) ∈ C i :=
      hCover _ (inr_mem_disjSum.mpr (mem_univ _))
    let f (t : Fin h) := (hEach t).exists.choose
    have hf (t : Fin h) : Sum.inr (b,t) ∈ C (f t) := (hEach t).exists.choose_spec
    have hInj : Function.Injective f := by
      intro t u he
      have ht : (b,t) ∈ (C (f t)).toRight.filter (fun x => x.1 = b) :=
        mem_filter.mpr ⟨mem_toRight.mpr (hf t),rfl⟩
      have hu : (b,u) ∈ (C (f t)).toRight.filter (fun x => x.1 = b) :=
        mem_filter.mpr ⟨mem_toRight.mpr (he.symm ▸ hf u),rfl⟩
      exact congrArg Prod.snd (card_le_one.mp (hFamily b (f t)) _ ht _ hu)
    have hIm : (univ : Finset (Fin h)).image f = members b := by
      ext i
      rw [hMem]
      constructor
      · rintro hi
        obtain ⟨t,_,rfl⟩ := mem_image.mp hi
        exact ⟨t,hf t⟩
      · rintro ⟨t,ht⟩
        exact mem_image.mpr ⟨t,mem_univ _,(hEach t).unique (hf t) ht⟩
    rw [← hIm,card_image_of_injective _ hInj,card_univ,Fintype.card_fin]
  refine ⟨hCount,fun b => ⟨?_,?_⟩⟩
  · have hc := card_sdiff_add_card_inter (members b) (members (!b))
    rw [hCount] at hc
    have hi : members b ∩ members (!b) = both := by cases b <;> simp [both,inter_comm]
    rw [hi] at hc
    omega
  · let f (c : Fin s) : Fin m ⊕ (Fin s × Bool) := .inr (c,b)
    have hInj : Function.Injective f := fun _ _ h => congrArg Prod.fst (Sum.inr.inj h)
    have hSub : (univ : Finset (Fin s)).image f ⊆ members b \ members (!b) := by
      intro i hi
      obtain ⟨c,_,rfl⟩ := mem_image.mp hi
      simp only [mem_sdiff,hMem,f,← mem_toRight,hR,mem_singleton,Prod.mk.injEq]
      exact ⟨⟨j c,True.intro,rfl⟩,by cases b <;> simp⟩
    have hb := card_le_card hSub
    rwa [card_image_of_injective _ hInj,card_univ,Fintype.card_fin] at hb


/-- The vertices used by the physical edges of an augmented circuit. -/
noncomputable def lemma529CircuitVertices {h : ℕ} (C : Finset (Lemma529Edge V h)) : Finset V :=
  C.toLeft.biUnion Sym2.toFinset

/-- At each original vertex, the number of circuits using it is bounded
by its incidence in the joining graph. -/
theorem lemma529_restored_circuit_footprint_load [Fintype V] [Fintype I] [Nonempty I]
    {J : Type*} [Fintype J] (G : SimpleGraph V) (U : I → Finset V)
    (hDis : Pairwise fun i j => Disjoint (U i) (U j)) (hCover : univ.biUnion U = univ)
    (a h : ℕ) (C : J → Finset (Lemma529Edge V h))
    (hExterior : ∀ i v, v ∈ U i → crossingIncidence (MultiGraph.ofSimpleGraph G) (U i) v ≤ a)
    (hSub : ∀ i, C i ⊆ lemma529AugmentedEdges (ordinaryQuotient U).part G.edgeFinset h)
    (hUnique : ∀ x ∈ lemma529AugmentedEdges (ordinaryQuotient U).part G.edgeFinset h, ∃! i, x ∈ C i) :
    ∀ v, (univ.filter (fun i => v ∈ lemma529CircuitVertices (C i))).card ≤ a := by
  intro v
  obtain ⟨q,_,hq⟩ := mem_biUnion.mp (hCover.symm ▸ mem_univ v)
  let L := univ.filter (fun i => v ∈ lemma529CircuitVertices (C i))
  let T := G.edgeFinset.filter (fun x => boundaryCrosses (U q) x ∧ v ∈ x)
  change L.card ≤ a
  have hWitness (i : ↥L) : ∃ x ∈ (C i.val).toLeft, v ∈ x := by
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp (mem_filter.mp i.property).2
    exact ⟨x,hx,Sym2.mem_toFinset.mp hv⟩
  let f (i : ↥L) : Sym2 V := (hWitness i).choose
  have hf (i : ↥L) : f i ∈ (C i.val).toLeft ∧ v ∈ f i := (hWitness i).choose_spec
  have hInj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    have hi := mem_toLeft.mp (hf i).1
    have hj := mem_toLeft.mp (hf j).1
    exact (hUnique _ (hSub i.val hi)).unique hi (hij.symm ▸ hj)
  have hMembership (w : V) : w ∈ U q ↔ (ordinaryQuotient U).part w = q := by
    constructor
    · exact ordinaryQuotient_part U hDis q
    · intro hw
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp (hCover.symm ▸ mem_univ w)
      have he := (ordinaryQuotient_part U hDis r hr).symm.trans hw
      exact he ▸ hr
  have hImage : (univ : Finset ↥L).image f ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have he := mem_filter.mp (inl_mem_disjSum.mp (hSub i.val (mem_toLeft.mp (hf i).1)))
    refine mem_filter.mpr ⟨he.1,?_,(hf i).2⟩
    have hv := (hf i).2
    have hvEnds : v = (endpoints (f i)).1 ∨ v = (endpoints (f i)).2 := by
      conv at hv => rw [← endpoints_eq (f i),Sym2.mem_iff]
      exact hv
    rw [← endpoints_eq (f i),boundary_crosses_mk]
    rcases hvEnds with hv | hv
    · left
      exact ⟨hv ▸ hq,fun h => he.2 ((hMembership _).mp (hv ▸ hq) |>.trans ((hMembership _).mp h).symm)⟩
    · right
      exact ⟨hv ▸ hq,fun h => he.2 (((hMembership _).mp h).trans ((hMembership _).mp (hv ▸ hq)).symm)⟩
  have hCard := card_le_card hImage
  rw [card_image_of_injective _ hInj,card_univ,Fintype.card_coe] at hCard
  exact hCard.trans ((lemma529_original_class_card G (U q) v).trans_le (hExterior q v hq))

/-- Pair the circuits that use only the first virtual family with those
that use only the second, keeping their original vertex sets disjoint. -/
theorem exists_lemma529_restored_path_pairing [Fintype V] [Fintype I] [Nonempty I]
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
    let members := lemma529VirtualCircuitIndices C
    let A := members false \ members true
    let B := members true \ members false
    ∃ p : ↥A ≃ ↥B, ∀ x : ↥A,
      Disjoint (lemma529CircuitVertices (C x.val)) (lemma529CircuitVertices (C (p x).val)) := by
  intro members A B
  let part := (ordinaryQuotient U).part
  let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
  have hCount := (lemma529_restored_virtual_family_counts part virt G.edgeFinset C
    (fun i => ⟨(hC i).1,(hC i).2.2⟩) hUnique j hR).2
  have hLoad := lemma529_restored_circuit_footprint_load G U hDis hCover a h C
    hExterior (fun i => (hC i).1) hUnique
  have hSize (b : Bool) (i : Fin m ⊕ (Fin s × Bool)) (hi : i ∈ members b) :
      (lemma529CircuitVertices (C i)).card ≤ 6 := by
    obtain ⟨t,ht⟩ := (mem_filter.mp hi).2
    have hThree := (lemma529_circuit_real_parity_and_size part e G.edgeFinset h (C i)
      (hC i).1 (hC i).2.1 (hC i).2.2).2 ⟨(b,t),ht⟩
    calc
      _ ≤ (C i).toLeft.card * 2 := card_biUnion_le_card_mul _ _ _
        (fun x _ => by rw [Sym2.card_toFinset]; split <;> decide)
      _ ≤ 6 := by omega
  have hSubLoad (S : Finset (Fin m ⊕ (Fin s × Bool))) (v : V) :
      (univ.filter (fun i : ↥S => v ∈ lemma529CircuitVertices (C i.val))).card ≤ a := by
    let L := univ.filter (fun i : ↥S => v ∈ lemma529CircuitVertices (C i.val))
    have hImage : L.map (Function.Embedding.subtype _) ⊆
        univ.filter (fun i => v ∈ lemma529CircuitVertices (C i)) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have hc := card_le_card hImage
    rw [card_map] at hc
    exact hc.trans (hLoad v)
  have hAC : A.card = h-(members false ∩ members true).card := (hCount false).1
  have hBC : B.card = h-(members false ∩ members true).card := (hCount true).1
  have hBS : s ≤ B.card := (hCount true).2
  exact lemma529_pair_disjoint_paths
    (fun x : ↥A => lemma529CircuitVertices (C x.val))
    (fun y : ↥B => lemma529CircuitVertices (C y.val)) a
    (by rw [Fintype.card_coe,Fintype.card_coe,hAC,hBC])
    (by rw [Fintype.card_coe]; exact ha.trans hBS)
    (fun x => hSize false x.val (mem_sdiff.mp x.property).1)
    (fun y => hSize true y.val (mem_sdiff.mp y.property).1) (hSubLoad A) (hSubLoad B)


/-- An index belonging to just one family has exactly one virtual copy. -/
theorem lemma529_single_virtual_of_index {J : Type*} [Fintype J] {h : ℕ}
    (part : V → I) (virt : Bool → I × I) (left : Finset (Sym2 V))
    (C : J → Finset (Lemma529Edge V h)) (i : J) (b : Bool)
    (hSub : C i ⊆ lemma529AugmentedEdges part left h)
    (hComp : RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) (C i))
    (hi : i ∈ lemma529VirtualCircuitIndices C b \ lemma529VirtualCircuitIndices C (!b)) :
    ∃ j : Fin h, (C i).toRight = {(b,j)} := by
  obtain ⟨hYes,hNo⟩ := mem_sdiff.mp hi
  obtain ⟨j,hj⟩ := (mem_filter.mp hYes).2
  have hOne := (lemma529_compatible_circuit_lifts part virt left h _ hSub hComp).2 b
  refine ⟨j,?_⟩
  ext x
  constructor
  · intro hx
    have he : x.1 = b := by
      by_contra hn
      have hn' : x.1 = !b := by
        rcases x with ⟨d,t⟩
        cases d <;> cases b <;> simp_all
      exact hNo (mem_filter.mpr ⟨mem_univ _,⟨x.2,by simpa only [← hn',Prod.eta] using hx⟩⟩)
    exact mem_singleton.mpr (card_le_one.mp hOne x (mem_filter.mpr ⟨hx,he⟩)
      (b,j) (mem_filter.mpr ⟨hj,rfl⟩))
  · intro hx
    rwa [mem_singleton.mp hx]

/-- The union of paired paths has odd degree at every quotient label. -/
theorem lemma529_paired_paths_odd_degrees [Fintype I] {h : ℕ}
    (part : V → I) (e : Fin 4 ≃ I) (left : Finset (Sym2 V))
    (A B : Finset (Lemma529Edge V h)) (j₀ j₁ : Fin h)
    (hA : A.toRight = {(false,j₀)}) (hB : B.toRight = {(true,j₁)})
    (hDis : Disjoint A.toLeft B.toLeft)
    (hC : let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
      ∀ C ∈ ({A,B} : Finset (Finset (Lemma529Edge V h))),
        C ⊆ lemma529AugmentedEdges part left h ∧
        IsQuotientCircuit (lemma529AugmentedEnds part virt) C ∧
        RespectsIncidenceClasses (lemma529AugmentedEnds part virt) (lemma529IncidenceLabel part) C) :
    ∀ q, Odd (quotientIncidences (fun x : Sym2 V => (part (endpoints x).1,part (endpoints x).2))
      (A.toLeft ∪ B.toLeft) q).card := by
  let virt := fun b => (e (lemma529VirtualEnds b).1,e (lemma529VirtualEnds b).2)
  let realEnds := fun x : Sym2 V => (part (endpoints x).1,part (endpoints x).2)
  intro q
  have hAr := hC A (by simp)
  have hBr := hC B (by simp)
  have hPa := (lemma529_circuit_real_parity_and_size part e left h A hAr.1 hAr.2.1 hAr.2.2).1 q
  have hPb := (lemma529_circuit_real_parity_and_size part e left h B hBr.1 hBr.2.1 hBr.2.2).1 q
  have hInc (b : Bool) (t : Fin h) :
      (quotientIncidences (fun x : Bool × Fin h => virt x.1) {(b,t)} q).card =
        if Incident virt b q then 1 else 0 := by
    by_cases hb : Incident virt b q
    · have hEq : quotientIncidences (fun x : Bool × Fin h => virt x.1) {(b,t)} q = {(b,t)} := by
        ext x
        constructor
        · exact fun hx => (mem_filter.mp hx).1
        · intro hx
          exact mem_filter.mpr ⟨hx,(mem_singleton.mp hx).symm ▸ hb⟩
      simp [hEq,hb]
    · have hEq : quotientIncidences (fun x : Bool × Fin h => virt x.1) {(b,t)} q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hX,hQ⟩ := mem_filter.mp hx
        have he : x = (b,t) := mem_singleton.mp hX
        subst x
        exact hb hQ
      simp [hEq,hb]
  change (quotientIncidences realEnds A.toLeft q).card % 2 =
    (quotientIncidences (fun x : Bool × Fin h => virt x.1) A.toRight q).card at hPa
  change (quotientIncidences realEnds B.toLeft q).card % 2 =
    (quotientIncidences (fun x : Bool × Fin h => virt x.1) B.toRight q).card at hPb
  rw [hA,hInc] at hPa
  rw [hB,hInc] at hPb
  have hLabels : ∀ i : Fin 4, Incident lemma529VirtualEnds false i ∨ Incident lemma529VirtualEnds true i := by
    simp only [Incident]
    decide
  have hHere (b : Bool) (hb : Incident lemma529VirtualEnds b (e.symm q)) : Incident virt b q :=
    hb.imp (fun h => by simpa using congrArg e h) (fun h => by simpa using congrArg e h)
  have hNo : ¬ (Incident virt false q ∧ Incident virt true q) :=
    fun h => Bool.false_ne_true (lemma529_virtual_families_vertex_disjoint e q _ _ h.1 h.2)
  have hAdd : (quotientIncidences realEnds (A.toLeft ∪ B.toLeft) q).card =
      (quotientIncidences realEnds A.toLeft q).card + (quotientIncidences realEnds B.toLeft q).card := by
    simp only [quotientIncidences,filter_union]
    exact card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))
  change Odd (quotientIncidences realEnds (A.toLeft ∪ B.toLeft) q).card
  rw [hAdd,Nat.odd_iff]
  rcases hLabels (e.symm q) with hf | ht
  · rw [ite_eq_left (hHere false hf)] at hPa
    rw [ite_eq_right (fun ht => hNo ⟨hHere false hf,ht⟩)] at hPb
    omega
  · rw [ite_eq_right (fun hf => hNo ⟨hf,hHere true ht⟩)] at hPa
    rw [ite_eq_left (hHere true ht)] at hPb
    omega


/-- Keep the parity-preserving forest of a paired matching on four
labels. The forest is a perfect matching or a star, and the discarded
copies split into quotient circuits. -/
theorem exists_lemma529_odd_quotient_forest [Fintype I] {E : Type*}
    (ends : E → I × I) (M : Finset E) (hFour : Fintype.card I = 4)
    (hLoop : ∀ x ∈ M, (ends x).1 ≠ (ends x).2)
    (hOdd : ∀ q, Odd (quotientIncidences ends M q).card) :
    ∃ D ⊆ M,
      (((∀ i, ∃! j, (quotientCopySupport ends D).Adj i j) ∨
        ∃ center, ∀ x y, (quotientCopySupport ends D).Adj x y ↔ x ≠ y ∧ (x = center ∨ y = center))) ∧
      Set.InjOn (fun x => s((ends x).1,(ends x).2)) D ∧
      HasCompatibleCircuitDecomposition ends (fun _ x => x) (M \ D) := by
  obtain ⟨D,hDM,hSize,_,hParity,hInj⟩ := quotient_parity_spanning_forest ends M hLoop
  let F := quotientCopySupport ends D
  let project := fun x => s((ends x).1,(ends x).2)
  have hEdges : F.edgeFinset ⊆ D.image project := by
    intro x hx
    have hx' := mem_edgeFinset.mp hx
    change x ∈ (fromEdgeSet {p | ∃ e ∈ D, project e = p}).edgeSet at hx'
    rw [edgeSet_fromEdgeSet] at hx'
    obtain ⟨y,hy,rfl⟩ := hx'.1
    exact mem_image_of_mem _ hy
  have hSize' : F.edgeFinset.card ≤ 3 :=
    (card_le_card hEdges).trans (card_image_le.trans (by simpa only [hFour] using hSize))
  have hOddF (q : I) : Odd (F.degree q) := by
    rw [quotient_copy_support_degree_eq_incidence ends D (fun x hx => hLoop x (hDM hx)) hInj q,
      Nat.odd_iff,hParity q,← Nat.odd_iff]
    exact hOdd q
  refine ⟨D,hDM,ordinary_joining_graph_matching_or_star F hFour hSize' hOddF,hInj,?_⟩
  let R := M \ D
  have hLoopR (x : E) (hx : x ∈ R) : (ends x).1 ≠ (ends x).2 := hLoop x (mem_sdiff.mp hx).1
  have hEven (q : I) : Even (quotientIncidences ends R q).card := by
    have hSame : (quotientIncidences ends M q \ quotientIncidences ends D q) =
        quotientIncidences ends R q := by
      ext x
      simp only [quotientIncidences,R,mem_filter,mem_sdiff]
      tauto
    have hSub : quotientIncidences ends D q ⊆ quotientIncidences ends M q :=
      filter_subset_filter _ hDM
    have hc := card_sdiff_add_card_eq_card hSub
    rw [hSame] at hc
    have hp := hParity q
    rw [Nat.even_iff]
    omega
  refine compatible_decomposition_of_order_le_four ends (fun _ x => x) R hFour.le hLoopR hEven ?_
  intro S q l
  have hClass : (classCutCopies ends (fun _ x => x) R S q l).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases hZero : (classCutCopies ends (fun _ x => x) R S q l).card = 0
  · simp [hZero]
  · have hSubset : classCutCopies ends (fun _ x => x) R S q l ⊆ crossingCopies ends R S :=
      fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
    have hc := card_le_card hSubset
    have hParityCut := Nat.even_iff.mp (even_crossingCopies ends R S hLoopR hEven)
    omega

end OverfullWork.ChenShan
