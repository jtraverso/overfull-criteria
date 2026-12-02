module

public import OverfullWork.ChenShanCoarseParityPackets
public import OverfullWork.ChenShanParityCompletionScales
public import OverfullWork.KuhnOsthusParityAfterChord
public import OverfullWork.KuhnOsthusOriginalAbsorptionRounds

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs InducedDigraphSampling
open scoped Classical

universe u

private theorem empty_induced_degrees {V : Type*} [Fintype V]
    (D : Digraph V) (v : ↥((∅ : Finset V)ᶜ)) :
    inDegree (induced D (∅ : Finset V)ᶜ) v = inDegree D v.val ∧
    outDegree (induced D (∅ : Finset V)ᶜ) v = outDegree D v.val := by
  rw [induced_inDegree,induced_outDegree]
  simp only [compl_empty,univ_inter,inProfile_card,outProfile_card,and_self]

private theorem pull_degrees_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (D : Digraph W) (v : V) :
    inDegree (pullDirectedPair e.toEmbedding e.toEmbedding D) v = inDegree D (e v) ∧
    outDegree (pullDirectedPair e.toEmbedding e.toEmbedding D) v = outDegree D (e v) := by
  have hMap : (univ : Finset V).map e.toEmbedding = (univ : Finset W) := by
    ext x
    obtain ⟨v,rfl⟩ := e.surjective x
    exact iff_of_true (mem_map.mpr ⟨v,mem_univ _,rfl⟩) (mem_univ _)
  have hi := pullDirectedPair_semidegree e.toEmbedding e.toEmbedding D false v
  have ho := pullDirectedPair_semidegree e.toEmbedding e.toEmbedding D true v
  rw [hMap] at hi ho
  exact ⟨hi,ho⟩

/-- Vertex-semidegree and path ownership data of the coarse parity
reserve. The five-factor reserve is chosen before the remainder is
supplied. -/
def CoarseParityAbsorber {V : Type*} [Fintype V]
    {core A B : Finset V} {D G H : Digraph V} {q r m : ℕ}
    {I : PaletteSpecialFactorInput 1 7 q r m core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H)
    (T : Digraph ↥core) : Prop :=
  (∀ v, inDegree T v = 5*r ∧ outDegree T v = 5*r) ∧
  T ≤ induced (H \ P.arcUnion) core ∧
  ∀ R : Digraph ↥core,
    (∀ v, inDegree R v = r ∧ outDegree R v = r) →
    (∀ i x y, x.val ∈ I.clusters (0,i) → R.Adj x y → y.val ∈ I.clusters (0,finRotate _ i)) →
    Disjoint R (T ⊔ induced P.arcUnion core) →
    ∃ F : Fin (r*7) → Equiv.Perm ↥core,
      matchingUnion F = R ⊔ (T ⊔ induced P.arcUnion core) ∧
      (∀ i j, i ≠ j → ∀ v, F i v ≠ F j v) ∧
      (∀ i, HasSpanningCycle (fun v w => F i v = w)) ∧
      ∀ i j, induced (P.paths (0,parityIntervalOrder j) i).unionPaths core ≤
        ⟨fun v w => F (finProdFinEquiv (i,j)) v = w⟩

set_option maxHeartbeats 3500000 in
/-- The coarse replacements of the recut give C.1(iii) of Granet.
All routing takes place in the complement of the original early
reserves and of the coarse replacement itself. -/
theorem exists_coarse_parity_absorber (q : ℕ) (hq : 15 ≤ q) (d : ℝ) (hd : 0 < d) (hdOne : d ≤ 1) :
    let θ := ExpandedCycleVisit.parityRoutingTolerance d
    let a := θ/256
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V]
      {core A B : Finset V} {D G : Digraph V} {r m : ℕ}
      {I : PaletteSpecialFactorInput 1 7 q r (2*m) core A B D G}
      {original : PaletteSpecialFactorWitness I} (H C : Digraph V)
      (P : PaletteSpecialFactorReplacement original (H \ C))
      (η : ℝ) (loss : ℕ),
      C ≤ H → 0 < m → N ≤ 2*m →
      (∀ v ∈ core, inDegree C v ≤ loss ∧ outDegree C v ≤ loss) →
      η ≤ a → (loss:ℝ) ≤ a*((2*m:ℕ)*(4*a)) →
      (r:ℝ) ≤ a*((2*m:ℕ)*(10*a)) →
      ((6*r:ℕ):ℝ) ≤ a*((2*m:ℕ)*(22*a)) → 3 ≤ a^2*(2*m:ℕ) →
      (∀ j, IsLowerSuperregularPair H η d (I.clusters (0,j)) (I.clusters (0,finRotate _ j))) →
      ∃ T, CoarseParityAbsorber P T := by
  intro θ a
  obtain ⟨hθ,hGap,hRoute⟩ := ExpandedCycleVisit.parityRoutingTolerance_bounds d hd hdOne
  change 0 < θ at hθ
  change 2*θ < d at hGap
  change 28*θ < (d-2*θ)^14*(d-θ) at hRoute
  have ha : 0 < a := by dsimp only [a]; positivity
  have hAT : 256*a = θ := by dsimp only [a]; ring
  have hLe (x : ℝ) (hx : x ≤ 256) : x*a ≤ θ :=
    hAT ▸ mul_le_mul_of_nonneg_right hx ha.le
  have hOne (x : ℝ) (hx : x ≤ 256) : x*a ≤ 1 := (hLe x hx).trans (by linarith)
  have hDensity (x : ℝ) (hx : x ≤ 256) : 2*(x*a) < d := by linarith only [hGap,hLe x hx]
  obtain ⟨N,hBuild⟩ := kuhn_osthus_parity_reserve_after_chord_deletion.{u,u}
    q hq (22*a) (46*a) (94*a) θ (46*a) (94*a) (190*a) d a
    (by positivity) (hOne _ (by norm_num)) (by positivity) (hOne _ (by norm_num))
    (by positivity) (hOne _ (by norm_num)) ha.le
    (by linarith) (by linarith) (by linarith)
    hGap (hDensity _ (by norm_num)) hdOne
    (by positivity) (by positivity) (by positivity)
    (hOne _ (by norm_num)) (hOne _ (by norm_num)) (hOne _ (by norm_num))
    (hDensity _ (by norm_num)) (hDensity _ (by norm_num)) (hDensity _ (by norm_num))
    (by linarith) (by linarith) (by linarith)
  obtain ⟨N₀,hCut⟩ := exists_parity_routing_cutoffs d θ hθ hGap hRoute
  refine ⟨max N (2*N₀),?_⟩
  intro V _ core A B D G r m I original H C P η loss hCH hm hN hDeg hη hLoss hPack hSix hInt hPairs
  have hM : N₀ ≤ m := by have h := (le_max_right N _).trans hN; omega
  obtain ⟨s,t,hs,ht,hCutθ,hRouteθ,hr⟩ := hCut m hm hM
  letI : DecidableEq ↥core := Classical.decEq _
  let Z : Finset ↥core := ∅
  let eq := exceptionalCoordinates Z
  let e := eq.toEmbedding
  let emb : ↥Zᶜ ↪ ↥core := Function.Embedding.subtype _
  let physical : ↥core ↪ V := Function.Embedding.subtype _
  let idx : Fin (7*(2*q)) ≃ Fin (14*q) := finCongr (by omega)
  obtain ⟨X,hX,hSize,hCover,hXDis,packets,hUnion,hDis,hReg,hMark⟩ := P.exists_coarse_parity_packets
  let H' := pullDirectedPair e e (induced H core)
  let C' := pullDirectedPair e e (induced C core)
  have hCH' : C' ≤ H' := fun _ _ h => hCH h
  have hMaps (j : Fin (7*(2*q))) : (X (idx j)).map (emb.trans physical) = I.clusters (0,j) := by
    rw [← map_map]
    change ((X (idx j)).map (Function.Embedding.subtype (· ∈ Zᶜ))).map physical = _
    rw [hX]
    ext v
    constructor
    · rintro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      exact mem_subtype.mp hw
    · intro hv
      exact mem_map.mpr ⟨⟨v,I.cluster_in_core _ hv⟩,mem_subtype.mpr hv,rfl⟩
  have hIdx (j : Fin (7*(2*q))) : finRotate (14*q) (idx j) = idx (finRotate _ j) := by
    change finRotate (14*q) (finCongr _ j) = finCongr _ (finRotate _ j)
    apply Fin.ext
    simp only [Fin.val_cast,finCongr_apply,finRotate_val_modulo]
    exact congrArg (fun n => (j.val+1)%n) (by ring)
  have hPairs' (i : Fin (14*q)) :
      IsLowerSuperregularPair (ordinaryCycleHost H') η d (X i) (X (finRotate _ i)) := by
    obtain ⟨j,rfl⟩ := idx.surjective i
    rw [hIdx]
    obtain ⟨δ,hδ,hδOne,hP⟩ := hPairs j
    refine ⟨δ,hδ,hδOne,superregular_pullDirectedPair H (emb.trans physical)
      (emb.trans physical) _ _ _ _ ?_⟩
    simpa only [hMaps] using hP
  have hCdeg (v : ↥Zᶜ) : inDegree C' (.inl v) ≤ loss ∧ outDegree C' (.inl v) ≤ loss := by
    have hh := pull_degrees_of_equiv eq (induced C core) (.inl v)
    change inDegree C' (.inl v) = inDegree (induced C core) v.val ∧
      outDegree C' (.inl v) = outDegree (induced C core) v.val at hh
    rw [hh.1,hh.2,induced_inDegree,induced_outDegree]
    exact ⟨(card_le_card inter_subset_right).trans (hDeg _ v.val.prop).1,
      (card_le_card inter_subset_right).trans (hDeg _ v.val.prop).2⟩
  have hSmall (x : ℝ) (hx : 1 ≤ x) : 3 ≤ a*((2*m:ℕ)*(x*a)) := by
    have hNm : 0 ≤ ((2*m:ℕ):ℝ) := Nat.cast_nonneg _
    have he := mul_le_mul_of_nonneg_right hx (mul_nonneg (sq_nonneg a) hNm)
    nlinarith only [hInt,he]
  have hTolerance (ε : ℝ) (h : ε ∈ ({46*a,94*a,46*a,94*a,190*a} : Finset ℝ)) : ε ≤ θ := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h | h | h | h <;> rw [h] <;> exact hLe _ (by norm_num)
  have hk : 0 < 14*q := by omega
  let eTop : Fin (2*m) ≃ cyclicCluster X hk 0 :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact hSize _)).symm
  let eLow : Fin (2*m) ≃ cyclicCluster (rotateClusterArray X hk (7*q)) hk 0 :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact hSize _)).symm
  obtain ⟨P₀,T₀,hBlocks,hSep,hSplit,hT₀,hDegT,_⟩ := hBuild H' C' X hCH' hm
    ((le_max_left _ _).trans hN) hCover (fun _ _ hij => hXDis hij) hSize
    loss η (4*a) (10*a) hCdeg (by positivity) (hOne _ (by norm_num)) (by positivity) (hOne _ (by norm_num))
    (by linarith) (by linarith) (by linarith) hLoss hPack hPairs' (by simpa only [Nat.mul_comm r 6] using hSix)
    ((by norm_num : (1:ℝ) ≤ 3).trans (hSmall 46 (by norm_num))) (hSmall 94 (by norm_num))
    (hSmall 46 (by norm_num)) ((by norm_num : (1:ℝ) ≤ 3).trans (hSmall 94 (by norm_num)))
    ((by norm_num : (1:ℝ) ≤ 3).trans (hSmall 190 (by norm_num))) s t hs ht hCutθ hRouteθ
    (fun ε h => (hr ε (hTolerance ε h)).1) (fun ε h => (hr ε (hTolerance ε h)).2)
    packets eTop eLow hDis (by
      intro v
      cases v with
      | inl v => exact hReg (.inl v)
      | inr v => exact (notMem_empty _ v.prop).elim)
  have hUnion' : (⨆ j, (packets j).original) = pullDirectedPair e e (induced P.arcUnion core) := hUnion
  let T := liftDirectedPair emb emb T₀
  have hPoint (x : ↥core) : x ∈ Zᶜ := by simp [Z]
  let sub (x : ↥core) : ↥Zᶜ := ⟨x,hPoint x⟩
  have hT (x y : ↥Zᶜ) : T.Adj x.val y.val ↔ T₀.Adj x y :=
    liftDirectedPair_adj emb emb T₀ x y
  have hTBound : T ≤ induced ((H \ C) \ P.arcUnion) core := by
    rintro _ _ ⟨x,y,rfl,rfl,h⟩
    have hh := hT₀ (show (liftOrdinaryCycleArcs (↥Z) T₀).Adj (.inl x) (.inl y) from h)
    refine ⟨hh.1,fun h => hh.2 ?_⟩
    exact (congrArg (fun D : Digraph (↥Zᶜ ⊕ ↥Z) => D.Adj (.inl x) (.inl y)) hUnion').mpr h
  refine ⟨T,?_,hTBound,?_⟩
  · intro x
    exact ⟨(lift_pair_semidegree emb emb T₀ false (sub x)).trans (hDegT (sub x)).1,
      (lift_pair_semidegree emb emb T₀ true (sub x)).trans (hDegT (sub x)).2⟩
  intro R hR hSucc hRDis
  let R' := induced R Zᶜ
  have hR' (x : ↥Zᶜ) : inDegree R' x = r ∧ outDegree R' x = r := by
    have he := empty_induced_degrees R x
    exact ⟨he.1.trans (hR x.val).1,he.2.trans (hR x.val).2⟩
  have hNext (i : Fin (14*q)) (x y : ↥Zᶜ) (hx : x ∈ X i) (hxy : R'.Adj x y) :
      y ∈ X (finRotate _ i) := by
    obtain ⟨j,rfl⟩ := idx.surjective i
    have hPhys (k : Fin (7*(2*q))) (v : ↥Zᶜ) : v ∈ X (idx k) ↔ v.val.val ∈ I.clusters (0,k) := by
      rw [← hMaps]
      exact ⟨fun h => mem_map.mpr ⟨v,h,rfl⟩,fun h => by
        obtain ⟨w,hw,he⟩ := mem_map.mp h
        exact (emb.trans physical).injective he ▸ hw⟩
    rw [hIdx]
    exact (hPhys _ _).mpr (hSucc j x.val y.val ((hPhys _ _).mp hx) hxy)
  have hBlockGraph : (⨆ i, P₀ i) = pullDirectedPair e e (T ⊔ induced P.arcUnion core) := by
    refine hSplit.trans ((congrArg (fun D => liftOrdinaryCycleArcs (↥Z) T₀ ⊔ D) hUnion').trans ?_)
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · exact or_congr (hT x y).symm Iff.rfl
    all_goals first | exact (notMem_empty _ x.prop).elim | exact (notMem_empty _ y.prop).elim
  have hReserved : Disjoint (liftOrdinaryCycleArcs (↥Z) R') (⨆ i, P₀ i) := by
    rw [hBlockGraph]
    apply disjoint_iff_inf_le.mpr
    rintro (x | x) (y | y) ⟨h₁,h₂⟩
    · exact disjoint_iff_inf_le.mp hRDis ⟨h₁,h₂⟩
    all_goals exact h₁
  obtain ⟨F,hF,hApart,hCycles,hKeep⟩ := kuhn_osthus_lemma_10_4_of_original_blocks X P₀
    (fun i => (packets i).absorptionOrder) (fun i => (hBlocks i).2.2) hSep R' hR' hNext hReserved
  let F' (i : Fin (r*7)) := eq.permCongr (F i)
  have hTransport (i : Fin (r*7)) (x y : ↥Zᶜ ⊕ ↥Z) : F' i (eq x) = eq y ↔ F i x = y := by
    rw [show F' i (eq x) = eq (F i x) by simp [F',Equiv.permCongr_apply]]
    exact eq.injective.eq_iff
  refine ⟨F',?_,?_,fun i => spanning_cycle_permCongr eq _ (hCycles i),?_⟩
  · ext x y
    obtain ⟨x,rfl⟩ := eq.surjective x
    obtain ⟨y,rfl⟩ := eq.surjective y
    have he : (matchingUnion F').Adj (eq x) (eq y) ↔ (matchingUnion F).Adj x y :=
      exists_congr (fun i => hTransport i x y)
    rw [he,hF,hBlockGraph]
    rcases x with x | x <;> rcases y with y | y
    · rfl
    all_goals first | exact (notMem_empty _ x.prop).elim | exact (notMem_empty _ y.prop).elim
  · intro i j hij x he
    obtain ⟨v,rfl⟩ := eq.surjective x
    have hi := (hTransport i v (F i v)).mpr rfl
    have hj := (hTransport j v (F j v)).mpr rfl
    exact hApart i j hij v (eq.injective (hi.symm.trans (he.trans hj)))
  · intro i j x y h
    obtain ⟨x,rfl⟩ := eq.surjective x
    obtain ⟨y,rfl⟩ := eq.surjective y
    apply (hTransport _ x y).mpr
    apply hKeep i j
    rw [show (packets i).absorptionOrder j =
      pullDirectedPair e e (induced (P.paths (0,parityIntervalOrder j) i).unionPaths core) from hMark i j]
    exact h

/-- The chord and parity families partition the physical remainder after
their own auxiliary intervals have been removed. The coarse auxiliary
arcs may share endpoints with arcs of the supplied remainder. -/
theorem chord_parity_external_partition {V : Type*}
    (J CA fine coarse T chord parity : Digraph V)
    (hChord : J ⊔ fine ≤ chord) (hChordBound : chord ≤ J ⊔ CA ⊔ fine)
    (hParity : parity = (CA \ chord) ⊔ (T ⊔ coarse))
    (hFineJ : Disjoint fine J) (hFineCA : Disjoint fine CA)
    (hCoarseCA : Disjoint coarse CA) (hCoarseT : Disjoint coarse T)
    (hTJ : Disjoint T J) (hTCA : Disjoint T CA) :
    Disjoint (chord \ fine) (parity \ coarse) ∧
      (chord \ fine) ⊔ (parity \ coarse) = J ⊔ CA ⊔ T := by
  have hFirst : chord \ fine = J ⊔ (chord ⊓ CA) := by
    ext x y
    simp only [Digraph.sup_adj,Digraph.sdiff_adj,Digraph.inf_adj]
    have hBound : chord.Adj x y → (J.Adj x y ∨ CA.Adj x y) ∨ fine.Adj x y := fun h => hChordBound h
    have hJ : J.Adj x y → chord.Adj x y := fun h => hChord (Or.inl h)
    have hJF : ¬ (fine.Adj x y ∧ J.Adj x y) :=
      fun h => disjoint_iff_inf_le.mp hFineJ h
    have hCF : ¬ (fine.Adj x y ∧ CA.Adj x y) :=
      fun h => disjoint_iff_inf_le.mp hFineCA h
    tauto
  have hSecond : parity \ coarse = (CA \ chord) ⊔ T := by
    rw [hParity]
    ext x y
    simp only [Digraph.sup_adj,Digraph.sdiff_adj]
    have hCC : ¬ (coarse.Adj x y ∧ CA.Adj x y) :=
      fun h => disjoint_iff_inf_le.mp hCoarseCA h
    have hCT : ¬ (coarse.Adj x y ∧ T.Adj x y) :=
      fun h => disjoint_iff_inf_le.mp hCoarseT h
    tauto
  rw [hFirst,hSecond]
  refine ⟨disjoint_iff_inf_le.mpr ?_,?_⟩
  · intro x y h
    have hh : (J.Adj x y ∨ chord.Adj x y ∧ CA.Adj x y) ∧
        (CA.Adj x y ∧ ¬ chord.Adj x y ∨ T.Adj x y) := h
    have hJ : J.Adj x y → chord.Adj x y := fun h => hChord (Or.inl h)
    have hJT : ¬ (T.Adj x y ∧ J.Adj x y) := fun h => disjoint_iff_inf_le.mp hTJ h
    have hCT : ¬ (T.Adj x y ∧ CA.Adj x y) := fun h => disjoint_iff_inf_le.mp hTCA h
    change False
    tauto
  · ext x y
    simp only [Digraph.sup_adj,Digraph.sdiff_adj,Digraph.inf_adj]
    tauto

end OverfullWork.ChenShan
