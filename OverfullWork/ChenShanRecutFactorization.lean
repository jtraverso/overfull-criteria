module

public import OverfullWork.ChenShanPackAndAbsorb
public import OverfullWork.ChenShanRecutPhysicalCopyIndex
public import OverfullWork.ChenShanOrdinaryPhaseCopyIndex
public import OverfullWork.ChenShanSpecialExteriorCopyIndex

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
  DirectedSpanningConfiguration InducedDigraphSampling
open scoped Classical

universe u v

noncomputable local instance (priority := high) recutFactorizationCopiesDecEq {V : Type*} {M : MultiGraph V} :
    DecidableEq (Copies M) := Classical.decEq _

private def separateRecutOccurrences {O A B P Q E I J : Type*} :
    (O ⊕ E) ⊕ (((A ⊕ P) ⊕ I) ⊕ ((B ⊕ Q) ⊕ J)) ≃
      (E ⊕ (I ⊕ J)) ⊕ (O ⊕ ((A ⊕ B) ⊕ (P ⊕ Q))) where
  toFun
    | .inl (.inl o) => .inr (.inl o)
    | .inl (.inr e) => .inl (.inl e)
    | .inr (.inl (.inl (.inl a))) => .inr (.inr (.inl (.inl a)))
    | .inr (.inl (.inl (.inr p))) => .inr (.inr (.inr (.inl p)))
    | .inr (.inl (.inr i)) => .inl (.inr (.inl i))
    | .inr (.inr (.inl (.inl b))) => .inr (.inr (.inl (.inr b)))
    | .inr (.inr (.inl (.inr q))) => .inr (.inr (.inr (.inr q)))
    | .inr (.inr (.inr j)) => .inl (.inr (.inr j))
  invFun
    | .inl (.inl e) => .inl (.inr e)
    | .inl (.inr (.inl i)) => .inr (.inl (.inr i))
    | .inl (.inr (.inr j)) => .inr (.inr (.inr j))
    | .inr (.inl o) => .inl (.inl o)
    | .inr (.inr (.inl (.inl a))) => .inr (.inl (.inl (.inl a)))
    | .inr (.inr (.inl (.inr b))) => .inr (.inr (.inl (.inl b)))
    | .inr (.inr (.inr (.inl p))) => .inr (.inl (.inl (.inr p)))
    | .inr (.inr (.inr (.inr q))) => .inr (.inr (.inl (.inr q)))
  left_inv := by rintro ((o | e) | (((a | p) | i) | ((b | q) | j))) <;> rfl
  right_inv := by rintro ((e | (i | j)) | (o | ((a | b) | (p | q)))) <;> rfl

private theorem paletteInputCastCore_graph
    {V : Type*} [Fintype V] {core core' A B : Finset V}
    {h f ℓ s n : ℕ} {D G : Digraph V}
    (e : core = core') (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) (c : Fin h × Fin f) :
    (paletteInputCastCore e I).graph c = I.graph c := by
  subst core'
  rfl

set_option maxHeartbeats 2000000 in
/-- The matchings completed in §5.1.6 factorize the original host.
All occurrences are indexed by original unordered edges and physical copy numbers. -/
theorem RecutPackedCycles.factorization
    {W : Type u} {V : Type v} {I : Type*} {T : Type}
    [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    {emb : W ↪ V} {H : SimpleGraph V} [DecidableRel H.Adj] {M : MultiGraph V}
    {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin K f L cellMin bOther m₀ : ℕ}
    {R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀}
    {ρ ξ εFinal d₀ : ℝ} {k g : ℕ}
    (hRecut : RecutPackedCycles (T := T) emb H M R ρ ξ εFinal d₀ k g)
    (hReg : ∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) :
    ∃ C : (M.addCopies (MultiGraph.ofSimpleGraph H)).EdgeColoring k, C.IsFactorization := by
  classical
  let A := (R.shore false).map emb
  let B := (R.shore true).map emb
  let U := A ∪ B
  let Y₀ := (R.del false ∪ R.del true).map emb
  let Hc := H \ restoredCoreEdges H Y₀
  let restored := M.addCopies (MultiGraph.ofSimpleGraph (restoredCoreEdges H Y₀))
  obtain ⟨rounds,P,Habs,CA,Q,hF,hHabs,hCA,hQ,hSpecial,C,hBounds,Pck,D,hAB,hD,hDreg,_,CA',Pc,_,_,hCycles⟩ :=
    hRecut
  obtain ⟨Late,Fcy,Ccy,markF,markC,hDisF,hDisC,hMarkF,hMarkC,hMF,hMC,hDis,hCov⟩ := hCycles
  let Orig := M.addCopies (MultiGraph.ofSimpleGraph H)
  let Pf := paletteWitnessCastCore (compl_compl U).symm P.finePaths
  let Pc₀ := paletteWitnessCastCore (compl_compl U).symm P.coarsePaths
  let F₀ := (hostEdges (H.induce ((Uᶜ)ᶜ : Finset V)) (induced CA (Uᶜ)ᶜ ⊔ Q)).map
      (Function.Embedding.subtype (· ∈ (Uᶜ)ᶜ))
  let F := fromEdgeSet P.finePaths.realEdges ⊔ fromEdgeSet P.coarsePaths.realEdges ⊔ F₀
  let G := Hc \ F
  let embA := (Equiv.Finset.union A B hAB).toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let J := liftDirectedPair embA embA D
  let X := matchingUnion Fcy \ induced Late.arcUnion (Uᶜ)ᶜ
  let Y := matchingUnion Ccy \ induced Pc.arcUnion (Uᶜ)ᶜ
  have hUsed : Pck.used ⊆ crossingPhysicalEdges G A B := by
    rintro ⟨x,y⟩ h
    exact Pck.used_supported h
  have hJ := (lift_crossing_ordinary_remainder G A B hAB Pck.used D rounds.r hD hDreg).1
  obtain ⟨hJdir,hJAvoid⟩ := lifted_ordinary_avoids_packed_copies G A B hAB Pck.used D hD
  have hMemF (a : Pf.Augmentation ⊕ Pf.Filling) :
      Pf.realEdge a ∈ (fromEdgeSet P.finePaths.realEdges).edgeSet := by
    rw [edgeSet_fromEdgeSet,← paletteWitnessCastCore_realEdges (compl_compl U).symm,
      ← Pf.realEdge_range]
    exact ⟨⟨a,rfl⟩,Pf.realEdge_nondiagonal a⟩
  have hMemC (a : Pc₀.Augmentation ⊕ Pc₀.Filling) :
      Pc₀.realEdge a ∈ (fromEdgeSet P.coarsePaths.realEdges).edgeSet := by
    rw [edgeSet_fromEdgeSet,← paletteWitnessCastCore_realEdges (compl_compl U).symm,
      ← Pc₀.realEdge_range]
    exact ⟨⟨a,rfl⟩,Pc₀.realEdge_nondiagonal a⟩
  obtain ⟨phys,hPO,hPF,hPC,hPathF,hPathC⟩ := exists_recut_physical_copy_index
    H Hc A B (Uᶜ)ᶜ hAB Pck.used P.finePaths.realEdges P.coarsePaths.realEdges
    ⟨Pf.realEdge,Pf.realEdge_injective⟩ ⟨Pc₀.realEdge,Pc₀.realEdge_injective⟩ hMemF hMemC
    P.paths_disjoint (P.reserve 0) Habs CA J Q X Y hCov hDis (P.reserve_in_host 0)
    hHabs hCA hQ P.absorber_oriented P.absorber_disjoint hF hUsed hJ hJdir hJAvoid
  let fineTag (c : Fin (Fintype.card T) × Fin f) : Fin (Fintype.card (Unit × Fin f × T)) ⊕ Fin 7 :=
    Sum.inl (columnPaletteIndex T f ((Fintype.equivFin T).symm c.1,c.2))
  let coarseTag (c : Fin 1 × Fin 7) : Fin (Fintype.card (Unit × Fin f × T)) ⊕ Fin 7 := Sum.inr c.2
  have hFineTag : Function.Injective fineTag := by
    intro a b h
    have he := (columnPaletteIndex T f).injective (Sum.inl.inj h)
    exact Prod.ext ((Fintype.equivFin T).symm.injective (congrArg Prod.fst he)) (congrArg (fun p : T × Fin f => p.2) he)
  have hCoarseTag : Function.Injective coarseTag := by
    intro a b h
    exact Prod.ext (Subsingleton.elim _ _) (Sum.inr.inj h)
  obtain ⟨extF,hExtF,hExtFE⟩ := exists_special_exterior_copy_index
    (I := paletteInputCastCore (compl_compl U).symm P.fine) restored (P.selected ∘ fineTag)
    (fun c => (paletteInputCastCore_graph _ _ _).trans (P.fine_graph c))
    (fun _ _ h => P.selected_disjoint (fun he => h (hFineTag he)))
  obtain ⟨extC,hExtC,hExtCE⟩ := exists_special_exterior_copy_index
    (I := paletteInputCastCore (compl_compl U).symm P.coarse) restored (P.selected ∘ coarseTag)
    (fun c => (paletteInputCastCore_graph _ _ _).trans (P.coarse_graph c))
    (fun _ _ h => P.selected_disjoint (fun he => h (hCoarseTag he)))
  have hSelectedDis : Disjoint (Set.range extF) (Set.range extC) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    exact disjoint_left.mp (P.selected_disjoint (show fineTag x.1.1.2 ≠ coarseTag y.1.1.2 from
      fun h => by cases h)) (hExtF x) (he ▸ hExtC y)
  let extSelected := disjoint_copy_sum extF extC hSelectedDis
  let S := univ \ univ.biUnion P.selected
  let extO := (exterior_copies_by_colour C).symm.toEmbedding.trans (palette_copy_embedding restored S)
  have hExtO (a) : extO a ∈ S := palette_copy_embedding_mem _ _ _
  have hOSelected : Disjoint (Set.range extO) (Set.range extSelected) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y | y,he⟩
    · have he' : extF y = extO x := he
      exact (mem_sdiff.mp (hExtO x)).2 (mem_biUnion.mpr ⟨_,mem_univ _,he' ▸ hExtF y⟩)
    · have he' : extC y = extO x := he
      exact (mem_sdiff.mp (hExtO x)).2 (mem_biUnion.mpr ⟨_,mem_univ _,he' ▸ hExtC y⟩)
  let extAll := disjoint_copy_sum extO extSelected hOSelected
  let colour := recut_palette_phase_index T f rounds.r₃ rounds.rDiamond k hSpecial
  let E : _ → Type _ := Sum.elim Pck.OrdinaryPhase
    (Sum.elim
      (fun b : SpecialMarkIndex rounds.r₃ (Fintype.card T) f × Fin 2 =>
        Late.CompletedPhase b.1 (Fcy (markF b.1)) b.2)
      (fun b : SpecialMarkIndex rounds.rDiamond 1 7 × Fin 2 =>
        Pc.CompletedPhase b.1 (Ccy (markC b.1)) b.2))
  let endsIn : ∀ i, E i → V × V
    | .inl i => Pck.ordinaryPhaseEnds i
    | .inr (.inl b) => Late.completedPhaseEnds b.1 (Fcy (markF b.1)) b.2
    | .inr (.inr b) => Pc.completedPhaseEnds b.1 (Ccy (markC b.1)) b.2
  let sOrd : _ ↪ _ := ⟨Pck.ordinaryCopyIndex,Pck.ordinaryCopyIndex_injective⟩
  let sFine : _ ↪ _ := ⟨Late.phaseCopyIndex (Fcy ∘ markF),Late.phaseCopyIndex_injective (Fcy ∘ markF)⟩
  let sCoarse : _ ↪ _ := ⟨Pc.phaseCopyIndex (Ccy ∘ markC),Pc.phaseCopyIndex_injective (Ccy ∘ markC)⟩
  let aFine := Late.unmarkedArcIndex Fcy markF hMarkF hDisF
  let aCoarse := Pc.unmarkedArcIndex Ccy markC hMarkC hDisC
  let hEq : restored.addCopies (MultiGraph.ofSimpleGraph Hc) = Orig :=
    recut_restoration_eq_original M H Y₀
  let split := (Equiv.sumSigmaDistrib E).toEmbedding.trans
    (sOrd.sumMap ((Equiv.sumSigmaDistrib (fun i => E (.inr i))).toEmbedding.trans (sFine.sumMap sCoarse)))
  let join := separateRecutOccurrences.toEmbedding.trans
    ((extAll.sumMap (((Function.Embedding.refl _).sumMap
      ((aFine.sumMap aCoarse).sumMap (Function.Embedding.refl _))).trans phys)).trans
      ((recut_copy_sum restored Hc).trans (Equiv.cast (congrArg Copies hEq)).toEmbedding))
  let index := split.trans join
  have hFineEnds (a : Late.PackedSpecialOccurrences (Fcy ∘ markF)) :
      let e := Late.packedSpecialEnds (Fcy ∘ markF) a
      s(e.1,e.2) = (join (.inr (.inl a))).1 := by
    intro e
    rw [show (join (.inr (.inl a))).1 = _ from cast_copy_edge hEq _]
    rcases a with ((⟨b,x⟩ | (a | a)) | a)
    · exact (hPF (aFine ⟨b,x⟩)).symm
    · exact (hPathF (.inl a)).symm
    · exact (hPathF (.inr a)).symm
    · exact (endpoints_eq a.2.1).trans (hExtFE a).symm
  have hCoarseEnds (a : Pc.PackedSpecialOccurrences (Ccy ∘ markC)) :
      let e := Pc.packedSpecialEnds (Ccy ∘ markC) a
      s(e.1,e.2) = (join (.inr (.inr a))).1 := by
    intro e
    rw [show (join (.inr (.inr a))).1 = _ from cast_copy_edge hEq _]
    rcases a with ((⟨b,x⟩ | (a | a)) | a)
    · exact (hPC (aCoarse ⟨b,x⟩)).symm
    · exact (hPathC (.inl a)).symm
    · exact (hPathC (.inr a)).symm
    · exact (endpoints_eq a.2.1).trans (hExtCE a).symm
  apply factorization_of_copy_injection Orig k hReg colour endsIn index
  · rintro (i | (b | b)) e
    · cases e with
      | inl x =>
        obtain ⟨p,hp,hEnds⟩ := Pck.ordinaryCopyIndex_left i x
        change _ = (join (.inl (Pck.ordinaryCopyIndex ⟨i,.inl x⟩))).1
        rw [hp,show (join (.inl (.inl p))).1 = _ from cast_copy_edge hEq _]
        exact hEnds.trans (hPO p).symm
      | inr c =>
        rw [show (index ⟨.inl i,.inr c⟩).1 = _ from cast_copy_edge hEq _]
        change s((ends _ c).1,(ends _ c).2) = (extO ⟨i,c⟩).1
        rw [show (extO ⟨i,c⟩).1 = _ from palette_copy_embedding_edge _ _ _]
        have h := exterior_copies_by_colour_edge C ((exterior_copies_by_colour C).symm ⟨i,c⟩)
        rw [Equiv.apply_symm_apply] at h
        exact (endpoints_eq c.1).trans h
    · have h := Late.phaseCopyIndex_ends (Fcy ∘ markF) b e
      exact (congrArg (fun z : V × V => s(z.1,z.2)) h.symm).trans
        (hFineEnds (Late.phaseCopyIndex (Fcy ∘ markF) ⟨b,e⟩))
    · have h := Pc.phaseCopyIndex_ends (Ccy ∘ markC) b e
      exact (congrArg (fun z : V × V => s(z.1,z.2)) h.symm).trans
        (hCoarseEnds (Pc.phaseCopyIndex (Ccy ∘ markC) ⟨b,e⟩))
  · rintro (i | (b | b)) v
    · exact Pck.ordinary_phase_perfect hBounds hAB i v
    · exact hMF b.1 b.2 v
    · exact hMC b.1 b.2 v

/-- Complete the sampled host construction of §5.1.5–6 with a
1-factorization under the same host hypotheses. -/
theorem exists_factorization_from_sampled_recut_host
    (ν τ α densityCut : ℝ) (kMin cellMin bClean bOther z g : ℕ) (hg : 802 ≤ g)
    (β θ₀ C degreeRate ηMax d₀ : ℝ)
    (hν : 0 < ν) (hα : 0 < α) (hαOne : α ≤ 1) (hντ : ν ≤ τ) (hτα : 64*τ ≤ α)
    (hd : 0 < densityCut) (hdν : densityCut ≤ ν/16) (hdα : densityCut ≤ α/32)
    (hbClean : 0 < bClean) (hbOther : 0 < bOther)
    (hβ : 0 < β) (hβOne : β ≤ 1) (hθ : 0 < θ₀) (hθβ : θ₀ ≤ β/2)
    (hC : 0 < C) (hDegreeRate : 0 < degreeRate) (hηMax : 0 < ηMax)
    (hd₀ : 0 < d₀) (hd₀One : d₀ ≤ 1)
    (hFloor : d₀ ≤ (min (densityCut/4) ((α/4)/4)/4)/40) :
    ∃ (cap : ℝ) (N Nk : ℕ), 0 < cap ∧
        ∀ {W : Type u} {V : Type v} [Fintype W] [Fintype V] [Nonempty V]
          (emb : W ↪ V) (H : SimpleGraph V) [DecidableRel H.Adj]
          (M : MultiGraph V) (side : W → Bool) (m₀ k a : ℕ) (special : Finset V),
          let D : Digraph W := ⟨fun x y => H.Adj (emb x) (emb y)⟩
          let A (b : Bool) := ((univ : Finset W).filter (fun x => side x = b)).map emb
          N ≤ m₀ → Nk ≤ k → (a:ℝ) ≤ cap*k →
          (∀ bit, Fintype.card (Side side bit) = m₀) →
          (∀ x y, H.Adj x y → (x ∈ A false ∧ y ∈ A true) ∨ (x ∈ A true ∧ y ∈ A false)) →
          BipartiteExpandsAt D side ⌈ν*(m₀:ℝ)⌉₊ ⌈τ*(m₀:ℝ)⌉₊ →
          (∀ x, α*(m₀:ℝ) ≤ (inDegree D x:ℝ)) →
          (k:ℝ) ≤ degreeRate*m₀ → (Fintype.card V:ℝ) ≤ C*k →
          Even (Fintype.card V) →
          (∀ v, (M.addCopies (MultiGraph.ofSimpleGraph H)).degree v = k) →
          (∀ v ∈ A false ∪ A true, M.degree v ≤ a) → Nonempty (M.EdgeColoring k) →
          (∀ x ∉ A false ∪ A true, x ∉ special →
            β*k ≤ (M.degreeInto (A false ∪ A true) x:ℝ) ∧
            (M.degreeInto (A false ∪ A true) x - (M.neighboursInto (A false ∪ A true) x).card ≤ a ∨
              β*k ≤ min ((M.neighboursInto (A false) x).card:ℝ)
                ((M.neighboursInto (A true) x).card:ℝ))) →
          special.card ≤ z →
          ∃ C : (M.addCopies (MultiGraph.ofSimpleGraph H)).EdgeColoring k, C.IsFactorization := by
  obtain ⟨f,_,_,param,εFinal,_,Hmin,_,θMax,ε,ξ,cap,_,_,hCap,N,K,Nk,hHost⟩ :=
    exists_sampled_recut_packed_cycles_from_host.{u,v} ν τ α densityCut kMin cellMin bClean bOther z g hg
      β θ₀ C degreeRate ηMax d₀ hν hα hαOne hντ hτα hd hdν hdα hbClean hbOther
      hβ hβOne hθ hθβ hC hDegreeRate hηMax hd₀ hd₀One hFloor
  refine ⟨cap,N,Nk,hCap,?_⟩
  intro W V _ _ _ emb H _ M side m₀ k a special D A
    hN hk ha hSides hCross hExpand hMin hUpper hSize hEven hReg hCore hColour hRows hz
  obtain ⟨I,hI,rMin,_,minCell,_,R,_,hPacked⟩ :=
    hHost emb H M side m₀ k a special hN hk ha hSides hCross hExpand hMin hUpper hSize hEven
      hReg hCore hColour hRows hz
  let _ := hI
  exact hPacked.factorization hReg

end OverfullWork.ChenShan.ExpandedCycleVisit
