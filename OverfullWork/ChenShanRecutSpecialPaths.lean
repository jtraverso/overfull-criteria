module

public import OverfullWork.ChenShanRecutSpecialFactorInput
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

noncomputable local instance (priority := high) {V : Type*} {N : MultiGraph V} :
    DecidableEq (Copies N) := Classical.decEq _

private theorem factor_graph_of_size_cast {V : Type*} [Fintype V] [DecidableEq V]
    {r f ℓ rounds n n' : ℕ} {core A B : Finset V} {D G : Digraph V}
    (I : PaletteSpecialFactorInput r f ℓ rounds n core A B D G) (h : n = n') :
    (h ▸ I : PaletteSpecialFactorInput r f ℓ rounds n' core A B D G).graph = I.graph := by
  subst n'
  rfl

private theorem factor_clusters_of_size_cast {V : Type*} [Fintype V] [DecidableEq V]
    {r f ℓ rounds n n' : ℕ} {core A B : Finset V} {D G : Digraph V}
    (I : PaletteSpecialFactorInput r f ℓ rounds n core A B D G) (h : n = n') :
    (h ▸ I : PaletteSpecialFactorInput r f ℓ rounds n' core A B D G).clusters = I.clusters := by
  subst n'
  rfl

/-- The lifted absorber reserve and both path partitions refer to the
same spanning bi-setup, with the fine partition given by its columns. -/
def RecutPathsAbsorber
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V)
    {D : Digraph W} {side : W → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ ℓF ℓC : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (fine : Fin (Fintype.card T) × Fin (f*(2*ℓF)) → Finset V)
    (coarse : Fin 1 × Fin (7*(2*ℓC)) → Finset V)
    (reserve : Digraph V) (εFinal d₀ : ℝ) : Prop :=
  let h := Fintype.card I
  let s := R.order.permCongr (finRotate h)
  let core := R.shore false ∪ R.shore true
  let inc := (Function.Embedding.subtype (· ∈ core)).trans emb
  ∃ (hh : 0 < h) (base : Fin h ≃ I) (start : I)
    (parts : Copy (Fin f) I → Finset core) (m : ℕ)
    (F : ∀ b, ProductRefinement (J := Fin (2*(L+1))) (K := T) (parts b) m)
    (G : Digraph core)
    (hFine : f*(2*ℓF) = f*(h*3)) (hCoarse : 7*(2*ℓC) = f*(h*3)),
    base ⟨0,hh⟩ = start ∧ (∀ i, base (finRotate h i) = s (base i)) ∧
    Pairwise (fun b c => Disjoint (parts b) (parts c)) ∧
    reserve = liftDirectedPair inc inc G ∧
    (∀ b, (parts b).map inc ⊆ if R.side b.2.1 then (R.shore true).map emb else (R.shore false).map emb) ∧
    RecutAbsorberGeometry R start parts m F G εFinal d₀ ∧
    (∀ j, fine j = ((F (cycleOrder base s (finCongr hFine j.2))).column
      ((Fintype.equivFin T).symm j.1)).map inc) ∧
    ∀ j, coarse j = (parts (cycleOrder base s (finCongr hCoarse j.2))).map inc

section

variable {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)

local notation "qCount" => Fintype.card (Unit × Fin f × T)
local notation "tCount" => Fintype.card (Copy (Fin f) I)
local notation "parentSize" => R.m/(3*R.h*f)
local notation "shoreA" => Finset.map emb (R.shore false)
local notation "shoreB" => Finset.map emb (R.shore true)
local notation "restored" => MultiGraph.addCopies M (MultiGraph.ofSimpleGraph
  (restoredCoreEdges H (Finset.map emb (R.del false ∪ R.del true))))

/-- The concrete paths and selected exterior copies on the retained recut.
The reserve and both witnesses can be used by subsequent constructions
while retaining the coloring of the unused copies. -/
structure RecutSpecialPathRealization (k roundsF roundsC : ℕ) (εFinal d₀ : ℝ) where
  reserve : Fin 5 → Digraph V
  fine : PaletteSpecialFactorInput (Fintype.card T) f (tCount/(2*f)) roundsF
    (parentSize/Fintype.card T) (shoreA ∪ shoreB) shoreA shoreB (reserve 1) (reserve 2)
  coarse : PaletteSpecialFactorInput 1 7 (tCount/14) roundsC parentSize
    (shoreA ∪ shoreB) shoreA shoreB (reserve 3) (reserve 4)
  finePaths : PaletteSpecialFactorWitness fine
  coarsePaths : PaletteSpecialFactorWitness coarse
  selected : Fin qCount ⊕ Fin 7 → Finset (Copies restored)
  selected_disjoint : Pairwise (fun i j => Disjoint (selected i) (selected j))
  fine_graph : ∀ c, fine.graph c = paletteCopySubgraph restored
    (selected (.inl (columnPaletteIndex T f ((Fintype.equivFin T).symm c.1,c.2))))
  coarse_graph : ∀ c, coarse.graph c = paletteCopySubgraph restored (selected (.inr c.2))
  remainder : ∃ C : (paletteCopySubgraph restored (univ \ univ.biUnion selected)).EdgeColoring
      (k - (qCount*(2*roundsF)+7*(2*roundsC))),
    PaletteMatchingBounds C shoreA shoreB
      (Finset.card shoreA * Finset.sup (shoreA ∪ shoreB) (MultiGraph.degree restored))
  paths_disjoint : Disjoint finePaths.realEdges coarsePaths.realEdges
  absorber_disjoint :
    Disjoint (finePaths.realEdges ∪ coarsePaths.realEdges) (unorderedReserveEdges (reserve 0))
  paths_in_host : finePaths.realEdges ∪ coarsePaths.realEdges ⊆ H.edgeSet
  reserve_in_host : ∀ i, unorderedReserveEdges (reserve i) ⊆ H.edgeSet
  reserve_in_core : ∀ i x y, (reserve i).Adj x y → x ∈ shoreA ∪ shoreB ∧ y ∈ shoreA ∪ shoreB
  absorber_oriented : ∀ x y, ¬ ((reserve 0).Adj x y ∧ (reserve 0).Adj y x)
  absorber : RecutPathsAbsorber (T := T) emb R fine.clusters coarse.clusters (reserve 0) εFinal d₀

/-- There is a realization of both kinds of special paths. -/
def RecutSpecialPaths {k : ℕ} (roundsF roundsC : ℕ) (εFinal d₀ : ℝ) : Prop :=
  Nonempty (RecutSpecialPathRealization emb H M R k roundsF roundsC εFinal d₀)

end

set_option maxHeartbeats 1200000 in
/-- Build both systems of special paths on the sampled recut. All fine
refinement labels are column indices. The targets may be supplied by
the uniform estimates for (5.12). -/
theorem SampledRecutMatchingIntervals.exists_special_paths
    {W V I : Type*} {T : Type} [Fintype W] [Fintype V] [Nonempty V] [Fintype I]
    [Fintype T] [Nonempty T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k roundsF roundsC : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
    (group : Fin (Fintype.card (Unit × Fin f × T)) → Fin 7)
    (εFinal εFine d₀ : ℝ) (hf : 0 < f) (hSeven : 7 ∣ f)
    (hd : 0 < d₀) (hdOne : d₀ ≤ 1)
    (hε : 0 ≤ εFinal) (hεC : εFinal ≤ d₀/64)
    (hεScale : max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine)
    (hεF : εFine ≤ d₀/64)
    (hMatch : SampledRecutMatchingIntervals (T := T) (Labels := Unit) emb H M R
      group εFinal d₀ hf hSeven (k := k) (fun a b => a = 2*roundsF ∧ b = 2*roundsC)) :
    let q := Fintype.card (Unit × Fin f × T)
    let t := Fintype.card (Copy (Fin f) I)
    let mcl := R.m/(3*R.h*f)
    let n := R.m/(3*R.h*q)
    let A := (R.shore false).map emb
    let B := (R.shore true).map emb
    let N := M.addCopies (MultiGraph.ofSimpleGraph
      (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
    let cap := (A ∪ B).sup N.degree
    (∃ bF bC,
      SpecialFactorTargetBounds (t/(2*f)) roundsF n (R.m/q*cap) bF d₀ ∧
      SpecialFactorTargetBounds (t/14) roundsC mcl (R.m/7*cap) bC d₀) →
    RecutSpecialPaths (T := T) emb H M R (k := k) roundsF roundsC εFinal d₀ := by
  intro q t mcl n A B N cap hTargets
  obtain ⟨bF,bC,hTargetF,hTargetC⟩ := hTargets
  obtain ⟨hh,base,start,parts,m,F,labels,P,block,S,hRoot,hStep,hStartSide,hAlt,hDis,hCover,
    hPartSide,hPartSize,_,⟨kF,kC,⟨rfl,rfl⟩,hPalette⟩,_,hBlock,hSelected,hColour,hRemainder,hReserves⟩ := hMatch
  let core := R.shore false ∪ R.shore true
  let _ : DecidableEq core := Classical.decEq _
  let inc := (Function.Embedding.subtype (· ∈ core)).trans emb
  let s := R.order.permCongr (finRotate (Fintype.card I))
  let cardT := Fintype.card T
  let ℓF := t/(2*f)
  let ℓC := t/14
  have hhBase : Fintype.card I = 2*R.h := by
    have h := side_card_add R.side
    rw [R.side_card false,R.side_card true] at h
    omega
  have ht : t = f*(Fintype.card I*3) := by
    simp [t,show Fintype.card ExpandedCycleVisit = 3 by decide]
  have hq : q = f*cardT := by simp [q,cardT]
  have hDiv : f ∣ q := ⟨cardT,hq⟩
  have hqPos := Nat.mul_pos hf (Fintype.card_pos (α := T))
  have htF : t = (2*f)*(3*R.h) := by rw [ht,hhBase]; ring
  have h7 : 7*(f/7) = f := Nat.mul_div_cancel' hSeven
  have htC : t = 14*((f/7)*(3*R.h)) := by
    calc
      t = f*(2*R.h*3) := by rw [ht,hhBase]
      _ = (7*(f/7))*(2*R.h*3) := congrArg (fun w => w*(2*R.h*3)) h7.symm
      _ = _ := by ring
  have hℓF : ℓF = 3*R.h := by dsimp only [ℓF]; rw [htF,Nat.mul_div_cancel_left _ (by positivity)]
  have hℓC : ℓC = (f/7)*(3*R.h) := by dsimp only [ℓC]; rw [htC,Nat.mul_div_cancel_left _ (by decide)]
  have hℓF₂ : 2 ≤ ℓF := by have := R.h_pos; omega
  have hWidth : 0 < f/7 := by omega
  have hℓC₂ : 2 ≤ ℓC := by
    have he := Nat.mul_le_mul_left (3*R.h) (show 1 ≤ f/7 by omega)
    have hp := R.h_pos
    rw [hℓC,Nat.mul_comm (f/7)]
    rw [Nat.mul_one] at he
    exact (show 2 ≤ 3*R.h by omega).trans he
  have hLenF : 2*ℓF = 1*(Fintype.card I*3) := by rw [hℓF,hhBase]; ring
  have hLenC : 2*ℓC = (f/7)*(Fintype.card I*3) := by rw [hℓC,hhBase]; ring
  have hTotF : f*(2*ℓF) = f*(Fintype.card I*3) := by rw [hLenF,one_mul]
  have hTotC : 7*(2*ℓC) = f*(Fintype.card I*3) := by rw [hLenC,← Nat.mul_assoc,h7]
  have hPartCard (b : Copy (Fin f) I) : (parts b).card = mcl := by
    obtain ⟨hPos,_,_,hSize⟩ := R.special_factor_dimensions hf (by change 0 < q; rw [hq]; exact hqPos) hDiv
    rw [hPartSize,hSize,Nat.mul_div_cancel_left _ hPos]
  have hColumnCard (b : Copy (Fin f) I) (z : T) : ((F b).column z).card = n :=
    R.special_factor_column_size hf hSeven hq _ (F b) (hPartSize b) z
  have hNSize : n = mcl/cardT := by
    let b := (cycleOrder (f := f) base s) ⟨0,by positivity⟩
    obtain ⟨z⟩ := ‹Nonempty T›
    have he := (F b).column_card_relation z
    rw [hPartCard b,hColumnCard b z] at he
    change mcl = cardT*n at he
    rw [he,Nat.mul_div_cancel_left _ Fintype.card_pos]
  let tOf := (Fintype.equivFin T).symm
  let fineParts (j : Fin cardT) b := ((F b).column (tOf j)).map inc
  let coarseParts (_ : Fin 1) (b : Copy (Fin f) I) := (parts b).map inc
  have hColSub (b : Copy (Fin f) I) (z : T) : (F b).column z ⊆ parts b :=
    (subset_biUnion_of_mem (F b).column (mem_univ z)).trans_eq (F b).columns_cover
  have hShorePart (b : Copy (Fin f) I) :
      (parts b).map inc ⊆ if R.side b.2.1 then B else A := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have hs := hPartSide b x hx
    have hFind : x.val ∈ R.shore (side x.val) := by
      rcases mem_union.mp x.property with h | h
      · have he := (mem_filter.mp (mem_sdiff.mp h).1).2
        rwa [he]
      · have he := (mem_filter.mp (mem_sdiff.mp h).1).2
        rwa [he]
    rw [hs] at hFind
    cases hb : R.side b.2.1
    · simpa only [hb,Bool.false_eq_true,ite_false] using
        (mem_map.mpr ⟨x.val,by simpa only [hb] using hFind,rfl⟩ : inc x ∈ (R.shore false).map emb)
    · simpa only [hb,ite_true] using
        (mem_map.mpr ⟨x.val,by simpa only [hb] using hFind,rfl⟩ : inc x ∈ (R.shore true).map emb)
  have hAB : Disjoint A B := (disjoint_map emb).mpr R.shore_disjoint
  have hCorePart (b : Copy (Fin f) I) : (parts b).map inc ⊆ A ∪ B := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    rcases mem_union.mp x.property with h | h
    · exact mem_union_left _ (mem_map.mpr ⟨x.val,h,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨x.val,h,rfl⟩)
  have hFind (v : V) (hv : v ∈ A ∪ B) : ∃ b x, x ∈ parts b ∧ inc x = v := by
    have he : A ∪ B = core.map emb := by simp only [A,B,core,map_union]
    rw [he] at hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have hm : (⟨x,hx⟩ : core) ∈ univ.biUnion parts := hCover.symm ▸ mem_univ _
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hm
    exact ⟨b,⟨x,hx⟩,hb,rfl⟩
  let order : LinearOrder core :=
    LinearOrder.lift' (Fintype.equivFin core) (Fintype.equivFin core).injective
  obtain ⟨G,w,_,hSep,hHost,_,hReq,hReqCols,hGeometry⟩ := hReserves order
  let D := @sampledSpecialReserves core order G w
  let reserve (i : Fin 5) := liftDirectedPair inc inc (D i)
  obtain ⟨hSep',hHost'⟩ := lift_special_reserve_edges inc D H hSep (fun i x y hxy =>
    ((H.comap emb).comap Subtype.val).mem_edgeSet.mp
      (hHost i (show s(x,y) ∈ unorderedReserveEdges (D i) from ⟨x,y,hxy,rfl⟩)))
  have hApart (i j : Fin 5) (hij : i ≠ j) (x y : V) (hxy : (reserve i).Adj x y) :
      ¬ (reserve j).Adj x y ∧ ¬ (reserve j).Adj y x := by
    have hx : s(x,y) ∈ unorderedReserveEdges (reserve i) := ⟨x,y,hxy,rfl⟩
    exact ⟨fun h => Set.disjoint_left.mp (hSep' hij) hx ⟨x,y,h,rfl⟩,
      fun h => Set.disjoint_left.mp (hSep' hij) hx ⟨y,x,h,Sym2.eq_swap⟩⟩
  have hCoreReq i a b (hab : required s (finRotate f) (base ⟨0,hh⟩) a b) :
      IsLowerSuperregularPair (reserve i) εFinal d₀ (coarseParts 0 a) (coarseParts 0 b) :=
    lift_lowerSuperregularPair_on_maps inc _ _ _ _ _ (hReq i a b (hRoot ▸ hab))
  have hFineReq i j a b (hab : required s (finRotate f) (base ⟨0,hh⟩) a b) :
      IsLowerSuperregularPair (reserve i) εFine d₀ (fineParts j a) (fineParts j b) :=
    lift_lowerSuperregularPair_on_maps inc _ _ _ _ _
      (hReqCols i a b (tOf j) (tOf j) εFine (hRoot ▸ hab) hε
        (by linarith only [hd,hεC]) hεScale (by linarith only [hdOne,hεF]))
  have hDisFine : Pairwise (fun a b : Fin cardT × Copy (Fin f) I =>
      Disjoint (fineParts a.1 a.2) (fineParts b.1 b.2)) := by
    intro a b hne
    apply (disjoint_map inc).mpr
    by_cases he : a.2 = b.2
    · have hIndex : tOf a.1 ≠ tOf b.1 := fun h => hne (Prod.ext (tOf.injective h) he)
      change Disjoint ((F a.2).column (tOf a.1)) ((F b.2).column (tOf b.1))
      rw [← he]
      exact (F a.2).columns_disjoint hIndex
    · exact (hDis he).mono (hColSub _ _) (hColSub _ _)
  let fineIndex (c : Fin cardT × Fin f) := columnPaletteIndex T f (tOf c.1,c.2)
  let fineGraph c := paletteCopySubgraph N (S (.inl (fineIndex c)))
  let coarseGraph (c : Fin 1 × Fin 7) := paletteCopySubgraph N (S (.inr c.2))
  have hSizesF (l : Fin q) : (A ∩ block (.inl l)).card = R.m/q := by
    have he : (A ∩ block (.inl l)).card*q = R.m := hBlock (.inl l)
    calc
      _ = ((A ∩ block (.inl l)).card*q)/q :=
        (Nat.mul_div_cancel _ (by rw [hq]; exact hqPos)).symm
      _ = _ := congrArg (fun z => z/q) he
  have hSizesC (j : Fin 7) : (A ∩ block (.inr j)).card = R.m/7 := by
    have he : (A ∩ block (.inr j)).card*7 = R.m := hBlock (.inr j)
    calc
      _ = ((A ∩ block (.inr j)).card*7)/7 := (Nat.mul_div_cancel _ (by decide)).symm
      _ = _ := congrArg (fun z => z/7) he
  have hColoursF (c : Fin cardT × Fin f) :
      ∃ C : (fineGraph c).EdgeColoring (roundsF*2),
        PaletteMatchingBounds C A B (R.m/q*cap) ∧
        ∀ j v, v ∈ paletteCoveredCore C A B j → ∃ i, 0 < i ∧ i < 2*ℓF ∧
          v ∈ fineParts c.1 (cycleOrder base s (canonicalSpecialPosition hf (by omega)
            c.2 i)) := by
    have h := hColour (.inl (fineIndex c))
    have hP : (P (.inl (fineIndex c))).card = roundsF*2 :=
      (hPalette _).trans (Nat.mul_comm _ _)
    rw [hP,hSizesF] at h
    obtain ⟨C,hBound,hOcc⟩ := h
    refine ⟨C,hBound,?_⟩
    intro j v hv
    have hTag : (recutLabelIndex Unit T f).symm (fineIndex c) = ((),c.2,tOf c.1) := by
      change (recutLabelIndex Unit T f).symm (recutLabelIndex Unit T f ((),c.2,tOf c.1)) = _
      exact Equiv.symm_apply_apply _ _
    obtain ⟨i,hi,hLim,hMem⟩ := hOcc j v hv
    have hFirst : ((recutLabelIndex Unit T f).symm (fineIndex c)).2.1 = c.2 :=
      congrArg (fun tag => tag.2.1) hTag
    have hLast : ((recutLabelIndex Unit T f).symm (fineIndex c)).2.2 = tOf c.1 :=
      congrArg (fun tag => tag.2.2) hTag
    change v ∈ (((F (cycleOrder base s (canonicalSpecialPosition hf (by omega)
      ((recutLabelIndex Unit T f).symm (fineIndex c)).2.1 i))).column
      ((recutLabelIndex Unit T f).symm (fineIndex c)).2.2).map inc) at hMem
    rw [hFirst,hLast] at hMem
    exact ⟨i,hi,by simpa only [hLenF,Sum.elim_inl] using hLim,hMem⟩
  have hColoursC (c : Fin 1 × Fin 7) :
      ∃ C : (coarseGraph c).EdgeColoring (roundsC*2),
        PaletteMatchingBounds C A B (R.m/7*cap) ∧
        ∀ j v, v ∈ paletteCoveredCore C A B j → ∃ i, 0 < i ∧ i < 2*ℓC ∧
          v ∈ coarseParts c.1 (cycleOrder base s (canonicalSpecialPosition hf (by omega)
            (coarseIntervalStart hf hSeven c.2) i)) := by
    have h := hColour (.inr c.2)
    have hP : (P (.inr c.2)).card = roundsC*2 := (hPalette _).trans (Nat.mul_comm _ _)
    rw [hP,hSizesC] at h
    obtain ⟨C,hBound,hOcc⟩ := h
    refine ⟨C,hBound,?_⟩
    intro j v hv
    simpa only [hLenC,Sum.elim_inr,coarseParts] using hOcc j v hv
  choose colourF hBoundsF hOccF using hColoursF
  choose colourC hBoundsC hOccC using hColoursC
  have hRootSide : R.side (base ⟨0,hh⟩) = false := by rw [hRoot]; exact hStartSide
  have hf₂ : 2 ≤ f := (by decide : 2 ≤ 7).trans (Nat.le_of_dvd hf hSeven)
  let fine := specialFactorInputOfRecutCycle hh hf hf₂ hℓF₂
    base s R.side hStep hAlt hRootSide id 1 hLenF hTotF
    (fun c i => by
      apply Fin.ext
      change (c.val*(2*ℓF)+i)%(f*(2*ℓF)) =
        (c.val*(Fintype.card I*3)+i)%(f*(Fintype.card I*3))
      rw [hLenF,one_mul])
    fineParts (A ∪ B) A B hDisFine
    (fun j b => (map_subset_map.mpr (hColSub b (tOf j))).trans (hCorePart b))
    (by
      intro v hv
      obtain ⟨b,x,hx,rfl⟩ := hFind v hv
      have he : x ∈ univ.biUnion (F b).column := (F b).columns_cover.symm ▸ hx
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp he
      exact ⟨tOf.symm z,b,mem_map.mpr ⟨x,by simpa only [Equiv.apply_symm_apply] using hz,rfl⟩⟩)
    (fun j b => by
      change (((F b).column (tOf j)).map inc).card = n
      rw [card_map,hColumnCard])
    (fun j b => (map_subset_map.mpr (hColSub b (tOf j))).trans (hShorePart b))
    hAB fineGraph colourF _ hBoundsF hOccF (reserve 1) (reserve 2)
    εFine d₀ bF hd hdOne hεF hTargetF (hApart 1 2 (by decide)) (hFineReq 1) (hFineReq 2)
  let coarse := specialFactorInputOfRecutCycle hh hf (by decide : 2 ≤ 7) hℓC₂
    base s R.side hStep hAlt hRootSide (coarseIntervalStart hf hSeven) (f/7) hLenC hTotC
    (fun c i => canonicalSpecialPosition_coarse hf hh hSeven (by omega) hLenC c i)
    coarseParts (A ∪ B) A B
    (by
      intro u v hne
      apply (disjoint_map inc).mpr
      exact hDis (fun he => hne (Prod.ext (Subsingleton.elim _ _) he)))
    (fun _ => hCorePart)
    (by
      intro v hv
      obtain ⟨b,x,hx,he⟩ := hFind v hv
      exact ⟨0,b,mem_map.mpr ⟨x,hx,he⟩⟩)
    (fun _ b => by change ((parts b).map inc).card = mcl; rw [card_map,hPartCard])
    (fun _ => hShorePart) hAB coarseGraph colourC _ hBoundsC hOccC
    (reserve 3) (reserve 4) εFinal d₀ bC hd hdOne hεC hTargetC
    (hApart 3 4 (by decide)) (fun _ => hCoreReq 3) (fun _ => hCoreReq 4)
  let fine' : PaletteSpecialFactorInput cardT f ℓF roundsF (mcl/cardT) (A ∪ B) A B
      (reserve 1) (reserve 2) := hNSize ▸ fine
  obtain ⟨P',Q',hApart',hAbs,hBoth⟩ := exists_fine_and_coarse_special_factors t f cardT mcl
    roundsF roundsC (A ∪ B) A B reserve H.edgeSet hSep' hHost' fine' coarse
  refine ⟨⟨reserve,fine',coarse,P',Q',S,hSelected,?_,fun _ => rfl,?_,hApart',hAbs,hBoth,hHost',?_,?_,?_⟩⟩
  · intro c
    exact congrFun (factor_graph_of_size_cast fine hNSize) c
  · have hSum : (∑ i, (P i).card) = q*(2*roundsF)+7*(2*roundsC) := by
      simp only [hPalette,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
        Fintype.card_fin,Nat.nsmul_eq_mul,q]
    change ∃ C : (paletteCopySubgraph N (univ \ univ.biUnion S)).EdgeColoring (k - ∑ i, (P i).card),
      PaletteMatchingBounds C A B (A.card*cap) at hRemainder
    rw [hSum] at hRemainder
    exact hRemainder
  · rintro i x y ⟨u,v,rfl,rfl,_⟩
    have hCore (w : core) : inc w ∈ A ∪ B := by
      rw [← map_union]
      exact mem_map.mpr ⟨w.val,w.property,rfl⟩
    exact ⟨hCore u,hCore v⟩
  · rintro x y ⟨⟨u,v,rfl,rfl,huv⟩,hvu⟩
    have hBack := (liftDirectedPair_adj inc inc (D 0) v u).mp hvu
    change (orientedSpecialAbsorber G w).Adj u v at huv
    change (orientedSpecialAbsorber G w).Adj v u at hBack
    have hOne := orientedSpecialAbsorber_exactly_one G w huv.1 huv.2.1
    simp [Xor,huv,hBack] at hOne
  · refine ⟨hh,base,start,parts,m,F,D 0,hTotF,hTotC,hRoot,hStep,hDis,rfl,hShorePart,hGeometry,?_,fun _ => rfl⟩
    intro c
    exact congrFun (factor_clusters_of_size_cast fine hNSize) c

/-- Choose the quantitative thresholds uniformly and then build the
two actual path systems from the rounded palettes on the retained recut. -/
theorem exists_uniform_recut_special_paths
    (K f L g : ℕ) (T : Type) [Fintype T] [Nonempty T]
    (d₀ ρ ξ : ℝ) (hK : 0 < K) (hf : 0 < f) (hSeven : 7 ∣ f)
    (hd₀ : 0 < d₀) (hdOne : d₀ ≤ 1) (hρ : 0 < ρ) (hξ : 0 < ξ) (hρSmall : ρ ≤ d₀^2/2048) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧
      ∀ {W V I : Type*} [Fintype W] [Fintype V] [Nonempty V] [Fintype I]
        (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
        {side : W → Bool} {ν τ α d ε θMax : ℝ} {kMin cellMin bOther m₀ k : ℕ}
        (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
          kMin K f (Fintype.card (Unit × Fin f × T)) L cellMin bOther m₀)
        (group : Fin (Fintype.card (Unit × Fin f × T)) → Fin 7)
        (εFinal εFine : ℝ),
        0 ≤ εFinal → εFinal ≤ d₀/64 →
        max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine → εFine ≤ d₀/64 →
        512 ≤ d₀^2*((f*(kMin*3):ℕ):ℝ) →
        2048 ≤ d₀^2*(cellMin:ℝ) → N ≤ (cellMin:ℝ) →
        let q := Fintype.card (Unit × Fin f × T)
        let t := Fintype.card (Copy (Fin f) I)
        let mcl := R.m/(3*R.h*f)
        let A := (R.shore false).map emb
        let B := (R.shore true).map emb
        let N' := M.addCopies (MultiGraph.ofSimpleGraph
          (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
        (↑((A ∪ B).sup N'.degree : ℕ):ℝ) ≤ δ*R.m →
        ∀ rounds : SpecialFactorRounds t f q (2*(L+1)) g mcl ρ ξ,
          SampledRecutMatchingIntervals (T := T) (Labels := Unit) emb H M R group
            εFinal d₀ hf hSeven (k := k) (fun a b => a = 2*rounds.r₃ ∧ b = 2*rounds.rDiamond) →
          RecutSpecialPaths (T := T) emb H M R (k := k) rounds.r₃ rounds.rDiamond εFinal d₀ := by
  obtain ⟨δ,N,hδ,hN,hTargets⟩ := exists_uniform_recut_special_path_targets
    K f (Fintype.card T) L g d₀ ρ ξ hK hf Fintype.card_pos hSeven hd₀ hρ hξ hρSmall
  refine ⟨δ,N,hδ,hN,?_⟩
  intro W V I _ _ _ _ emb H M side ν τ α d ε θMax kMin cellMin bOther m₀ k R group
    εFinal εFine hε hεC hεScale hεF hFD hLarge hNCell q t mcl A B N' hCap rounds hMatch
  have hq : q = f*Fintype.card T := by simp [q]
  exact hMatch.exists_special_paths emb H M R group εFinal εFine d₀ hf hSeven hd₀ hdOne
    hε hεC hεScale hεF (hTargets R hq hFD hLarge hNCell rounds _ hCap)

end OverfullWork.ChenShan.ExpandedCycleVisit
