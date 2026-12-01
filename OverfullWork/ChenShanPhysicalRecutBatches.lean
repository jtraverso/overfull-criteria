module

public import OverfullWork.ChenShanRecutInsertionProfiles
public import OverfullWork.ChenShanCertifiedBatchAssembly
public import OverfullWork.CMSCrossingPairTransport
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedClusterQuotient DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

universe uI

/-- Insert each vertex into slot zero of its assigned cluster. -/
noncomputable def placementCells {V K : Type*}
    (old : K × Fin 3 → Finset V) (pool : Finset V) (place : pool → K)
    (j : K × Fin 3) : Finset V :=
  old j ∪ if j.2 = 0 then
    (univ.filter (fun x : pool => place x = j.1)).map (Function.Embedding.subtype _)
  else ∅

/-- The physical insertion sets realize the exact same fibers used
to compute the route demands. -/
theorem placementCells_spec {V K : Type*} [Fintype K]
    (old : K × Fin 3 → Finset V) (pool : Finset V) (place : pool → K) (m : ℕ)
    (hDisj : Pairwise (fun p p' => Disjoint (old p) (old p')))
    (hPool : ∀ p, Disjoint (old p) pool) (hSize : ∀ p, (old p).card = m) :
    let B := placementCells old pool place
    let added (j : K) := (univ.filter (fun x : pool => place x = j)).card
    Pairwise (fun p p' => Disjoint (B p) (B p')) ∧
    univ.biUnion B = univ.biUnion old ∪ pool ∧
    (∀ p, old p ⊆ B p) ∧
    (∀ j k, (B (j,k)).card = m+(if k = 0 then added j else 0)) ∧
    ∀ p x, x ∈ B p \ old p ↔ ∃ hx : x ∈ pool, p.2 = 0 ∧ place ⟨x,hx⟩ = p.1 := by
  intro B added
  let insert (p : K × Fin 3) := if p.2 = 0 then
    (univ.filter (fun x : pool => place x = p.1)).map (Function.Embedding.subtype _) else ∅
  have hMem (p : K × Fin 3) (x : V) :
      x ∈ insert p ↔ ∃ hx : x ∈ pool, p.2 = 0 ∧ place ⟨x,hx⟩ = p.1 := by
    by_cases hp : p.2 = 0
    · simp only [insert,ite_eq_left hp,mem_map,mem_filter,mem_univ,true_and,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property,hp,hy⟩
      · rintro ⟨hx,_,he⟩
        exact ⟨⟨x,hx⟩,he,rfl⟩
    · simp [insert,hp]
  have hSub (p : K × Fin 3) : insert p ⊆ pool :=
    fun x hx => ((hMem p x).mp hx).choose
  have hCross (p p' : K × Fin 3) : Disjoint (old p) (insert p') :=
    (hPool p).mono_right (hSub p')
  refine ⟨?_,?_,fun _ => subset_union_left,?_,?_⟩
  · intro p p' hp
    change Disjoint (old p ∪ insert p) (old p' ∪ insert p')
    refine disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hDisj hp,hCross p p'⟩,
        disjoint_union_right.mpr ⟨(hCross p' p).symm,Finset.disjoint_left.mpr ?_⟩⟩
    intro x hx hy
    obtain ⟨_,h₁,h₂⟩ := (hMem p x).mp hx
    obtain ⟨_,h₃,h₄⟩ := (hMem p' x).mp hy
    exact hp (Prod.ext (h₂.symm.trans h₄) (h₁.trans h₃.symm))
  · ext x
    change x ∈ univ.biUnion (fun p => old p ∪ insert p) ↔ _
    simp only [mem_union,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨p,hp | hp⟩
      · exact Or.inl ⟨p,hp⟩
      · exact Or.inr (hSub p hp)
    · rintro (⟨p,hp⟩ | hx)
      · exact ⟨p,Or.inl hp⟩
      · exact ⟨(place ⟨x,hx⟩,0),Or.inr ((hMem _ _).mpr ⟨hx,rfl,rfl⟩)⟩
  · intro j k
    change (old (j,k) ∪ insert (j,k)).card = _
    rw [card_union_of_disjoint (hCross _ _),hSize]
    by_cases hk : k = 0 <;> simp only [insert,added,hk,ite_true,ite_false,card_map,card_empty]
  · intro p x
    change x ∈ (old p ∪ insert p) \ old p ↔ _
    rw [← hMem]
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h,fun hx => Finset.disjoint_left.mp (hCross p p) hx h⟩⟩

/-- Group the cleaned visit cells of one label into the three slots
on each base cluster of a shore. -/
noncomputable def cleanBatchCells {V I Labels T : Type*} {f visits : ℕ}
    {p : I → Bool} {bit : Bool}
    (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
    (l : Labels) (w : Fin f) (t : T) (j : Side p bit × Fin 3) : Finset V :=
  univ.biUnion (fun v : Fin visits => C (w,j.1.val,ofTransferIndex j.2) (l,v,t))

theorem cleanBatchCells_spec {V I Labels T : Type*} [Fintype I] {f visits : ℕ}
    (p : I → Bool) (bit : Bool)
    (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
    (l : Labels) (w : Fin f) (t : T) (m : ℕ)
    (hDisj : Pairwise (fun x y : Copy (Fin f) I × (Labels × (Fin visits × T)) =>
      Disjoint (C x.1 x.2) (C y.1 y.2)))
    (hSize : ∀ b z, (C b z).card = m) :
    let old := cleanBatchCells (p := p) (bit := bit) C l w t
    Pairwise (fun j j' => Disjoint (old j) (old j')) ∧
    (∀ j, (old j).card = visits*m) ∧
    univ.biUnion old = ((univ : Finset I).filter (fun j => p j = bit)).biUnion
      (fun j => (univ : Finset (ExpandedCycleVisit × Fin visits)).biUnion
        (fun z => C (w,j,z.1) (l,z.2,t))) := by
  intro old
  have hInj : Function.Injective (fun x : (Side p bit × Fin 3) × Fin visits =>
      ((w,x.1.1.val,ofTransferIndex x.1.2),(l,x.2,t)) :
        (Side p bit × Fin 3) × Fin visits → Copy (Fin f) I × (Labels × (Fin visits × T))) := by
    intro x y h
    apply Prod.ext _ (congrArg (fun v : Copy (Fin f) I × (Labels × (Fin visits × T)) => v.2.2.1) h)
    exact (transferCopyEmbedding w (Function.Embedding.subtype fun j => p j = bit)).injective
      (congrArg Prod.fst h)
  have hPair (j j' : Side p bit × Fin 3) (v v' : Fin visits) (hn : (j,v) ≠ (j',v')) :
      Disjoint (C (w,j.1.val,ofTransferIndex j.2) (l,v,t))
        (C (w,j'.1.val,ofTransferIndex j'.2) (l,v',t)) :=
    hDisj (fun he => hn (hInj (a₁ := (j,v)) (a₂ := (j',v')) he))
  refine ⟨?_,?_,?_⟩
  · intro j j' hj
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    obtain ⟨v',_,hv'⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hPair j j' v v'
      (fun he => hj (congrArg Prod.fst he))) hv hv'
  · intro j
    change (univ.biUnion (fun v : Fin visits => C (w,j.1.val,ofTransferIndex j.2) (l,v,t))).card = _
    rw [card_biUnion (fun v _ v' _ hn =>
      hPair j j v v' (fun he => hn (congrArg Prod.snd he)))]
    simp [hSize]
  · ext x
    simp only [old,cleanBatchCells,mem_biUnion,mem_univ,mem_filter,true_and]
    constructor
    · rintro ⟨⟨j,k⟩,v,hv⟩
      exact ⟨j.val,j.property,(ofTransferIndex k,v),hv⟩
    · rintro ⟨j,hj,⟨z,v⟩,hv⟩
      obtain ⟨k,rfl⟩ := transferVisitEquiv.surjective z
      exact ⟨(⟨j,hj⟩,k),v,hv⟩

/-- Simultaneously realize the insertion fibers as physical batches.
The labels, the degree tests and the routes all use these same fibers. -/
theorem FixedDensityRecut.physical_routed_batches
    {V I Labels T : Type*} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f
      (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (hν : 0 < ν) (hr : 2 ≤ ⌈(ν/4)*(R.h:ℝ)⌉₊)
    (θ μ : ℝ) (lost : ℕ) :
    let q := Fintype.card (Labels × Fin f × T)
    let visits := 2*(L+1)
    let s := R.order.permCongr (finRotate (Fintype.card I))
    ∀ (labels : Bool → Fin q → Finset V)
      (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V),
      RecutInsertionPools R.side R.cell R.h (R.m/(3*R.h*q)) labels C lost →
      RecutInsertionPlacements D R.side s labels C θ μ (α/2) R.h →
      Pairwise (fun x y : Copy (Fin f) I × (Labels × (Fin visits × T)) =>
        Disjoint (C x.1 x.2) (C y.1 y.2)) →
      (∀ b z, (C b z).card = R.cell-lost) →
      ∃ growth : ℕ, R.m/(3*R.h*q) = visits*((R.cell-lost)+growth) ∧
        ∀ bit l w t (avoid : Side R.side bit),
          let label := labels bit (recutLabelIndex Labels T f (l,w,t))
          let old := cleanBatchCells (p := R.side) (bit := bit) C l w t
          let pool := label \ univ.biUnion old
          pool.card = 3*R.h*(visits*growth) ∧
          let cap := ⌈4*(pool.card:ℝ)/((α/2-θ)*R.h)⌉₊ + 1
          ∃ B : Side R.side bit × Fin 3 → Finset V, ∃ added : Side R.side bit → ℕ,
            Pairwise (fun j j' => Disjoint (B j) (B j')) ∧
            univ.biUnion B = label ∧
            (∀ j, old j ⊆ B j) ∧
            (∀ j k, (B (j,k)).card = visits*(R.cell-lost)+(if k = 0 then added j else 0)) ∧
            (B (avoid,0) = old (avoid,0)) ∧
            (∀ j, added j ≤ cap) ∧ RecutTransferRoutes R bit (visits*growth) cap added ∧
            ∀ j x, x ∈ B j \ old j → j.2 = 0 ∧
              ∀ b z, b.2.1 = s j.1.val →
                μ*(C b z).card ≤ profileCount (C b z) (outProfile D x) := by
  intro q visits s labels C hPools hPlacements hSep hSize
  obtain ⟨growth,hTarget,hBatches⟩ := R.route_tested_placements hν hr θ μ lost labels C hPools hPlacements
  obtain ⟨growth₀,hTarget₀,hCover⟩ := hPools
  have hGrowth : growth₀ = growth := by
    have h := Nat.eq_of_mul_eq_mul_left (by dsimp [visits]; omega : 0 < visits)
      (hTarget₀.symm.trans hTarget)
    omega
  refine ⟨growth,hTarget,?_⟩
  intro bit l w t avoid label old pool
  obtain ⟨hDis,hCard,hOld⟩ := cleanBatchCells_spec R.side bit C l w t (R.cell-lost) hSep hSize
  refine ⟨?_,?_⟩
  · dsimp only [pool]
    rw [hOld,←hGrowth]
    exact (hCover bit l w t).2.2.2
  intro cap
  have hOldSub : univ.biUnion old ⊆ label := by
    rw [hOld]
    exact (hCover bit l w t).1
  have hBatches₀ := hBatches bit l w t avoid
  rw [← hOld] at hBatches₀
  obtain ⟨place,hTest,hCap,hRoutes⟩ := hBatches₀
  let B := placementCells old pool place
  let added (j : Side R.side bit) := (univ.filter (fun x : pool => place x = j)).card
  have hPoolDis (j : Side R.side bit × Fin 3) : Disjoint (old j) pool := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
  obtain ⟨hDisB,hUnion,hSub,hCardB,hNew⟩ := placementCells_spec old pool place
    (visits*(R.cell-lost)) hDis hPoolDis hCard
  have hUnionLabel : univ.biUnion B = label := by
    change univ.biUnion (placementCells old pool place) = label
    rw [hUnion]
    exact union_sdiff_of_subset hOldSub
  refine ⟨B,added,hDisB,hUnionLabel,hSub,?_,?_,hCap,hRoutes,?_⟩
  · intro j k
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      have hc := hCardB j k
      rw [ite_eq_left hk] at hc
      convert hc using 1
      apply congrArg (fun n => visits*(R.cell-lost)+n)
      apply congrArg Finset.card
      ext x
      simp
    · simpa only [ite_eq_right hk] using hCardB j k
  · apply subset_antisymm _ (hSub _)
    intro x hx
    by_contra hn
    obtain ⟨hp,_,he⟩ := (hNew (avoid,0) x).mp (mem_sdiff.mpr ⟨hx,hn⟩)
    exact (hTest ⟨x,hp⟩).1 he
  · intro j x hx
    obtain ⟨hp,h0,he⟩ := (hNew j x).mp hx
    exact ⟨h0,fun b z hb => (hTest ⟨x,hp⟩).2 b z (by rw [he]; exact hb)⟩

/-- Realize a routed batch by distinct original vertices. All moves
use the tests of their physical target, and the returned certificate
uses those very same vertices in its weight bound and arrival account. -/
theorem FixedDensityRecut.realize_physical_routes
    {V J : Type*} {I : Type uI} [Fintype V] [Fintype I]
    {D : Digraph V} {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (bit : Bool) (w : Fin f) (added : Side R.side bit → ℕ) (m u startCap cap : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (old B : Side R.side bit × Fin 3 → Finset V)
    (target : J → Finset V) (requiredTest : Copy (Fin f) I → J → Prop) (quota : J → ℕ)
    (ω : V → ℝ) (hω : ∀ x, 0 ≤ ω x)
    (hDis : Pairwise (fun j j' => Disjoint (B j) (B j')))
    (hOld : ∀ j, old j ⊆ B j)
    (hOldSize : ∀ j, (old j).card = m)
    (hB : ∀ j k, (B (j,k)).card = m+(if k = 0 then added j else 0))
    (hm : 0 < m) (hSmall : 4*cap ≤ m)
    (hRoutes : RecutTransferRoutes R bit u startCap added)
    (hCap : 3*⌈3/(ν/4)⌉₊*(⌈3/(ν/4)⌉₊+3)*u+1+startCap+2*u ≤ cap) :
    let s := R.order.permCongr (finRotate (Fintype.card I))
    let Rbase := simpleReducedGraph (quotient R.pure R.retained) R.side R.adj_cross R.adj_symm
    let base := Function.Embedding.subtype (fun i => R.side i = bit)
    let copy := transferCopyEmbedding w base
    let Dtr := chenShanTransferGraph Rbase base (base.trans s.toEmbedding)
    (∀ i j, admissibleThreeCellStep Dtr (i,0) j →
      ∃ test : TransferDestinationTests (J := J) G (old (i,0)),
        ∀ t, requiredTest (copy j) t →
          t ∈ test.indices ∧ test.target t = target t ∧ quota t ≤ test.threshold t) →
    Nonempty (CertifiedTransferBatch.{uI} G B copy target requiredTest quota
      (m+u) cap (univ.biUnion (fun j => old (j,0))) ω (4*(cap:ℝ)/m)) := by
  intro s Rbase base copy Dtr hTests
  obtain ⟨src,dst,tails,hSrc,hDst,hPath,hDepart⟩ := hRoutes
  let A (i : Side R.side bit) := old (i,0)
  let tests (i : Side R.side bit) (j : Side R.side bit × Fin 3) :
      TransferDestinationTests (J := J) G (A i) :=
    if h : admissibleThreeCellStep Dtr (i,0) j then (hTests i j h).choose else
      { indices := ∅, parent := fun _ => ∅, target := fun _ => ∅,
        threshold := fun _ => 0, density := fun _ => 0, error := 1, error_pos := by norm_num,
        budget := by simp, parent_nonempty := by simp, target_subset := by simp,
        target_size := by simp, regular := by simp, density_lower := by simp, degree_margin := by simp }
  have hEligible i j (_ : admissibleThreeCellStep Dtr (i,0) j) :
      (tests i j).eligible ⊆ A i ∧ m ≤ 2*(tests i j).eligible.card := by
    have hNonempty : (A i).Nonempty := card_pos.mp (by rwa [hOldSize])
    simpa only [A,hOldSize] using (tests i j).eligible_spec hNonempty
  obtain ⟨C,move,hDisC,hCover,hSize,hInj,hPassed,hWeight,hChange,hArrive⟩ :=
    exists_equalization_with_destination_eligibility_and_changes Dtr B hDis A
      (fun i => hOld (i,0)) added m u cap hm hSmall hB src dst
      (fun i => by
        convert hSrc i using 1
        congr 1
        ext j
        simp)
      (fun i k => by
        convert hDst i k using 1
        congr 1
        ext j
        simp) tails
      (fun j => ⟨(hPath j).1,(hPath j).2.1⟩) (fun j => (hDepart j).trans hCap)
      (fun i j => (tests i j).eligible) hEligible ω hω
  refine ⟨{
    cells := C
    Move := Σ j, (cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j)) : Type _)
    dest := fun e => e.2.val.2
    moved := move
    disjoint := hDisC
    cover := hCover
    card := hSize
    departure := fun j => (hChange.removed j).trans (by split_ifs <;> omega)
    arrivals := hArrive
    injective := hInj
    source := fun e => A e.2.val.1.1
    tests := fun e => tests e.2.val.1.1 e.2.val.2
    passed := fun e j => (mem_filter.mp (hPassed e).1).2 j
    targets := ?_
    weight := hWeight }⟩
  intro e t ht
  have hStep := lifted_transfer_arc_admissible (hPath e.1).1 e.2.property
  have hStep₀ : admissibleThreeCellStep Dtr (e.2.val.1.1,0) e.2.val.2 := ⟨rfl,hStep.2⟩
  simpa only [tests,dite_eq_left hStep₀] using (hTests _ _ hStep₀).choose_spec t ht

/-- Derive the tests for each physical transfer from the regular
pairs of the actual recut. The source is the cleaned slot zero,
and the tested targets are the actual cleaned product cells. -/
theorem FixedDensityRecut.transfer_tests_of_cleaned_cells
    {V I Labels T : Type*} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (bit : Bool) (start : I) (w : Fin f) (label : Labels) (block : T)
    (m growth : ℕ) (dTest η εTest μ σ : ℝ)
    (hd : 0 ≤ dTest) (hε : 0 < εTest) (hεOne : εTest ≤ 1)
    (hσ : 0 ≤ σ) (hErr : 2*η ≤ εTest) (hSlice : η ≤ εTest*σ)
    (hHalf : dTest ≤ μ/4) (hMargin : η+εTest ≤ μ)
    (hReg : R.reg ≤ η) (hDensity : 2*μ ≤ R.densityFloor)
    (hm : 0 < m)
    (hBudget : (Fintype.card Labels:ℝ)*(2+3*(f:ℝ))*
      Fintype.card (Fin (2*(L+1)) × T)*εTest ≤ 1/2) :
    let visits := 2*(L+1)
    ∀ (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
      (loss : Labels → Copy (Fin f) I × (Fin visits × T) → ℕ),
      (∀ b z, C b z ⊆ cluster R.retained b.2.1) →
      (∀ b z, (C b z).card = m) →
      Pairwise (fun x y : Copy (Fin f) I × (Labels × (Fin visits × T)) =>
        Disjoint (C x.1 x.2) (C y.1 y.2)) →
      (∀ j, ((cluster R.retained j).card:ℝ)*εTest ≤ m) →
      (∀ j, ((cluster R.retained j).card:ℝ)*σ ≤ (visits:ℝ)*m) →
      m+growth ≤ 2*m →
      (∀ l j, (loss l j:ℝ)+1 ≤ (μ/2)*m) →
      let s := R.order.permCongr (finRotate (Fintype.card I))
      let Rbase := simpleReducedGraph (quotient R.pure R.retained) R.side R.adj_cross R.adj_symm
      let base := Function.Embedding.subtype (fun i => R.side i = bit)
      let copy := transferCopyEmbedding w base
      let Dtr := chenShanTransferGraph Rbase base (base.trans s.toEmbedding)
      let old := cleanBatchCells (p := R.side) (bit := bit) C label w block
      ∀ i j, admissibleThreeCellStep Dtr (i,0) j →
        ∃ test : TransferDestinationTests (J := Labels × (Copy (Fin f) I × (Fin visits × T))) G (old (i,0)),
          ∀ b z, required s (finRotate f) start (copy j) b → ∀ l,
            (l,(b,z)) ∈ test.indices ∧ test.target (l,(b,z)) = C b (l,z.1,z.2) ∧
            ⌈dTest*(m+growth)+loss l (b,z)⌉₊ ≤ test.threshold (l,(b,z)) := by
  intro visits C loss hSub hSize hDis hTarget hSource hGrow hLoss s Rbase base copy Dtr old i j hStep
  have hCycle (i : I) : Rbase.Adj i (s i) := by
    obtain ⟨k,rfl⟩ := R.order.surjective i
    simpa only [Rbase,simpleReducedGraph,s,Equiv.permCongr_apply,Equiv.symm_apply_apply] using R.cycle k
  have hArc (i j : Side R.side bit) (h : Dtr.Adj i j) : Rbase.Adj (base i) (s (base j)) := h.2
  have hMove := transfer_move_of_admissible_step s Rbase.Adj base Dtr hArc hStep
  obtain ⟨_,hCard,_⟩ := cleanBatchCells_spec R.side bit C label w block m hDis hSize
  have hBefore : old (i,0) ⊆ cluster R.retained (base i) := by
    intro x hx
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact hSub _ _ hv
  have hSource₀ : ((cluster R.retained (base i)).card:ℝ)*σ ≤ (old (i,0)).card := by
    rw [hCard (i,0),Nat.cast_mul]
    exact hSource _
  have hUniform (a b : I) (hab : Rbase.Adj a b) :
      G.IsUniform η (cluster R.retained b) (cluster R.retained a) ∧
      2*μ ≤ (G.edgeDensity (cluster R.retained b) (cluster R.retained a):ℝ) := by
    obtain ⟨hU,hD⟩ := R.pairs b a (R.adj_symm a b hab)
    refine ⟨SimpleGraph.IsUniform.mono hReg ?_,?_⟩
    · intro U hU₁ W hW₁ hU₂ hW₂
      rw [← CMSBalancedCut.symmetric_density,← CMSBalancedCut.symmetric_density]
      exact hU U hU₁ W hW₁ hU₂ hW₂
    · rw [← CMSBalancedCut.symmetric_density]
      exact hDensity.trans hD
  have hNonempty (j : I) : (cluster R.retained j).Nonempty := by
    have hv : 0 < visits := by dsimp [visits]; omega
    have hc := card_le_card (hSub (w,j,.forward) (label,⟨0,hv⟩,block))
    rw [hSize] at hc
    exact card_pos.mp (hm.trans_le hc)
  have hResult := exists_transfer_tests G s (finRotate f) start Rbase.Adj
    (fun _ _ h => h.symm) hCycle (cluster R.retained) (base i) (copy j) (old (i,0)) hMove
    (fun l j => C j.1 (l,j.2.1,j.2.2)) (fun _ => m+growth) loss
    dTest η εTest μ σ hd hε hεOne hσ hErr hSlice hHalf hMargin
    (by simpa only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] using hBudget)
    hBefore hSource₀ (hUniform (base i)) (fun a _ => hNonempty a)
    (fun l b z _ => hSub b (l,z.1,z.2))
    (fun l b z _ => by rw [hSize]; exact hTarget _)
    (fun l b z _ => by rw [hSize]; exact hGrow)
    (fun l b z _ => by rw [hSize]; exact hLoss _ _)
  simpa only [Nat.cast_add] using hResult

/-- Realize the chosen routes with the marked-visit loss budget.
The regularity of the fixed recut supplies the vertex tests. -/
theorem FixedDensityRecut.certify_cleaned_physical_routes
    {V Labels T : Type*} {I : Type uI} [Fintype V] [Fintype I] [Fintype Labels] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph G) a ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (bit : Bool) (start : I) (w : Fin f) (label : Labels) (block : T)
    (m growth startCap cap : ℕ) (added : Side R.side bit → ℕ)
    (dTest η εTest μ σ γ : ℝ)
    (hd : 0 ≤ dTest) (hε : 0 < εTest) (hεOne : εTest ≤ 1)
    (hσ : 0 ≤ σ) (hErr : 2*η ≤ εTest) (hSlice : η ≤ εTest*σ)
    (hHalf : dTest ≤ μ/4) (hMargin : η+εTest ≤ μ)
    (hReg : R.reg ≤ η) (hDensity : 2*μ ≤ R.densityFloor)
    (hm : 0 < m) (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : 1 ≤ (μ/4)*m)
    (hBudget : (Fintype.card Labels:ℝ)*(2+3*(f:ℝ))*
      Fintype.card (Fin (2*(L+1)) × T)*εTest ≤ 1/2) :
    let visits := 2*(L+1)
    ∀ (C : Copy (Fin f) I → Labels × (Fin visits × T) → Finset V)
      (mark : Copy (Fin f) I → Fin visits) (B : Side R.side bit × Fin 3 → Finset V)
      (ω : V → ℝ),
      (∀ x, 0 ≤ ω x) →
      (∀ b z, C b z ⊆ cluster R.retained b.2.1) →
      (∀ b z, (C b z).card = m) →
      Pairwise (fun x y : Copy (Fin f) I × (Labels × (Fin visits × T)) =>
        Disjoint (C x.1 x.2) (C y.1 y.2)) →
      (∀ j, ((cluster R.retained j).card:ℝ)*εTest ≤ m) →
      (∀ j, ((cluster R.retained j).card:ℝ)*σ ≤ (visits:ℝ)*m) →
      (((visits+2:ℕ):ℝ)*growth+2*cap ≤ γ*((m:ℝ)+growth)) →
      4*cap ≤ visits*m →
      RecutTransferRoutes R bit (visits*growth) startCap added →
      3*⌈3/(ν/4)⌉₊*(⌈3/(ν/4)⌉₊+3)*(visits*growth)+1+startCap+2*(visits*growth) ≤ cap →
      let old := cleanBatchCells (p := R.side) (bit := bit) C label w block
      Pairwise (fun j j' => Disjoint (B j) (B j')) →
      (∀ j, old j ⊆ B j) →
      (∀ j k, (B (j,k)).card = visits*m+(if k = 0 then added j else 0)) →
      let s := R.order.permCongr (finRotate (Fintype.card I))
      let copy := transferCopyEmbedding w (Function.Embedding.subtype (fun i => R.side i = bit))
      let Key := Labels × (Copy (Fin f) I × (Fin visits × T))
      let loss (b : Copy (Fin f) I) (z : Fin visits × T) :=
        cap + if z.1 = mark b then visits*growth+cap else 0
      Nonempty (CertifiedTransferBatch.{uI} G B copy
        (fun j : Key => C j.2.1 (j.1,j.2.2.1,j.2.2.2))
        (fun b j => required s (finRotate f) start b j.2.1)
        (fun j => ⌈dTest*(m+growth)+loss j.2.1 j.2.2⌉₊)
        (visits*(m+growth)) cap (univ.biUnion (fun j => old (j,0))) ω (4*(cap:ℝ)/(visits*m))) := by
  intro visits C mark B ω hω hSub hSize hDis hTarget hSource hEdit hEnough hRoutes hCap
    old hDisB hOld hSizeB s copy Key loss
  obtain ⟨_,hOldSize,_⟩ := cleanBatchCells_spec R.side bit C label w block m hDis hSize
  obtain ⟨_,hGrow,hLossBudget⟩ :=
    marked_capacity_and_rounded_margin_of_edit_budget m growth cap visits γ μ
      hγ hγOne hγSmall hRound hEdit
  have hLoss (_l : Labels) (j : Copy (Fin f) I × (Fin visits × T)) :
      ((loss j.1 j.2:ℕ):ℝ)+1 ≤ (μ/2)*m := by
    have h := show loss j.1 j.2 ≤ visits*growth+2*cap by
      dsimp only [loss]
      split_ifs <;> omega
    exact (add_le_add (by exact_mod_cast h) le_rfl).trans hLossBudget
  rw [Nat.mul_add,← Nat.cast_mul]
  refine R.realize_physical_routes bit w added (visits*m) (visits*growth) startCap cap
    G old B _ _ _ ω hω hDisB hOld hOldSize hSizeB (Nat.mul_pos (by dsimp [visits]; omega) hm)
    hEnough hRoutes hCap ?_
  intro i j hStep
  obtain ⟨tests,hTests⟩ := R.transfer_tests_of_cleaned_cells G bit start w label block
    m growth dTest η εTest μ σ hd hε hεOne hσ hErr hSlice hHalf hMargin
    hReg hDensity hm hBudget C (fun _ j => loss j.1 j.2)
    hSub hSize hDis hTarget hSource hGrow hLoss i j hStep
  exact ⟨tests,fun t ht => hTests t.2.1 t.2.2 ht t.1⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
