module

public import OverfullWork.ChenShanTransferBatchAssembly
public import OverfullWork.ChenShanRoutedBatchConstruction
public import OverfullWork.ChenShanTestedSpanningPartition
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

universe u v

/-- The part of a realized batch used by the spanning refinement and
the boundary estimate. The tests and the weight bound refer to the
same move indices as the arrival account. -/
structure CertifiedTransferBatch {V X K D : Type*} [Fintype V] [Fintype X]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (before : X → Finset V) (index : X → K)
    (targetCell : D → Finset V) (testAt : K → D → Prop) (quota : D → ℕ)
    (size cap : ℕ) (sourceUnion : Finset V) (ω : V → ℝ) (factor : ℝ) where
  cells : X → Finset V
  Move : Type u
  [finiteMoves : Fintype Move]
  dest : Move → X
  moved : Move → V
  disjoint : Pairwise (fun i j => Disjoint (cells i) (cells j))
  cover : univ.biUnion cells = univ.biUnion before
  card : ∀ i, (cells i).card = size
  departure : ∀ i, (before i \ cells i).card ≤ cap
  arrivals : ∀ i x, x ∈ cells i \ before i ↔ ∃ e, dest e = i ∧ moved e = x
  injective : Function.Injective moved
  source : Move → Finset V
  tests : ∀ e, TransferDestinationTests (J := D) G (source e)
  passed : ∀ e i, i ∈ (tests e).indices →
    (tests e).threshold i ≤ PrunedCore.neighboursIn G ((tests e).target i) (moved e)
  targets : ∀ e i, testAt (index (dest e)) i →
    i ∈ (tests e).indices ∧ (tests e).target i = targetCell i ∧ quota i ≤ (tests e).threshold i
  weight : (∑ e, ω (moved e)) ≤ factor*(∑ v ∈ sourceUnion, ω v)

attribute [instance] CertifiedTransferBatch.finiteMoves

/-- Select all the certified batches together and assemble one
spanning refinement. Preserve the moves and their total weight for
the subsequent estimate on the same final boundary. -/
theorem exists_spanning_refinement_of_certified_batches {V K L J T : Type*} {A : Type v}
    [Fintype V] [Fintype K] [Fintype L] [Fintype J] [Fintype T] [Fintype A]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (labels : L → Finset V)
    (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    {support : Finset V}
    (hLabelsSpan : univ.biUnion labels = support)
    (O : L → K × (J × T) → Finset V)
    (B : L → K × T → Finset V)
    (mark : K → J) (m u : L → ℕ) (c : L → T → ℕ)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hBefore : ∀ l, univ.biUnion (B l) = labels l)
    (hSub : ∀ l a t, univ.biUnion (fun j => O l (a,(j,t))) ⊆ B l (a,t))
    (hBeforeDis : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (γ μ d : ℝ) (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*c l t ≤ γ*((m l:ℝ)+u l))
    (required : K → K → Prop)
    {X : A → Type*} [∀ a, Fintype (X a)] (index : (Σ a, X a) ≃ K)
    (sources : L → T → A → Finset V) (ω : V → ℝ) :
    let initial l a t := univ.biUnion (fun j => O l (a,(j,t)))
    let clean a := univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let loss (l : L) (i : K × (J × T)) :=
      c l i.2.2 + if i.2.1 = mark i.1 then Fintype.card J*u l+c l i.2.2 else 0
    let factor l t := 4*(c l t:ℝ)/(Fintype.card J*m l)
    (∀ l t, Pairwise (fun a b => Disjoint (sources l t a) (sources l t b))) →
    (∀ l t a, Nonempty (CertifiedTransferBatch.{u} G
      (fun i => B l (index ⟨a,i⟩,t)) (fun i => index ⟨a,i⟩)
      (fun i : L × (K × (J × T)) => O i.1 i.2)
      (fun k i => required k i.2.1)
      (fun i => ⌈d*(m i.1+u i.1)+loss i.1 i.2⌉₊)
      (Fintype.card J*(m l+u l)) (c l t) (sources l t a) ω (factor l t))) →
    (∀ l a t x, x ∈ B l (a,t) \ initial l a t →
      ∀ b q, required a b → ∀ j,
        ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) →
    ∃ P : L → K × T → Finset V,
      (∀ l t a i, P l (index ⟨a,i⟩,t) ⊆
        univ.biUnion (fun j => B l (index ⟨a,j⟩,t))) ∧
      (∀ (boundary : Finset K) (original core : Finset V) (mass share η : ℝ),
        (∀ x, 0 ≤ ω x) → 0 ≤ η →
        (∀ l a t, a ∈ boundary → B l (a,t) ⊆ original) →
        (∀ l t, univ.biUnion (sources l t) ⊆ core) →
        Pairwise (fun (i j : L × T) => Disjoint
          (univ.biUnion (sources i.1 i.2)) (univ.biUnion (sources j.1 j.2))) →
        (∑ x ∈ core, ω x) ≤ mass → (∑ x ∈ original, ω x) ≤ share →
        (∀ l t, factor l t ≤ η) →
        (∑ x ∈ boundary.biUnion (fun a => univ.biUnion (fun t => labelledCell P (a,t))), ω x) ≤
          share+η*mass) ∧
      let final a := univ.biUnion (fun t => labelledCell P (a,t))
      (∀ x ∈ coarseAdded clean final, ∀ a b q, x ∈ final a → required a b → ∀ j,
        ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) ∧
      Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = support ∧
      ∃ C : L → K × (J × T) → Finset V,
        (∀ l a t, univ.biUnion (fun j => C l (a,(j,t))) = P l (a,t)) ∧
        (∀ l i, C l i ⊆ labels l) ∧
        (∀ l a q, (O l (a,q) \ C l (a,q)).card ≤ loss l (a,q)) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)),
          (∀ a q, (F a).cells q = labelledCell C (a,q)) ∧
          ∀ a j, j ≠ mark a → (F a).row j ⊆ clean a := by
  intro initial clean loss factor hSources hBatch hInserted
  let batch (l : L) (t : T) (a : A) := Classical.choice (hBatch l t a)
  let M (l : L) (t : T) := Σ a, (batch l t a).Move
  let dest (l : L) (t : T) (e : M l t) := index ⟨e.1,(batch l t e.1).dest e.2⟩
  let moved (l : L) (t : T) (e : M l t) := (batch l t e.1).moved e.2
  let source (l : L) (t : T) (e : M l t) := (batch l t e.1).source e.2
  let tests (l : L) (t : T) (e : M l t) := (batch l t e.1).tests e.2
  obtain ⟨P,hCell,hCover,hDis,hSize,hDepart,hArrive⟩ :=
    assemble_labelled_transfer_batches index B (fun l t a => (batch l t a).cells)
      m u (Fintype.card J) c hBeforeDis (fun l t a => (batch l t a).disjoint)
      (fun l t a => (batch l t a).cover) (fun l t a => (batch l t a).card)
      (fun l t a => (batch l t a).departure) (fun l t a => (batch l t a).dest)
      (fun l t a => (batch l t a).moved)
      (fun l t a i x hx => ((batch l t a).arrivals i x).mp hx)
  have hMoveMem (l t) (e : M l t) : moved l t e ∈ P l (dest l t e,t) := by
    rw [show P l (dest l t e,t) = (batch l t e.1).cells ((batch l t e.1).dest e.2)
      from hCell _ _ _ _]
    exact (mem_sdiff.mp (((batch l t e.1).arrivals _ _).mpr ⟨e.2,rfl,rfl⟩)).1
  have hInj (l t) : Function.Injective (moved l t) := by
    intro e f he
    have hDest : dest l t e = dest l t f := by
      by_contra hn
      exact disjoint_left.mp (hDis l t hn) (hMoveMem l t e) (he.symm ▸ hMoveMem l t f)
    have hSide : e.1 = f.1 := congrArg (fun p : Σ a, X a => p.1) (index.injective hDest)
    rcases e with ⟨a,e⟩
    rcases f with ⟨b,f⟩
    change a = b at hSide
    subst b
    exact congrArg (Sigma.mk a) ((batch l t a).injective he)
  obtain ⟨_,hQuota,hFinalDis,hSpan,C,hCovers,hC,hLoss,F,hF,hMark⟩ :=
    exists_tested_spanning_refinement_after_transfers G labels hLabels hLabelsSpan O B P
      mark m u c hOldDis hOldSize hBefore hSub hCover hBeforeDis hDis (fun l p => hSize l p.1 p.2) hDepart
      γ μ d hγ hγOne hγSmall hRound hEdit required dest moved hArrive source tests
      (fun l t e i hi => (batch l t e.1).passed e.2 i hi) hInserted
      (fun l t e b q h j => (batch l t e.1).targets e.2 (j,(b,q)) h)
  let instLocal (l : L) (t : T) (a : A) : Fintype (batch l t a).Move :=
    (batch l t a).finiteMoves
  let instGlobal (l : L) (t : T) : Fintype (M l t) :=
    @Sigma.instFintype A _ (instLocal l t) _
  have hWeight (l t) :
      @Finset.sum (M l t) ℝ _ (@Finset.univ _ (instGlobal l t)) (fun e => ω (moved l t e)) ≤
        factor l t * (∑ x ∈ univ.biUnion (sources l t), ω x) := by
    let := instLocal l t
    exact weight_bound_of_assembled_transfers (fun a => (batch l t a).moved)
      (sources l t) ω (factor l t) (hSources l t) (fun a => (batch l t a).weight)
  refine ⟨P,?_,?_,hQuota,hFinalDis,hSpan,C,hCovers,hC,hLoss,F,hF,hMark⟩
  · intro l t a i
    rw [hCell,← (batch l t a).cover]
    exact subset_biUnion_of_mem _ (mem_univ i)
  intro boundary original core mass share η hω hη hOriginalCells hCore hSeparate
    hMass hOriginal hRatio
  let : ∀ p : L × T, Fintype (M p.1 p.2) := fun p => instGlobal p.1 p.2
  exact labelled_boundary_weight_after_transfers B P boundary original core
    (fun p => moved p.1 p.2) (fun p => univ.biUnion (sources p.1 p.2)) ω hω hOriginalCells
    (fun l a t x hx => by
      obtain ⟨e,_,he⟩ := hArrive l a t x hx
      exact ⟨e,he⟩)
    (fun p => hInj p.1 p.2) (fun p => hCore p.1 p.2) hSeparate
    (fun l => Fintype.card J*m l) c mass share η hη hMass hOriginal
    (fun p => by simpa only [factor,Nat.cast_mul] using hRatio p.1 p.2)
    (fun p => by simpa only [factor,Nat.cast_mul] using hWeight p.1 p.2)

namespace ExpandedCycleVisit

/-- Package the routed batch for simultaneous selection. The move
type consists of the physical arcs in the chosen routes, so every
arrival, test and weight bound refers to the same selected vertices. -/
theorem exists_certified_routed_batch
    {I W V L J T : Type*} {K : Type u} [Fintype I] [Fintype W] [Fintype K] [Fintype V]
    [Fintype L] [Fintype J] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : SimpleGraph I) [DecidableRel R.Adj] (s : I ≃ I) (r : W ≃ W) (start : I) (w : W)
    (base opposite : K ↪ I) (hMatched : ∀ i, opposite i = s (base i))
    (hCycle : ∀ i, R.Adj i (s i))
    (P : I → Finset V) (B : K × Fin 3 → Finset V)
    (hDis : Pairwise (fun p p' => Disjoint (B p) (B p')))
    (A : K → Finset V) (hA : ∀ i, A i ⊆ B (i,0))
    (m u : L → ℕ) (cap : L → T → ℕ) (label : L) (block : T)
    (O : L → Copy W I × (J × T) → Finset V) (mark : Copy W I → J)
    (added : K → ℕ) (reach width forbidden congestion startCap : ℕ)
    (reachAfter : ℕ)
    (hExpand : BipartiteRobustMargin.ExpandsTo R (univ.map base) (univ.map opposite)
      (reach+1) width)
    (hReach : 0 < reachAfter) (hForbidden : forbidden+reachAfter ≤ reach)
    (hOut : ∀ i, width+forbidden+1 ≤ PrunedCore.neighboursIn R (univ.map opposite) (base i))
    (hIn : ∀ i, width+1 ≤ PrunedCore.neighboursIn R (univ.map base) (opposite i))
    (hCongestion : Fintype.card K ≤ congestion*(forbidden+1))
    (hTotal : (∑ i, added i) = 3*Fintype.card K*(Fintype.card J*u label))
    (hStarts : ∀ i, added i-Fintype.card J*u label ≤ startCap)
    (hCap : 3*congestion*(Fintype.card K/reachAfter+3)*(Fintype.card J*u label)+1+
      startCap+2*(Fintype.card J*u label) ≤ cap label block)
    (hEnough : 4*cap label block ≤ Fintype.card J*m label)
    (hVisits : 0 < Fintype.card J) (hm : 0 < m label)
    (hInitial : ∀ i k, (B (i,k)).card = Fintype.card J*m label+(if k = 0 then added i else 0))
    (hSize : ∀ i, Fintype.card J*m label ≤ (A i).card)
    (d η ε μ σ : ℝ) (hd : 0 ≤ d) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hσ : 0 ≤ σ) (hErr : 2*η ≤ ε) (hSlice : η ≤ ε*σ)
    (hHalf : d ≤ μ/4) (hDensityMargin : η+ε ≤ μ)
    (hBudget : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card (J × T)*ε ≤ 1/2)
    (hSource : ∀ i, A i ⊆ P (base i))
    (hSourceSize : ∀ i, ((P (base i)).card:ℝ)*σ ≤ (A i).card)
    (hReg : ∀ a b, R.Adj a b → G.IsUniform η (P b) (P a) ∧
      2*μ ≤ (G.edgeDensity (P b) (P a):ℝ))
    (hNonempty : ∀ a, (P a).Nonempty)
    (hOld : ∀ l b q, O l (b,q) ⊆ P b.2.1)
    (hOldSize : ∀ l b q, ((P b.2.1).card:ℝ)*ε ≤ (O l (b,q)).card)
    (hOldCard : ∀ l b q, (O l (b,q)).card = m l)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l))
    (ω : V → ℝ) (hω : ∀ x, 0 ≤ ω x) :
    let loss (l : L) (i : Copy W I × (J × T)) :=
      cap l i.2.2 + if i.2.1 = mark i.1 then Fintype.card J*u l+cap l i.2.2 else 0
    Nonempty (CertifiedTransferBatch.{u} G B (transferCopyEmbedding w base)
      (fun i : L × (Copy W I × (J × T)) => O i.1 i.2)
      (fun k i => required s r start k i.2.1)
      (fun i => ⌈d*(m i.1+u i.1)+loss i.1 i.2⌉₊)
      (Fintype.card J*(m label+u label)) (cap label block) (univ.biUnion A) ω
      (4*(cap label block:ℝ)/(Fintype.card J*m label))) := by
  intro loss
  obtain ⟨src,dst,tails,_,C,f,hDisC,hCover,hCard,hInj,hWeight,hChange,hArrive,
    tests,hPassed,hTargets⟩ :=
    exists_routed_batch_with_common_cost_bounds G R s r start w base opposite hMatched hCycle
      P B hDis A hA m u cap label block O mark added reach width forbidden congestion startCap
      reachAfter hExpand hReach hForbidden hOut hIn hCongestion hTotal hStarts hCap hEnough
      hVisits hm hInitial hSize d η ε μ σ hd hε hεOne hσ hErr hSlice hHalf hDensityMargin hBudget
      hSource hSourceSize hReg hNonempty hOld hOldSize hOldCard γ hγ hγOne hγSmall hRound hEdit ω hω
  refine ⟨{
    cells := C
    Move := Σ j, (cellTransferArcs (src j,0) (threeCellTail (dst j) (tails j)) : Type _)
    dest := fun e => e.2.val.2
    moved := f
    disjoint := hDisC
    cover := hCover
    card := hCard
    departure := fun p => (hChange.removed p).trans (by split_ifs <;> omega)
    arrivals := hArrive
    injective := hInj
    source := fun e => A e.2.val.1.1
    tests := fun e => tests e.2.val.1.1 e.2.val.2
    passed := hPassed
    targets := ?_
    weight := hWeight }⟩
  rintro e ⟨l,b,q⟩ h
  exact hTargets e b q h l

end ExpandedCycleVisit

end OverfullWork.ChenShan
