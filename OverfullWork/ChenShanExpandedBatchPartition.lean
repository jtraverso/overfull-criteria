module

public import OverfullWork.ChenShanCertifiedBatchAssembly
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset
open scoped Classical

universe u

set_option maxHeartbeats 1000000

/-- Select and realize every route batch on the expanded cycle,
then build the marked spanning partition. The source of a move is
the union of the old visit cells of its successor-backtracking copy.
These same source sets pay for the final boundary weight. -/
theorem exists_spanning_refinement_from_expanded_routes
    {V I W L J T : Type*} {S : Bool → Type u}
    [Fintype V] [Fintype I] [Fintype W] [Fintype L] [Fintype J] [Fintype T]
    [∀ side, Fintype (S side)]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : SimpleGraph I) [DecidableRel R.Adj]
    (base : (Σ side : Bool, S side) ≃ I) (s : I ≃ I) (r : W ≃ W) (start : I)
    (hCycle : ∀ i, R.Adj i (s i))
    (initialBase : I → Finset V)
    (labels : L → Finset V) (hLabels : Pairwise (fun l l' => Disjoint (labels l) (labels l')))
    {support : Finset V}
    (hLabelsSpan : univ.biUnion labels = support)
    (O : L → Copy W I × (J × T) → Finset V) (B : L → Copy W I × T → Finset V)
    (mark : Copy W I → J) (m u : L → ℕ) (cap : L → T → ℕ)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hBefore : ∀ l, univ.biUnion (B l) = labels l)
    (hSub : ∀ l a t, univ.biUnion (fun j => O l (a,(j,t))) ⊆ B l (a,t))
    (hBeforeDis : ∀ l, Pairwise (fun i j => Disjoint (B l i) (B l j)))
    (reach reachAfter width forbidden : Bool → ℕ) (congestion : ℕ)
    (startCap : L → T → W × Bool → ℕ)
    (added : L → T → ∀ a : W × Bool, S a.2 → ℕ)
    (η ε σ γ μ d : ℝ)
    (hε : 0 < ε) (hεσ : ε ≤ σ) (hεOne : ε ≤ 1)
    (hErr : 2*η ≤ ε) (hSlice : η ≤ ε*σ) (hDensityMargin : η+ε ≤ μ)
    (hd : 0 ≤ d) (hHalf : d ≤ μ/4)
    (hBudget : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card (J × T)*ε ≤ 1/2)
    (hγ : 0 ≤ γ) (hγOne : γ ≤ 1) (hγSmall : γ ≤ μ/8)
    (hRound : ∀ l, 1 ≤ (μ/4)*(m l:ℝ))
    (hEdit : ∀ l t, ((Fintype.card J+2:ℕ):ℝ)*u l+2*cap l t ≤ γ*((m l:ℝ)+u l))
    (hEnough : ∀ l t, 4*cap l t ≤ Fintype.card J*m l)
    (hVisits : 0 < Fintype.card J) (hm : ∀ l, 0 < m l)
    (hReg : ∀ a b, R.Adj a b → G.IsUniform η (initialBase b) (initialBase a) ∧
      2*μ ≤ (G.edgeDensity (initialBase b) (initialBase a):ℝ))
    (hNonempty : ∀ a, (initialBase a).Nonempty)
    (hOld : ∀ l b q, O l (b,q) ⊆ initialBase b.2.1)
    (hFraction : ∀ l b q, ((initialBase b.2.1).card:ℝ)*σ ≤ (O l (b,q)).card)
    (ω : V → ℝ) (hω : ∀ x, 0 ≤ ω x) :
    let sideBase (side : Bool) : S side ↪ I :=
      ⟨fun i => base ⟨side,i⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (base.injective h)).2.eq⟩
    let opposite side := (sideBase side).trans s.toEmbedding
    let index := transferBatchesEquiv (W := W) base
    let initial l a t := univ.biUnion (fun j => O l (a,(j,t)))
    let sources (l : L) (t : T) (a : W × Bool) :=
      univ.biUnion (fun i : S a.2 => initial l (index ⟨a,(i,0)⟩) t)
    let clean a := univ.biUnion (fun q : J × T => labelledCell O (a,q))
    let loss (l : L) (i : Copy W I × (J × T)) :=
      cap l i.2.2 + if i.2.1 = mark i.1 then Fintype.card J*u l+cap l i.2.2 else 0
    (∀ side, BipartiteRobustMargin.ExpandsTo R (univ.map (sideBase side))
      (univ.map (opposite side)) (reach side+1) (width side)) →
    (∀ side, 0 < reachAfter side) → (∀ side, forbidden side+reachAfter side ≤ reach side) →
    (∀ side i, width side+forbidden side+1 ≤
      PrunedCore.neighboursIn R (univ.map (opposite side)) (sideBase side i)) →
    (∀ side i, width side+1 ≤
      PrunedCore.neighboursIn R (univ.map (sideBase side)) (opposite side i)) →
    (∀ side, Fintype.card (S side) ≤ congestion*(forbidden side+1)) →
    (∀ l t a, (∑ i, added l t a i) = 3*Fintype.card (S a.2)*(Fintype.card J*u l)) →
    (∀ l t a i, added l t a i-Fintype.card J*u l ≤ startCap l t a) →
    (∀ l t a, 3*congestion*(Fintype.card (S a.2)/reachAfter a.2+3)*(Fintype.card J*u l)+1+
      startCap l t a+2*(Fintype.card J*u l) ≤ cap l t) →
    (∀ l t a i k, (B l (index ⟨a,(i,k)⟩,t)).card =
      Fintype.card J*m l+(if k = 0 then added l t a i else 0)) →
    (∀ l a t x, x ∈ B l (a,t) \ initial l a t →
      ∀ b q, required s r start a b → ∀ j,
        ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) →
    ∃ P : L → Copy W I × T → Finset V,
      (∀ l t a i, P l (index ⟨a,i⟩,t) ⊆
        univ.biUnion (fun j => B l (index ⟨a,j⟩,t))) ∧
      (∀ (boundary : Finset (Copy W I)) (original core : Finset V) (mass share shift : ℝ),
        0 ≤ shift →
        (∀ l a t, a ∈ boundary → B l (a,t) ⊆ original) →
        (∀ l t, univ.biUnion (sources l t) ⊆ core) →
        (∑ x ∈ core, ω x) ≤ mass → (∑ x ∈ original, ω x) ≤ share →
        (∀ l t, 4*(cap l t:ℝ)/(Fintype.card J*m l) ≤ shift) →
        (∑ x ∈ boundary.biUnion (fun a => univ.biUnion (fun t => labelledCell P (a,t))), ω x) ≤
          share+shift*mass) ∧
      let final a := univ.biUnion (fun t => labelledCell P (a,t))
      (∀ x ∈ coarseAdded clean final, ∀ a b q, x ∈ final a → required s r start a b → ∀ j,
        ⌈d*(m j+u j)+loss j (b,q)⌉₊ ≤ ((O j (b,q)).filter (G.Adj x)).card) ∧
      Pairwise (fun a b => Disjoint (final a) (final b)) ∧ univ.biUnion final = support ∧
      ∃ C : L → Copy W I × (J × T) → Finset V,
        (∀ l i, C l i ⊆ labels l) ∧
        (∀ l a q, (O l (a,q) \ C l (a,q)).card ≤ loss l (a,q)) ∧
        ∃ F : ∀ a, ProductRefinement (J := J) (K := T) (final a) (∑ l, (m l+u l)),
          (∀ a q, (F a).cells q = labelledCell C (a,q)) ∧
          ∀ a j, j ≠ mark a → (F a).row j ⊆ clean a := by
  intro sideBase opposite index initial sources clean loss
    hExpand hReach hForbidden hOut hIn hCongestion hTotal hStarts hCap hInitial hInserted
  have hSourceDis (l t) : Pairwise (fun a b => Disjoint (sources l t a) (sources l t b)) := by
    intro a b hab
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    apply disjoint_left.mp (hBeforeDis l (show (index ⟨a,(i,0)⟩,t) ≠ (index ⟨b,(j,0)⟩,t) from
      fun h => hab (congrArg (fun p : Σ a : W × Bool, S a.2 × Fin 3 => p.1)
        (index.injective (congrArg Prod.fst h))))) (hSub l _ _ hi) (hSub l _ _ hj)
  obtain ⟨P,hLocal,hWeight,hQuota,hDis,hCover,C,_,hC,hLoss,F,hF,hMarked⟩ :=
    exists_spanning_refinement_of_certified_batches G labels hLabels hLabelsSpan O B mark m u cap
      hOldDis hOldSize hBefore hSub hBeforeDis γ μ d hγ hγOne hγSmall hRound hEdit
      (required s r start) index sources ω hSourceDis (fun l t a => by
        let A (i : S a.2) := initial l (index ⟨a,(i,0)⟩) t
        have hA (i : S a.2) : A i ⊆ B l (index ⟨a,(i,0)⟩,t) := hSub l _ _
        have hParent (i : S a.2) : A i ⊆ initialBase (sideBase a.2 i) := by
          intro x hx
          obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
          exact hOld l _ _ hj
        have hSize (i : S a.2) : (A i).card = Fintype.card J*m l := by
          change (univ.biUnion (fun j => O l (index ⟨a,(i,0)⟩,(j,t)))).card = _
          rw [card_biUnion (fun j _ k _ h => hOldDis l
            (fun e => h (congrArg (fun p : Copy W I × (J × T) => p.2.1) e)))]
          simp [hOldSize]
        have hFrac (i : S a.2) : ((initialBase (sideBase a.2 i)).card:ℝ)*σ ≤ (A i).card := by
          obtain ⟨j⟩ := Fintype.card_pos_iff.mp hVisits
          refine (hFraction l (index ⟨a,(i,0)⟩) (j,t)).trans ?_
          have hSubA : O l (index ⟨a,(i,0)⟩,(j,t)) ⊆ A i :=
            subset_biUnion_of_mem (fun j => O l (index ⟨a,(i,0)⟩,(j,t))) (mem_univ j)
          exact_mod_cast card_le_card hSubA
        exact exists_certified_routed_batch G R s r start a.1 (sideBase a.2) (opposite a.2)
          (fun _ => rfl) hCycle initialBase (fun p => B l (index ⟨a,p⟩,t))
          (fun _ _ h => hBeforeDis l (fun e => h ((Sigma.mk.inj_iff.mp (index.injective (congrArg Prod.fst e))).2.eq))) A hA m u cap l t O mark
          (added l t a) (reach a.2) (width a.2) (forbidden a.2) congestion (startCap l t a)
          (reachAfter a.2) (hExpand a.2) (hReach a.2) (hForbidden a.2) (hOut a.2) (hIn a.2)
          (hCongestion a.2) (hTotal l t a) (hStarts l t a) (hCap l t a) (hEnough l t)
          hVisits (hm l) (hInitial l t a) (fun i => (hSize i).ge)
          d η ε μ σ hd hε hεOne (hε.le.trans hεσ) hErr hSlice hHalf hDensityMargin hBudget
          hParent hFrac hReg hNonempty hOld
          (fun j b q => (mul_le_mul_of_nonneg_left hεσ (Nat.cast_nonneg _)).trans (hFraction j b q))
          (fun j b q => hOldSize j (b,q)) γ hγ hγOne hγSmall hRound hEdit ω hω) hInserted
  refine ⟨P,hLocal,?_,hQuota,hDis,hCover,C,hC,hLoss,F,hF,hMarked⟩
  intro boundary original core mass share shift hShift hOriginal hCore hMass hShare hRatio
  refine hWeight boundary original core mass share shift hω hShift
    hOriginal hCore ?_ hMass hShare hRatio
  intro p q hpq
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
  have hs (l : L) (t : T) (k : Copy W I) : B l (k,t) ⊆ labels l := by
    rw [← hBefore l]
    exact subset_biUnion_of_mem _ (mem_univ _)
  by_cases hLabel : p.1 = q.1
  · exact disjoint_left.mp (hBeforeDis p.1 (show (index ⟨a,(i,0)⟩,p.2) ≠
      (index ⟨b,(j,0)⟩,q.2) from fun h => hpq (Prod.ext hLabel (congrArg (fun z : Copy W I × T => z.2) h))))
      (hSub p.1 _ _ hi) (hLabel.symm ▸ hSub q.1 _ _ hj)
  · exact disjoint_left.mp (hLabels hLabel)
      (hs p.1 p.2 _ (hSub p.1 _ _ hi)) (hs q.1 q.2 _ (hSub q.1 _ _ hj))

end OverfullWork.ChenShan.ExpandedCycleVisit
