module

public import OverfullWork.ChenShanSampledAbsorberRounds
public import OverfullWork.ChenShanRecutSpecialIntervals
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph MultiGraph.GeneralCopies DirectedRobustExpansion BiUniversalWalkPadding
open DirectedClusterQuotient
open scoped Classical

noncomputable local instance (priority := high) {V : Type*} {N : MultiGraph V} :
    DecidableEq (Copies N) := Classical.decEq _

/-- The walks and regular pairs for the oriented reserve on the
particular partition and refinement used in the path systems. -/
def RecutAbsorberGeometry
    {W I : Type*} {T : Type} [Fintype W] [Fintype I] [Fintype T]
    {D : Digraph W} {side : W → Bool}
    {ν τ α d ε θMax : ℝ} {kMin K f q L cellMin bOther m₀ : ℕ}
    (R : FixedDensityRecut (I := I) D side ν τ α d ε θMax kMin K f q L cellMin bOther m₀)
    (start : I) (parts : Copy (Fin f) I → Finset (R.shore false ∪ R.shore true : Finset W))
    (m : ℕ) (F : ∀ b, ProductRefinement (J := Fin (2*(L+1))) (K := T) (parts b) m)
    (G : Digraph (R.shore false ∪ R.shore true : Finset W)) (εFinal d₀ : ℝ) : Prop :=
  let proj (b : Copy (Fin f) I) := b.2.1
  let R₁ := fibrePullback (quotient R.pure R.retained) proj proj
  let s := R.order.permCongr (finRotate (Fintype.card I))
  ∃ (g : Equiv.Perm (Copy (Fin f) I)) (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R₁ g (L+1) (chordSource g tail) (chordTarget tail)
      (fun j => R.side (proj j.1))),
    (∀ b, g b = next s (finRotate f) start b) ∧
    SpanningBiSetupGeometry R.side tail walk parts m F G εFinal d₀ R.m

/-- The selected color classes together with their physical Hamilton
interval support and the reserves on the same retained partition. -/
def SampledRecutMatchingIntervals
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (εFinal d₀ : ℝ) (hf : 0 < f) (hSeven : 7 ∣ f)
    (paletteSizes : ℕ → ℕ → Prop) : Prop :=
  let h := Fintype.card I
  let q := Fintype.card (Labels × Fin f × T)
  let s := R.order.permCongr (finRotate h)
  let A := (R.shore false).map emb
  let B := (R.shore true).map emb
  let core := R.shore false ∪ R.shore true
  let _ : DecidableEq core := Classical.decEq _
  let inc := (Function.Embedding.subtype (· ∈ core)).trans emb
  let N := M.addCopies (MultiGraph.ofSimpleGraph
    (restoredCoreEdges H ((R.del false ∪ R.del true).map emb)))
  ∃ (hh : 0 < h) (base : Fin h ≃ I) (start : I)
    (parts : Copy (Fin f) I → Finset core) (m : ℕ)
    (F : ∀ b, ProductRefinement (J := Fin (2*(L+1))) (K := T) (parts b) m)
    (labels : Bool → Fin q → Finset W)
    (P : Fin q ⊕ Fin 7 → Finset (Fin k))
    (block : Fin q ⊕ Fin 7 → Finset V) (S : Fin q ⊕ Fin 7 → Finset (Copies N)),
    base ⟨0,hh⟩ = start ∧ (∀ i, base (finRotate h i) = s (base i)) ∧
    R.side start = false ∧ (∀ i, R.side (s i) = !R.side i) ∧
    Pairwise (fun b c => Disjoint (parts b) (parts c)) ∧ univ.biUnion parts = univ ∧
    (∀ b x, x ∈ parts b → side x.val = R.side b.2.1) ∧
    (∀ b, (parts b).card = 2*R.m / Fintype.card (Copy (Fin f) I)) ∧
    RecutPaletteCells R.side labels
      (fun b z => InducedDigraphSampling.host core ((F b).cells z)) ∧
    (∃ k₁ k₂, paletteSizes k₁ k₂ ∧
      ∀ i, (P i).card = Sum.elim (fun _ => k₁) (fun _ => k₂) i) ∧
    (∀ i, block i = match i with
      | .inl l => (labels false l).map emb ∪ (labels true l).map emb
      | .inr g => (univ.filter (fun l => group l = g)).biUnion
          (fun l => (labels false l).map emb ∪ (labels true l).map emb)) ∧
    (∀ i, (A ∩ block i).card * Sum.elim (fun _ => q) (fun _ => 7) i = R.m) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    (∀ i, ∃ D : (paletteCopySubgraph N (S i)).EdgeColoring (P i).card,
      PaletteMatchingBounds D A B ((A ∩ block i).card*(A ∪ B).sup N.degree) ∧
      ∀ j v, v ∈ paletteCoveredCore D A B j →
        let first := Sum.elim (fun l => ((recutLabelIndex Labels T f).symm l).2.1)
          (coarseIntervalStart hf hSeven) i
        let width := Sum.elim (fun _ => 1) (fun _ => f/7) i
        ∃ p, 0 < p ∧ p < width*(h*3) ∧
          let b := cycleOrder base s (canonicalSpecialPosition hf (by omega : 0 < h*3) first p)
          v ∈ (match i with
            | .inl l => (F b).column (((recutLabelIndex Labels T f).symm l).2.2)
            | .inr _ => parts b).map inc) ∧
    (∃ D : (paletteCopySubgraph N (univ \ univ.biUnion S)).EdgeColoring (k - ∑ i, (P i).card),
      PaletteMatchingBounds D A B (A.card*(A ∪ B).sup N.degree)) ∧
    ∀ order : LinearOrder core,
      ∃ (G : SimpleGraph core) (w : Sym2 core → Fin 5 × Bool),
        G ≤ (H.comap emb).comap Subtype.val ∧
        let reserve := @sampledSpecialReserves core order G w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ ((H.comap emb).comap Subtype.val).edgeSet) ∧
        (∀ x y, G.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i b c, required s (finRotate f) start b c →
          IsLowerSuperregularPair (reserve i) εFinal d₀ (parts b) (parts c)) ∧
        (∀ i b c t t' εFine, required s (finRotate f) start b c →
          0 ≤ εFinal → 2*εFinal ≤ d₀ →
          max (2*εFinal) ((Fintype.card T:ℝ)*εFinal) ≤ εFine → εFine ≤ 1 →
          IsLowerSuperregularPair (reserve i) εFine d₀ ((F b).column t) ((F c).column t')) ∧
        RecutAbsorberGeometry R start parts m F (reserve 0) εFinal d₀

/-- The normalized product columns inherit the reserve's density floor.
The loss in regularity is at most the larger of twice the parent error
and the parent error scaled by the number of columns. -/
theorem IsLowerSuperregularPair.on_product_columns
    {V J T : Type*} [Fintype V] [Fintype J] [Fintype T]
    {D : Digraph V} {A B : Finset V} {m n : ℕ} {ε d εFine : ℝ}
    (F : ProductRefinement (J := J) (K := T) A m)
    (G : ProductRefinement (J := J) (K := T) B n)
    (t t' : T) (hPair : IsLowerSuperregularPair D ε d A B)
    (hIn : UniformProfileCell (inProfile D) A (F.column t) (Fintype.card T) ε)
    (hOut : UniformProfileCell (outProfile D) B (G.column t') (Fintype.card T) ε)
    (hε : 0 ≤ ε) (hDensity : 2*ε ≤ d)
    (hFine : max (2*ε) ((Fintype.card T:ℝ)*ε) ≤ εFine) (hFineOne : εFine ≤ 1) :
    IsLowerSuperregularPair D εFine d (F.column t) (G.column t') := by
  obtain ⟨ρ,hρ,hρOne,hSuper⟩ := hPair
  have hk : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨t⟩
  have hLeft : F.column t ⊆ A :=
    (subset_biUnion_of_mem F.column (mem_univ t)).trans_eq F.columns_cover
  have hRight : G.column t' ⊆ B :=
    (subset_biUnion_of_mem G.column (mem_univ t')).trans_eq G.columns_cover
  have hScale {P : Finset V} {a : ℕ} (R : ProductRefinement (J := J) (K := T) P a) (j : T) :
      (P.card:ℝ)*ε ≤ ((R.column j).card:ℝ)*εFine := by
    rw [R.column_card_relation j,Nat.cast_mul]
    calc
      ((Fintype.card T:ℝ)*(R.column j).card)*ε =
          (R.column j).card*((Fintype.card T:ℝ)*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hFine) (Nat.cast_nonneg _)
  refine ⟨ρ,hρ,hρOne,IsSuperregularPair.on_profile_cells D hSuper hLeft hRight
    (F.column_card_relation t) (G.column_card_relation t') hk hk hIn hOut hε
    (by linarith only [hDensity,hρ]) ?_ hFineOne (hScale F t) (hScale G t')⟩
  simpa only [← two_mul,max_self] using (le_max_left (2*ε) ((Fintype.card T:ℝ)*ε)).trans hFine

set_option maxHeartbeats 900000 in
/-- Transfer the palette-block location to the occupied vertices of
each actual color class, keeping the same colorings and reserves. -/
theorem SampledRecutMatchingFamilies.exists_matching_intervals
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (β θmin εFinal d₀ : ℝ) (hf : 0 < f) (hSeven : 7 ∣ f)
    (hGroup : ∀ l w t, (group (recutLabelIndex Labels T f (l,w,t))).val = w.val/(f/7))
    (paletteSizes : ℕ → ℕ → Prop)
    (hMatch : SampledRecutMatchingFamilies (T := T) (Labels := Labels) emb H M special R group
      β θmin εFinal d₀ (k := k) (paletteSizes := paletteSizes)) :
    SampledRecutMatchingIntervals (T := T) (Labels := Labels) emb H M R group
      εFinal d₀ hf hSeven (k := k) paletteSizes := by
  unfold SampledRecutMatchingIntervals
  unfold SampledRecutMatchingFamilies at hMatch
  intro h q s A B core _ inc N
  let _ : DecidableEq core := Classical.decEq _
  obtain ⟨P,block,start,labels,low,θ,cap,hCap,hSize,hBlock,hBlockCard,g,tail,walk,hStart,hNext,parts,m,F,
    hDis,hCover,hSide,hPartSize,hCells,⟨S,hSelected,hColours,hRem⟩,hReserve⟩ := hMatch
  obtain ⟨base,hRoot,hStep,hAlt⟩ := R.exists_anchored_special_interval_order start
  have hh : 0 < h := Fintype.card_pos_iff.mpr ⟨start⟩
  have hRoot' : base ⟨0,hh⟩ = start := hRoot _ rfl
  have hParent (b : Copy (Fin f) I) (z : Fin (2*(L+1)) × T) :
      InducedDigraphSampling.host core ((F b).cells z) ⊆ InducedDigraphSampling.host core (parts b) := by
    apply map_subset_map.mpr
    intro x hx
    rw [← (F b).cover]
    exact mem_biUnion.mpr ⟨z,mem_univ _,hx⟩
  refine ⟨hh,base,start,parts,m,F,labels,P,block,S,hRoot',hStep,hStart,hAlt,hDis,hCover,hSide,
    hPartSize,hCells,hSize,hBlock,hBlockCard,hSelected,?_,?_,?_⟩
  · intro i
    obtain ⟨D,hBounds,hOutside⟩ := hColours i
    refine ⟨D,by simpa only [hCap] using hBounds,?_⟩
    intro j v hv
    obtain ⟨hvCore,hvDegree⟩ := mem_filter.mp hv
    have hInside : v ∈ block i \ (((univ : Finset (Fin f)).biUnion
        (fun w => parts (w,start,.forward))).map inc) := by
      by_contra hn
      have hZero := hOutside v hvCore hn j
      omega
    have hInside' : v ∈ Sum.elim (fun l => (labels false l).map emb ∪ (labels true l).map emb)
        (fun g => (univ.filter (fun l => group l = g)).biUnion
          (fun l => (labels false l).map emb ∪ (labels true l).map emb)) i \
        (((univ : Finset (Fin f)).biUnion
          (fun w => InducedDigraphSampling.host core (parts (w,base ⟨0,hh⟩,.forward)))).map emb) := by
      rw [hRoot']
      have hBoundary : (((univ : Finset (Fin f)).biUnion (fun w => parts (w,start,.forward))).map inc) =
          (((univ : Finset (Fin f)).biUnion (fun w =>
            InducedDigraphSampling.host core (parts (w,start,.forward)))).map emb) := by
        ext y
        simp only [mem_map,mem_biUnion,mem_univ,true_and,InducedDigraphSampling.host]
        constructor
        · rintro ⟨x,⟨w,hx⟩,hxy⟩
          exact ⟨x.val,⟨w,x,hx,rfl⟩,hxy⟩
        · rintro ⟨v,⟨w,x,hx,rfl⟩,hxy⟩
          exact ⟨x,⟨w,hx⟩,hxy⟩
      rw [← hBoundary]
      cases i with
      | inl l => simpa only [hBlock (.inl l),Sum.elim_inl] using hInside
      | inr g => simpa only [hBlock (.inr g),Sum.elim_inr] using hInside
    obtain ⟨p,hp,hpLen,hVertex⟩ := hCells.mem_interior_of_palette_block hh hf hSeven
      base s R.side labels _ _ hParent emb group hGroup i v hInside'
    obtain ⟨hvPart,hvCell⟩ := hVertex
    refine ⟨p,hp,hpLen,?_⟩
    cases i with
    | inl l =>
      obtain ⟨j,hj⟩ := hvCell
      obtain ⟨x,hx,hv⟩ := mem_map.mp hj
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨u,mem_biUnion.mpr ⟨j,mem_univ _,hu⟩,hv⟩
    | inr g =>
      obtain ⟨x,hx,hv⟩ := mem_map.mp hvPart
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨u,hu,hv⟩
  · simpa only [hCap] using hRem
  · intro order
    obtain ⟨G,w,hG,hDisjoint,hHost,hOrientation,hRequired,hColumns,hGeometry⟩ := hReserve order
    refine ⟨G,w,hG,hDisjoint,hHost,hOrientation,hRequired,?_,g,tail,walk,hNext,hGeometry.1⟩
    intro i b c t t' εFine hReq hε hDensity hFine hFineOne
    exact IsLowerSuperregularPair.on_product_columns (F b) (F c) t t' (hRequired i b c hReq)
      (hColumns i b t).2 (hColumns i c t').1 hε hDensity hFine hFineOne

/-- The two palettes retain their prescribed round sizes when their
matchings are located in the physical fine and coarse intervals. -/
theorem SampledRecutMatchingFamiliesWithRounds.exists_matching_intervals
    {W V I Labels : Type*} {T : Type} [Fintype W] [Fintype V] [Fintype I]
    [Fintype Labels] [Fintype T]
    (emb : W ↪ V) (H : SimpleGraph V) (M : MultiGraph V) (special : Finset V)
    {side : W → Bool} {ν τ α d ε θMax : ℝ}
    {kMin K f L cellMin bOther m₀ k g : ℕ}
    (R : FixedDensityRecut (I := I) (retainedDigraph (H.comap emb)) side ν τ α d ε θMax
      kMin K f (Fintype.card (Labels × Fin f × T)) L cellMin bOther m₀)
    (group : Fin (Fintype.card (Labels × Fin f × T)) → Fin 7)
    (β θmin εFinal d₀ ρ ξ : ℝ) (hf : 0 < f) (hSeven : 7 ∣ f)
    (hGroup : ∀ l w t, (group (recutLabelIndex Labels T f (l,w,t))).val = w.val/(f/7))
    (hMatch : SampledRecutMatchingFamiliesWithRounds (T := T) (Labels := Labels) emb H M special
      R group β θmin εFinal d₀ ρ ξ (k := k) (g := g)) :
    ∃ rounds : SpecialFactorRounds (Fintype.card (Copy (Fin f) I)) f
        (Fintype.card (Labels × Fin f × T)) (2*(L+1)) g (R.m/(3*R.h*f)) ρ ξ,
      SampledRecutMatchingIntervals (T := T) (Labels := Labels) emb H M R group
        εFinal d₀ hf hSeven (k := k) (fun s₁ s₂ => s₁ = 2*rounds.r₃ ∧ s₂ = 2*rounds.rDiamond) := by
  obtain ⟨rounds,hColours⟩ := hMatch
  exact ⟨rounds,hColours.exists_matching_intervals emb H M special R group
    β θmin εFinal d₀ hf hSeven hGroup _⟩

end OverfullWork.ChenShan.ExpandedCycleVisit
