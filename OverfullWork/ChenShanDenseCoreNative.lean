module

public import OverfullWork.ChenShanFactorization42
public import OverfullWork.ChenShanMixedCrossingExterior

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph KLOS PrunedCore RobustExpansion
open scoped Classical

universe u

/-- Forget the copy labels after transporting the incidence relation
of a factorization to the edges of a simple graph. -/
private theorem colourable_of_covering_labelled_edges
    {V X W : Type*} (R : SimpleGraph V) (k : ℕ) (edge : X → R.edgeSet)
    (hEdge : Function.Surjective edge) (e : W ≃ V)
    (incident : X → W → Prop) (c : X → Fin k)
    (hInc : ∀ x w, e w ∈ (edge x).val ↔ incident x w)
    (hColour : ∀ w j, ∃! x, incident x w ∧ c x = j) :
    R.EdgeColorable k := by
  let s (f : R.edgeSet) : X := (hEdge f).choose
  have hs (f : R.edgeSet) : edge (s f) = f := (hEdge f).choose_spec
  refine ⟨⟨fun f => c (s f),?_⟩⟩
  intro f g hfg hEq
  obtain ⟨hne,v,hf,hg⟩ := (lineGraph_adj_iff_exists).mp hfg
  let w := e.symm v
  have hV : e w = v := e.apply_symm_apply v
  have hf' : incident (s f) w := (hInc (s f) w).mp (by rwa [hs f,hV])
  have hg' : incident (s g) w := (hInc (s g) w).mp (by rwa [hs g,hV])
  obtain ⟨x,_,hx⟩ := hColour w (c (s f))
  have hSame : s f = s g := (hx _ ⟨hf',rfl⟩).trans (hx _ ⟨hg',hEq.symm⟩).symm
  exact hne ((hs f).symm.trans ((congrArg edge hSame).trans (hs g)))

private theorem card_crossing_row {V : Type u} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj] (B : Finset V) (v : V) :
    Fintype.card {w : ↥B // R.Adj v w.val} = neighboursIn R B v := by
  rw [neighboursIn_eq_filter_card]
  let f : {w : ↥B // R.Adj v w.val} ≃ ↥(B.filter (R.Adj v)) :=
    { toFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩
      invFun := fun x => ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr f).trans (Fintype.card_coe _)

private theorem degree_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (E : SimpleGraph V) [DecidableRel E.Adj] (e : W ≃ V) (w : W) :
    (E.comap e).degree w = E.degree (e w) := by
  rw [← (E.comap e).card_neighborSet_eq_degree,← E.card_neighborSet_eq_degree]
  exact Fintype.card_congr ((SimpleGraph.Iso.comap e E).mapNeighborSet w)

set_option maxHeartbeats 1200000 in
/-- Theorem 4.2 on a native simple graph with specified equal
shores. The separately indexed factorization colors the actual
edges of the regular graph. -/
theorem exists_native_dense_bipartite_core_colouring (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, ∃ m₀ : ℕ, 0 < ε ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (R : SimpleGraph V) [DecidableRel R.Adj] (A B : Finset V) (k a : ℕ),
      m₀ ≤ A.card → A.card = B.card → Disjoint A B → Even (Fintype.card V) →
      (∀ v, R.degree v = k) →
      (∀ v ∈ A, k-a ≤ neighboursIn R B v ∧
        (1/2+η)*(A.card:ℝ) ≤ neighboursIn R B v) →
      (∀ v ∈ B, k-a ≤ neighboursIn R A v ∧
        (1/2+η)*(A.card:ℝ) ≤ neighboursIn R A v) →
      (a:ℝ) ≤ ε*A.card →
      (R \ R.between (A : Set V) (B : Set V)).EdgeColorable k →
      R.EdgeColorable k := by
  obtain ⟨ε,N,hε,hFactor⟩ := exists_factorization_of_dense_bipartite_core.{u} η hη
  refine ⟨ε,N,hε,?_⟩
  intro V _ _ R _ A B k a hN hAB hD hEven hReg hA hB ha hCol
  let J := R.between (A : Set V) (B : Set V)
  let E := R \ J
  obtain ⟨_,_,_,hECore,_⟩ := mixed_crossing_exterior_properties R A B k a hD hReg
    (fun v hv => (hA v hv).1) (fun v hv => (hB v hv).1)
  let L := ↥A
  let P := ↥B
  let Z := ↥(A ∪ B)ᶜ
  letI : DecidableEq L := Classical.decEq L
  letI : DecidableEq P := Classical.decEq P
  letI : DecidableEq Z := Classical.decEq Z
  let S := L ⊕ (P ⊕ Z)
  have hSetD : Disjoint (A : Set V) (B : Set V) := by
    exact Finset.disjoint_coe.mpr hD
  let U := ((A : Set V) ∪ (B : Set V))
  let ez : Z ≃ ↥Uᶜ := Equiv.subtypeEquivRight (by intro v; simp [U])
  let e : S ≃ V := (Equiv.sumCongr (Equiv.refl L) (Equiv.sumCongr (Equiv.refl P) ez)).trans
    ((Equiv.sumAssoc L P ↥Uᶜ).symm.trans
      ((Equiv.sumCongr (Equiv.Set.union hSetD).symm (Equiv.refl _)).trans
        (Equiv.Set.sumCompl U)))
  have heL (x : L) : e (.inl x) = x.val := rfl
  have heP (x : P) : e (.inr (.inl x)) = x.val := rfl
  have heZ (x : Z) : e (.inr (.inr x)) = x.val := rfl
  let rel (x : L) (y : P) := R.Adj x.val y.val
  let F := E.comap e
  let M := MultiGraph.ofSimpleGraph F
  have hM (x : S) : M.degree x = E.degree (e x) := by
    rw [MultiGraph.degree_ofSimpleGraph]
    simpa only [← ncard_neighborSet] using degree_comap_equiv E e x
  have hLCard : Fintype.card L = A.card := Fintype.card_coe A
  have hPCard : Fintype.card P = A.card := (Fintype.card_coe B).trans hAB.symm
  have hZEven : Even (Fintype.card Z) := by
    have h := Fintype.card_congr e
    change Fintype.card (L ⊕ (P ⊕ Z)) = Fintype.card V at h
    rw [Fintype.card_sum,Fintype.card_sum,hLCard,hPCard] at h
    obtain ⟨j,hj⟩ := hEven
    exact ⟨j-A.card,by omega⟩
  have hRow (x : L) : Fintype.card {y : P // rel x y} = neighboursIn R B x.val :=
    card_crossing_row R B x.val
  have hColCount (y : P) : Fintype.card {x : L // rel x y} = neighboursIn R A y.val := by
    let f : {x : L // rel x y} ≃ {x : L // R.Adj y.val x.val} :=
      Equiv.subtypeEquivRight fun _ => ⟨fun h => h.symm,fun h => h.symm⟩
    exact (Fintype.card_congr f).trans (card_crossing_row R A y.val)
  have hDRow (x : L) : Fintype.card {y : P // rel x y} + M.degree (.inl x) = k := by
    rw [hRow,hM,heL,← crossing_degree_eq_neighbours R A B hD x.val x.property]
    have h := (MaximumMatching.degree_sdiff_add_of_le R J between_le x.val).trans (hReg x.val)
    simpa only [add_comm,← ncard_neighborSet] using h
  have hDCol (y : P) : Fintype.card {x : L // rel x y} + M.degree (.inr (.inl y)) = k := by
    rw [hColCount,hM,heP,← crossing_degree_eq_neighbours R B A hD.symm y.val y.property]
    have h := (MaximumMatching.degree_sdiff_add_of_le R J between_le y.val).trans (hReg y.val)
    have hEq : (R.between (B : Set V) (A : Set V)).degree y.val = J.degree y.val := by
      simp only [← ncard_neighborSet]
      rw [between_comm]
    simpa only [← ncard_neighborSet,add_comm] using (congrArg (fun d => d+E.degree y.val) hEq).trans
      (by simpa only [← ncard_neighborSet,add_comm] using h)
  have hDZ (z : Z) : M.degree (.inr (.inr z)) = k := by
    rw [hM,heZ]
    have h := (MaximumMatching.degree_sdiff_add_of_le R J between_le z.val).trans (hReg z.val)
    have hz : z.val ∉ A ∪ B := mem_compl.mp z.property
    have hZero : J.degree z.val = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hPos
      obtain ⟨v,hv⟩ := (J.degree_pos_iff_exists_adj z.val).mp hPos
      exact hz (mem_union.mpr (hv.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)))
    have hZero' : J.degree z.val = 0 := hZero
    simpa only [hZero',Nat.add_zero,← ncard_neighborSet] using h
  have hMaxA (x : L) : (M.degree (.inl x):ℝ) ≤ ε*A.card := by
    rw [hM,heL]
    exact (by exact_mod_cast hECore _ (mem_union_left _ x.property) :
      (E.degree x.val:ℝ) ≤ a).trans ha
  have hMaxB (y : P) : (M.degree (.inr (.inl y)):ℝ) ≤ ε*A.card := by
    rw [hM,heP]
    exact (by exact_mod_cast hECore _ (mem_union_right _ y.property) :
      (E.degree y.val:ℝ) ≤ a).trans ha
  have hFCol : F.EdgeColorable k := Critical.colourable_of_copy
    (SimpleGraph.Iso.comap e E).toCopy hCol
  have hMCol : Nonempty (M.EdgeColoring k) := MultiGraph.ofSimpleGraph_colouring F k hFCol
  have hMinA (x : L) : (1/2+η)*(A.card:ℝ) ≤ ((univ.filter (rel x)).card:ℝ) := by
    rw [← Fintype.card_subtype, hRow]
    exact (hA _ x.property).2
  have hMinB (y : P) : (1/2+η)*(A.card:ℝ) ≤ ((univ.filter (fun x => rel x y)).card:ℝ) := by
    rw [← Fintype.card_subtype, hColCount]
    exact (hB _ y.property).2
  have hDecA (x : L) : (fun y : P => inferInstanceAs (Decidable (R.Adj x.val y.val))) =
      (fun y => Classical.propDecidable (rel x y)) := Subsingleton.elim _ _
  have hDecB (y : P) : (fun x : L => inferInstanceAs (Decidable (R.Adj x.val y.val))) =
      (fun x => Classical.propDecidable (rel x y)) := Subsingleton.elim _ _
  obtain ⟨c,hc⟩ := hFactor A.card hN k L P Z rel M hLCard hPCard hZEven
    (fun x => by have h := hMinA x; rwa [hDecA x] at h)
    (fun y => by have h := hMinB y; rwa [hDecB y] at h)
    (fun x => by have h := hDRow x; rwa [hDecA x] at h)
    (fun y => by have h := hDCol y; rwa [hDecB y] at h)
    hDZ hMaxA hMaxB hMCol
  let H := {p : L × P // rel p.1 p.2}
  let X := MultiGraph.GeneralCopies.Copies M
  have hXM (x : X) : x.1 ∈ F.edgeSet := by
    have hx := x.2.isLt
    change x.2.val < (if x.1 ∈ F.edgeSet then 1 else 0) at hx
    split at hx <;> omega
  let edge : H ⊕ X → R.edgeSet := Sum.elim
    (fun h => ⟨s(h.val.1.val,h.val.2.val),h.property⟩)
    (fun x => ⟨x.1.map e,edgeSet_mono sdiff_le
      ((SimpleGraph.Iso.comap e E).toHom.map_mem_edgeSet (hXM x))⟩)
  have hEdge : Function.Surjective edge := by
    rintro ⟨f,hf⟩
    induction f using Sym2.inductionOn with
    | hf v w =>
      by_cases hj : J.Adj v w
      · rcases hj.2 with h | h
        · exact ⟨Sum.inl ⟨(⟨v,h.1⟩,⟨w,h.2⟩),hj.1⟩,rfl⟩
        · refine ⟨Sum.inl ⟨(⟨w,h.2⟩,⟨v,h.1⟩),hj.1.symm⟩,?_⟩
          exact Subtype.ext Sym2.eq_swap
      · have hE : E.Adj v w := ⟨hf,hj⟩
        let g := s(e.symm v,e.symm w)
        have hg : g ∈ F.edgeSet := by
          change E.Adj (e (e.symm v)) (e (e.symm w))
          simpa only [Equiv.apply_symm_apply] using hE
        have hgM : M.mult g = 1 := by
          change (if g ∈ F.edgeSet then 1 else 0) = 1
          simp [hg]
        let x : X := ⟨g,⟨0,by rw [hgM]; decide⟩⟩
        refine ⟨Sum.inr x,Subtype.ext ?_⟩
        change g.map e = s(v,w)
        simp [g]
  let incident (x : H ⊕ X) (w : S) :=
    Sum.elim (fun h => Sum.inl h.val.1 = w ∨ .inr (.inl h.val.2) = w)
      (fun x => w ∈ x.1) x
  have hInc (x : H ⊕ X) (w : S) : e w ∈ (edge x).val ↔ incident x w := by
    rcases x with h | x
    · change e w ∈ s(h.val.1.val,h.val.2.val) ↔
          Sum.inl h.val.1 = w ∨ .inr (.inl h.val.2) = w
      rw [Sym2.mem_iff,← heL,← heP]
      simp [eq_comm,e.injective.eq_iff]
    · change e w ∈ x.1.map e ↔ w ∈ x.1
      rw [Sym2.mem_map]
      exact ⟨fun ⟨z,hz,h⟩ => e.injective h ▸ hz,fun h => ⟨w,h,rfl⟩⟩
  exact colourable_of_covering_labelled_edges R k edge hEdge e incident c hInc hc

end OverfullWork.ChenShan
