module

public import OverfullWork.ChenShanJointReserveSchedule
public import OverfullWork.ChenShanExpandedBiSetup
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open Finset SimpleGraph DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

/-- BST and exterior boundary exclusions on the absorber of the same
five-reserve edge labelling. -/
def RecutBiSetupCertificate
    {V Y I D X Q : Type*} {T : Type} [Fintype V] [Fintype Q] [Fintype I] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (s : Equiv.Perm I) (start : I) (side : I → Bool)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g (L+1) (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (G : SimpleGraph V) (a : V → Bool) (core : Finset V) (emb : V ↪ Y)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (E : Bool → Finset D) (endsInCore : D → Finset Y) (active : Finset X)
    (rows : X → Finset D) (rep : D → Y) (ε d β p₁ p₂ θ : ℝ) (k sideSize : ℕ)
    (ready : Finset Y → Prop := fun _ => True) : Prop :=
  let _ : DecidableEq core := Classical.decEq _
  let inc := (Function.Embedding.subtype (· ∈ core)).trans emb
  let G' : SimpleGraph core := G.comap Subtype.val
  ∃ (P : Copy (Fin f) I → Finset core) (m : ℕ)
    (F : ∀ b, ProductRefinement (J := Fin (2*(L+1))) (K := T) (P b) m),
    Pairwise (fun b c => Disjoint (P b) (P c)) ∧ univ.biUnion P = univ ∧
    (∀ b x, x ∈ P b → a x.val = side b.2.1) ∧
    (∀ b, (P b).card = 2*sideSize / Fintype.card (Copy (Fin f) I)) ∧
    RecutPaletteCells side labels
      (fun b z => InducedDigraphSampling.host core ((F b).cells z)) ∧
    ready (((univ : Finset (Fin f)).biUnion (fun w => P (w,start,.forward))).map inc) ∧
    ∀ order : LinearOrder core,
      ∃ (M : SimpleGraph core) (w : Sym2 core → Fin 5 × Bool), M ≤ G' ∧
        let reserve := @sampledSpecialReserves core order M w
        Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i))
          (unorderedReserveEdges (reserve j))) ∧
        (∀ i, unorderedReserveEdges (reserve i) ⊆ G'.edgeSet) ∧
        (∀ x y, M.Adj x y → (w s(x,y)).1 = 0 →
          Xor ((reserve 0).Adj x y) ((reserve 0).Adj y x)) ∧
        (∀ i b c, required s (finRotate f) start b c →
          IsLowerSuperregularPair (reserve i) ε d (P b) (P c)) ∧
        (∀ i b t, UniformProfileCell (outProfile (reserve i)) (P b)
            ((F b).column t) (Fintype.card T) ε ∧
          UniformProfileCell (inProfile (reserve i)) (P b)
            ((F b).column t) (Fintype.card T) ε) ∧
        SpanningBiSetupBoundaryCertificate s start side tail walk P m F (reserve 0)
          ε d inc E endsInCore active rows rep β p₁ p₂ θ k sideSize

set_option maxHeartbeats 1000000 in
/-- Pass from the sampled reserves to BST on the retained core, using
the image of its forward boundary in the exterior graph. -/
theorem AssembledRecutReserveCertificate.to_biSetup
    {V Y I D X Q : Type*} {T : Type} [Fintype V] [Fintype Q] [Fintype I] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (s : Equiv.Perm I) (start : I) (side : I → Bool)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g (L+1) (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (G : SimpleGraph V) (a : V → Bool) (core : Finset V) (emb : V ↪ Y)
    (labels : Bool → Fin (Fintype.card (Q × Fin f × T)) → Finset V)
    (ω : V → ℝ) (mass share weightError ε d : ℝ)
    (hs : ∀ x, side (s x) = !side x)
    (hRBip : ∀ x y, R.Adj x y → side y.2.1 = !side x.2.1)
    (hSame : ∀ x y, g.SameCycle x y)
    (hg : ∀ x, g x = next s (finRotate f) start x)
    (hReq : ∀ x y, required s (finRotate f) start x y → R.Adj x y)
    (hRoute : ∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
      4*(tail j).length*(tail j).length ≤ 2*(L+1))
    (hCross : ∀ x y, G.Adj x y → a y = !a x)
    (E : Bool → Finset D) (endsInCore : D → Finset Y) (active : Finset X)
    (rows : X → Finset D) (rep : D → Y) (α β p₁ p₂ θ : ℝ) (hα : 0 < α)
    (h k sideSize : ℕ) (hh : 0 < h) (hBase : Fintype.card I = 2*h)
    (hAmbient : Fintype.card core = 2*sideSize)
    (hDegree : α*sideSize ≤ (k:ℝ)) (hOrder : 32 ≤ (3*h:ℝ)*α*β*p₁*θ)
    (hWeight : ∀ x : core, boundaryWeight E endsInCore active rows rep (emb x.val) = ω x.val)
    (hBudget : share+weightError*mass ≤ min (min (p₁^2/512) (p₂^2/1024)) (p₁/12))
    (hSample : AssembledRecutReserveCertificate (T := T) (Q := Q) walk G a side s start core labels
      ω mass share weightError ε d) :
    RecutBiSetupCertificate (T := T) (Q := Q) s start side tail walk G a core emb labels E endsInCore active rows rep
      ε d β p₁ p₂ θ k sideSize := by
  obtain ⟨P,m,F,hP,hPaletteCells,hDis,hSpan,hSide,_,hBoundary,hReserves⟩ := hSample
  obtain ⟨hDis',hSpan',_⟩ := spanning_on_retained_support core P hDis hSpan
  let P' (b : Copy (Fin f) I) := (P b).subtype (· ∈ core)
  let F' (b : Copy (Fin f) I) := (F b).onSupport core (hP b)
  have hMember (x : core) : ∃ b, x ∈ P' b := by
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp (hSpan'.symm ▸ (mem_univ x : x ∈ (univ : Finset core)))
    exact ⟨b,hb⟩
  let _ : DecidableEq core := Classical.decEq _
  have hCover : univ.biUnion P' = univ := by
    ext x
    obtain ⟨b,hb⟩ := hMember x
    exact ⟨fun _ => mem_univ _,fun _ => mem_biUnion.mpr ⟨b,mem_univ _,hb⟩⟩
  let inc := (Function.Embedding.subtype (· ∈ core)).trans emb
  have hTotal : 2*sideSize = Fintype.card (Copy (Fin f) I) *
      (2*(L+1)*Fintype.card T*m) := by
    rw [← hAmbient,← card_univ,← hCover,card_biUnion (fun _ _ _ _ h => hDis' h)]
    simp only [fun b => (F' b).parent_card,Fintype.card_fin,sum_const,card_univ,Nat.nsmul_eq_mul]
  have hSize (b : Copy (Fin f) I) :
      (P' b).card = 2*sideSize / Fintype.card (Copy (Fin f) I) := by
    let _ : Nonempty (Copy (Fin f) I) := ⟨b⟩
    rw [hTotal,Nat.mul_div_cancel_left _ Fintype.card_pos]
    simpa only [Fintype.card_fin] using (F' b).parent_card
  refine ⟨P',m,F',hDis',hCover,fun b x hx => hSide b x.val (mem_subtype.mp hx),hSize,?_,trivial,?_⟩
  · simpa only [F',ProductRefinement.onSupport_host_cell] using hPaletteCells
  intro order
  obtain ⟨M,w,hM,hDisjoint,hHost,hOrientation,hRequired,hWalk,hReduced,hRows,hCols⟩ :=
    hReserves order
  let reserve := @sampledSpecialReserves core order M w
  let _ := order
  have hGBip (b c : Copy (Fin f) I) (x y : core)
      (hx : x ∈ P' b) (hy : y ∈ P' c) (hxy : (reserve 0).Adj x y) :
      side c.2.1 = !side b.2.1 := by
    have hEdge : M.Adj x y := ((sampledSpecialReserves_adj M w 0 x y).mp hxy).1
    have hA := hCross _ _ (hM hEdge)
    rwa [hSide b x.val (mem_subtype.mp hx),hSide c y.val (mem_subtype.mp hy)] at hA
  have hMapped : (∑ x ∈ ((univ : Finset (Fin f)).biUnion
      (fun i => P' (i,start,.forward))).map inc, boundaryWeight E endsInCore active rows rep x)
      ≤ min (min (p₁^2/512) (p₂^2/1024)) (p₁/12) := by
    rw [sum_map]
    simp only [inc,Function.Embedding.trans_apply,Function.Embedding.subtype_apply,hWeight]
    exact hBoundary.trans hBudget
  refine ⟨M,w,hM,hDisjoint,hHost,hOrientation,hRequired,hCols,?_⟩
  exact spanning_bi_setup_with_boundary s start side hs tail walk
    hRoute hSame hg (fun a => hReq _ _ (Or.inl (hg a))) hRBip P' m F' hDis' hCover
    (reserve 0) ε d hGBip (hReduced 0) (hRequired 0) (hWalk 0) (hRows 0) (hCols 0)
    inc E endsInCore active rows rep α β p₁ p₂ θ hα h k sideSize hh hBase hAmbient hDegree hOrder hMapped

end OverfullWork.ChenShan.ExpandedCycleVisit
