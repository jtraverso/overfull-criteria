module

public import OverfullWork.ChenShanBoundaryWeights
public import OverfullWork.ChenShanRefinedBiUniversalWalk
public import OverfullWork.ChenShanLabelledCoarseChanges
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs BiUniversalWalkPadding
open scoped Classical

/-- Choose a single lower bound on the number of clusters per side
and an upper bound on the transfer weight fraction. The choices work
for any number of active rows up to `z`. -/
theorem exists_common_boundary_scales (z : ℕ) (α β p₁ p₂ θ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hθ : 0 < θ) :
    ∃ H : ℕ, 0 < H ∧ ∃ η : ℝ, 0 < η ∧
      ∀ h active : ℕ, H ≤ h → active ≤ z →
        (4+(active:ℝ))/h+η*(4+active) ≤ min (min (p₁^2/512) (p₂^2/1024)) (p₁/12) ∧
        32 ≤ (3*h:ℝ)*α*β*p₁*θ := by
  let t := min (min (p₁^2/512) (p₂^2/1024)) (p₁/12)
  let mass := 4+(z:ℝ)
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hm : 0 < mass := by dsimp [mass]; positivity
  let η := t/(2*mass)
  let d := 3*α*β*p₁*θ
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max (2*mass/t) (32/d))
  refine ⟨max N 1,by omega,η,by dsimp [η]; positivity,?_⟩
  intro h active hh ha
  have hNat : 0 < h := lt_of_lt_of_le (by omega : 0 < max N 1) hh
  have hPos : (0:ℝ) < h := by exact_mod_cast hNat
  have hLower : max (2*mass/t) (32/d) ≤ (h:ℝ) :=
    hN.trans (by exact_mod_cast (le_max_left N 1).trans hh)
  have h₁ : mass/(h:ℝ) ≤ t/2 := by
    have hPay := (div_le_iff₀ ht).mp ((le_max_left _ _).trans hLower)
    apply (div_le_iff₀ hPos).mpr
    linarith only [hPay,show t*h=(h:ℝ)*t by ring]
  have h₂ : η*mass = t/2 := by
    dsimp [η]
    field_simp [hm.ne']
  have hAct : 4+(active:ℝ) ≤ mass := by dsimp [mass]; exact_mod_cast (Nat.add_le_add_left ha 4)
  have ha₁ := div_le_div_of_nonneg_right hAct hPos.le
  have ha₂ := mul_le_mul_of_nonneg_left hAct (by dsimp [η]; positivity : 0 ≤ η)
  have hdPay := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hLower)
  change (4+(active:ℝ))/h+η*(4+active) ≤ t ∧ 32 ≤ (3*h:ℝ)*α*β*p₁*θ
  refine ⟨?_,?_⟩
  · linarith only [h₁,h₂,ha₁,ha₂]
  · calc
      32 ≤ (h:ℝ)*d := hdPay
      _ = _ := by dsimp [d]; ring

namespace ExpandedCycleVisit

/-- An arrival in a marked row forces both incident walk pairs to
be required pairs. This is the placement input of reserve sampling. -/
theorem added_rows_use_required_pairs
    {V I W J T : Type*} [Fintype V] [Fintype I] [Fintype W] [Fintype T]
    {R : Digraph (Copy W I)} {g : Equiv.Perm (Copy W I)} {L : ℕ}
    {src dst : J → Copy W I} {colour : J → Bool}
    (walk : RefinedBiUniversalWalk R g L src dst colour)
    (s : Equiv.Perm I) (r : Equiv.Perm W) (start : I)
    (hg : ∀ x, g x = next s r start x)
    (clean P : Copy W I → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (m : ℕ) (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (P a) m)
    (hRows : ∀ a j, j ≠ walk.mark a → (F a).row j ⊆ clean a)
    (w : Fin walk.length)
    (hArr : (((F (walk.visits w).1).row (walk.visits w).2) ∩ coarseAdded clean P).Nonempty) :
    required s r start (walk.visits ((finRotate walk.length).symm w)).1 (walk.visits w).1 ∧
      required s r start (walk.visits w).1 (walk.visits (finRotate walk.length w)).1 := by
  obtain ⟨x,hx⟩ := hArr
  obtain ⟨hRow,hAdded⟩ := mem_inter.mp hx
  have hClean : x ∉ clean (walk.visits w).1 := by
    have hSub : (F (walk.visits w).1).row (walk.visits w).2 ⊆ P (walk.visits w).1 := by
      let a := (walk.visits w).1
      exact (subset_biUnion_of_mem (F a).row (mem_univ (walk.visits w).2)).trans_eq
        (F a).rows_cover
    exact (mem_coarseAdded_iff clean P hDis (hSub hRow)).mp hAdded
  have hMark : (walk.visits w).2 = walk.mark (walk.visits w).1 :=
    not_not.mp (fun h => hClean (hRows _ _ h hRow))
  have hOut : (walk.visits (finRotate walk.length w)).1 = g (walk.visits w).1 :=
    not_not.mp (fun h => (walk.unmarked_off_cycle w h).1 hMark)
  let prev := (finRotate walk.length).symm w
  have hRot : finRotate walk.length prev = w := (finRotate walk.length).apply_symm_apply w
  have hIn : (walk.visits w).1 = g (walk.visits prev).1 := by
    by_contra h
    have h' : (walk.visits (finRotate walk.length prev)).1 ≠ g (walk.visits prev).1 := by
      rwa [hRot]
    exact (walk.unmarked_off_cycle prev h').2 (by rwa [hRot])
  exact ⟨Or.inl (hIn.trans (hg _)),Or.inl (hOut.trans (hg _))⟩

/-- Structural properties of the oriented reserve on the spanning partition. -/
def SpanningBiSetupGeometry
    {V I T : Type*} [Fintype V] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (side : I → Bool)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g L (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (P : Copy (Fin f) I → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (P a) m)
    (G : Digraph V) (ε d : ℝ) (sideSize : ℕ) : Prop :=
    (∃ A B : Finset V,
        Disjoint A B ∧ A ∪ B = univ ∧ A.card = sideSize ∧ B.card = sideSize ∧
        (∀ a, (P a).card = (2*L)*Fintype.card T*m ∧ (if side a.2.1 then P a ⊆ A else P a ⊆ B)) ∧
        (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))) ∧
      (∀ a b, R.Adj a b → side b.2.1 = !side a.2.1 ∧
        IsUniform G ε (P a) (P b) ∧ d ≤ density G (P a) (P b)) ∧
      (∀ a b, g.SameCycle a b) ∧ (∀ a, R.Adj a (g a) ∧ IsLowerSuperregularPair G ε d (P a) (P (g a))) ∧
      (∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
        4*(tail j).length*(tail j).length ≤ 2*L) ∧
      (∀ a j, UniformProfileCell (outProfile G) (P a) ((F a).row j) (2*L) ε ∧
        UniformProfileCell (inProfile G) (P a) ((F a).row j) (2*L) ε) ∧
      (∀ i, let a := walk.visits i; let b := walk.visits (finRotate walk.length i)
        IsLowerSuperregularPair G ε d ((F a.1).row a.2) ((F b.1).row b.2)) ∧
      (∀ a t, UniformProfileCell (outProfile G) (P a) ((F a).column t) (Fintype.card T) ε ∧
        UniformProfileCell (inProfile G) (P a) ((F a).column t) (Fintype.card T) ε)

/-- The spanning geometry and the three exterior boundary estimates. -/
def SpanningBiSetupBoundaryCertificate
    {V Y I T D X : Type*} [Fintype V] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (s : Equiv.Perm I) (start : I) (side : I → Bool)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g L (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (P : Copy (Fin f) I → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (P a) m)
    (G : Digraph V) (ε d : ℝ) (emb : V ↪ Y)
    (E : Bool → Finset D) (support : D → Finset Y) (active : Finset X)
    (rows : X → Finset D) (rep : D → Y) (β p₁ p₂ θ : ℝ) (k sideSize : ℕ) : Prop :=
    let boundary := (univ : Finset (Fin f)).biUnion (fun w => P (w,start,.forward))
    SpanningBiSetupGeometry side tail walk P m F G ε d sideSize ∧
      (∀ b, ((E b).filter (fun e => (support e ∩ boundary.map emb).Nonempty)).card ≤
        min (p₁^2/512) (p₂^2/1024) * ((E b).card:ℝ)) ∧
      (∀ x ∈ active, ((rows x).filter (fun e => rep e ∈ boundary.map emb)).card ≤ (p₁/12) * ((rows x).card:ℝ)) ∧
      (boundary.card:ℝ) ≤ β*p₁*θ*k/32

/-- The spanning setup and the palette exclusions share the same
coarse clusters, product refinement and canonical interval heads. -/
theorem spanning_bi_setup_with_boundary
    {V Y I T D X : Type*} [Fintype V] [Fintype I] [Fintype T] {f L : ℕ}
    {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    (s : Equiv.Perm I) (start : I) (side : I → Bool) (hs : ∀ x, side (s x) = !side x)
    (tail : Copy (Fin f) I → List (Copy (Fin f) I))
    (walk : RefinedBiUniversalWalk R g L (chordSource g tail) (chordTarget tail)
      (fun j => side j.1.2.1))
    (hRoute : ∀ j, DirectedListRoutes.Route (reindexSources R g.symm) j (g (g j)) (tail j) ∧
      4*(tail j).length*(tail j).length ≤ 2*L)
    (hCycle : ∀ i j, g.SameCycle i j) (hg : ∀ x, g x = next s (finRotate f) start x)
    (hCycleR : ∀ x, R.Adj x (g x)) (hRBip : ∀ x y, R.Adj x y → side y.2.1 = !side x.2.1)
    (P : Copy (Fin f) I → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (P a) m)
    (hDis : Pairwise (fun a b => Disjoint (P a) (P b))) (hCover : univ.biUnion P = univ)
    (G : Digraph V) (ε d : ℝ)
    (hGBip : ∀ a b x y, x ∈ P a → y ∈ P b → G.Adj x y → side b.2.1 = !side a.2.1)
    (hReduced : ∀ a b, R.Adj a b → IsUniform G ε (P a) (P b) ∧ d ≤ density G (P a) (P b))
    (hRequired : ∀ a b, required s (finRotate f) start a b → IsLowerSuperregularPair G ε d (P a) (P b))
    (hRefined : ∀ i, let a := walk.visits i; let b := walk.visits (finRotate walk.length i)
      IsLowerSuperregularPair G ε d ((F a.1).row a.2) ((F b.1).row b.2))
    (hRows : ∀ a j, UniformProfileCell (outProfile G) (P a) ((F a).row j) (2*L) ε ∧
      UniformProfileCell (inProfile G) (P a) ((F a).row j) (2*L) ε)
    (hCols : ∀ a t, UniformProfileCell (outProfile G) (P a) ((F a).column t) (Fintype.card T) ε ∧
      UniformProfileCell (inProfile G) (P a) ((F a).column t) (Fintype.card T) ε)
    (emb : V ↪ Y) (E : Bool → Finset D) (support : D → Finset Y) (active : Finset X)
    (rows : X → Finset D) (rep : D → Y) (α β p₁ p₂ θ : ℝ) (hα : 0 < α)
    (h k sideSize : ℕ) (hh : 0 < h)
    (hBaseSize : Fintype.card I = 2*h) (hAmbient : Fintype.card V = 2*sideSize)
    (hDegree : α*sideSize ≤ (k:ℝ)) (hOrder : 32 ≤ (3*h:ℝ)*α*β*p₁*θ) :
    let boundary := (univ : Finset (Fin f)).biUnion (fun w => P (w,start,.forward))
    (∑ v ∈ boundary.map emb, boundaryWeight E support active rows rep v) ≤
      min (min (p₁^2/512) (p₂^2/1024)) (p₁/12) →
    SpanningBiSetupBoundaryCertificate s start side tail walk P m F G ε d emb
      E support active rows rep β p₁ p₂ θ k sideSize := by
  intro boundary₀ hWeight
  unfold SpanningBiSetupBoundaryCertificate
  intro boundary
  obtain ⟨A,B,hAB,hAll,hBal,hP⟩ := balanced_spanning_product_partition s side hs P m F hDis hCover
  have hP' (a : Copy (Fin f) I) :
      (P a).card = (2*L)*Fintype.card T*m ∧ (if side a.2.1 then P a ⊆ A else P a ⊆ B) := by
    simpa only [Fintype.card_fin] using hP a
  let mcl := (2*L)*Fintype.card T*m
  have hCopies : Fintype.card (Copy (Fin f) I) = 6*f*h := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin,hBaseSize,
      show Fintype.card ExpandedCycleVisit = 3 by decide]
    ring
  have hTotal : Fintype.card V = (6*f*h)*mcl := by
    rw [← card_univ,← hCover,card_biUnion (fun _ _ _ _ h => hDis h)]
    simp only [fun a => (hP' a).1,sum_const,card_univ,Nat.nsmul_eq_mul,hCopies,mcl]
  have hSideSize : sideSize = 3*f*h*mcl := by
    rw [hAmbient] at hTotal
    have hEq : (6*f*h)*mcl = 2*(3*f*h*mcl) := by ring
    omega
  have hSideCounts : A.card = sideSize ∧ B.card = sideSize := by
    have h := card_union_of_disjoint hAB
    rw [hAll,card_univ,hAmbient] at h
    omega
  have hBip (x y : V) (hxy : G.Adj x y) : (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
    have hFind (z : V) : ∃ a, z ∈ P a := by
      have hz : z ∈ univ.biUnion P := hCover.symm ▸ mem_univ z
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
      exact ⟨a,ha⟩
    obtain ⟨a,ha⟩ := hFind x
    obtain ⟨b,hb⟩ := hFind y
    have hab := hGBip a b x y ha hb hxy
    cases he : side a.2.1
    · have ht : side b.2.1 = true := by simpa [he] using hab
      exact Or.inr ⟨(by simpa [he] using (hP' a).2 : P a ⊆ B) ha,
        (by simpa [ht] using (hP' b).2 : P b ⊆ A) hb⟩
    · have ht : side b.2.1 = false := by simpa [he] using hab
      exact Or.inl ⟨(by simpa [he] using (hP' a).2 : P a ⊆ A) ha,
        (by simpa [ht] using (hP' b).2 : P b ⊆ B) hb⟩
  obtain ⟨hSigns,hSpecial⟩ := boundary_palette_exclusions_of_weight E support active rows rep (boundary.map emb) p₁ p₂
    (hWeight.trans (min_le_left _ _)) (hWeight.trans (min_le_right _ _))
  refine ⟨?_,hSigns,hSpecial,?_⟩
  · exact ⟨⟨A,B,hAB,hAll,hSideCounts.1,hSideCounts.2,hP',hBip⟩,
      fun a b hab => ⟨hRBip a b hab,hReduced a b hab⟩,
      hCycle,fun a => ⟨hCycleR a,hRequired _ _ (Or.inl (hg a))⟩,
      hRoute,hRows,hRefined,hCols⟩
  · exact forward_boundary_palette_size P start ((2*L)*Fintype.card T*m) h sideSize k α β p₁ θ
      hα hh hDis (fun a => (hP' a).1) hSideSize hDegree hOrder

end ExpandedCycleVisit
end OverfullWork.ChenShan
