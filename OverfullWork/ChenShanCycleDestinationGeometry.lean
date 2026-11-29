module

public import OverfullWork.ChenShanLabelledDestinationGeometry
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs
open scoped Classical

/-- The three occurrences of a base cluster in the expanded cycle of
§5.1.3, distinguished by the base clusters on their two sides. -/
inductive ExpandedCycleVisit
  | forward
  | betweenPredecessors
  | betweenSuccessors
  deriving DecidableEq

instance : Fintype ExpandedCycleVisit where
  elems := {.forward,.betweenPredecessors,.betweenSuccessors}
  complete x := by cases x <;> simp

namespace ExpandedCycleVisit

variable {W I : Type*}

abbrev Copy (W I : Type*) := W × I × ExpandedCycleVisit

/-- In each interval a base arc is traversed forward, backward, and
forward again. Only the last step into the start of the base cycle
moves to the next interval. -/
noncomputable def next (s : I ≃ I) (r : W ≃ W) (start : I) : Copy W I → Copy W I
  | (w,a,.forward) => (w,s a,.betweenPredecessors)
  | (w,a,.betweenPredecessors) => (w,s.symm a,.betweenSuccessors)
  | (w,a,.betweenSuccessors) =>
      (if s a = start then r w else w,s a,.forward)

noncomputable def prev (s : I ≃ I) (r : W ≃ W) (start : I) : Copy W I → Copy W I
  | (w,a,.forward) => (if a = start then r.symm w else w,s.symm a,.betweenSuccessors)
  | (w,a,.betweenPredecessors) => (w,s.symm a,.forward)
  | (w,a,.betweenSuccessors) => (w,s a,.betweenPredecessors)

theorem prev_next (s : I ≃ I) (r : W ≃ W) (start : I) (x : Copy W I) :
    prev s r start (next s r start x) = x := by
  rcases x with ⟨w,a,_ | _ | _⟩
  · simp [next,prev]
  · simp [next,prev]
  · by_cases h : s a = start
    · have hInv : s.symm start = a := by rw [← h, s.symm_apply_apply]
      simp [next,prev,h,hInv]
    · simp [next,prev,h]

theorem next_prev (s : I ≃ I) (r : W ≃ W) (start : I) (x : Copy W I) :
    next s r start (prev s r start x) = x := by
  rcases x with ⟨w,a,_ | _ | _⟩
  · by_cases h : a = start <;> simp [next,prev,h]
  · simp [next,prev]
  · simp [next,prev]

/-- The forward copies of the distinguished base cluster are the
replaceable interval boundaries. -/
def boundary (start : I) (x : Copy W I) : Prop :=
  x.2.1 = start ∧ x.2.2 = .forward

def boundaryNeighbour (s : I ≃ I) (start : I) (x : Copy W I) : Prop :=
  (x.2.1 = s start ∧ x.2.2 = .betweenPredecessors) ∨
  (x.2.1 = s.symm start ∧ x.2.2 = .betweenSuccessors)

/-- Opening and closing pairs replace the forward boundary copy,
and retain the predecessor or successor copy from its interval. -/
noncomputable def required (s : I ≃ I) (r : W ≃ W) (start : I) (x y : Copy W I) : Prop :=
  y = next s r start x ∨ y = prev s r start x ∨
    (boundary start x ∧ boundaryNeighbour s start y) ∨
    (boundaryNeighbour s start x ∧ boundary start y)

theorem required_symm (s : I ≃ I) (r : W ≃ W) (start : I) (x y : Copy W I) :
    required s r start x y ↔ required s r start y x := by
  have h (x y : Copy W I) :
      required s r start x y → required s r start y x := by
    rintro (h | h | ⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact Or.inr (Or.inl (by rw [h,prev_next]))
    · exact Or.inl (by rw [h,next_prev])
    · exact Or.inr (Or.inr (Or.inr ⟨hy,hx⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy,hx⟩))
  exact ⟨h x y,h y x⟩

/-- This is the support test used in §5.1.3. A backtracking copy has
only one opposite base cluster, even when it meets a replaceable
boundary. A forward copy can have both base neighbors. -/
theorem required_base (s : I ≃ I) (r : W ≃ W) (start : I)
    (x y : Copy W I) (h : required s r start x y) :
    match x.2.2 with
    | .forward => y.2.1 = s x.2.1 ∨ y.2.1 = s.symm x.2.1
    | .betweenPredecessors => y.2.1 = s.symm x.2.1
    | .betweenSuccessors => y.2.1 = s x.2.1 := by
  rcases x with ⟨w,a,_ | _ | _⟩ <;>
    rcases h with (h | h | ⟨hx,hy⟩ | ⟨hx,hy⟩)
  · subst y
    exact Or.inl rfl
  · subst y
    exact Or.inr rfl
  · rcases hx with ⟨ha,_⟩
    rw [ha]
    exact hy.imp And.left And.left
  · simp [boundaryNeighbour] at hx
  · subst y
    rfl
  · subst y
    rfl
  · simp [boundary] at hx
  · obtain ⟨hya,_⟩ := hy
    simp [boundaryNeighbour] at hx
    change y.2.1 = s.symm a
    rw [hya,hx,s.symm_apply_apply]
  · subst y
    rfl
  · subst y
    rfl
  · simp [boundary] at hx
  · obtain ⟨hya,_⟩ := hy
    simp [boundaryNeighbour] at hx
    change y.2.1 = s a
    rw [hya,hx,s.apply_symm_apply]

/-- Every required pair lies over an original cycle edge of the
symmetric reduced graph. -/
theorem required_over_base_cycle (s : I ≃ I) (r : W ≃ W) (start : I)
    (R : I → I → Prop) (hSym : ∀ a b, R a b → R b a) (hCycle : ∀ a, R a (s a))
    {x y : Copy W I} (h : required s r start x y) : R x.2.1 y.2.1 := by
  have hp (a : I) : R a (s.symm a) := by
    apply hSym
    simpa only [s.apply_symm_apply] using hCycle (s.symm a)
  have hBase := required_base s r start x y h
  rcases x with ⟨w,a,_ | _ | _⟩
  · rcases hBase with hy | hy
    · rw [hy]
      exact hCycle a
    · rw [hy]
      exact hp a
  · rw [hBase]
    exact hp a
  · rw [hBase]
    exact hCycle a

/-- The source of a transfer is tested against the actual support of
the destination. Cross-base transfers go to a successor-backtracking
copy. Within-base transfers can use either of the other visits. -/
theorem transfer_has_required_base_support (s : I ≃ I) (r : W ≃ W) (start : I)
    (R : I → I → Prop) (hSym : ∀ a b, R a b → R b a) (hCycle : ∀ a, R a (s a))
    (source : I) {dst other : Copy W I} (hPair : required s r start dst other)
    (hMove : source = dst.2.1 ∨
      (dst.2.2 = .betweenSuccessors ∧ R source (s dst.2.1))) :
    R source other.2.1 := by
  rcases hMove with h | ⟨hSlot,hArc⟩
  · rw [h]
    exact required_over_base_cycle s r start R hSym hCycle hPair
  · have h := required_base s r start dst other hPair
    rw [hSlot] at h
    rwa [h]

/-- The transfer network numbers the successor-backtracking cell
zero. A terminal move can enter either of the other two cells. -/
noncomputable def ofTransferIndex (j : Fin 3) : ExpandedCycleVisit :=
  if j = 0 then .betweenSuccessors else if j = 1 then .betweenPredecessors else .forward

theorem transfer_move_of_admissible_step {B : Type*}
    (s : I ≃ I) (R : I → I → Prop) (base : B → I) (D : Digraph B)
    (hArc : ∀ a b, D.Adj a b → R (base a) (s (base b)))
    {src dst : B × Fin 3} (h : admissibleThreeCellStep D src dst) :
    base src.1 = base dst.1 ∨
      (ofTransferIndex dst.2 = .betweenSuccessors ∧ R (base src.1) (s (base dst.1))) := by
  rcases h.2 with ⟨hZero,hEdge⟩ | ⟨hSame,_⟩
  · exact Or.inr ⟨by simp [ofTransferIndex,hZero],hArc _ _ hEdge⟩
  · exact Or.inl (congrArg base hSame)

/-- A move selected on the actual loopless contracted graph has a
regular base support at every tested destination. -/
theorem required_support_of_contracted_route {K : Type*}
    (G : SimpleGraph I) (s : I ≃ I) (r : W ≃ W) (start : I) (w : W)
    (a b : K ↪ I) (hMatched : ∀ i, b i = s (a i))
    (hCycle : ∀ i, G.Adj i (s i))
    {src : K} {dst : K × Fin 3} {tail : List K}
    (hRoute : DirectedListRoutes.Route (chenShanTransferGraph G a b) src dst.1 tail)
    {p : (K × Fin 3) × (K × Fin 3)}
    (hp : p ∈ cellTransferArcs (src,0) (threeCellTail dst tail))
    {other : Copy W I}
    (hPair : required s r start (w,a p.2.1,ofTransferIndex p.2.2) other) :
    G.Adj (a p.1.1) other.2.1 := by
  have hArc (i j : K) (h : (chenShanTransferGraph G a b).Adj i j) :
      G.Adj (a i) (s (a j)) := by
    change i ≠ j ∧ G.Adj (a i) (b j) at h
    simpa only [hMatched j] using h.2
  exact transfer_has_required_base_support s r start G.Adj (fun _ _ h => h.symm) hCycle
    (a p.1.1) hPair (transfer_move_of_admissible_step s G.Adj a _ hArc
      (lifted_transfer_arc_admissible hRoute hp))

/-- The cycle and boundary tests have bounded incidence independently
of the number of base clusters. -/
theorem required_neighbour_count [Fintype W] [Fintype I]
    (s : I ≃ I) (r : W ≃ W) (start : I) (x : Copy W I) :
    (univ.filter (required s r start x)).card ≤ 2+3*Fintype.card W := by
  let T (a : I) (z : ExpandedCycleVisit) : Finset (Copy W I) :=
    univ.image (fun w : W => (w,a,z))
  let pair : Finset (Copy W I) := {next s r start x,prev s r start x}
  have hSub : univ.filter (required s r start x) ⊆
      ((pair ∪ T start .forward) ∪ T (s start) .betweenPredecessors) ∪
        T (s.symm start) .betweenSuccessors := by
    intro y hy
    rcases (mem_filter.mp hy).2 with (h | h | ⟨_,h⟩ | ⟨_,h⟩)
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp [pair])))
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp [pair])))
    · rcases h with (⟨hb,hz⟩ | ⟨hb,hz⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨y.1,mem_univ _,Prod.ext rfl (Prod.ext hb.symm hz.symm)⟩))
      · exact mem_union_right _ (mem_image.mpr
          ⟨y.1,mem_univ _,Prod.ext rfl (Prod.ext hb.symm hz.symm)⟩)
    · obtain ⟨hb,hz⟩ := h
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨y.1,mem_univ _,Prod.ext rfl (Prod.ext hb.symm hz.symm)⟩)))
  have hT (a : I) (z : ExpandedCycleVisit) : (T a z).card ≤ Fintype.card W :=
    card_image_le.trans_eq card_univ
  have hPair : pair.card ≤ 2 := by
    unfold pair
    exact (card_insert_le _ _).trans (by simp)
  calc
    _ ≤ _ := card_le_card hSub
    _ ≤ pair.card+(T start .forward).card+(T (s start) .betweenPredecessors).card+
        (T (s.symm start) .betweenSuccessors).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    _ ≤ _ := by
      have h1 := hT start .forward
      have h2 := hT (s start) .betweenPredecessors
      have h3 := hT (s.symm start) .betweenSuccessors
      omega


/-- Restrict the source of a base regular pair to a large label cell.
The original base density controls the density used in the tests. -/
private theorem regularity_on_transfer_source {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (P B A : Finset V)
    {η ε σ : ℝ} (hA : A ⊆ B) (hSize : (B.card:ℝ)*σ ≤ A.card)
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hMargin : η ≤ ε*σ) (hErr : 2*η ≤ ε)
    (hReg : G.IsUniform η P B) :
    G.IsUniform ε P A ∧ (G.edgeDensity P B:ℝ)-η ≤ (G.edgeDensity P A:ℝ) := by
  have hηε : η ≤ ε := by linarith only [hErr,hε]
  have hFull : |(G.edgeDensity P A:ℝ)-(G.edgeDensity P B:ℝ)| < η := by
    apply hReg Subset.rfl hA
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hηε.trans hεOne)
    · have hs : ε*σ ≤ σ := mul_le_of_le_one_left hσ hεOne
      exact (mul_le_mul_of_nonneg_left (hMargin.trans hs) (Nat.cast_nonneg _)).trans hSize
  refine ⟨?_,by linarith only [(abs_lt.mp hFull).1]⟩
  intro X hX Y hY hXL hYL
  have hSmall := hReg hX (hY.trans hA)
    ((mul_le_mul_of_nonneg_left hηε (Nat.cast_nonneg _)).trans hXL)
    (calc
      (B.card:ℝ)*η ≤ (B.card:ℝ)*(ε*σ) :=
        mul_le_mul_of_nonneg_left hMargin (Nat.cast_nonneg _)
      _ = ((B.card:ℝ)*σ)*ε := by ring
      _ ≤ (A.card:ℝ)*ε := mul_le_mul_of_nonneg_right hSize hε.le
      _ ≤ Y.card := hYL)
  have hTriangle := abs_sub_le (G.edgeDensity X Y:ℝ) (G.edgeDensity P B:ℝ)
    (G.edgeDensity P A:ℝ)
  rw [abs_sub_comm (G.edgeDensity P B:ℝ) (G.edgeDensity P A:ℝ)] at hTriangle
  linarith only [hTriangle,hSmall,hFull,hErr]

/-- Construct the destination tests on the real cycle copies. The
base edges of the source determine all the support pairs, and the
test budget depends on interval and refinement counts only. -/
theorem exists_transfer_tests [Fintype W] [Fintype I] {V L Q : Type*}
    [Fintype L] [Fintype Q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : I ≃ I) (r : W ≃ W) (start : I) (R : I → I → Prop)
    (hSym : ∀ a b, R a b → R b a) (hCycle : ∀ a, R a (s a))
    (P : I → Finset V) (source : I) (dst : Copy W I) (A : Finset V)
    (hMove : source = dst.2.1 ∨ (dst.2.2 = .betweenSuccessors ∧ R source (s dst.2.1)))
    (O : L → Copy W I × Q → Finset V) (size : L → ℕ)
    (loss : L → Copy W I × Q → ℕ)
    (d η ε μ σ : ℝ) (hd : 0 ≤ d) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hσ : 0 ≤ σ) (hErr : 2*η ≤ ε) (hSlice : η ≤ ε*σ)
    (hHalf : d ≤ μ/4) (hDensityMargin : η+ε ≤ μ)
    (hBudget : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card Q*ε ≤ 1/2)
    (hA : A ⊆ P source) (hASize : ((P source).card:ℝ)*σ ≤ A.card)
    (hReg : ∀ a, R source a → G.IsUniform η (P a) (P source) ∧
      2*μ ≤ (G.edgeDensity (P a) (P source):ℝ))
    (hNonempty : ∀ a, R source a → (P a).Nonempty)
    (hOld : ∀ l b q, required s r start dst b → O l (b,q) ⊆ P b.2.1)
    (hOldSize : ∀ l b q, required s r start dst b →
      ((P b.2.1).card:ℝ)*ε ≤ (O l (b,q)).card)
    (hGrow : ∀ l b q, required s r start dst b → size l ≤ 2*(O l (b,q)).card)
    (hLoss : ∀ l b q, required s r start dst b →
      (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card) :
    ∃ tests : TransferDestinationTests (J := L × (Copy W I × Q)) G A,
      ∀ b q, required s r start dst b → ∀ l,
        (l,(b,q)) ∈ tests.indices ∧ tests.target (l,(b,q)) = O l (b,q) ∧
        ⌈d*size l+loss l (b,q)⌉₊ ≤ tests.threshold (l,(b,q)) := by
  have hSupport (b : Copy W I) (hb : required s r start dst b) : R source b.2.1 :=
    transfer_has_required_base_support s r start R hSym hCycle source hb hMove
  have hBase (b : Copy W I) (hb : required s r start dst b) :=
    regularity_on_transfer_source G (P b.2.1) (P source) A hA hASize hσ hε hεOne
      hSlice hErr (hReg b.2.1 (hSupport b hb)).1
  have hCount : ((univ.filter (required s r start dst)).card:ℝ) ≤ 2+3*Fintype.card W := by
    exact_mod_cast required_neighbour_count s r start dst
  apply exists_required_product_destination_tests G A dst (required s r start) O
    (fun _ p => P p.1.2.1) size loss
    (fun _ p => (G.edgeDensity (P p.1.2.1) (P source):ℝ)-η) d ε μ hd hε hHalf
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCount (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hε.le).trans hBudget
  · exact fun _ b _ hb => hNonempty _ (hSupport b hb)
  · exact hOld
  · exact hOldSize
  · exact fun _ b _ hb => (hBase b hb).1
  · exact fun _ b _ hb => (hBase b hb).2
  · intro _ b _ hb
    linarith only [(hReg b.2.1 (hSupport b hb)).2,hDensityMargin]
  · exact hGrow
  · exact hLoss


/-- A vertex assigned to a successor-backtracking copy needs its
large-neighborhood hypothesis in just the successor base cluster. -/
theorem rounded_insertion_tests {V L Q : Type*} [Fintype V]
    (G : SimpleGraph V) (s : I ≃ I) (r : W ≃ W) (start : I)
    (dst : Copy W I) (hSlot : dst.2.2 = .betweenSuccessors) (x : V)
    (P : Finset V) (O : L → Copy W I × Q → Finset V)
    (size : L → ℕ) (loss : L → Copy W I × Q → ℕ) (parts : L → ℕ)
    (d ε μ θ : ℝ) (hεOne : ε ≤ 1) (hThreshold : ε ≤ θ)
    (hDegree : θ*(P.card:ℝ) ≤ ((P.filter (G.Adj x)).card:ℝ))
    (hd : 0 ≤ d) (hHalf : d ≤ μ/4) (hFloor : μ ≤ (1-ε)*θ)
    (hUniform : ∀ l b q, b.2.1 = s dst.2.1 →
      UniformProfileCell (outProfile (retainedDigraph G)) P (O l (b,q)) (parts l) ε)
    (hRatio : ∀ l b q, b.2.1 = s dst.2.1 → P.card = parts l*(O l (b,q)).card)
    (hParts : ∀ l, 0 < parts l)
    (hGrow : ∀ l b q, required s r start dst b → size l ≤ 2*(O l (b,q)).card)
    (hLoss : ∀ l b q, required s r start dst b →
      (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card) :
    ∀ b q, required s r start dst b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card := by
  intro b q hb l
  have hBase := required_base s r start dst b hb
  rw [hSlot] at hBase
  exact rounded_insertion_test_of_uniform_cell G x P (O l (b,q)) (hParts l)
    (hRatio l b q hBase) hεOne hThreshold (hUniform l b q hBase)
    hDegree hd hHalf (hGrow l b q hb) (hLoss l b q hb) hFloor

/-- Insert the extra vertices of one side and one interval into their
successor-backtracking copies. The degree lower bound on the opposite
base clusters yields the rounded quota tests on the actual destinations. -/
theorem exists_insertions_on_cycle_copies {V K L Q : Type*} [Fintype V] [Fintype K]
    (G : SimpleGraph V) (s : I ≃ I) (r : W ≃ W) (start : I) (w : W) (base : K ↪ I)
    (initial : K × ExpandedCycleVisit → Finset V)
    (hDis : Pairwise (fun i j => Disjoint (initial i) (initial j)))
    (extra : Finset V) (hExtra : ∀ i, Disjoint (initial i) extra)
    (P : K → Finset V) (hPDis : Pairwise (fun a b => Disjoint (P a) (P b)))
    (m : ℕ) (hm : 0 < m) (hPSize : ∀ a, (P a).card = m)
    (avoid : K) (θ δ : ℝ) (hθ : 0 ≤ θ)
    (hg : 2 ≤ (δ-θ)*(Fintype.card K:ℝ))
    (hTotal : ∀ x ∈ extra, δ*(Fintype.card K:ℝ)*m ≤
      profileCount (univ.biUnion P) (outProfile (retainedDigraph G) x))
    (O : L → Copy W I × Q → Finset V) (size : L → ℕ)
    (loss : L → Copy W I × Q → ℕ) (parts : L → ℕ)
    (d ε μ : ℝ) (hd : 0 ≤ d) (hεOne : ε ≤ 1) (hThreshold : ε ≤ θ)
    (hHalf : d ≤ μ/4) (hFloor : μ ≤ (1-ε)*θ)
    (hParts : ∀ l, 0 < parts l) :
    let copy := fun (i : K × ExpandedCycleVisit) => (w,base i.1,i.2)
    (∀ a l b q, b.2.1 = s (base a) →
      UniformProfileCell (outProfile (retainedDigraph G)) (P a) (O l (b,q)) (parts l) ε ∧
      (P a).card = parts l*(O l (b,q)).card) →
    (∀ a l b q, required s r start (copy (a,.betweenSuccessors)) b →
      size l ≤ 2*(O l (b,q)).card ∧ (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card) →
    ∃ B : K × ExpandedCycleVisit → Finset V,
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      univ.biUnion B = (univ.biUnion initial) ∪ extra ∧
      (∀ i, initial i ⊆ B i) ∧
      (∀ i, (B i \ initial i).card ≤ ⌈4*(extra.card:ℝ)/((δ-θ)*(Fintype.card K:ℝ))⌉₊ + 1) ∧
      (∀ i, i.1 = avoid ∨ i.2 ≠ .betweenSuccessors → B i = initial i) ∧
      ∀ i x, x ∈ B i \ initial i → ∀ b q, required s r start (copy i) b → ∀ l,
        ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card := by
  intro copy hUniform hCosts
  let tested (x : V) (a : K) : Prop :=
    ∀ b q, required s r start (copy (a,.betweenSuccessors)) b → ∀ l,
      ⌈d*size l+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card
  have hTest (x : V) (_ : x ∈ extra) (a : K)
      (hx : θ*m ≤ profileCount (P a) (outProfile (retainedDigraph G) x)) : tested x a := by
    have hCount : profileCount (P a) (outProfile (retainedDigraph G) x) =
        ((P a).filter (G.Adj x)).card := by
      unfold profileCount outProfile
      congr 2
      ext y
      change y ∈ P a ∩ (univ.filter (G.Adj x)) ↔ y ∈ (P a).filter (G.Adj x)
      simp
    rw [hCount,← hPSize a] at hx
    exact rounded_insertion_tests G s r start (copy (a,.betweenSuccessors)) rfl x
      (P a) O size loss parts d ε μ θ hεOne hThreshold hx hd hHalf hFloor
      (fun l b q hb => (hUniform a l b q hb).1)
      (fun l b q hb => (hUniform a l b q hb).2) hParts
      (fun l b q hb => (hCosts a l b q hb).1)
      (fun l b q hb => (hCosts a l b q hb).2)
  obtain ⟨B,hB,hCover,hSub,hCap,hGood,hFixed⟩ := exists_tested_insertions_from_large_profiles
    initial hDis extra hExtra (fun a => (a,.betweenSuccessors)) Prod.fst (fun _ => rfl)
    P hPDis m hm hPSize (outProfile (retainedDigraph G)) avoid θ δ hθ hg hTotal tested hTest
  refine ⟨B,hB,hCover,hSub,hCap,?_,?_⟩
  · intro i hi
    apply hFixed
    rintro ⟨a,ha,hEq⟩
    rcases hi with h | h
    · exact ha ((congrArg Prod.fst hEq).trans h)
    · exact h (congrArg Prod.snd hEq).symm
  · rintro ⟨a,z⟩ x hx b q hb l
    have hz : z = .betweenSuccessors := by
      by_contra hn
      have hEq : B (a,z) = initial (a,z) := hFixed (a,z) (by
        rintro ⟨i,_,he⟩
        exact hn (congrArg Prod.snd he).symm)
      exact (mem_sdiff.mp hx).2 (hEq ▸ (mem_sdiff.mp hx).1)
    subst z
    exact hGood (a,.betweenSuccessors) x hx b q hb l

/-- Choose all analytic test tolerances before the cell-size threshold.
The test count is the product of the interval bound and the refinement
sizes, with no dependence on the number of base clusters. -/
theorem exists_test_tolerances (budget : ℕ) {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσOne : σ ≤ 1) :
    ∃ η ε d : ℝ, ∃ N : ℕ,
      0 < η ∧ 0 < ε ∧ ε ≤ σ ∧ ε ≤ 1 ∧
      2*η ≤ ε ∧ η ≤ ε*σ ∧ η+ε ≤ μ ∧ (budget:ℝ)*ε ≤ 1/2 ∧ d = μ/4 ∧
      (∀ m loss : ℕ, N ≤ m → (loss:ℝ) ≤ (μ/4)*m →
        (loss:ℝ)+1 ≤ (μ/2)*m) := by
  let k : ℝ := (budget:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  let ε : ℝ := min σ (min (μ/2) (1/(2*k)))
  let η : ℝ := min (ε/2) (ε*σ)
  have hε : 0 < ε := lt_min hσ (lt_min (by positivity) (by positivity))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hεσ : ε ≤ σ := min_le_left _ _
  have hεμ : ε ≤ μ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε/2 := min_le_left _ _
  have hBudget : (budget:ℝ)*ε ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left
      ((min_le_right σ _).trans (min_le_right (μ/2) (1/(2*k)))) hk.le
    calc
      _ ≤ k*ε := mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) hε.le
      _ ≤ k*(1/(2*k)) := h
      _ = _ := by field_simp
  obtain ⟨N,hN⟩ := exists_nat_ge (4/μ)
  refine ⟨η,ε,μ/4,N,hη,hε,hεσ,hεσ.trans hσOne,by linarith only [hηε],
    min_le_right _ _,by linarith only [hηε,hεμ,hμ],hBudget,rfl,?_⟩
  intro m loss hm hLoss
  have hReal : 4/μ ≤ (m:ℝ) := hN.trans (by exact_mod_cast hm)
  have hRound := (div_le_iff₀ hμ).mp hReal
  linarith only [hRound,hLoss]


/-- Equalizing the walk visits loses vertices only in the designated
visit. With a uniform increment in the other visits, its exact loss is
the number of other visits times that increment. -/
theorem designated_loss_of_equalized_visits {V J : Type*} [Fintype J]
    (B A : J → Finset V) (j : J) (m u : ℕ)
    (hBefore : ∀ i ≠ j, (B i).card = m)
    (hTotal : (∑ i, (B i).card) = Fintype.card J*(m+u))
    (hLoss : (B j \ A j).card = (B j).card-(m+u)) :
    (B j \ A j).card = (Fintype.card J-1)*u := by
  let S := (univ : Finset J).erase j
  have hS : S.card+1 = Fintype.card J := by
    simpa only [S,card_univ] using card_erase_add_one (mem_univ j)
  have hRemain : ∑ i ∈ S, (B i).card = S.card*m := by
    calc
      _ = ∑ _i ∈ S, m := sum_congr rfl (fun i hi => hBefore i (mem_erase.mp hi).1)
      _ = _ := by simp
  have h := sum_erase_add (univ : Finset J) (fun i => (B i).card) (mem_univ j)
  change (∑ i ∈ S, (B i).card) + (B j).card = _ at h
  have hExpand : Fintype.card J*(m+u) = S.card*m+(m+u)+S.card*u := by
    rw [← hS]
    ring
  rw [hRemain,hTotal,hExpand] at h
  rw [hLoss,← hS,Nat.add_sub_cancel]
  omega

/-- The transfer schedule's congestion formula has a linear bound
once the route length and initial insertion cap are bounded. The
second adjustment charges only the additional loss in its cell. -/
theorem loss_budget_from_transfer_and_equalization {I V : Type*}
    (O B C D : I × Fin 3 → Finset V) (hOriginal : ∀ p, O p ⊆ B p)
    (h K r u startCap pathBound insertRate insertConst visitRate visitConst : ℕ)
    (hPath : h/r+3 ≤ pathBound)
    (hStart : startCap ≤ insertRate*u+insertConst)
    (hTransfer : ThreeCellAdjustmentBounds B C (3*K*(h/r+3)*u+1+startCap+2*u) u)
    (hVisit : ∀ p, (C p \ D p).card ≤ visitRate*u+visitConst) :
    ∀ p, (O p \ D p).card ≤ (3*K*pathBound+insertRate+2+visitRate)*u+
      (1+insertConst+visitConst) := by
  intro p
  have hBefore : (O p \ C p).card ≤ (B p \ C p).card :=
    card_le_card (sdiff_subset_sdiff (hOriginal p) Subset.rfl)
  have hStep : (B p \ C p).card ≤ 3*K*(h/r+3)*u+1+startCap+2*u := by
    apply (hTransfer.removed p).trans
    split_ifs <;> omega
  have hUnion : O p \ D p ⊆ (O p \ C p) ∪ (C p \ D p) := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨hO,hD⟩
    by_cases hC : x ∈ C p
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hC,hD⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hO,hC⟩)
  have hFixed := Nat.mul_le_mul_right u (Nat.mul_le_mul_left (3*K) hPath)
  calc
    _ ≤ (O p \ C p).card+(C p \ D p).card :=
      (card_le_card hUnion).trans (card_union_le _ _)
    _ ≤ (3*K*(h/r+3)*u+1+startCap+2*u)+(visitRate*u+visitConst) :=
      Nat.add_le_add (hBefore.trans hStep) (hVisit p)
    _ ≤ (3*K*pathBound*u+1+(insertRate*u+insertConst)+2*u)+(visitRate*u+visitConst) := by
      exact Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_right hFixed 1) hStart) _) _
    _ = _ := by ring

/-- A single choice works for all transfer sources and destinations.
The loss estimate allows a term linear in the deficit, and a bounded
rounding term. The tolerance and the size threshold are chosen before
the number of base clusters or the individual cell sizes. -/
theorem exists_tests_for_all_transfers {W L Q : Type*} [Fintype W] [Fintype L] [Fintype Q]
    (C B : ℕ) {μ σ γ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hσOne : σ ≤ 1) (hγ : 0 < γ) :
    ∃ η ε ξ d : ℝ, ∃ N : ℕ, 0 < η ∧ 0 < ε ∧ 0 < ξ ∧ d = μ/4 ∧
      (∀ m u loss : ℕ, N ≤ m → (u:ℝ) ≤ ξ*m → loss ≤ C*u+B →
        m+u ≤ 2*m ∧ (loss:ℝ)+1 ≤ (μ/2)*m ∧ (loss:ℝ)+2*u ≤ γ*m) ∧
      ∀ {I V : Type*} [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
        (s : I ≃ I) (r : W ≃ W) (start : I) (R : I → I → Prop) (P : I → Finset V)
        (O : L → Copy W I × Q → Finset V) (m u : L → ℕ) (loss : L → Copy W I × Q → ℕ),
      (∀ a b, R a b → R b a) → (∀ a, R a (s a)) →
      (∀ a b, R a b → G.IsUniform η (P b) (P a) ∧ 2*μ ≤ (G.edgeDensity (P b) (P a):ℝ)) →
      (∀ a, (P a).Nonempty) →
      (∀ l, N ≤ m l) → (∀ l, (u l:ℝ) ≤ ξ*m l) →
      (∀ l b q, (O l (b,q)).card = m l) →
      (∀ l b q, O l (b,q) ⊆ P b.2.1) →
      (∀ l b q, ((P b.2.1).card:ℝ)*σ ≤ (O l (b,q)).card) →
      (∀ l b q, loss l (b,q) ≤ C*u l+B) →
      ∀ source dst (A : Finset V),
      (source = dst.2.1 ∨ (dst.2.2 = .betweenSuccessors ∧ R source (s dst.2.1))) →
      A ⊆ P source → ((P source).card:ℝ)*σ ≤ A.card →
      ∃ tests : TransferDestinationTests (J := L × (Copy W I × Q)) G A,
        ∀ b q, required s r start dst b → ∀ l,
          (l,(b,q)) ∈ tests.indices ∧ tests.target (l,(b,q)) = O l (b,q) ∧
          ⌈d*(m l+u l)+loss l (b,q)⌉₊ ≤ tests.threshold (l,(b,q)) := by
  let budget := Fintype.card L*(2+3*Fintype.card W)*Fintype.card Q
  obtain ⟨η,ε,d,N,hη,hε,hεσ,hεOne,hErr,hSlice,hMargin,hBudget,hd,hRound⟩ :=
    exists_test_tolerances budget hμ hσ hσOne
  let allowance : ℝ := min (μ/4) γ
  have hAllowance : 0 < allowance := lt_min (by positivity) hγ
  let ξ : ℝ := min 1 (allowance/(2*((C:ℝ)+2)))
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_ge (2*(B:ℝ)/allowance)
  have hCosts (m u loss : ℕ) (hm : max N M ≤ m) (hu : (u:ℝ) ≤ ξ*m)
      (hLoss : loss ≤ C*u+B) : m+u ≤ 2*m ∧ (loss:ℝ)+1 ≤ (μ/2)*m ∧
        (loss:ℝ)+2*u ≤ γ*m := by
    have hU : u ≤ m := by
      have hOne : ξ ≤ 1 := min_le_left _ _
      have h := mul_le_mul_of_nonneg_right hOne (Nat.cast_nonneg (α := ℝ) m)
      rw [one_mul] at h
      exact_mod_cast hu.trans h
    have hNat : (loss:ℝ) ≤ (C:ℝ)*u+B := by exact_mod_cast hLoss
    have hM' : 2*(B:ℝ)/allowance ≤ (m:ℝ) :=
      hM.trans (by exact_mod_cast (le_max_right N M).trans hm)
    have hFixed := (div_le_iff₀ hAllowance).mp hM'
    have hDen : 0 < 2*((C:ℝ)+2) := by positivity
    have hξUpper := (le_div_iff₀ hDen).mp
      (min_le_right (1:ℝ) (allowance/(2*((C:ℝ)+2))))
    have hVar := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*((C:ℝ)+2) by positivity)
    have hVar' := mul_le_mul_of_nonneg_right hξUpper (Nat.cast_nonneg (α := ℝ) m)
    have hEdit : (loss:ℝ)+2*u ≤ allowance*m := by nlinarith only [hNat,hFixed,hVar,hVar']
    refine ⟨by omega,hRound m loss ((le_max_left N M).trans hm) ?_,?_⟩
    · exact (le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)*u)).trans
        (hEdit.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
    · exact hEdit.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  refine ⟨η,ε,ξ,d,max N M,hη,hε,hξ,hd,hCosts,?_⟩
  intro I V _ G _ s r start R P O m u loss hSym hCycle hReg hNonempty
    hm hu hOldSize hOld hFrac hLoss source dst A hMove hA hASize
  have hCellCosts (l : L) (b : Copy W I) (q : Q) :
      m l+u l ≤ 2*(O l (b,q)).card ∧ (loss l (b,q):ℝ)+1 ≤ (μ/2)*(O l (b,q)).card := by
    rw [hOldSize]
    have h := hCosts (m l) (u l) (loss l (b,q)) (hm l) (hu l) (hLoss l b q)
    exact ⟨h.1,h.2.1⟩
  have hBudget' : (Fintype.card L:ℝ)*(2+3*Fintype.card W)*Fintype.card Q*ε ≤ 1/2 := by
    simpa only [budget,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hBudget
  obtain ⟨tests,hTests⟩ := exists_transfer_tests G s r start R hSym hCycle P source dst A hMove
    O (fun l => m l+u l) loss d η ε μ σ (by rw [hd]; positivity) hε hεOne hσ.le
    hErr hSlice hd.le hMargin hBudget' hA hASize (hReg source) (fun a _ => hNonempty a)
    (fun l b q _ => hOld l b q)
    (fun l b q _ => (mul_le_mul_of_nonneg_left hεσ (Nat.cast_nonneg _)).trans (hFrac l b q))
    (fun l b q _ => (hCellCosts l b q).1)
    (fun l b q _ => (hCellCosts l b q).2)
  refine ⟨tests,?_⟩
  intro b q hb l
  simpa only [Nat.cast_add] using hTests b q hb l


/-- Assemble the three normalization inputs on the labelled cells of
the expanded cycle. These are the edit budget, the rounded capacity
of added vertices, and the two-sided original degree test. -/
theorem labelled_normalization_inputs
    {V L Q : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype L] [Fintype Q] [Nonempty Q]
    (G : SimpleGraph V) (s : I ≃ I) (r : W ≃ W) (start : I)
    (labels : L → Finset V) (hLabels : Pairwise (fun l k => Disjoint (labels l) (labels k)))
    (O C : L → Copy W I × Q → Finset V)
    (hO : ∀ l i, O l i ⊆ labels l) (hC : ∀ l i, C l i ⊆ labels l)
    (hOldDis : ∀ l, Pairwise (fun i j => Disjoint (O l i) (O l j)))
    (final : Copy W I → Finset V)
    (hCover : ∀ b, univ.biUnion (fun q => labelledCell C (b,q)) = final b)
    (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (owner : V → Copy W I) (hOwner : ∀ x, x ∈ final (owner x))
    (m u : L → ℕ) (loss : L → Copy W I × Q → ℕ)
    (hLoss : ∀ l i, (O l i \ C l i).card ≤ loss l i)
    (hOldSize : ∀ l i, (O l i).card = m l)
    (hNewSize : ∀ l i, (C l i).card = m l+u l)
    (d η κ εProduct γ α : ℝ) (hη : 0 ≤ η)
    (hProduct : 0 ≤ εProduct) (hCombined : εProduct+γ ≤ α)
    (ρ : Copy W I → Copy W I → ℝ)
    (hMargin : ∀ a b, required s r start a b → η+κ ≤ ρ a b)
    (hBudget : ∀ a b, required s r start a b → η*(ρ a b+κ)+κ ≤ εProduct) :
    let old := fun b q => labelledCell O (b,q)
    let new := fun b q => labelledCell C (b,q)
    let clean := fun b => univ.biUnion (old b)
    let U := coarseAdded clean final
    (∀ b q, (∑ l, ((loss l (b,q):ℝ)+2*u l)) ≤ γ*(new b q).card) →
    (∀ b q, UniformProfileCell (outProfile (retainedDigraph G))
      (clean b) (old b q) (Fintype.card Q) η) →
    (∀ a b, required s r start a b →
      IsSuperregularPair (retainedDigraph G) κ (ρ a b) (clean a) (clean b)) →
    (∀ x ∈ U, ∀ b q, required s r start (owner x) b → ∀ l,
      ⌈d*(m l+u l)+loss l (b,q)⌉₊ ≤ ((O l (b,q)).filter (G.Adj x)).card) →
    (∀ b q, (max (old b q \ (new b q \ U)).card ((new b q \ U) \ old b q).card:ℝ) +
      |((old b q).card:ℝ)-(new b q).card| ≤ γ*(new b q).card) ∧
    (∀ b q, εProduct*(old b q).card +
      (max (old b q \ (new b q \ U)).card ((new b q \ U) \ old b q).card:ℝ) +
      |((old b q).card:ℝ)-(new b q).card| ≤ α*(new b q).card) ∧
    (∀ x ∈ U, ∀ b q, required s r start (owner x) b →
      ⌈d*(new b q).card+((old b q \ (new b q \ U)).card:ℝ)⌉₊ ≤
        ((old b q).filter (G.Adj x)).card) ∧
    (∀ x ∉ U, ∀ b q, required s r start (owner x) b →
      |(((old b q).filter (G.Adj x)).card:ℝ)-ρ (owner x) b*(old b q).card| ≤
        εProduct*(old b q).card) := by
  intro old new clean U hEdits hUniform hClean hTests
  have hSubOld (i : Copy W I × Q) : labelledCell O i ⊆ clean i.1 := by
    intro x hx
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hSubNew (i : Copy W I × Q) : labelledCell C i ⊆ final i.1 := by
    intro x hx
    rw [← hCover i.1]
    exact mem_biUnion.mpr ⟨i.2,mem_univ _,hx⟩
  have hDisOld (b : Copy W I) : Pairwise (fun q q' => Disjoint (old b q) (old b q')) :=
    fun _ _ hn => labelledCell_pairwise_disjoint labels hLabels O hO hOldDis
      (fun h => hn (congrArg Prod.snd h))
  have hSize (b : Copy W I) (q : Q) : (old b q).card = ∑ l, m l := by
    change (labelledCell O (b,q)).card = _
    rw [labelledCell_card labels hLabels O hO]
    simp only [hOldSize]
  have hCellEdit (b : Copy W I) (q : Q) :
      (max (old b q \ (new b q \ U)).card ((new b q \ U) \ old b q).card:ℝ) +
      |((old b q).card:ℝ)-(new b q).card| ≤ γ*(new b q).card := by
    have hGrow (l : L) (i : Copy W I × Q) : (C l i).card = (O l i).card+u l := by
      rw [hOldSize,hNewSize]
    exact (labelled_cell_edit_budget labels hLabels O C hO hC clean final Prod.fst
      hDis hSubOld hSubNew loss u hLoss hGrow (b,q)).trans (hEdits b q)
  refine ⟨hCellEdit,?_,?_,original_product_degrees_of_cleaned_pairs G old (fun _ => ∑ l, m l)
    hDisOld hSize final owner (required s r start) ρ η κ εProduct hη hMargin hBudget
    hOwner hUniform hClean⟩
  · intro b q
    have hGrow : (old b q).card ≤ (new b q).card := by
      change (labelledCell O (b,q)).card ≤ (labelledCell C (b,q)).card
      rw [labelledCell_card labels hLabels O hO,labelledCell_card labels hLabels C hC]
      apply sum_le_sum
      intro l _
      rw [hOldSize,hNewSize]
      exact Nat.le_add_right _ _
    have hScaled := mul_le_mul_of_nonneg_left (by exact_mod_cast hGrow : ((old b q).card:ℝ) ≤
      (new b q).card) hProduct
    have hα := mul_le_mul_of_nonneg_right hCombined (Nat.cast_nonneg (α := ℝ) (new b q).card)
    linarith only [hScaled,hα,hCellEdit b q]
  · intro x hx b q hr
    let Qx := univ.filter (G.Adj x)
    have hFilter (A : Finset V) : A ∩ Qx = A.filter (G.Adj x) := by
      ext y
      simp [Qx]
    have h := labelled_rounded_destination_tests_pay_original_loss labels hLabels O C hO hC
      clean final Prod.fst hDis (b,q) (hSubOld _) (hSubNew _) Qx d (fun l => loss l (b,q))
      (fun l => hLoss l (b,q)) (fun l => by
        rw [hFilter,hNewSize]
        simpa only [Nat.cast_add] using hTests x hx b q hr l)
    rwa [hFilter] at h


end ExpandedCycleVisit

end OverfullWork.ChenShan
