module

public import OverfullWork.ChenShanRefinedBiUniversalWalk
public import OverfullWork.ChenShanWalkPairInputs
public import OverfullWork.ChenShanAdjustedPairRegularity
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedRegularPairs DirectedClusterQuotient
open scoped Classical

/-- The sampler needs a positive symmetric center on every coarse
pair. Flooring the initial density at the sampling target leaves the
center unchanged on every pair whose initial density meets the target. -/
theorem exists_sampling_density_centers {V K : Type*} [Fintype V]
    (G : SimpleGraph V) (initial : K → Finset V) (d : ℝ)
    (hd : 0 < d) (hdOne : d ≤ 1) :
    ∃ ρ : K → K → ℝ, (∀ a b, ρ a b = ρ b a) ∧
      (∀ a b, 0 < ρ a b ∧ d ≤ ρ a b ∧ ρ a b ≤ 1) ∧
      (∀ a b, d ≤ density (retainedDigraph G) (initial a) (initial b) →
        ρ a b = density (retainedDigraph G) (initial a) (initial b)) := by
  have hReverse : reverseArcs (retainedDigraph G) = retainedDigraph G := by
    ext x y
    exact G.adj_comm y x
  have hSym (A B : Finset V) : density (retainedDigraph G) A B =
      density (retainedDigraph G) B A := by
    calc
      _ = density (reverseArcs (retainedDigraph G)) B A := by
        unfold density
        rw [incidences_reverseArcs,mul_comm (B.card:ℝ)]
      _ = _ := by rw [hReverse]
  refine ⟨fun a b => max d (density (retainedDigraph G) (initial a) (initial b)),?_,?_,?_⟩
  · intro a b
    exact congrArg (max d) (hSym (initial a) (initial b))
  · intro a b
    exact ⟨hd.trans_le (le_max_left _ _),le_max_left _ _,
      max_le hdOne (DirectedPairEnergy.density_le_one _ _ _)⟩
  · intro a b h
    exact max_eq_right h

/-- Clean each ordered pair used by the walk once, even if several
visits use the same pair. -/
def walkPairs {K J : Type*} {R : Digraph K} {s : Equiv.Perm K} {L : ℕ}
    {src dst : J → K} {part : J → Bool} (w : RefinedBiUniversalWalk R s L src dst part) :
    Digraph K :=
  ⟨fun a b => ∃ i, (w.visits i).1 = a ∧ (w.visits (finRotate w.length i)).1 = b⟩

theorem walkPairs_le_reduced {K J : Type*} {R : Digraph K} {s : Equiv.Perm K} {L : ℕ}
    {src dst : J → K} {part : J → Bool} (w : RefinedBiUniversalWalk R s L src dst part) :
    walkPairs w ≤ R := by
  rintro a b ⟨i,ha,hb⟩
  rw [← ha,← hb]
  exact w.arc i

/-- Every cluster has at most one incoming and one outgoing partner
for each refined visit. Counting distinct partners only reduces the
number of degree tests. -/
theorem walkPairs_semidegrees {K J : Type*} [Fintype K]
    {R : Digraph K} {s : Equiv.Perm K} {L : ℕ}
    {src dst : J → K} {part : J → Bool} (w : RefinedBiUniversalWalk R s L src dst part)
    (a : K) :
    inDegree (walkPairs w) a ≤ 2*L ∧ outDegree (walkPairs w) a ≤ 2*L := by
  let following (j : Fin (2*L)) := (w.visits (finRotate w.length (w.visits.symm (a,j)))).1
  let preceding (j : Fin (2*L)) := (w.visits ((finRotate w.length).symm (w.visits.symm (a,j)))).1
  have hOut : (univ.filter ((walkPairs w).Adj a)) ⊆ univ.image following := by
    intro b hb
    obtain ⟨i,ha,hi⟩ := (mem_filter.mp hb).2
    have he : (a,(w.visits i).2) = w.visits i := Prod.ext ha.symm rfl
    refine mem_image.mpr ⟨(w.visits i).2,mem_univ _,?_⟩
    simp only [following,he,w.visits.symm_apply_apply,hi]
  have hIn : (univ.filter (fun b => (walkPairs w).Adj b a)) ⊆ univ.image preceding := by
    intro b hb
    obtain ⟨i,hi,ha⟩ := (mem_filter.mp hb).2
    let k := finRotate w.length i
    have he : (a,(w.visits k).2) = w.visits k := Prod.ext ha.symm rfl
    refine mem_image.mpr ⟨(w.visits k).2,mem_univ _,?_⟩
    simp only [preceding,he,w.visits.symm_apply_apply,k,Equiv.symm_apply_apply,hi]
  exact ⟨(card_le_card hIn).trans (by simpa using card_image_le (s := univ) (f := preceding)),
    (card_le_card hOut).trans (by simpa using card_image_le (s := univ) (f := following))⟩

namespace ExpandedCycleVisit

/-- Required pairs and actual walk pairs form one cleaning graph.
Its incident-test bound is independent of the number of base clusters. -/
theorem expanded_walk_cleaning_graph {I J : Type*} [Fintype I]
    {f L : ℕ} {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (w : RefinedBiUniversalWalk R g L src dst part)
    (s : Equiv.Perm I) (start : I)
    (hRequired : ∀ a b, required s (finRotate f) start a b → R.Adj a b) :
    let H : Digraph (Copy (Fin f) I) := ⟨fun i j =>
      required s (finRotate f) start i j ∨ (walkPairs w).Adj i j⟩
    H ≤ R ∧ ∀ i, inDegree H i+outDegree H i ≤ 2*(2+3*f+2*L) := by
  intro H
  have hHR : H ≤ R := by
    intro i j hij
    exact hij.elim (hRequired i j) (fun hw => walkPairs_le_reduced w hw)
  have hDegree (i : Copy (Fin f) I) :
      inDegree H i+outDegree H i ≤ 2*(2+3*f+2*L) := by
    let S := (univ : Finset (Copy (Fin f) I)).filter (required s (finRotate f) start i)
    have hS : S.card ≤ 2+3*f := by
      simpa only [S,Fintype.card_fin] using required_neighbour_count s (finRotate f) start i
    have hOut : outDegree H i ≤ S.card+outDegree (walkPairs w) i := by
      have hSub : univ.filter (H.Adj i) ⊆ S ∪ univ.filter ((walkPairs w).Adj i) := by
        intro j hj
        rcases (mem_filter.mp hj).2 with hr | hw
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hr⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw⟩)
      convert (card_le_card hSub).trans (card_union_le _ _) using 1
      all_goals simp only [outDegree]
      all_goals congr 1
      all_goals ext j
      all_goals simp
    have hIn : inDegree H i ≤ S.card+inDegree (walkPairs w) i := by
      have hSub : univ.filter (fun j => H.Adj j i) ⊆
          S ∪ univ.filter (fun j => (walkPairs w).Adj j i) := by
        intro j hj
        rcases (mem_filter.mp hj).2 with hr | hw
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(required_symm s (finRotate f) start j i).mp hr⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw⟩)
      convert (card_le_card hSub).trans (card_union_le _ _) using 1
      all_goals simp only [inDegree,inNeighbours]
      all_goals congr 1
      all_goals ext j
      all_goals simp
    obtain ⟨hWIn,hWOut⟩ := walkPairs_semidegrees w i
    omega
  exact ⟨hHR,hDegree⟩

/-- Clean the Hamilton, opening and closing pairs and the pairs of
the actual refined walk, using one common divisible cluster size.
The density center remains the one before cleaning. -/
theorem exists_cleaned_expanded_walk_pairs {V I J : Type*} [Fintype V] [Fintype I]
    {f L : ℕ} {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (w : RefinedBiUniversalWalk R g L src dst part)
    (s : Equiv.Perm I) (start : I)
    (hRequired : ∀ a b, required s (finRotate f) start a b → R.Adj a b)
    (G : Digraph V) (host : V → Option (Copy (Fin f) I))
    (n b : ℕ) (ε η d : ℝ)
    (hSize : ∀ i, (cluster host i).card = n)
    (hb : 0 < b) (hε : 0 < ε) (hεOne : ε ≤ 1) (hη : 0 ≤ η) (hηOne : η ≤ 1)
    (hMargin : 2*(2*ε*n+((2*(2+3*f+2*L):ℕ):ℝ)*(2*ε*n)+b+1) ≤ η*n)
    (hReg : ∀ i j, R.Adj i j → IsUniform G ε (cluster host i) (cluster host j) ∧
      d+ε ≤ density G (cluster host i) (cluster host j)) :
    ∃ (clean : V → Option (Copy (Fin f) I)) (a : ℕ),
      (∀ i, cluster clean i ⊆ cluster host i ∧ (cluster clean i).card = a) ∧
      b ∣ a ∧ a ≤ n ∧
      ((n-a:ℕ):ℝ) ≤ ((2*(2+3*f+2*L):ℕ):ℝ)*(2*ε*n)+b+1 ∧
      (∀ i j, R.Adj i j → IsUniform G η (cluster clean i) (cluster clean j) ∧
        d ≤ density G (cluster clean i) (cluster clean j)) ∧
      ∀ i j, (required s (finRotate f) start i j ∨ (walkPairs w).Adj i j) →
        IsSuperregularPair G η (density G (cluster host i) (cluster host j))
          (cluster clean i) (cluster clean j) := by
  let H : Digraph (Copy (Fin f) I) := ⟨fun i j =>
    required s (finRotate f) start i j ∨ (walkPairs w).Adj i j⟩
  obtain ⟨hHR,hDegree⟩ := expanded_walk_cleaning_graph w s start hRequired
  exact exists_cleaned_walk_partition_with_centers G host R H n b (2*(2+3*f+2*L)) ε η d
    hHR hSize hb hε hεOne hη hηOne hDegree hMargin hReg

/-- The common budget on additions controls both the final coarse
pairs and the final rows along the walk. Both use the same original
coarse density as center, as required by the reserve sampler. -/
theorem centered_pairs_of_transferred_walk
    {V I J T : Type*} [Fintype V] [Fintype I] [Fintype T] [Nonempty T]
    {f L : ℕ} {R : Digraph (Copy (Fin f) I)} {g : Equiv.Perm (Copy (Fin f) I)}
    {src dst : J → Copy (Fin f) I} {part : J → Bool}
    (w : RefinedBiUniversalWalk R g L src dst part)
    (G : Digraph V) (clean initial final : Copy (Fin f) I → Finset V) (m : ℕ)
    (F : ∀ a, ProductRefinement (J := Fin (2*L)) (K := T) (final a) m)
    (hL : 0 < L) (hSub : ∀ a, clean a ⊆ initial a)
    (hDis : Pairwise (fun a b => Disjoint (final a) (final b)))
    (η ζ ε β : ℝ) (hζ : 0 ≤ ζ) (hε : 0 < ε) (hεOne : ε ≤ 1)
    (hζε : ζ ≤ ε)
    (hScale : ∀ a, (initial a).card*η ≤ (ε-ζ)*m)
    (hBudget : 2*(η+2*ζ/ε) ≤ ε) (hCenter : η+2*ζ/ε ≤ β)
    (hReg : ∀ a b, R.Adj a b → IsUniform G η (initial a) (initial b))
    (hAdded : ∀ a q, ((((F a).cells q) ∩ coarseAdded clean final).card:ℝ) ≤ ζ*((F a).cells q).card) :
    (∀ a b, R.Adj a b → IsUniform G ε (final a) (final b) ∧
      |density G (final a) (final b)-density G (initial a) (initial b)| ≤ β) ∧
    (∀ wpos, let a := w.visits wpos; let b := w.visits (finRotate w.length wpos)
      IsUniform G ε ((F a.1).row a.2) ((F b.1).row b.2) ∧
      |density G ((F a.1).row a.2) ((F b.1).row b.2)-density G (initial a.1) (initial b.1)| ≤ β) := by
  have hInput (a : Copy (Fin f) I) (A : Finset V) (hA : m ≤ A.card) :
      ((initial a).card:ℝ)*η+ζ*A.card ≤ ε*A.card := by
    have hPay := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ A.card by exact_mod_cast hA)
      (sub_nonneg.mpr hζε)
    linarith only [hScale a,hPay]
  have hRowSize (a : Copy (Fin f) I) (q : Fin (2*L)) : m ≤ ((F a).row q).card := by
    rw [(F a).row_card]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hParentSize (a : Copy (Fin f) I) : m ≤ (final a).card := by
    let q : Fin (2*L) := ⟨0,by omega⟩
    exact (hRowSize a q).trans (card_le_card
      ((subset_biUnion_of_mem (F a).row (mem_univ q)).trans_eq (F a).rows_cover))
  have hOutside (a : Copy (Fin f) I) := coarse_and_row_outside_bounds clean initial final a m (F a)
    (hSub a) hDis ζ (hAdded a)
  constructor
  · intro a b hab
    obtain ⟨hU,hD⟩ := uniform_and_density_after_cell_changes G (initial a) (initial b) (final a) (final b)
      hζ hε hεOne (hReg a b hab) (hOutside a).1 (hOutside b).1
      (hInput a (final a) (hParentSize a)) (hInput b (final b) (hParentSize b)) hBudget
    exact ⟨hU,hD.le.trans hCenter⟩
  · intro wpos a b
    obtain ⟨hU,hD⟩ := uniform_and_density_after_cell_changes G (initial a.1) (initial b.1)
      ((F a.1).row a.2) ((F b.1).row b.2)
      hζ hε hεOne (hReg a.1 b.1 (w.arc wpos)) ((hOutside a.1).2 a.2) ((hOutside b.1).2 b.2)
      (hInput a.1 _ (hRowSize a.1 a.2)) (hInput b.1 _ (hRowSize b.1 b.2)) hBudget
    exact ⟨hU,hD.le.trans hCenter⟩

end ExpandedCycleVisit
end OverfullWork.ChenShan
