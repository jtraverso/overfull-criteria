module

public import OverfullWork.ChenShanSpecialFactorAssembly
public import OverfullWork.ChenShanPaletteCycleDemands
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph DirectedRobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Input for one scale of §5.1.5. The palette on each interval has
two colors per round. The reserve assumptions are imposed on the
two actual augmentation cycles and on the consecutive filling pairs. -/
structure PaletteSpecialFactorInput (h f ℓ s n : ℕ) (core A B : Finset V)
    (D G : Digraph V) where
  hf : 2 ≤ f
  hℓ : 2 ≤ ℓ
  hCycle : 3 ≤ f*(2*ℓ)
  hn : 0 < n
  clusters : Fin h × Fin (f*(2*ℓ)) → Finset V
  cluster_disjoint : Pairwise (fun i j => Disjoint (clusters i) (clusters j))
  cluster_in_core : ∀ i, clusters i ⊆ core
  cluster_cover : ∀ v ∈ core, ∃ i, v ∈ clusters i
  cluster_size : ∀ i, (clusters i).card = n
  graph : Fin h × Fin f → MultiGraph V
  colour : ∀ c, (graph c).EdgeColoring (s*2)
  mass : ℕ
  interior : Fin h × Fin f → Finset V
  side_disjoint : Disjoint A B
  bounds : ∀ c, PaletteMatchingBounds (colour c) A B mass
  outside : ∀ c v, v ∈ A ∪ B → v ∉ interior c → ∀ i, ((colour c).colourGraph i).degree v = 0
  even_side : let L := canonicalSpecialCluster (by omega : 0 < f) (by omega : 0 < 2*ℓ) clusters
    ∀ c i, i ≤ ℓ → L c (2*i) ⊆ A
  odd_side : let L := canonicalSpecialCluster (by omega : 0 < f) (by omega : 0 < 2*ℓ) clusters
    ∀ c i, i < ℓ → L c (2*i+1) ⊆ B
  interior_covered : let L := canonicalSpecialCluster (by omega : 0 < f) (by omega : 0 < 2*ℓ) clusters
    ∀ c v, v ∈ interior c → ∃ i, 0 < i ∧ i < 2*ℓ ∧ v ∈ L c i
  ε : ℝ
  d : ℝ
  target : ℕ
  d_positive : 0 < d
  d_le_one : d ≤ 1
  n_large : 200 ≤ d*n
  epsilon_bound : ε ≤ d/64
  rounds_bound : (s:ℝ) ≤ d^2*n/512
  target_lower : (ℓ:ℝ)*(2*(mass:ℝ)/(s*2)+4)+1 ≤ (target:ℝ)
  target_upper : (target:ℝ) ≤ d*n/100
  target_rounds : (s:ℝ)*target ≤ d^3*(n:ℝ)^2/80000
  reserve_disjoint : ∀ x y, D.Adj x y → ¬ G.Adj x y ∧ ¬ G.Adj y x
  aug_pairs : let L := canonicalSpecialCluster (by omega : 0 < f) (by omega : 0 < 2*ℓ) clusters
    ∀ c (u : Fin 2) (x y : Fin ℓ), y = x ∨ y = paletteAugmentationNext ℓ u x →
      IsLowerSuperregularPair D ε d (L c (2*x.val+if u=0 then 0 else 2)) (L c (2*y.val+1))
  fill_pairs : let L := canonicalSpecialCluster (by omega : 0 < f) (by omega : 0 < 2*ℓ) clusters
    ∀ c i, i < 2*ℓ → IsLowerSuperregularPair G ε d (L c i) (L c (i+1))

variable {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}

def PaletteSpecialFactorInput.interval (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) :=
  canonicalSpecialCluster (by have := I.hf; omega : 0 < f)
    (by have := I.hℓ; omega : 0 < 2*ℓ) I.clusters

noncomputable def PaletteSpecialFactorInput.blocked (I : PaletteSpecialFactorInput h f ℓ s n core A B D G)
    (j : (Fin h × Fin f) × (Fin s × Fin 2)) : Finset V :=
  paletteCoveredCore (I.colour j.1) A B (finProdFinEquiv j.2)

/-- Actual special paths and real reserve edges, with the initially
occupied vertices still linked to their original palette colors. -/
structure PaletteSpecialFactorWitness (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) where
  matrix : (Fin h × Fin f) × (Fin s × Fin 2) → Fin ℓ → Fin ℓ → ℕ
  cap : ℕ
  realization :
    let M j := embeddedAugmentationMatrix (canonicalAugmentationLeft j.1 j.2.2)
      (canonicalAugmentationRight j.1) (matrix j)
    let requests j := @Finset.filter (ScheduledAugmentationRequest M) (fun e => e.1 = j)
      (Classical.decPred _) univ
    SpecialFactorReserveRealization I.interval core D.Adj G (fun c j u => I.blocked (c,j,u))
      (fun e : ScheduledAugmentationRequest M => e.1) (fun c j u => requests (c,j,u))
      (2*ℓ) n I.target cap

/-- Follow the entire selected-palette construction from the actual
color classes through the integral cycle demands and physical reserves. -/
theorem exists_palette_special_factor_witness [Nonempty V]
    (I : PaletteSpecialFactorInput h f ℓ s n core A B D G) :
    Nonempty (PaletteSpecialFactorWitness I) := by
  classical
  let bound : ℝ := 2*(I.mass:ℝ)/(s*2)+4
  let z : ℕ := ⌊bound⌋₊
  have hBound : bound < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hFloor : (z:ℝ) ≤ bound := Nat.floor_le (by dsimp [bound]; positivity)
  have hLower : (ℓ:ℝ)*bound+1 ≤ (I.target:ℝ) := I.target_lower
  have hBudget : ℓ*z ≤ I.target := by
    have hm := mul_le_mul_of_nonneg_left hFloor (Nat.cast_nonneg (α := ℝ) ℓ)
    exact_mod_cast (show (ℓ:ℝ)*(z:ℝ) ≤ (I.target:ℝ) by linarith only [hm, hLower])
  have hz : z ≤ I.target := by
    have h := Nat.mul_le_mul_right z (show 1 ≤ ℓ by have := I.hℓ; omega)
    exact (by simpa using h : z ≤ ℓ*z).trans hBudget
  have hBlocked (j : (Fin h × Fin f) × (Fin s × Fin 2)) : (I.blocked j).card ≤ I.target := by
    have h := paletteCoveredCore_properties (I.colour j.1) A B (I.interior j.1)
      (finProdFinEquiv j.2) I.side_disjoint (I.bounds j.1)
      (fun v hv hOut => I.outside j.1 v hv hOut _)
    have hcard : ((I.blocked j).card:ℝ) ≤ bound := by
      simpa only [PaletteSpecialFactorInput.blocked, bound, Nat.cast_mul, Nat.cast_ofNat] using h.2.2
    have hZ : (I.blocked j).card < z+1 := by exact_mod_cast hcard.trans_lt hBound
    exact (Nat.le_of_lt_succ hZ).trans hz
  have hMatrices (c : Fin h × Fin f) :
      ∃ H : (Fin s × Fin 2) → Fin ℓ → Fin ℓ → ℕ,
        (∀ p i j, j ≠ i → j ≠ paletteAugmentationNext ℓ p.2 i → H p i j = 0) ∧
        (∀ p i, (I.interval c (2*i.val+if p.2=0 then 0 else 2) ∩ I.blocked (c,p)).card +
          ∑ j, H p i j = I.target) ∧
        (∀ p j, (I.interval c (2*j.val+1) ∩ I.blocked (c,p)).card + ∑ i, H p i j = I.target) := by
    have hDis (i j : ℕ) (hi : i ≤ 2*ℓ) (hj : j ≤ 2*ℓ) (hij : i ≠ j) :
        Disjoint (I.interval c i) (I.interval c j) := by
      apply I.cluster_disjoint
      intro he
      exact hij (canonicalSpecialPosition_injOn I.hf (by have := I.hℓ; omega) c.2 hi hj
        (congrArg Prod.snd he))
    obtain ⟨H, _, hSupport, hRows, hCols⟩ := exists_palette_interval_augmentation_demands
      (I.colour c) A B (I.interior c) (I.interval c) rfl I.hℓ I.target z I.side_disjoint
      (I.bounds c) (I.outside c) hDis (I.even_side c) (I.odd_side c) (I.interior_covered c)
      (by simpa only [bound, Nat.cast_mul, Nat.cast_ofNat] using hBound) hBudget
    exact ⟨H,hSupport,hRows,hCols⟩
  choose H hSupport hRows hCols using hMatrices
  have hAug (j : (Fin h × Fin f) × (Fin s × Fin 2)) (x y : Fin ℓ) (hp : 0 < H j.1 j.2 x y) :
      IsLowerSuperregularPair D I.ε I.d (I.interval j.1 (2*x.val+if j.2.2=0 then 0 else 2))
        (I.interval j.1 (2*y.val+1)) := by
    apply I.aug_pairs
    by_contra! h
    exact (Nat.ne_of_gt hp) (hSupport j.1 j.2 x y h.1 h.2)
  have hResult := exists_canonical_special_factors_of_superregular_reserves I.hf
    (by have := I.hℓ; omega : 0 < ℓ) I.hCycle I.clusters core D G
    (fun j => H j.1 j.2) I.blocked I.target n I.ε I.d I.cluster_disjoint I.cluster_in_core
    I.cluster_cover I.hn I.cluster_size hBlocked I.reserve_disjoint I.d_positive I.d_le_one
    I.n_large I.target_upper I.target_rounds I.epsilon_bound I.rounds_bound
    (fun j x => hRows j.1 j.2 x) (fun j y => hCols j.1 j.2 y) hAug I.fill_pairs
  obtain ⟨cap, hR⟩ := hResult
  obtain ⟨P⟩ := hR
  exact ⟨⟨(fun j => H j.1 j.2),cap,P⟩⟩

/-- An arc reserve viewed as a set of physical unordered edges. -/
def unorderedReserveEdges (D : Digraph V) : Set (Sym2 V) :=
  {e | ∃ x y, D.Adj x y ∧ s(x,y) = e}

def PaletteSpecialFactorWitness.realEdges {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (P : PaletteSpecialFactorWitness I) : Set (Sym2 V) :=
  {e | (∃ j, s(P.realization.gL j,P.realization.gR j) = e) ∨
    ∃ (c : Fin h × Fin f) (j : Fin s) (i : Fin (2*ℓ)) (x y : V),
      (specialPathFillingArcs (P.realization.paths c j) (P.realization.U c j i.val) i.val).Adj x y ∧
      s(x,y) = e}

theorem PaletteSpecialFactorWitness.realEdges_subset_reserves
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G} (P : PaletteSpecialFactorWitness I) :
    P.realEdges ⊆ unorderedReserveEdges D ∪ unorderedReserveEdges G := by
  intro e he
  rcases he with ⟨j,hj⟩ | ⟨c,j,i,x,y,hAdj,he⟩
  · exact Or.inl ⟨_,_,(P.realization.aug_edges j).1,hj⟩
  · exact Or.inr ⟨x,y,P.realization.fill_in_reserve c j i hAdj,he⟩

omit [Fintype V] [DecidableEq V] in
/-- A single label on each physical edge separates the five
reserves even when their arcs have different orientations. -/
theorem unorderedReserveEdges_disjoint_of_labels (reserve : Fin 5 → Digraph V)
    (label : Sym2 V → Fin 5) (hLabel : ∀ i x y, (reserve i).Adj x y → label s(x,y) = i) :
    Pairwise (fun i j => Disjoint (unorderedReserveEdges (reserve i)) (unorderedReserveEdges (reserve j))) := by
  intro i j hNe
  apply Set.disjoint_left.mpr
  rintro e ⟨x,y,hxy,he⟩ ⟨u,v,huv,he'⟩
  exact hNe ((hLabel i x y hxy).symm.trans
    ((congrArg label (he.trans he'.symm)).trans (hLabel j u v huv)))

/-- Both expressions for the cycle length in the paper give the
original cluster count. -/
theorem special_factor_scales_cycle_length (t f : ℕ)
    (hFine : 2*f ∣ t) (hCoarse : 14 ∣ t) :
    f*(2*(t/(2*f))) = t ∧ 7*(2*(t/14)) = t := by
  constructor
  · calc
      _ = (t/(2*f))*(2*f) := by ac_rfl
      _ = t := Nat.div_mul_cancel hFine
  · calc
      _ = (t/14)*14 := by ring
      _ = t := Nat.div_mul_cancel hCoarse

/-- Assemble the fine and coarse special factors of §5.1.5, using
the paper's respective subcluster sizes, interval lengths and
round counts. Reserve zero is the absorber reserve; the other
four are the fine augmentation and filling reserves followed by
the coarse augmentation and filling reserves. -/
theorem exists_fine_and_coarse_special_factors [Nonempty V]
    (t f refinement mcl r₃ rDiamond : ℕ) (core A B : Finset V)
    (reserve : Fin 5 → Digraph V) (host : Set (Sym2 V))
    (hApart : Pairwise (fun i j =>
      Disjoint (unorderedReserveEdges (reserve i)) (unorderedReserveEdges (reserve j))))
    (hHost : ∀ i, unorderedReserveEdges (reserve i) ⊆ host)
    (fine : PaletteSpecialFactorInput refinement f (t/(2*f)) r₃ (mcl/refinement)
      core A B (reserve 1) (reserve 2))
    (coarse : PaletteSpecialFactorInput 1 7 (t/14) rDiamond mcl
      core A B (reserve 3) (reserve 4)) :
    ∃ P : PaletteSpecialFactorWitness fine, ∃ Q : PaletteSpecialFactorWitness coarse,
      Disjoint P.realEdges Q.realEdges ∧
      Disjoint (P.realEdges ∪ Q.realEdges) (unorderedReserveEdges (reserve 0)) ∧
      P.realEdges ∪ Q.realEdges ⊆ host := by
  obtain ⟨P⟩ := exists_palette_special_factor_witness fine
  obtain ⟨Q⟩ := exists_palette_special_factor_witness coarse
  have hP := P.realEdges_subset_reserves
  have hQ := Q.realEdges_subset_reserves
  have hSep {i j : Fin 5} (h : i ≠ j) {e : Sym2 V}
      (hi : e ∈ unorderedReserveEdges (reserve i))
      (hj : e ∈ unorderedReserveEdges (reserve j)) : False :=
    Set.disjoint_left.mp (hApart h) hi hj
  refine ⟨P,Q,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_,?_⟩
  · intro e heP heQ
    rcases hP heP with h1 | h2 <;> rcases hQ heQ with h3 | h4
    · exact hSep (by decide) h1 h3
    · exact hSep (by decide) h1 h4
    · exact hSep (by decide) h2 h3
    · exact hSep (by decide) h2 h4
  · intro e he h0
    rcases he with heP | heQ
    · rcases hP heP with h1 | h2
      · exact hSep (by decide) h1 h0
      · exact hSep (by decide) h2 h0
    · rcases hQ heQ with h3 | h4
      · exact hSep (by decide) h3 h0
      · exact hSep (by decide) h4 h0
  · intro e he
    rcases he with heP | heQ
    · rcases hP heP with h1 | h2
      · exact hHost 1 h1
      · exact hHost 2 h2
    · rcases hQ heQ with h3 | h4
      · exact hHost 3 h3
      · exact hHost 4 h4

/-- An arc occurrence of a special factor. The round label is kept
separate, so coincident endpoint pairs in different rounds still
have distinct occurrences. -/
def PaletteSpecialFactorWitness.arc {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (P : PaletteSpecialFactorWitness I) (round : Fin s)
    (p : (Fin h × Fin f) × (Fin (2*ℓ) × Fin n)) : V × V :=
  ((P.realization.paths p.1 round).vertex p.2.1.val p.2.2,
    (P.realization.paths p.1 round).vertex (p.2.1.val+1) p.2.2)

theorem PaletteSpecialFactorWitness.factor_adj_iff_arc
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (P : PaletteSpecialFactorWitness I) (round : Fin s) (x y : V) :
    (specialFactorDigraph (fun c => P.realization.paths c round)).Adj x y ↔
      ∃ p, P.arc round p = (x,y) := by
  constructor
  · rintro ⟨⟨c,i⟩,j,hx,hy⟩
    exact ⟨(c,i,j),Prod.ext hx hy⟩
  · rintro ⟨⟨c,i,j⟩,hEq⟩
    exact ⟨(c,i),j,congrArg Prod.fst hEq,congrArg Prod.snd hEq⟩

/-- Within each factor the transition and path labels are recovered
from the source vertex. This certifies its decomposition into
special path systems indexed by the refinement class and interval. -/
theorem PaletteSpecialFactorWitness.arc_source_injective
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (P : PaletteSpecialFactorWitness I) (round : Fin s) :
    Function.Injective (fun p => (P.arc round p).1) := by
  intro p q he
  have hPos : 0 < 2*ℓ := by have := I.hℓ; omega
  obtain ⟨hSub, _, _, _, hSources, _⟩ := canonicalSpecial_interval_geometry I.hf hPos I.hCycle
    I.clusters core I.cluster_disjoint I.cluster_in_core I.cluster_cover
  have hP := (P.realization.paths p.1 round).part p.2.1.val (Nat.zero_le _) p.2.1.isLt.le p.2.2
  have hQ := (P.realization.paths q.1 round).part q.2.1.val (Nat.zero_le _) q.2.1.isLt.le q.2.2
  change (P.realization.paths p.1 round).vertex p.2.1.val p.2.2 =
    (P.realization.paths q.1 round).vertex q.2.1.val q.2.2 at he
  have hx := hSub p.1 p.2.1.val p.2.1.isLt.le hP
  obtain ⟨r, _, hr⟩ := hSources _ hx
  have h1 : (p.1,p.2.1) = r := hr _ hP
  have h2 : (q.1,q.2.1) = r := hr _ (he.symm ▸ hQ)
  have hPair := h1.trans h2.symm
  rcases p with ⟨c,i,j⟩
  rcases q with ⟨c',i',j'⟩
  change (c,i) = (c',i') at hPair
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hPair
  have hj := (P.realization.paths c round).injective i.val (Nat.zero_le _) i.isLt.le he
  change j = j' at hj
  subst j'
  rfl

end OverfullWork.ChenShan
