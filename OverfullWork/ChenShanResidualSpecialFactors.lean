module

public import OverfullWork.ChenShanPaletteSpecialFactors
public import OverfullWork.ChenShanEquivalentSpecialIntervalPack
public import OverfullWork.ChenShanReserveHalfSplit
public import OverfullWork.DirectedConfigurationDegrees
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedSpanningConfiguration
open scoped Classical

universe u

/-- Uniform fraction available for both removed arcs and replacement rounds. -/
noncomputable def paletteReplacementFraction (d : ℝ) : ℝ := ((d/2)^15/112/8)^2/8

theorem paletteReplacementFraction_pos {d : ℝ} (hd : 0 < d) :
    0 < paletteReplacementFraction d := by
  unfold paletteReplacementFraction
  positivity

private theorem residual_factor_parameters (d : ℝ) (hd : 0 < d) (hdOne : d ≤ 1) :
    let γ := paletteReplacementFraction d
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ 0 < γ ∧ ∃ N : ℕ,
      ∀ m k rounds : ℕ, N ≤ m → (k:ℝ) ≤ γ*m → (rounds:ℝ) ≤ γ*m →
        ∃ ζ η μ a : ℝ, ∃ cut : ℕ,
          0 < ζ ∧ ζ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ μ ∧ 0 ≤ a ∧ 2*η < d ∧
          2*(ε₀+a) ≤ ζ ∧ (k:ℝ) ≤ a*((m:ℝ)*ζ) ∧
          2*(ζ+μ) ≤ η ∧ (rounds:ℝ) ≤ μ*((m:ℝ)*η) ∧
          0 < cut ∧ (m:ℝ)*η ≤ cut ∧
          28*((cut:ℝ)+1) < (d-2*η)^14*((d-η)*(m:ℝ)) := by
  let b := (d/2)^15
  let η := b/112
  let ζ := η/8
  let γ := paletteReplacementFraction d
  have hb : 0 < b := by dsimp [b]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hγ : 0 < γ := paletteReplacementFraction_pos hd
  have hbd : b ≤ d/2 := by
    dsimp only [b]
    exact pow_le_of_le_one (by positivity) (by linarith only [hdOne]) (by norm_num)
  have hηd : 4*η ≤ d := by dsimp [η]; linarith only [hbd,hd]
  have hηOne : η ≤ 1 := by linarith only [hηd,hdOne]
  have hζη : ζ ≤ η := by dsimp [ζ]; linarith only [hη]
  obtain ⟨N,hN⟩ := exists_nat_ge (112/b)
  refine ⟨ζ/8,by positivity,hγ,max N 1,?_⟩
  intro m k rounds hm hk hRounds
  have hmPos : 0 < m := (le_max_right N 1).trans hm
  have hmReal : (0:ℝ) < m := by exact_mod_cast hmPos
  have hOrder : 112/b ≤ (m:ℝ) := hN.trans (by exact_mod_cast (le_max_left N 1).trans hm)
  have hLarge : 112 ≤ b*(m:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hOrder
  let cut := ⌈(m:ℝ)*η⌉₊
  have hCut : (m:ℝ)*η ≤ (cut:ℝ) := Nat.le_ceil _
  have hCutPos : 0 < cut := by
    by_contra! h
    have he : cut = 0 := Nat.eq_zero_of_le_zero h
    rw [he,Nat.cast_zero] at hCut
    exact (not_lt_of_ge hCut) (mul_pos hmReal hη)
  have hCeil : (cut:ℝ) < (m:ℝ)*η+1 := Nat.ceil_lt_add_one (by positivity)
  have hTail : b*(m:ℝ) ≤ (d-2*η)^14*((d-η)*(m:ℝ)) := by
    have hPow : (d/2)^14 ≤ (d-2*η)^14 := by gcongr <;> linarith only [hd,hηd]
    have hLinear : d/2 ≤ d-η := by linarith only [hηd,hd]
    calc
      b*(m:ℝ) = (d/2)^14*((d/2)*(m:ℝ)) := by dsimp [b]; ring
      _ ≤ _ := by gcongr
  have hCost : (rounds:ℝ) ≤ (η/8)*((m:ℝ)*η) := by
    apply hRounds.trans
    have he : ζ^2 ≤ η^2 := by gcongr
    change ζ^2/8*(m:ℝ) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right he hmReal.le]
  refine ⟨ζ,η,η/8,ζ/8,cut,hζ,hζη.trans hηOne,hη,hηOne,by positivity,by positivity,
    by linarith only [hηd,hd],by linarith only [hζ],?_,?_,hCost,hCutPos,hCut,?_⟩
  · convert hk using 1
    change (ζ/8)*((m:ℝ)*ζ) = ζ^2/8*m
    ring
  · dsimp [ζ]
    linarith only [hη]
  · apply lt_of_lt_of_le _ hTail
    have h : 112*η = b := by dsimp [η]; ring
    nlinarith only [hCeil,hLarge,mul_left_comm (28:ℝ) (m:ℝ) η,
      mul_le_mul_of_nonneg_right h.le hmReal.le]

/-- A replacement of a palette witness in a graph of genuine arcs.
Round and interval labels still refer to the original paths. -/
structure PaletteSpecialFactorReplacement {V : Type*} [Fintype V] [DecidableEq V]
    {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (original : PaletteSpecialFactorWitness I) (H : Digraph V) where
  paths : ∀ c : Fin h × Fin f, Fin s → OrderedClusterPaths H (I.interval c) (Fin n) 0 (2*ℓ)
  ends : ∀ c i j, (paths c i).vertex 0 j = (original.realization.paths c i).vertex 0 j ∧
    (paths c i).vertex (2*ℓ) j = (original.realization.paths c i).vertex (2*ℓ) j
  disjoint : Pairwise (fun i j => Disjoint (specialFactorDigraph (fun c => paths c i))
    (specialFactorDigraph (fun c => paths c j)))
  regular : ∀ i v, v ∈ core →
    (∃! w, (specialFactorDigraph (fun c => paths c i)).Adj v w) ∧
    (∃! w, (specialFactorDigraph (fun c => paths c i)).Adj w v)

theorem PaletteSpecialFactorReplacement.factor_le {V : Type*} [Fintype V] [DecidableEq V]
    {h f ℓ s n : ℕ} {core A B : Finset V} {D G H : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H)
    (i : Fin s) : specialFactorDigraph (fun c => P.paths c i) ≤ H := by
  rintro _ _ ⟨p,j,rfl,rfl⟩
  exact (P.paths p.1 i).edge p.2.val (Nat.zero_le _) p.2.isLt j

/-- The union of the genuine-arc replacements is a subdigraph of the
same reserve used by their construction. -/
def PaletteSpecialFactorReplacement.arcUnion {V : Type*} [Fintype V] [DecidableEq V]
    {h f ℓ s n : ℕ} {core A B : Finset V} {D G H : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H) :
    Digraph V :=
  ⨆ i, specialFactorDigraph (fun c => P.paths c i)

theorem PaletteSpecialFactorReplacement.arcUnion_le {V : Type*} [Fintype V] [DecidableEq V]
    {h f ℓ s n : ℕ} {core A B : Finset V} {D G H : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H) :
    P.arcUnion ≤ H :=
  iSup_le P.factor_le

/-- The initial special pack to be removed before constructing the
chord absorber has semidegree exactly the number of rounds on the
retained core and zero elsewhere. -/
theorem PaletteSpecialFactorReplacement.arcUnion_semidegrees
    {V : Type*} [Fintype V] [DecidableEq V]
    {h f ℓ s n : ℕ} {core A B : Finset V} {D G H : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H)
    (v : V) :
    inDegree P.arcUnion v = (if v ∈ core then s else 0) ∧
      outDegree P.arcUnion v = (if v ∈ core then s else 0) := by
  have hSupport (i : Fin s) {x y : V} (ha : (specialFactorDigraph (fun c => P.paths c i)).Adj x y) :
      x ∈ core ∧ y ∈ core := by
    obtain ⟨p,j,rfl,rfl⟩ := ha
    exact ⟨I.cluster_in_core _ ((P.paths p.1 i).part _ (Nat.zero_le _) p.2.isLt.le j),
      I.cluster_in_core _ ((P.paths p.1 i).part _ (Nat.zero_le _) p.2.isLt j)⟩
  have hOne (u : V → Prop) (hU : ∃! w, u w)
      (hPred : (fun w => w ∈ ((univ : Finset V).filter u)) = u) :
      ((univ : Finset V).filter u).card = 1 := by
    exact card_eq_one_iff_existsUnique.mpr (by rw [hPred]; exact hU)
  rw [PaletteSpecialFactorReplacement.arcUnion,inDegree_iSup_of_disjoint _ P.disjoint,
    outDegree_iSup_of_disjoint _ P.disjoint]
  by_cases hv : v ∈ core
  · have hi (i : Fin s) : inDegree (specialFactorDigraph (fun c => P.paths c i)) v = 1 := by
      apply hOne _ (P.regular i v hv).2
      funext w
      simp
    have ho (i : Fin s) : outDegree (specialFactorDigraph (fun c => P.paths c i)) v = 1 := by
      apply hOne _ (P.regular i v hv).1
      funext w
      simp
    simp [hi,ho,hv]
  · have hi (i : Fin s) : inDegree (specialFactorDigraph (fun c => P.paths c i)) v = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun w hw => hv (hSupport i (mem_filter.mp hw).2).2
    have ho (i : Fin s) : outDegree (specialFactorDigraph (fun c => P.paths c i)) v = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun w hw => hv (hSupport i (mem_filter.mp hw).2).1
    simp [hi,ho,hv]

/-- After subtracting a bounded-degree digraph from a reserve, pack
equivalent systems for a whole selected palette. Only the consecutive
pairs and the stated deletion and round budgets are used. -/
theorem PaletteSpecialFactorWitness.exists_replacement_after_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    {h f ℓ s n : ℕ} {core A B : Finset V} {D G : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    (original : PaletteSpecialFactorWitness I) (reserve removed : Digraph V)
    (d ε₀ ζ η μ a : ℝ) (k cut : ℕ)
    (hLoss : ∀ v, inDegree removed v ≤ k ∧ outDegree removed v ≤ k)
    (hPairs : ∀ j i, IsLowerSuperregularPair reserve ε₀ d
      (I.clusters (j,i)) (I.clusters (j,finRotate _ i)))
    (hζ : 0 < ζ) (hζOne : ζ ≤ 1) (hη : 0 < η) (hηOne : η ≤ 1) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hGap : 2*η < d) (hdOne : d ≤ 1)
    (hTolFirst : 2*(ε₀+a) ≤ ζ) (hDel : (k:ℝ) ≤ a*((n:ℝ)*ζ))
    (hTol : 2*(ζ+μ) ≤ η) (hLoad : (s:ℝ) ≤ μ*((n:ℝ)*η))
    (hCut : 0 < cut) (hCutSize : (n:ℝ)*η ≤ cut)
    (hBudget : 28*((cut:ℝ)+1) < (d-2*η)^14*((d-η)*(n:ℝ))) :
    Nonempty (PaletteSpecialFactorReplacement original (reserve \ removed)) := by
  have ht : 3 ≤ 2*ℓ := by have := I.hℓ; omega
  have hSize (c : Fin h × Fin f) (i : ℕ) : (I.interval c i).card = n := I.cluster_size _
  have hResidual (c : Fin h × Fin f) (i : ℕ) (_hi : i < 2*ℓ) :
      IsLowerSuperregularPair (reserve \ removed) ζ d (I.interval c i) (I.interval c (i+1)) := by
    have hUp : IsLowerSuperregularPair reserve ε₀ d (I.interval c i) (I.interval c (i+1)) := by
      unfold PaletteSpecialFactorInput.interval canonicalSpecialCluster
      rw [canonicalSpecialPosition_succ]
      exact hPairs _ _
    exact superregular_after_external_arc_deletion k hLoss _ _
      (card_pos.mp ((hSize c i).symm ▸ I.hn))
      (card_pos.mp ((hSize c (i+1)).symm ▸ I.hn))
      n (hSize c i) (hSize c (i+1)) ε₀ ζ d a hζ hζOne ha (by linarith only [hη,hGap])
      hTolFirst hDel hUp
  obtain ⟨P,hEnds,hDis,hReg⟩ := exists_equivalent_canonical_special_factors
    I.hf ht I.hCycle I.clusters core (reserve \ removed) n s cut I.hn
    I.cluster_disjoint I.cluster_in_core I.cluster_cover I.cluster_size
    ζ η d μ hη hηOne hμ hGap hdOne hTol hLoad hCut hCutSize hBudget
    (fun c i => (original.realization.paths c i).orderAt 0 le_rfl (Nat.zero_le _))
    (fun c i => (original.realization.paths c i).orderAt (2*ℓ) (Nat.zero_le _) le_rfl)
    hResidual
  exact ⟨⟨P,hEnds,hDis,fun i => (hReg i).2⟩⟩

/-- One choice of error tolerance, deletion fraction and cluster
cutoff works for all palette inputs at a fixed density floor. -/
theorem exists_uniform_palette_replacement_after_deletion (d : ℝ) (hd : 0 < d) (hdOne : d ≤ 1) :
    let γ := paletteReplacementFraction d
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ 0 < γ ∧ ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {h f ℓ s n : ℕ}
        {core A B : Finset V} {D G : Digraph V}
        {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
        (original : PaletteSpecialFactorWitness I) (reserve removed : Digraph V)
        (ε : ℝ) (k : ℕ),
        ε ≤ ε₀ → N ≤ n → (k:ℝ) ≤ γ*n → (s:ℝ) ≤ γ*n →
        (∀ v, inDegree removed v ≤ k ∧ outDegree removed v ≤ k) →
        (∀ j i, IsLowerSuperregularPair reserve ε d
          (I.clusters (j,i)) (I.clusters (j,finRotate _ i))) →
        Nonempty (PaletteSpecialFactorReplacement original (reserve \ removed)) := by
  obtain ⟨ε₀,hε₀,hγ,N,hN⟩ := residual_factor_parameters d hd hdOne
  refine ⟨ε₀,hε₀,hγ,N,?_⟩
  intro V _ _ h f ℓ s n core A B D G I original reserve removed ε k hε hn hk hs hLoss hPairs
  obtain ⟨ζ,η,μ,a,cut,hζ,hζOne,hη,hηOne,hμ,ha,hGap,hTol₀,hDel,hTol,hLoad,hCut,hCutSize,hBudget⟩ :=
    hN n k s hn hk hs
  exact original.exists_replacement_after_deletion reserve removed d ε ζ η μ a k cut
    hLoss hPairs hζ hζOne hη hηOne hμ ha hGap hdOne
    (by linarith only [hTol₀,hε]) hDel hTol hLoad hCut hCutSize hBudget

end OverfullWork.ChenShan
