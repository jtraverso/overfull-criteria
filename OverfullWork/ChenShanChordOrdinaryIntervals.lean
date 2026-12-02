module

public import OverfullWork.ChenShanResidualSpecialFactors
public import OverfullWork.KuhnOsthusExceptionalFactorSequence
public import OverfullWork.KuhnOsthusOrderedPathCover
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.DirectedRobustExpansion

open Finset InducedDigraphSampling
open scoped Classical

/-- Keep an ordered interval on its retained vertex set. -/
noncomputable def OrderedClusterPaths.induceOnCore {V J : Type*}
    {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (S : Finset V)
    (hS : ∀ i ≤ n, A i ⊆ S) :
    OrderedClusterPaths (induced G S) (fun i => (A i).subtype (· ∈ S)) J 0 n := by
  let p (i : ℕ) (j : J) : S :=
    ⟨P.vertex (min i n) j,hS _ (min_le_right _ _) (P.part _ (Nat.zero_le _) (min_le_right _ _) j)⟩
  have hp (i : ℕ) (hi : i ≤ n) (j : J) : (p i j).val = P.vertex i j := by
    dsimp [p]
    rw [min_eq_left hi]
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i _ hi j
    exact mem_subtype.mpr ((hp i hi j).symm ▸ P.part i (Nat.zero_le _) hi j)
  · intro i _ hi x y hxy
    apply P.injective i (Nat.zero_le _) hi
    have h := congrArg Subtype.val hxy
    rwa [hp i hi x,hp i hi y] at h
  · intro i _ hi v hv
    obtain ⟨j,hj⟩ := P.covers i (Nat.zero_le _) hi v.val (mem_subtype.mp hv)
    exact ⟨j,Subtype.ext ((hp i hi j).trans hj)⟩
  · intro i _ hi j
    change G.Adj (p i j).val (p (i+1) j).val
    rw [hp i hi.le j,hp (i+1) hi j]
    exact P.edge i (Nat.zero_le _) hi j

theorem OrderedClusterPaths.induceOnCore_unionPaths {V J : Type*}
    {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (S : Finset V)
    (hS : ∀ i ≤ n, A i ⊆ S) :
    (P.induceOnCore S hS).unionPaths = induced P.unionPaths S := by
  ext x y
  change (P.induceOnCore S hS).unionPaths.Adj x y ↔ P.unionPaths.Adj x.val y.val
  unfold OrderedClusterPaths.unionPaths
  rw [Digraph.iSup_adj,Digraph.iSup_adj]
  constructor
  · rintro ⟨j,i,hi,ht,hx,hy⟩
    refine ⟨j,i,hi,ht,?_,?_⟩
    · have he := congrArg Subtype.val hx
      simpa only [OrderedClusterPaths.induceOnCore,min_eq_left ht.le] using he
    · have he := congrArg Subtype.val hy
      simpa only [OrderedClusterPaths.induceOnCore,min_eq_left (Nat.succ_le_of_lt ht)] using he
  · rintro ⟨j,i,hi,ht,hx,hy⟩
    refine ⟨j,i,hi,ht,Subtype.ext ?_,Subtype.ext ?_⟩
    · simpa only [OrderedClusterPaths.induceOnCore,min_eq_left ht.le] using hx
    · simpa only [OrderedClusterPaths.induceOnCore,min_eq_left (Nat.succ_le_of_lt ht)] using hy

/-- A layered path system of genuine arcs is an original interval in
Kühn–Osthus coordinates with an empty exceptional set. -/
theorem OrderedClusterPaths.exists_ordinary_original_interval
    {V J : Type*} [Fintype V] {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j)) :
    ∃ O : OriginalInterval G ∅ (clusterIntervalVertices A 0 n) (A 0) (A n),
      O.digraph = P.unionPaths := by
  obtain ⟨Q,hQ,_⟩ := P.exists_interval_path_cover (Nat.zero_le _)
    (fun i j _ hi _ hj hij => hDis i j hi hj hij)
  have hEmpty (z : (∅ : Finset V)) : False := Finset.notMem_empty z.val z.prop
  let endpoint : Bool × (∅ : Finset V) → V := fun z => (hEmpty z.2).elim
  refine ⟨{
    digraph := Q.digraph
    le := Q.digraph_le
    path_system := Q.is_path_system
    cover := by simp [CoversExceptional]
    no_internal := fun _ hx => (Finset.notMem_empty _ hx).elim
    slots := fun v _ => Q.slots v
    exceptional_inside := ?_
    exceptional_matching := ?_
    projection := ⟨G,Q,endpoint,fun x _ _ => (hEmpty x.2).elim,
      fun x => (hEmpty x.2).elim,fun z => (hEmpty z).elim,?_⟩ },hQ⟩
  · intro v _ h
    rcases h with ⟨w,hw⟩ | ⟨w,hw⟩ <;> exact (by simpa using hw.2 : False).elim
  · intro _ _ _ _ h
    exact (by simpa using h.2 : False).elim
  · intro x y
    constructor
    · exact fun h => Or.inl ⟨h,fun ⟨z,_⟩ => hEmpty z⟩
    · rintro (h | ⟨z,_⟩ | ⟨z,_⟩)
      · exact h.1
      · exact (hEmpty z).elim
      · exact (hEmpty z).elim

end OverfullWork.DirectedRobustExpansion

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion InducedDigraphSampling
open scoped Classical

/-- Read the actual auxiliary factors in the half-open coordinates
of the chord proof. The terminal cluster is the next initial cluster,
and every marked interval retains precisely its original arcs. -/
theorem PaletteSpecialFactorReplacement.exists_ordinary_intervals
    {V : Type*} [Fintype V] {h f ℓ s n : ℕ}
    {core A B : Finset V} {D G H : Digraph V}
    {I : PaletteSpecialFactorInput h f ℓ s n core A B D G}
    {original : PaletteSpecialFactorWitness I} (P : PaletteSpecialFactorReplacement original H) :
    let hℓ : 0 < 2*ℓ := by have := I.hℓ; omega
    let C c := (I.clusters c).subtype (· ∈ core)
    let U (c : Fin h × Fin f) := @Finset.biUnion (Fin (2*ℓ)) ↥core (Classical.decEq _) univ
      (fun i => C (c.1,intervalPosition c.2 i))
    let S (c : Fin h × Fin f) := C (c.1,intervalPosition c.2 ⟨0,hℓ⟩)
    let next (c : Fin h × Fin f) := (c.1,finRotate f c.2)
    let A (c : Fin h × Fin f) :=
      @Union.union _ (@Finset.instUnion ↥core (Classical.decEq _)) (U c) (S (next c))
    ∃ O : ∀ (_i : Fin s) c, OriginalInterval (induced H core) ∅
        (A c) (S c) (S (next c)),
      (∀ i c, (O i c).digraph = induced (P.paths c i).unionPaths core) ∧
      (∀ i, (⨆ c, (O i c).digraph) = induced (specialFactorDigraph (fun c => P.paths c i)) core) ∧
      Pairwise (fun i j => Disjoint (⨆ c, (O i c).digraph) (⨆ c, (O j c).digraph)) ∧
      (⨆ i, ⨆ c, (O i c).digraph) = induced P.arcUnion core := by
  intro hℓ C U S next A
  letI : DecidableEq ↥core := Classical.decEq _
  let L (c : Fin h × Fin f) (i : ℕ) := (I.interval c i).subtype (· ∈ core)
  have hAt (c : Fin h × Fin f) (j : Fin (2*ℓ)) :
      L c j.val = C (c.1,intervalPosition c.2 j) := by
    unfold L C PaletteSpecialFactorInput.interval canonicalSpecialCluster
    rw [canonicalSpecialPosition_of_lt]
    rfl
  have hStart (c : Fin h × Fin f) : L c 0 = S c := hAt c ⟨0,hℓ⟩
  have hEnd (c : Fin h × Fin f) : L c (2*ℓ) = S (next c) := by
    unfold L PaletteSpecialFactorInput.interval canonicalSpecialCluster
    rw [canonicalSpecialPosition_terminal]
    exact hStart (next c)
  have hSet (c : Fin h × Fin f) : clusterIntervalVertices (L c) 0 (2*ℓ) =
      U c ∪ S (next c) := by
    ext x
    rw [mem_clusterIntervalVertices,mem_union]
    change (∃ j, 0 ≤ j ∧ j ≤ 2*ℓ ∧ x ∈ L c j) ↔
      x ∈ U c ∨ x ∈ S (next c)
    constructor
    · rintro ⟨j,_,hj,hx⟩
      rcases lt_or_eq_of_le hj with hj' | rfl
      · exact Or.inl (mem_biUnion.mpr ⟨⟨j,hj'⟩,mem_univ _,hAt c ⟨j,hj'⟩ ▸ hx⟩)
      · exact Or.inr (hEnd c ▸ hx)
    · rintro (hx | hx)
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        exact ⟨i.val,Nat.zero_le _,i.isLt.le,(hAt c i).symm ▸ hi⟩
      · exact ⟨2*ℓ,Nat.zero_le _,le_rfl,(hEnd c).symm ▸ hx⟩
  obtain ⟨hCore,hDis,_,_,_,_⟩ := canonicalSpecial_interval_geometry I.hf hℓ I.hCycle I.clusters
    core I.cluster_disjoint I.cluster_in_core I.cluster_cover
  have hDis' (c : Fin h × Fin f) (i j : ℕ) (hi : i ≤ 2*ℓ) (hj : j ≤ 2*ℓ) (hne : i ≠ j) :
      Disjoint (L c i) (L c j) := by
    exact disjoint_left.mpr fun v hv hw => disjoint_left.mp (hDis c i j hi hj hne)
      (mem_subtype.mp hv) (mem_subtype.mp hw)
  let Q (i : Fin s) (c : Fin h × Fin f) := (P.paths c i).induceOnCore core (hCore c)
  have hOne (i : Fin s) (c : Fin h × Fin f) :=
    (Q i c).exists_ordinary_original_interval (hDis' c)
  choose O₀ hO₀ using hOne
  let O (i : Fin s) (c : Fin h × Fin f) := (O₀ i c).castSets (hSet c) (hStart c) (hEnd c)
  have hO (i c) : (O i c).digraph = induced (P.paths c i).unionPaths core := by
    change ((O₀ i c).castSets (hSet c) (hStart c) (hEnd c)).digraph =
      induced (P.paths c i).unionPaths core
    rw [OriginalInterval.castSets_digraph,hO₀]
    exact (P.paths c i).induceOnCore_unionPaths core (hCore c)
  have hFactor (i : Fin s) : (⨆ c, (O i c).digraph) =
      induced (specialFactorDigraph (fun c => P.paths c i)) core := by
    ext x y
    rw [Digraph.iSup_adj]
    constructor
    · rintro ⟨c,hc⟩
      rw [hO] at hc
      change (P.paths c i).unionPaths.Adj x.val y.val at hc
      obtain ⟨j,k,_,hk,hx,hy⟩ := Digraph.iSup_adj.mp hc
      exact ⟨(c,⟨k,hk⟩),j,hx.symm,hy.symm⟩
    · rintro ⟨⟨c,k⟩,j,hx,hy⟩
      refine ⟨c,?_⟩
      rw [hO]
      exact Digraph.iSup_adj.mpr ⟨j,k.val,Nat.zero_le _,k.isLt,hx.symm,hy.symm⟩
  refine ⟨O,hO,hFactor,?_,?_⟩
  · intro i j hij
    rw [hFactor,hFactor]
    exact disjoint_iff_inf_le.mpr (fun _ _ h => disjoint_iff_inf_le.mp (P.disjoint hij) h)
  · simp_rw [hFactor]
    ext x y
    change (⨆ i, induced (specialFactorDigraph (fun c => P.paths c i)) core).Adj x y ↔
      (⨆ i, specialFactorDigraph (fun c => P.paths c i)).Adj x.val y.val
    simp only [Digraph.iSup_adj]
    rfl

end OverfullWork.ChenShan
