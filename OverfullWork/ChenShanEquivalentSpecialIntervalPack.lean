module

public import OverfullWork.KuhnOsthusExceptionalFactorPacking
public import OverfullWork.KuhnOsthusCycleAbsorberRepairPair
public import OverfullWork.ChenShanCanonicalSpecialIntervals
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

/-- The interval replacement step of Granet's Lemma C.2. The packed
systems preserve the prescribed start-to-end bijection of every round. -/
theorem exists_equivalent_special_interval_pack
    {V J : Type*} [Fintype V]
    (G : Digraph V) (A : ℕ → Finset V) (n m rounds cut : ℕ)
    (hn : 3 ≤ n) (hm : 0 < m)
    (first : Fin rounds → J ≃ A 0) (last : Fin rounds → J ≃ A n)
    (ε η d μ : ℝ) (hη : 0 < η) (hηOne : η ≤ 1) (hμ : 0 ≤ μ)
    (hGap : 2*η < d) (hdOne : d ≤ 1) (hTol : 2*(ε+μ) ≤ η)
    (hLoad : (rounds:ℝ) ≤ μ*((m:ℝ)*η))
    (hCut : 0 < cut) (hCutSize : (m:ℝ)*η ≤ cut)
    (hBudget : 28*((cut:ℝ)+1) < (d-2*η)^14*((d-η)*(m:ℝ)))
    (hSize : ∀ i ≤ n, (A i).card = m)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hPairs : ∀ i < n, IsLowerSuperregularPair G ε d (A i) (A (i+1))) :
    ∃ P : Fin rounds → OrderedClusterPaths G A J 0 n,
      (∀ i j, (P i).vertex 0 j = (first i j).val ∧ (P i).vertex n j = (last i j).val) ∧
      Pairwise (fun i j => Disjoint (P i).unionPaths (P j).unionPaths) := by
  let IsFactor (t : ℕ) (F : Digraph V) : Prop :=
    ∀ ht : t < rounds, ∃ P : OrderedClusterPaths G A J 0 n,
      P.unionPaths = F ∧
      (∀ j, P.vertex 0 j = (first ⟨t,ht⟩ j).val ∧ P.vertex n j = (last ⟨t,ht⟩ j).val)
  have hPick : ∀ t < rounds, ∀ H : Digraph V, H ≤ G →
      (∀ v, inDegree H v ≤ t ∧ outDegree H v ≤ t) →
      ∃ F : Digraph V, F ≤ G \ H ∧ IsFactor t F ∧
        ∀ v, inDegree F v ≤ 1 ∧ outDegree F v ≤ 1 := by
    intro t ht H hH hDegree
    have hPairs' (i : ℕ) (hi : i < n) :
        IsLowerSuperregularPair (G \ H) η d (A i) (A (i+1)) :=
      IsLowerSuperregularPair.after_bounded_arc_deletion hH t hDegree _ _
        (card_pos.mp ((hSize i hi.le).symm ▸ hm))
        (card_pos.mp ((hSize (i+1) (by omega)).symm ▸ hm)) m
        (hSize i hi.le) (hSize (i+1) (by omega)) ε η d μ hη hηOne hμ
        (by linarith only [hGap,hη]) hTol
        ((by exact_mod_cast ht.le : (t:ℝ) ≤ rounds).trans hLoad) (hPairs i hi)
    obtain ⟨P,hFirst,hLast⟩ := exists_ordered_cluster_paths (G \ H) A 0 n m cut
      (by simpa using hn) (first ⟨t,ht⟩) (last ⟨t,ht⟩) η d hη.le hGap hdOne
      hCut hCutSize hBudget (fun i _ hi => hSize i hi)
      (fun i j _ hi _ hj hij => hDis i j hi hj hij) (fun i _ hi => hPairs' i hi)
    let Q : OrderedClusterPaths G A J 0 n :=
      { P with edge := fun i hi hn j => (P.edge i hi hn j).1 }
    have hUnion : Q.unionPaths = P.unionPaths := rfl
    refine ⟨P.unionPaths,P.unionPaths_le,fun _ => ⟨Q,hUnion,fun j => ⟨hFirst j,hLast j⟩⟩,?_⟩
    exact P.unionPaths_semidegrees (fun i j _ hi _ hj hij => hDis i j hi hj hij)
  obtain ⟨F,hF,hDisjoint,_⟩ := exists_disjoint_indexed_exceptional_factor_packing G
    (∅ : Finset V) rounds 1 1 IsFactor (by
      simpa only [Nat.mul_one,ite_self] using hPick)
  have hGet (i : Fin rounds) := (hF i).2 i.isLt
  choose P hP hEnds using hGet
  refine ⟨P,hEnds,?_⟩
  intro i j hij
  simpa only [← hP i, ← hP j] using hDisjoint hij

/-- Replace a family of spanning interval systems by arc-disjoint systems
in a different digraph on the same layers, preserving each path's endpoints. -/
theorem exists_special_interval_pack_replacing
    {V J : Type*} [Fintype V] (G H : Digraph V) (A : ℕ → Finset V)
    (n m rounds cut : ℕ) (hn : 3 ≤ n) (hm : 0 < m)
    (original : Fin rounds → OrderedClusterPaths H A J 0 n)
    (ε η d μ : ℝ) (hη : 0 < η) (hηOne : η ≤ 1) (hμ : 0 ≤ μ)
    (hGap : 2*η < d) (hdOne : d ≤ 1) (hTol : 2*(ε+μ) ≤ η)
    (hLoad : (rounds:ℝ) ≤ μ*((m:ℝ)*η))
    (hCut : 0 < cut) (hCutSize : (m:ℝ)*η ≤ cut)
    (hBudget : 28*((cut:ℝ)+1) < (d-2*η)^14*((d-η)*(m:ℝ)))
    (hSize : ∀ i ≤ n, (A i).card = m)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hPairs : ∀ i < n, IsLowerSuperregularPair G ε d (A i) (A (i+1))) :
    ∃ P : Fin rounds → OrderedClusterPaths G A J 0 n,
      (∀ i j, (P i).vertex 0 j = (original i).vertex 0 j ∧
        (P i).vertex n j = (original i).vertex n j) ∧
      Pairwise (fun i j => Disjoint (P i).unionPaths (P j).unionPaths) := by
  exact exists_equivalent_special_interval_pack G A n m rounds cut hn hm
    (fun i => (original i).orderAt 0 le_rfl (Nat.zero_le n))
    (fun i => (original i).orderAt n (Nat.zero_le n) le_rfl)
    ε η d μ hη hηOne hμ hGap hdOne hTol hLoad hCut hCutSize hBudget hSize hDis hPairs

/-- Assemble the replacements over the whole canonical partition. A boundary
cluster may be shared by two intervals, but each transition source belongs to
only one interval. Hence the unions are edge-disjoint spanning factors. -/
theorem exists_equivalent_canonical_special_factors
    {V J : Type*} [Fintype V] {h f t : ℕ} (hf : 2 ≤ f) (ht : 3 ≤ t)
    (hCycle : 3 ≤ f*t) (C : Fin h × Fin (f*t) → Finset V)
    (core : Finset V) (G : Digraph V) (m rounds cut : ℕ) (hm : 0 < m)
    (hC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hSub : ∀ i, C i ⊆ core) (hCover : ∀ v ∈ core, ∃ i, v ∈ C i)
    (hSize : ∀ i, (C i).card = m)
    (ε η d μ : ℝ) (hη : 0 < η) (hηOne : η ≤ 1) (hμ : 0 ≤ μ)
    (hGap : 2*η < d) (hdOne : d ≤ 1) (hTol : 2*(ε+μ) ≤ η)
    (hLoad : (rounds:ℝ) ≤ μ*((m:ℝ)*η))
    (hCut : 0 < cut) (hCutSize : (m:ℝ)*η ≤ cut)
    (hBudget : 28*((cut:ℝ)+1) < (d-2*η)^14*((d-η)*(m:ℝ))) :
    let A := canonicalSpecialCluster (by omega : 0 < f) (by omega : 0 < t) C
    ∀ (first : ∀ c, Fin rounds → J ≃ A c 0) (last : ∀ c, Fin rounds → J ≃ A c t),
      (∀ c i, i < t → IsLowerSuperregularPair G ε d (A c i) (A c (i+1))) →
      ∃ P : ∀ c, Fin rounds → OrderedClusterPaths G (A c) J 0 t,
        (∀ c i j, (P c i).vertex 0 j = (first c i j).val ∧
          (P c i).vertex t j = (last c i j).val) ∧
        Pairwise (fun i j => Disjoint (specialFactorDigraph (fun c => P c i))
          (specialFactorDigraph (fun c => P c j))) ∧
        ∀ i, (∀ x y, (specialFactorDigraph (fun c => P c i)).Adj x y → x ∈ core ∧ y ∈ core) ∧
          ∀ v ∈ core, (∃! w, (specialFactorDigraph (fun c => P c i)).Adj v w) ∧
            (∃! w, (specialFactorDigraph (fun c => P c i)).Adj w v) := by
  classical
  intro A first last hPairs
  obtain ⟨hCore, hDis, hStartsDis, _, hStarts, hEnds⟩ :=
    canonicalSpecial_interval_geometry hf (by omega : 0 < t) hCycle C core hC hSub hCover
  have hPack (c : Fin h × Fin f) := exists_equivalent_special_interval_pack
    G (A c) t m rounds cut ht hm (first c) (last c) ε η d μ hη hηOne hμ hGap hdOne
    hTol hLoad hCut hCutSize hBudget (fun _ _ => hSize _) (hDis c) (hPairs c)
  choose P hEnds' hDis' using hPack
  refine ⟨P, hEnds', ?_, fun i => specialFactorDigraph_regular_on_core
    (fun c => P c i) core hCore hStarts hEnds⟩
  intro i j hij
  apply disjoint_iff_inf_le.mpr
  rintro x y ⟨⟨p,k,hStart,hEnd⟩,⟨q,l,hStart',hEnd'⟩⟩
  have hp : x ∈ A p.1 p.2.val := hStart ▸ (P p.1 i).part _ (Nat.zero_le _) p.2.isLt.le k
  have hq : x ∈ A q.1 q.2.val := hStart' ▸ (P q.1 j).part _ (Nat.zero_le _) q.2.isLt.le l
  have he : p = q := by
    by_contra hn
    exact disjoint_left.mp (hStartsDis p q hn) hp hq
  subst q
  exact disjoint_iff_inf_le.mp (hDis' p.1 hij)
    (show ((P p.1 i).unionPaths ⊓ (P p.1 j).unionPaths).Adj x y from
      ⟨Digraph.iSup_adj.mpr ⟨k,p.2.val,Nat.zero_le _,p.2.isLt,hStart.symm,hEnd.symm⟩,
       Digraph.iSup_adj.mpr ⟨l,p.2.val,Nat.zero_le _,p.2.isLt,hStart'.symm,hEnd'.symm⟩⟩)

end OverfullWork.ChenShan
