module

public import OverfullWork.KuhnOsthusCycleAbsorberReserveMiddle
public import OverfullWork.RobustHamiltonDecomposition
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

private noncomputable def intervalCoordinates {V J : Type*}
    {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j)) :
    Fin (n+1) × J ≃ {v : V // ∃ i ≤ n, v ∈ A i} :=
  Equiv.ofBijective (fun ij => ⟨P.vertex ij.1.val ij.2,
    ⟨ij.1.val, Nat.lt_succ_iff.mp ij.1.isLt,
      P.part _ (Nat.zero_le _) (Nat.lt_succ_iff.mp ij.1.isLt) _⟩⟩) (by
    constructor
    · intro i j he
      obtain ⟨hPos,hLabel⟩ := P.unique_coordinates
        (fun a b _ ha _ hb hab => hDis a b ha hb hab)
        (Nat.zero_le _) (Nat.lt_succ_iff.mp i.1.isLt) (Nat.zero_le _)
        (Nat.lt_succ_iff.mp j.1.isLt) (congrArg Subtype.val he)
      exact Prod.ext (Fin.ext hPos) hLabel
    · rintro ⟨v,i,hi,hv⟩
      obtain ⟨j,hj⟩ := P.covers i (Nat.zero_le _) hi v hv
      exact ⟨(⟨i,Nat.lt_succ_of_le hi⟩,j),Subtype.ext hj⟩)

/-- A relabeling from one spanning interval system to another fixes
all vertices outside the interior layers if the endpoints agree pathwise. -/
theorem exists_interval_replacement_perm {V J : Type*}
    {G H : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (Q : OrderedClusterPaths H A J 0 n)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hEnds : ∀ j, P.vertex 0 j = Q.vertex 0 j ∧ P.vertex n j = Q.vertex n j) :
    ∃ e : Equiv.Perm V,
      (∀ i ≤ n, ∀ j, e (P.vertex i j) = Q.vertex i j) ∧
      ∀ v, (∀ i, 0 < i → i < n → v ∉ A i) → e v = v := by
  classical
  let p := intervalCoordinates P hDis
  let q := intervalCoordinates Q hDis
  let e := Equiv.Perm.extendDomain (p.symm.trans q) (Equiv.refl _)
  have hMap (i : ℕ) (hi : i ≤ n) (j : J) : e (P.vertex i j) = Q.vertex i j := by
    let ij : Fin (n+1) × J := (⟨i,Nat.lt_succ_of_le hi⟩,j)
    change Equiv.Perm.extendDomain (p.symm.trans q) (Equiv.refl _) (p ij).val = (q ij).val
    rw [Equiv.Perm.extendDomain_apply_subtype (p.symm.trans q) (Equiv.refl _) (p ij).prop]
    change (q (p.symm (p ij))).val = (q ij).val
    rw [Equiv.symm_apply_apply]
  refine ⟨e,hMap,?_⟩
  intro v hv
  by_cases hS : ∃ i ≤ n, v ∈ A i
  · obtain ⟨i,hi,hvi⟩ := hS
    obtain ⟨j,hj⟩ := P.covers i (Nat.zero_le _) hi v hvi
    have hBoundary : i = 0 ∨ i = n := by
      by_contra! hn
      exact hv i (Nat.pos_of_ne_zero hn.1) (lt_of_le_of_ne hi hn.2) hvi
    rw [←hj,hMap i hi j]
    rcases hBoundary with rfl | rfl
    · exact (hEnds j).1.symm
    · exact (hEnds j).2.symm
  · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hS

private theorem map_spanning_cycle {V : Type*}
    (e : Equiv.Perm V) {R S : V → V → Prop}
    (hMap : ∀ x y, R x y → S (e x) (e y)) (h : HasSpanningCycle R) :
    HasSpanningCycle S := by
  obtain ⟨T,z,hN,hAll,hHead,hCh⟩ := h
  refine ⟨T.map e,e z,hN.map e.injective,?_,?_,?_⟩
  · intro v
    exact List.mem_map.mpr ⟨e.symm v,hAll _,e.apply_symm_apply v⟩
  · rw [List.head?_map,hHead]
    rfl
  · rw [←List.map_singleton,←List.map_append]
    exact List.isChain_map_of_isChain e hMap hCh

/-- Replacing a whole interval system preserves the cycle digraph up to a
permutation, and fixes the endpoints of all complementary arcs. -/
theorem exists_interval_cycle_relabeling {V J : Type*}
    {G H : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (Q : OrderedClusterPaths H A J 0 n)
    (D : Digraph V)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hEnds : ∀ j, P.vertex 0 j = Q.vertex 0 j ∧ P.vertex n j = Q.vertex n j)
    (hConnect : ∀ x y, D.Adj x y → ∀ i, 0 < i → i < n → x ∉ A i ∧ y ∉ A i) :
    ∃ e : Equiv.Perm V,
      (∀ x y, D.Adj x y → e x = x ∧ e y = y) ∧
      (∀ i ≤ n, ∀ j, e (P.vertex i j) = Q.vertex i j) ∧
      ∀ x y, (D ⊔ P.unionPaths).Adj x y ↔ (D ⊔ Q.unionPaths).Adj (e x) (e y) := by
  obtain ⟨e,hMap,hFixed⟩ := exists_interval_replacement_perm P Q hDis hEnds
  have hConnectFixed (x y : V) (h : D.Adj x y) : e x = x ∧ e y = y :=
    ⟨hFixed x (fun i hi hj => (hConnect x y h i hi hj).1),
      hFixed y (fun i hi hj => (hConnect x y h i hi hj).2)⟩
  refine ⟨e,hConnectFixed,hMap,fun x y => ?_⟩
  change (D.Adj x y ∨ P.unionPaths.Adj x y) ↔ (D.Adj (e x) (e y) ∨ Q.unionPaths.Adj (e x) (e y))
  constructor
  · intro h
    rcases h with h | h
    · left
      rw [(hConnectFixed x y h).1,(hConnectFixed x y h).2]
      exact h
    · right
      obtain ⟨j,i,_,hi,rfl,rfl⟩ := Digraph.iSup_adj.mp h
      exact Digraph.iSup_adj.mpr ⟨j,i,Nat.zero_le _,hi,hMap i hi.le j,hMap (i+1) hi j⟩
  · intro h
    rcases h with h | h
    · left
      obtain ⟨hx,hy⟩ := hConnectFixed (e x) (e y) h
      rwa [e.injective hx,e.injective hy] at h
    · right
      obtain ⟨j,i,_,hi,hx,hy⟩ := Digraph.iSup_adj.mp h
      exact Digraph.iSup_adj.mpr ⟨j,i,Nat.zero_le _,hi,
        e.injective (hx.trans (hMap i hi.le j).symm),
        e.injective (hy.trans (hMap (i+1) hi j).symm)⟩

/-- Granet's Fact 6.6 for spanning systems on the same ordered interval. -/
theorem spanning_cycle_iff_replace_interval {V J : Type*}
    {G H : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (Q : OrderedClusterPaths H A J 0 n)
    (D : Digraph V)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hEnds : ∀ j, P.vertex 0 j = Q.vertex 0 j ∧ P.vertex n j = Q.vertex n j)
    (hConnect : ∀ x y, D.Adj x y → ∀ i, 0 < i → i < n → x ∉ A i ∧ y ∉ A i) :
    HasSpanningCycle (D ⊔ P.unionPaths).Adj ↔ HasSpanningCycle (D ⊔ Q.unionPaths).Adj := by
  obtain ⟨e,_,_,hAdj⟩ := exists_interval_cycle_relabeling P Q D hDis hEnds hConnect
  refine ⟨map_spanning_cycle e (fun x y => (hAdj x y).mp),map_spanning_cycle e.symm ?_⟩
  intro x y h
  apply (hAdj (e.symm x) (e.symm y)).mpr
  simpa only [Equiv.apply_symm_apply] using h

/-- In a directed cycle containing a complete interval system, the
complementary edges can only meet the boundary of the interval. -/
theorem interval_connectors_avoid_interior {V J : Type*}
    {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (D : Digraph V)
    (hDis : Disjoint D P.unionPaths)
    (hOut : ∀ {x y z}, (D ⊔ P.unionPaths).Adj x y → (D ⊔ P.unionPaths).Adj x z → y = z)
    (hIn : ∀ {x y z}, (D ⊔ P.unionPaths).Adj x z → (D ⊔ P.unionPaths).Adj y z → x = y) :
    ∀ x y, D.Adj x y → ∀ i, 0 < i → i < n → x ∉ A i ∧ y ∉ A i := by
  intro x y hxy i hi hn
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := P.covers i (Nat.zero_le _) hn.le x hx
    have hArc : P.unionPaths.Adj x (P.vertex (i+1) j) :=
      Digraph.iSup_adj.mpr ⟨j,i,Nat.zero_le _,hn,hj.symm,rfl⟩
    have he := hOut (Or.inl hxy) (Or.inr hArc)
    exact disjoint_iff_inf_le.mp hDis (show (D ⊓ P.unionPaths).Adj x y from
      ⟨hxy,he.symm ▸ hArc⟩)
  · intro hy
    obtain ⟨j,hj⟩ := P.covers i (Nat.zero_le _) hn.le y hy
    have hp : i-1+1 = i := by omega
    have hLast : y = P.vertex (i-1+1) j := by simpa only [hp] using hj.symm
    have hArc : P.unionPaths.Adj (P.vertex (i-1) j) y :=
      Digraph.iSup_adj.mpr ⟨j,i-1,Nat.zero_le _,by omega,rfl,hLast⟩
    have he := hIn (Or.inl hxy) (Or.inr hArc)
    exact disjoint_iff_inf_le.mp hDis (show (D ⊓ P.unionPaths).Adj x y from
      ⟨hxy,he.symm ▸ hArc⟩)

/-- Remove the arcs of the marked interval and install the paired
replacement. Every remaining arc keeps its identity. -/
theorem replace_interval_in_spanning_cycle {V J : Type*}
    {G H : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (Q : OrderedClusterPaths H A J 0 n)
    (C : Digraph V) (hn : 2 ≤ n)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hEnds : ∀ j, P.vertex 0 j = Q.vertex 0 j ∧ P.vertex n j = Q.vertex n j)
    (hSub : P.unionPaths ≤ C)
    (hOut : ∀ {x y z}, C.Adj x y → C.Adj x z → y = z)
    (hIn : ∀ {x y z}, C.Adj x z → C.Adj y z → x = y)
    (hC : HasSpanningCycle C.Adj) :
    let D := C \ P.unionPaths
    Disjoint D Q.unionPaths ∧
      HasSpanningCycle (D ⊔ Q.unionPaths).Adj ∧
      ∃ e : Equiv.Perm V, (∀ x y, D.Adj x y → e x = x ∧ e y = y) ∧
        ∀ x y, C.Adj x y ↔ (D ⊔ Q.unionPaths).Adj (e x) (e y) := by
  classical
  intro D
  have hOld : D ⊔ P.unionPaths = C := by
    ext x y
    change ((C.Adj x y ∧ ¬P.unionPaths.Adj x y) ∨ P.unionPaths.Adj x y) ↔ C.Adj x y
    exact ⟨fun h => h.elim And.left (fun hp => hSub hp),fun hc => by
      by_cases hp : P.unionPaths.Adj x y
      · exact Or.inr hp
      · exact Or.inl ⟨hc,hp⟩⟩
  have hDSep : Disjoint D P.unionPaths := by
    apply disjoint_iff_inf_le.mpr
    exact fun _ _ h => h.1.2 h.2
  have hCon := interval_connectors_avoid_interior P D hDSep
    (fun h₁ h₂ => hOut (hOld ▸ h₁) (hOld ▸ h₂))
    (fun h₁ h₂ => hIn (hOld ▸ h₁) (hOld ▸ h₂))
  refine ⟨?_,(spanning_cycle_iff_replace_interval P Q D hDis hEnds hCon).mp (hOld.symm ▸ hC),?_⟩
  · apply disjoint_iff_inf_le.mpr
    rintro x y ⟨hx,hy⟩
    obtain ⟨j,i,_,hi,rfl,rfl⟩ := Digraph.iSup_adj.mp hy
    by_cases hZero : i = 0
    · subst i
      exact (hCon _ _ hx 1 (by omega) (by omega)).2 (Q.part 1 (by omega) (by omega) j)
    · exact (hCon _ _ hx i (Nat.pos_of_ne_zero hZero) hi).1 (Q.part i (Nat.zero_le _) hi.le j)
  obtain ⟨e,hFixed,_,hAdj⟩ := exists_interval_cycle_relabeling P Q D hDis hEnds hCon
  exact ⟨e,hFixed,fun x y => (congrArg (fun F : Digraph V => F.Adj x y) hOld).symm.to_iff.trans (hAdj x y)⟩

end OverfullWork.ChenShan
