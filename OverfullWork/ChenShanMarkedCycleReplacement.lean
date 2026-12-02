module

public import OverfullWork.ChenShanSpecialCycleReplacement
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

/-- Digraph read from endpoints of distinct arc occurrences. -/
def occurrenceDigraph {V E : Type*} (ends : E → V × V) : Digraph V :=
  ⟨fun x y => ∃ e, ends e = (x,y)⟩

/-- An exact Hamilton cycle on labelled occurrences. Injectivity only
holds within a cycle. Several cycles may contain parallel copies. -/
structure IsOccurrenceHamiltonCycle {V E : Type*} (ends : E → V × V) : Prop where
  injective : Function.Injective ends
  spanning : HasSpanningCycle (occurrenceDigraph ends).Adj
  out_unique : ∀ {x y z}, (occurrenceDigraph ends).Adj x y →
    (occurrenceDigraph ends).Adj x z → y = z
  in_unique : ∀ {x y z}, (occurrenceDigraph ends).Adj x z →
    (occurrenceDigraph ends).Adj y z → x = y

private theorem IsOccurrenceHamiltonCycle.relabel {V E : Type*}
    {old new : E → V × V} (h : IsOccurrenceHamiltonCycle old)
    (e : Equiv.Perm V) (he : ∀ a, new a = Prod.map e e (old a)) :
    IsOccurrenceHamiltonCycle new := by
  have hAdj (x y : V) : (occurrenceDigraph old).Adj x y ↔
      (occurrenceDigraph new).Adj (e x) (e y) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,by rw [he,ha]; rfl⟩
    · rintro ⟨a,ha⟩
      rw [he] at ha
      exact ⟨a,Prod.ext (e.injective (congrArg Prod.fst ha))
          (e.injective (congrArg Prod.snd ha))⟩
  have hBack {x y : V} (hxy : (occurrenceDigraph new).Adj x y) :
      (occurrenceDigraph old).Adj (e.symm x) (e.symm y) :=
    (hAdj _ _).mpr (by simpa only [e.apply_symm_apply] using hxy)
  refine ⟨fun a b hab => h.injective (Prod.ext ?_ ?_),?_,
    fun h₁ h₂ => e.symm.injective (h.out_unique (hBack h₁) (hBack h₂)),
    fun h₁ h₂ => e.symm.injective (h.in_unique (hBack h₁) (hBack h₂))⟩
  · rw [he,he] at hab
    exact e.injective (congrArg Prod.fst hab)
  · rw [he,he] at hab
    exact e.injective (congrArg Prod.snd hab)
  obtain ⟨T,z,hN,hAll,hHead,hCh⟩ := h.spanning
  refine ⟨T.map e,e z,hN.map e.injective,?_,?_,?_⟩
  · intro v
    exact List.mem_map.mpr ⟨e.symm v,hAll _,e.apply_symm_apply v⟩
  · rw [List.head?_map,hHead]
    rfl
  · rw [←List.map_singleton,←List.map_append]
    exact List.isChain_map_of_isChain e (fun x y => (hAdj x y).mp) hCh

/-- In one marked cycle the arcs outside the special interval are
indexed separately from the arcs of the special paths. -/
def intervalOccurrenceEnds {V E J : Type*}
    {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (external : E → V × V) :
    E ⊕ (Fin n × J) → V × V :=
  Sum.elim external (fun ij => (P.vertex ij.1.val ij.2,P.vertex (ij.1.val+1) ij.2))

theorem occurrenceDigraph_intervalOccurrenceEnds {V E J : Type*}
    {G : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (external : E → V × V) :
    occurrenceDigraph (intervalOccurrenceEnds P external) =
      occurrenceDigraph external ⊔ P.unionPaths := by
  ext x y
  constructor
  · rintro ⟨a,ha⟩
    cases a with
    | inl a => exact Or.inl ⟨a,ha⟩
    | inr ij =>
      exact Or.inr (Digraph.iSup_adj.mpr ⟨ij.2,ij.1.val,Nat.zero_le _,ij.1.isLt,
        (congrArg Prod.fst ha).symm,(congrArg Prod.snd ha).symm⟩)
  · rintro (⟨a,ha⟩ | hp)
    · exact ⟨.inl a,ha⟩
    · obtain ⟨j,i,_,hi,hx,hy⟩ := Digraph.iSup_adj.mp hp
      exact ⟨.inr (⟨i,hi⟩,j),Prod.ext hx.symm hy.symm⟩

/-- Substitution of a marked system changes its internal arc endpoints
and keeps the same occurrence indices and every external occurrence. -/
theorem replace_interval_occurrence_cycle {V E J : Type*}
    {G H : Digraph V} {A : ℕ → Finset V} {n : ℕ}
    (P : OrderedClusterPaths G A J 0 n) (Q : OrderedClusterPaths H A J 0 n)
    (external : E → V × V)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hEnds : ∀ j, P.vertex 0 j = Q.vertex 0 j ∧ P.vertex n j = Q.vertex n j)
    (hC : IsOccurrenceHamiltonCycle (intervalOccurrenceEnds P external)) :
    IsOccurrenceHamiltonCycle (intervalOccurrenceEnds Q external) := by
  have hNot : Disjoint (occurrenceDigraph external) P.unionPaths := by
    apply disjoint_iff_inf_le.mpr
    rintro x y ⟨⟨a,ha⟩,hp⟩
    obtain ⟨j,i,_,hi,hx,hy⟩ := Digraph.iSup_adj.mp hp
    have hEq : intervalOccurrenceEnds P external (.inl a) =
        intervalOccurrenceEnds P external (.inr (⟨i,hi⟩,j)) :=
      ha.trans (Prod.ext hx.symm hy.symm).symm
    have he := hC.injective hEq
    cases he
  have hGraph := occurrenceDigraph_intervalOccurrenceEnds P external
  have hConnect := interval_connectors_avoid_interior P (occurrenceDigraph external) hNot
    (fun h₁ h₂ => hC.out_unique (hGraph.symm ▸ h₁) (hGraph.symm ▸ h₂))
    (fun h₁ h₂ => hC.in_unique (hGraph.symm ▸ h₁) (hGraph.symm ▸ h₂))
  obtain ⟨e,hFixed,hVertices,_⟩ :=
    exists_interval_cycle_relabeling P Q (occurrenceDigraph external) hDis hEnds hConnect
  apply hC.relabel e
  rintro (a | ⟨i,j⟩)
  · have hFix := hFixed (external a).1 (external a).2 ⟨a,Prod.ext rfl rfl⟩
    exact Prod.ext hFix.1.symm hFix.2.symm
  · exact Prod.ext (hVertices i.val i.isLt.le j).symm (hVertices (i.val+1) i.isLt j).symm

/-- Collect the cycles' local occurrence sets into the global sum of
the external occurrences and the marked path occurrences. -/
def intervalCycleOccurrencePartition {E S : Type*} (owner : E → S)
    (n : S → ℕ) (J : S → Type*) :
    (E ⊕ (Σ s, Fin (n s) × J s)) ≃
      (Σ s, {e : E // owner e = s} ⊕ (Fin (n s) × J s)) where
  toFun
    | .inl e => ⟨owner e,.inl ⟨e,rfl⟩⟩
    | .inr ⟨s,ij⟩ => ⟨s,.inr ij⟩
  invFun
    | ⟨_,.inl e⟩ => .inl e.val
    | ⟨s,.inr ij⟩ => .inr ⟨s,ij⟩
  left_inv := by rintro (e | ⟨s,ij⟩) <;> rfl
  right_inv := by
    rintro ⟨s,⟨e,rfl⟩ | ij⟩ <;> rfl

/-- Transfer a family of marked cycles. The fixed owner assignment and
the global occurrence partition are shared by the two decompositions. -/
theorem replace_marked_interval_cycle_family {V E S : Type*}
    (owner : E → S) (external : E → V × V)
    {n : S → ℕ} {J : S → Type*} {A : S → ℕ → Finset V} {G H : S → Digraph V}
    (P : ∀ s, OrderedClusterPaths (G s) (A s) (J s) 0 (n s))
    (Q : ∀ s, OrderedClusterPaths (H s) (A s) (J s) 0 (n s))
    (hDis : ∀ s i j, i ≤ n s → j ≤ n s → i ≠ j → Disjoint (A s i) (A s j))
    (hEnds : ∀ s j, (P s).vertex 0 j = (Q s).vertex 0 j ∧
      (P s).vertex (n s) j = (Q s).vertex (n s) j)
    (hC : ∀ s, IsOccurrenceHamiltonCycle (intervalOccurrenceEnds (P s)
      (fun e : {e : E // owner e = s} => external e.val))) :
    ∀ s, IsOccurrenceHamiltonCycle (intervalOccurrenceEnds (Q s)
      (fun e : {e : E // owner e = s} => external e.val)) :=
  fun s => replace_interval_occurrence_cycle (P s) (Q s) _ (hDis s) (hEnds s) (hC s)

/-- A bijection assigning nonempty systems to disjoint cycles
identifies the unique complete marked system in each cycle. -/
theorem unique_complete_mark_of_disjoint_cycles {V I J : Type*}
    (cycles : I → Digraph V) (marked : J → Digraph V) (owner : J ≃ I)
    (hDis : Pairwise (fun i j => Disjoint (cycles i) (cycles j)))
    (hNonempty : ∀ j, ∃ x y, (marked j).Adj x y)
    (hContains : ∀ j, marked j ≤ cycles (owner j)) :
    ∀ i, ∃! j, marked j ≤ cycles i := by
  intro i
  refine ⟨owner.symm i,?_,?_⟩
  · simpa only [owner.apply_symm_apply] using hContains (owner.symm i)
  · intro j hj
    apply owner.injective
    rw [owner.apply_symm_apply]
    by_contra hn
    obtain ⟨x,y,he⟩ := hNonempty j
    exact disjoint_iff_inf_le.mp (hDis hn) (show (cycles (owner j) ⊓ cycles i).Adj x y from
      ⟨hContains j he,hj he⟩)

end OverfullWork.ChenShan
