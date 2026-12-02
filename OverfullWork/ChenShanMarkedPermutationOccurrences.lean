module

public import OverfullWork.ChenShanCycleMatchingOccurrences

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion
open scoped Classical

variable {V J : Type*} {A : ℕ → Finset V} {G H : Digraph V} {n : ℕ}

/-- Index unmarked arc occurrences by their tails in the original
Hamilton cycle. The marked occurrences have their own lane indices. -/
abbrev UnmarkedSuccessors (P : OrderedClusterPaths G A J 0 n) (π : Equiv.Perm V) :=
  {v : V // ¬ P.unionPaths.Adj v (π v)}

/-- A Hamilton successor containing the marked interval gives an exact
occurrence cycle, with separate indices for unmarked and marked arcs. -/
theorem interval_occurrence_cycle_of_successor
    (P : OrderedClusterPaths G A J 0 n) (π : Equiv.Perm V)
    (hSpan : HasSpanningCycle (fun x y => π x = y))
    (hMark : P.unionPaths ≤ ⟨fun x y => π x = y⟩)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j)) :
    IsOccurrenceHamiltonCycle (intervalOccurrenceEnds P
      (fun v : UnmarkedSuccessors P π => (v.val,π v.val))) := by
  let ends := intervalOccurrenceEnds P (fun v : UnmarkedSuccessors P π => (v.val,π v.val))
  have hMarkArc (e : Fin n × J) :
      P.unionPaths.Adj (P.vertex e.1.val e.2) (P.vertex (e.1.val+1) e.2) :=
    Digraph.iSup_adj.mpr ⟨e.2,e.1.val,Nat.zero_le _,e.1.isLt,rfl,rfl⟩
  have hArc (e) : π (ends e).1 = (ends e).2 := by
    cases e with
    | inl u => rfl
    | inr a => exact hMark (hMarkArc a)
  have hEq : ∀ x y, (occurrenceDigraph ends).Adj x y ↔ π x = y := by
    intro x y
    constructor
    · rintro ⟨a,he⟩
      simpa only [he] using hArc a
    · rintro rfl
      by_cases h : P.unionPaths.Adj x (π x)
      · obtain ⟨j,i,_,hi,hx,hy⟩ := Digraph.iSup_adj.mp h
        exact ⟨.inr (⟨i,hi⟩,j),Prod.ext hx.symm hy.symm⟩
      · exact ⟨.inl ⟨x,h⟩,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a b hab
    change ends a = ends b at hab
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst hab))
      | inr y =>
        have hx : P.unionPaths.Adj (ends (.inl x)).1 (ends (.inl x)).2 := by
          rw [hab]
          exact hMarkArc y
        exact (x.property hx).elim
    | inr x =>
      cases b with
      | inl y =>
        have hy : P.unionPaths.Adj (ends (.inl y)).1 (ends (.inl y)).2 := by
          rw [← hab]
          exact hMarkArc x
        exact (y.property hy).elim
      | inr y =>
        have hx : P.vertex x.1.val x.2 ∈ A x.1.val :=
          P.part _ (Nat.zero_le _) x.1.isLt.le x.2
        have hy : P.vertex y.1.val y.2 ∈ A y.1.val :=
          P.part _ (Nat.zero_le _) y.1.isLt.le y.2
        have hTail : P.vertex x.1.val x.2 = P.vertex y.1.val y.2 := congrArg Prod.fst hab
        have hi : x.1.val = y.1.val := by
          by_contra hn
          exact disjoint_left.mp (hDis _ _ x.1.isLt.le y.1.isLt.le hn) hx (hTail.symm ▸ hy)
        have hj : x.2 = y.2 := P.injective _ (Nat.zero_le _) x.1.isLt.le
          (by simpa only [← hi] using hTail)
        exact congrArg Sum.inr (Prod.ext (Fin.ext hi) hj)
  · obtain ⟨C,z,hDistinct,hAll,hFirst,hChain⟩ := hSpan
    exact ⟨C,z,hDistinct,hAll,hFirst,List.IsChain.imp (fun x y h => (hEq x y).mpr h) hChain⟩
  · intro x y z hxy hxz
    exact ((hEq x y).mp hxy).symm.trans ((hEq x z).mp hxz)
  · intro x y z hxz hyz
    exact π.injective (((hEq x z).mp hxz).trans ((hEq y z).mp hyz).symm)

/-- Restore the original interval in a completed cycle and split its
occurrences into the two crossing matchings. Unmarked arc identities
are unchanged even if endpoints meet a restored auxiliary arc. -/
theorem restore_marked_interval_and_split
    (P : OrderedClusterPaths G A J 0 n) (Q : OrderedClusterPaths H A J 0 n) (π : Equiv.Perm V)
    (hSpan : HasSpanningCycle (fun x y => π x = y))
    (hMark : P.unionPaths ≤ ⟨fun x y => π x = y⟩)
    (hDis : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (A i) (A j))
    (hEnds : ∀ j, P.vertex 0 j = Q.vertex 0 j ∧ P.vertex n j = Q.vertex n j)
    (side : V → Bool)
    (hExternal : ∀ v : UnmarkedSuccessors P π, side (π v.val) = !side v.val)
    (hInternal : ∀ (i : Fin n) j, side (Q.vertex (i.val+1) j) = !side (Q.vertex i.val j)) :
    let ends := intervalOccurrenceEnds Q (fun v : UnmarkedSuccessors P π => (v.val,π v.val))
    ∀ b : Bool, ∀ v : V, ∃! e, side (ends e).1 = b ∧ ((ends e).1 = v ∨ (ends e).2 = v) := by
  intro ends
  have hOld := interval_occurrence_cycle_of_successor P π hSpan hMark hDis
  have hNew : IsOccurrenceHamiltonCycle ends :=
    replace_interval_occurrence_cycle P Q _ hDis hEnds hOld
  apply occurrence_hamilton_cycle_splits_crossing_matchings ends side hNew
  rintro (v | ⟨i,j⟩)
  · exact hExternal v
  · exact hInternal i j

/-- Replace all auxiliary occurrences of one restored crossing
matching using the matching of exterior copies for that phase.
The physical occurrences keep their original indices. -/
theorem replace_auxiliary_in_restored_matching {V W E L : Type*}
    (inc : V ↪ W) (ends : E → V × V) (aux : E → Prop) (replacement : L → W × W)
    (hPerfect : ∀ v, ∃! e, (ends e).1 = v ∨ (ends e).2 = v)
    (hCore : ∀ v,
      (∃ e : {e : E // aux e}, (ends e.val).1 = v ∨ (ends e.val).2 = v) ↔
        (∃ l, (replacement l).1 = inc v ∨ (replacement l).2 = inc v))
    (hUnique : ∀ v l l', ((replacement l).1 = v ∨ (replacement l).2 = v) →
      ((replacement l').1 = v ∨ (replacement l').2 = v) → l = l')
    (hOutside : ∀ v, (∀ x, inc x ≠ v) → ∃ l, (replacement l).1 = v ∨ (replacement l).2 = v) :
    let matched := Sum.elim (fun e : {e : E // ¬ aux e} => Prod.map inc inc (ends e.val)) replacement
    ∀ v, ∃! e, (matched e).1 = v ∨ (matched e).2 = v := by
  intro matched
  let e := (Equiv.sumComm {x : E // ¬ aux x} {x : E // aux x}).trans (Equiv.sumCompl aux)
  let physical (a : {x : E // ¬ aux x}) := ends a.val
  let virtual (a : {x : E // aux x}) := ends a.val
  have hSplit (a) : ends (e a) = Sum.elim physical virtual a := by
    cases a <;> rfl
  have hOld (v : V) : ∃! i : {x : E // ¬ aux x} ⊕ {x : E // aux x},
      (Sum.elim physical virtual i).1 = v ∨ (Sum.elim physical virtual i).2 = v := by
    obtain ⟨x,hx,hUnique⟩ := hPerfect v
    refine ⟨e.symm x,?_,?_⟩
    · change (Sum.elim physical virtual (e.symm x)).1 = v ∨
        (Sum.elim physical virtual (e.symm x)).2 = v
      rw [← hSplit,e.apply_symm_apply]
      exact hx
    · intro y hy
      apply e.injective
      rw [e.apply_symm_apply]
      change (Sum.elim physical virtual y).1 = v ∨ (Sum.elim physical virtual y).2 = v at hy
      rw [← hSplit] at hy
      exact hUnique (e y) hy
  exact replace_auxiliary_matching_occurrences inc physical virtual replacement hOld hCore hUnique hOutside

/-- The local unmarked occurrences enumerate exactly the arcs of the
global cycle union after the marked intervals have been removed. -/
noncomputable def unmarked_successors_equiv {t : ℕ} (cycles : Fin t → Equiv.Perm V)
    (marks : Fin t → Digraph V)
    (hMark : ∀ i, marks i ≤ ⟨fun x y => cycles i x = y⟩)
    (hSeparate : ∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v) :
    (Σ i, {x : V // ¬ (marks i).Adj x (cycles i x)}) ≃
      {e : V × V // (matchingUnion cycles \ ⨆ i, marks i).Adj e.1 e.2} := by
  let map (p : Σ i, {x : V // ¬ (marks i).Adj x (cycles i x)}) :
      {e : V × V // (matchingUnion cycles \ ⨆ i, marks i).Adj e.1 e.2} := by
    refine ⟨(p.2.val,cycles p.1 p.2.val),⟨⟨p.1,rfl⟩,?_⟩⟩
    intro h
    obtain ⟨j,hj⟩ := Digraph.iSup_adj.mp h
    have hEq : j = p.1 := by
      by_contra hn
      exact hSeparate j p.1 hn p.2.val (hMark j hj)
    exact p.2.property (hEq ▸ hj)
  apply Equiv.ofBijective map
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hTail : x.val = y.val := congrArg (fun e => e.val.1) he
    have hHead : cycles i x.val = cycles j y.val := congrArg (fun e => e.val.2) he
    have hEq : i = j := by
      by_contra hn
      exact hSeparate i j hn x.val (by simpa only [hTail] using hHead)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hTail)
  · rintro ⟨⟨x,y⟩,hc,hm⟩
    obtain ⟨i,hi⟩ := hc
    have hNot : ¬ (marks i).Adj x (cycles i x) := by
      rw [hi]
      exact fun h => hm (Digraph.iSup_adj.mpr ⟨i,h⟩)
    exact ⟨⟨i,⟨x,hNot⟩⟩,Subtype.ext (Prod.ext rfl hi)⟩

@[simp] theorem unmarked_successors_equiv_ends {t : ℕ} (cycles : Fin t → Equiv.Perm V)
    (marks : Fin t → Digraph V)
    (hMark : ∀ i, marks i ≤ ⟨fun x y => cycles i x = y⟩)
    (hSeparate : ∀ i j, i ≠ j → ∀ v, cycles i v ≠ cycles j v)
    (p : Σ i, {x : V // ¬ (marks i).Adj x (cycles i x)}) :
    (unmarked_successors_equiv cycles marks hMark hSeparate p).val =
      (p.2.val, cycles p.1 p.2.val) := rfl

end OverfullWork.ChenShan
