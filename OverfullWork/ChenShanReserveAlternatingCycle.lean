module

public import OverfullWork.DirectedRobustShortPaths
public import Mathlib.GroupTheory.Perm.List

@[expose] public section

namespace OverfullWork.ChenShan

open Finset DirectedRobustExpansion DirectedListRoutes DirectedRobustShortPaths
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem permutation_edges_of_closed_list (D : Digraph V) (a : V) (L : List V)
    (hSimple : (a :: L).Nodup) (hCycle : ((a :: L) ++ [a]).IsChain D.Adj) :
    ∀ v ∈ a :: L, D.Adj v ((a :: L).formPerm v) := by
  let T := a :: L
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  change i < T.length at hi
  have hStep : i+1 < (T++[a]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  have hEdge := (List.isChain_iff_getElem.mp hCycle) i hStep
  rw [List.getElem_append_left hi] at hEdge
  by_cases hNext : i+1 < T.length
  · rw [List.getElem_append_left hNext] at hEdge
    rw [List.formPerm_apply_lt_getElem _ hSimple _ hNext]
    exact hEdge
  · have hiL : i = L.length := by
      change i < L.length+1 at hi
      change ¬ i+1 < L.length+1 at hNext
      omega
    subst i
    rw [List.getElem_append_right (by simp)] at hEdge
    rw [List.formPerm_apply_getElem_length]
    simpa [T] using hEdge

/-- Contract an arbitrary pairing of the two sides before searching
for an augmenting path. In these coordinates, a short directed cycle
through the prescribed pair is a permutation which changes only the
pairs on the cycle and avoids all forbidden pairs. -/
theorem exists_short_reserve_cycle_through_pair (D : Digraph V) (Z : Finset V)
    (r r' t : ℕ) (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hBudget : Z.card+r' ≤ r) (a : V) (ha : a ∉ Z)
    (hOut : Z.card < outDegree D a) (hIn : t ≤ inDegree D a)
    (hStart : ∀ x, D.Adj a x → t+Z.card ≤ outDegree D x) :
    ∃ (S : Finset V) (π : Equiv.Perm V),
      a ∈ S ∧ Disjoint S Z ∧ S.card ≤ Fintype.card V/r'+4 ∧
      (∀ x ∈ S, D.Adj x (π x)) ∧ (∀ x ∉ S, π x = x) := by
  by_cases hLoop : D.Adj a a
  · refine ⟨{a},Equiv.refl _,mem_singleton_self _,disjoint_singleton_left.mpr ha,by simp,?_,?_⟩
    · intro x hx
      obtain rfl := mem_singleton.mp hx
      exact hLoop
    · intro x _
      rfl
  let N := univ.filter (D.Adj a)
  have hEx : ¬ N ⊆ Z := fun h => (not_le_of_gt hOut) (card_le_card h)
  obtain ⟨x,hx,hxZ⟩ := Finset.not_subset.mp hEx
  have hax : D.Adj a x := (mem_filter.mp hx).2
  obtain ⟨l,hRoute,hND,hLen,hAvoid⟩ :=
    exists_short_path_avoiding D Z r r' t hRobust hr' hBudget x a hxZ ha (hStart x hax) hIn
  let L := (x :: l).dropLast
  have hLast : L ++ [a] = x :: l :=
    List.dropLast_append_getLast? a (by simp only [hRoute.2,Option.mem_some_iff])
  have hNodup : (L ++ [a]).Nodup := hLast ▸ hND
  have hL : (a :: L).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => (List.nodup_append.mp hNodup).2.2 a h a (by simp) rfl,
      (List.nodup_append.mp hNodup).1⟩
  have hCycle : ((a :: L) ++ [a]).IsChain D.Adj := by
    rw [List.cons_append,hLast]
    exact hRoute.1.cons_cons hax
  let T := a :: L
  refine ⟨T.toFinset,T.formPerm,by simp [T],disjoint_left.mpr ?_,?_,?_,?_⟩
  · intro y hy hZ
    rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hy'
    · exact ha hZ
    · exact hAvoid y (hLast ▸ List.mem_append_left _ hy') hZ
  · rw [List.toFinset_card_of_nodup hL]
    have hMass := congrArg List.length hLast
    simp only [List.length_append,List.length_cons] at hMass
    change L.length+1 ≤ _
    omega
  · intro y hy
    exact permutation_edges_of_closed_list D a L hL hCycle y (List.mem_toFinset.mp hy)
  · intro y hy
    exact List.formPerm_apply_of_notMem (by simpa only [List.mem_toFinset] using hy)

/-- The repairs within one round can use a fixed reserve relation and
a fixed pairing. Their supports are disjoint, so the changes compose
without altering a previously chosen repair. -/
theorem exists_disjoint_reserve_cycle_repairs (D : Digraph V) (K Z : Finset V)
    (r r' t : ℕ) (hRobust : IsRobustAt D r t) (hr' : 0 < r')
    (hDis : Disjoint K Z) (hIn : ∀ x, t ≤ inDegree D x)
    (hOut : ∀ x, t+Z.card+K.card*(Fintype.card V/r'+4) ≤ outDegree D x)
    (hBudget : Z.card+K.card*(Fintype.card V/r'+4)+r' ≤ r) :
    ∃ (S : Finset V) (π : Equiv.Perm V),
      K ⊆ S ∧ Disjoint S Z ∧ S.card ≤ K.card*(Fintype.card V/r'+4) ∧
      (∀ x ∈ S, D.Adj x (π x)) ∧ (∀ x ∉ S, π x = x) := by
  let L := Fintype.card V/r'+4
  have hL : 1 ≤ L := (by decide : 1 ≤ 4).trans (Nat.le_add_left _ _)
  change Z.card+K.card*L+r' ≤ r at hBudget
  change (∀ x, t+Z.card+K.card*L ≤ outDegree D x) at hOut
  induction K using Finset.induction_on generalizing Z with
  | empty =>
    exact ⟨∅,Equiv.refl _,Subset.rfl,by simp,by simp,by simp,fun _ _ => rfl⟩
  | @insert a K ha ih =>
    have haZ : a ∉ Z := fun h => (disjoint_left.mp hDis (mem_insert_self _ _) h)
    have hKZ : Disjoint K Z := hDis.mono_left (subset_insert _ _)
    let W := Z ∪ K
    have haW : a ∉ W := by simp [W,haZ,ha]
    have hW : W.card ≤ Z.card+K.card := card_union_le _ _
    have hK : K.card ≤ K.card*L := Nat.le_mul_of_pos_right _ (by omega)
    rw [card_insert_of_notMem ha,Nat.add_mul,one_mul] at hBudget hOut
    obtain ⟨S₁,P,hAS,hS₁Dis,hS₁,hAct₁,hFix₁⟩ :=
      exists_short_reserve_cycle_through_pair D W r r' t hRobust hr'
        (by omega) a haW (by have h := hOut a; omega) (hIn a)
        (fun x _ => by have h := hOut x; omega)
    change S₁.card ≤ L at hS₁
    have hS₁Z : Disjoint S₁ Z := hS₁Dis.mono_right subset_union_left
    have hKS₁ : Disjoint K S₁ := (hS₁Dis.mono_right subset_union_right).symm
    have hUnion : (Z ∪ S₁).card ≤ Z.card+L :=
      (card_union_le _ _).trans (Nat.add_le_add_left hS₁ _)
    obtain ⟨S₂,Q,hK₂,hS₂Dis,hS₂,hAct₂,hFix₂⟩ :=
      ih (Z ∪ S₁) (disjoint_union_right.mpr ⟨hKZ,hKS₁⟩)
        (by omega) (fun x => by have h := hOut x; omega)
    have hS₂Z : Disjoint S₂ Z := hS₂Dis.mono_right subset_union_left
    have hS₂S₁ : Disjoint S₂ S₁ := hS₂Dis.mono_right subset_union_right
    refine ⟨S₁ ∪ S₂,P.trans Q,?_,disjoint_union_left.mpr ⟨hS₁Z,hS₂Z⟩,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_union_left _ hAS
      · exact mem_union_right _ (hK₂ hx')
    · rw [card_insert_of_notMem ha,Nat.add_mul,one_mul]
      exact (card_union_le _ _).trans (by omega)
    · intro x hx
      change D.Adj x (Q (P x))
      rcases mem_union.mp hx with h₁ | h₂
      · have hP : P x ∈ S₁ := by
          by_contra hn
          have he := P.injective (hFix₁ (P x) hn)
          exact hn (by rwa [he])
        rw [hFix₂ _ (fun h => disjoint_left.mp hS₂S₁ h hP)]
        exact hAct₁ x h₁
      · rw [hFix₁ _ (fun h => disjoint_left.mp hS₂S₁ h₂ h)]
        exact hAct₂ x h₂
    · intro x hx
      change Q (P x) = x
      rw [hFix₁ _ (fun h => hx (mem_union_left _ h)),hFix₂ _ (fun h => hx (mem_union_right _ h))]

/-- Transport the bounded repairs back to a bipartite matching. Every
changed pair uses an edge of the reserve, whereas untouched pairs keep
their original mate. -/
theorem repair_pairs_in_bipartite_reserve {W : Type*} [Fintype W]
    (E : V → W → Prop) (e : V ≃ W) (K Z : Finset V)
    (r r' t : ℕ) (hr' : 0 < r') (hDis : Disjoint K Z)
    (hBudget : Z.card+K.card*(Fintype.card V/r'+4)+r' ≤ r)
    (hIn : ∀ y, t ≤ (univ.filter (fun x => E x y)).card)
    (hOut : ∀ x, t+Z.card+K.card*(Fintype.card V/r'+4) ≤ (univ.filter (E x)).card)
    (hExpand : ∀ S : Finset V, t ≤ S.card → S.card+t ≤ Fintype.card V →
      S.card+r ≤ (univ.filter (fun y : W => r ≤ (S.filter (fun x => E x y)).card)).card) :
    ∃ (S : Finset V) (f : V ≃ W),
      K ⊆ S ∧ Disjoint S Z ∧ S.card ≤ K.card*(Fintype.card V/r'+4) ∧
      (∀ x ∈ S, E x (f x)) ∧ (∀ x ∉ S, f x = e x) := by
  let D : Digraph V := ⟨fun x y => E x (e y)⟩
  have hFilter (p : W → Prop) [DecidablePred p] :
      ((univ : Finset V).filter (fun x => p (e x))).map e.toEmbedding = univ.filter p := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq]
    exact ⟨fun ⟨w,hw,he⟩ => he ▸ hw,fun hx => ⟨x,hx,rfl⟩⟩
  have hCount (p : W → Prop) [DecidablePred p] :
      ((univ : Finset V).filter (fun x => p (e x))).card = (univ.filter p).card :=
    (card_map _).symm.trans (congrArg Finset.card (hFilter p))
  have hRobust : IsRobustAt D r t := by
    intro S hLo hHi
    change S.card+r ≤ ((univ : Finset V).filter
      (fun y => r ≤ (S.filter (fun x => E x (e y))).card)).card
    exact (hExpand S hLo hHi).trans_eq (hCount (fun y => r ≤ (S.filter fun x => E x y).card)).symm
  have hO (x : V) : t+Z.card+K.card*(Fintype.card V/r'+4) ≤ outDegree D x := by
    change _ ≤ ((univ : Finset V).filter (fun y => E x (e y))).card
    exact (hOut x).trans_eq (hCount (E x)).symm
  obtain ⟨S,π,hK,hZ,hSize,hAct,hFix⟩ :=
    exists_disjoint_reserve_cycle_repairs D K Z r r' t hRobust hr' hDis
      (fun y => hIn (e y)) hO hBudget
  exact ⟨S,π.trans e,hK,hZ,hSize,hAct,fun x hx => congrArg e (hFix x hx)⟩

end OverfullWork.ChenShan
