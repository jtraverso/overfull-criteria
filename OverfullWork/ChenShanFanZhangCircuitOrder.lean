module

public import OverfullWork.ChenShanFanZhangAntiChain

@[expose] public section

namespace OverfullWork.ChenShan

open Finset SimpleGraph ShannonColouring
open scoped Classical

variable {Q E : Type*}

/-- An oriented route records the original copy and the next vertex
at each step, so parallel edges remain distinguishable. -/
inductive CopyRoute (ends : E → Q × Q) : Q → List (E × Q) → Q → Prop where
  | nil (a : Q) : CopyRoute ends a [] a
  | cons {a b z : Q} {e : E} {steps : List (E × Q)}
      (hEnds : ends e = (a,b) ∨ ends e = (b,a)) (hTail : CopyRoute ends b steps z) :
      CopyRoute ends a ((e,b) :: steps) z

private theorem support_adj_iff_copy (ends : E → Q × Q) (F : Finset E) (a b : Q) :
    (quotientCopySupport ends F).Adj a b ↔
      a ≠ b ∧ ∃ e ∈ F, ends e = (a,b) ∨ ends e = (b,a) := by
  rw [quotientCopySupport,fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e,he,hee⟩,hab⟩
    exact ⟨hab,e,he,(Sym2.mk_eq_mk_iff (p := ends e) (q := (a,b))).mp hee⟩
  · rintro ⟨hab,e,he,hee⟩
    exact ⟨⟨e,he,(Sym2.mk_eq_mk_iff (p := ends e) (q := (a,b))).mpr hee⟩,hab⟩

/-- Removing a chosen copy from an even family leaves a route between
its endpoints. A separating shore would have exactly one crossing. -/
theorem reachable_after_erase_in_even_copy_family [Fintype Q]
    (ends : E → Q × Q) (F : Finset E) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ a, Even (quotientIncidences ends F a).card)
    (e : E) (he : e ∈ F) :
    (quotientCopySupport ends (F.erase e)).Reachable (ends e).1 (ends e).2 := by
  by_contra hn
  let G := quotientCopySupport ends (F.erase e)
  let S : Finset Q := univ.filter (fun a => G.Reachable (ends e).1 a)
  have ha : (ends e).1 ∈ S := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩
  have hb : (ends e).2 ∉ S := fun hh => hn (mem_filter.mp hh).2
  have hCut : crossingCopies ends F S = {e} := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfF,hCross⟩ := mem_filter.mp hf
      apply mem_singleton.mpr
      by_contra hne
      have hfE := mem_erase.mpr ⟨hne,hfF⟩
      have hAdj : G.Adj (ends f).1 (ends f).2 :=
        (support_adj_iff_copy ends (F.erase e) _ _).mpr ⟨hLoop f hfF,f,hfE,Or.inl (Prod.eta _)⟩
      rcases hCross with h | h
      · exact h.2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h.1).2.trans hAdj.reachable⟩)
      · exact h.2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h.1).2.trans hAdj.symm.reachable⟩)
    · intro hf
      have hf' := mem_singleton.mp hf
      subst f
      exact mem_filter.mpr ⟨he,Or.inl ⟨ha,hb⟩⟩
  have hc := even_crossingCopies ends F S hLoop hEven
  rw [hCut,card_singleton] at hc
  exact (by decide : ¬ Even (1 : ℕ)) hc

private theorem lifted_walk_exists (ends : E → Q × Q) (F : Finset E) {a b : Q}
    (p : (quotientCopySupport ends F).Walk a b) :
    ∃ W : List (E × Q), CopyRoute ends a W b ∧
      (∀ x ∈ W, x.1 ∈ F) ∧ a :: W.map Prod.snd = p.support ∧
      (W.map (fun x => s((ends x.1).1,(ends x.1).2))) = p.edges := by
  induction p with
  | nil => exact ⟨[],.nil _,by simp,rfl,rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨e,he,hPair⟩ := ((support_adj_iff_copy ends F a b).mp h).2
    obtain ⟨W,hW,hFW,hV,hE⟩ := ih
    refine ⟨(e,b) :: W,.cons hPair hW,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact hFW x hx
    · rw [List.map_cons,Walk.support_cons,← hV]
    · rw [List.map_cons,Walk.edges_cons,hE]
      congr 1
      exact (Sym2.mk_eq_mk_iff (p := ends e) (q := (a,b))).mpr hPair

/-- Close a simple path in the graph with the selected copy removed
by prefixing that copy at the root. The resulting route has distinct
copies and visits the root only at the last arrival. -/
theorem exists_rooted_copy_route [Fintype Q]
    (ends : E → Q × Q) (F : Finset E) (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (hEven : ∀ a, Even (quotientIncidences ends F a).card)
    (root : Q) (e : E) (he : e ∈ quotientIncidences ends F root) :
    ∃ (w : Q) (W : List (E × Q)),
      w ≠ root ∧ CopyRoute ends root ((e,w) :: W) root ∧
      (∀ x ∈ W, x.1 ∈ F.erase e) ∧
      (((e,w) :: W).map Prod.fst).Nodup ∧ (w :: W.map Prod.snd).Nodup := by
  obtain ⟨heF,hRoot⟩ := mem_filter.mp he
  let w := if (ends e).1 = root then (ends e).2 else (ends e).1
  have hPair : ends e = (root,w) ∨ ends e = (w,root) := by
    rcases hRoot with h | h
    · exact Or.inl (Prod.ext h (by simp [w,h]))
    · by_cases h' : (ends e).1 = root
      · exact (hLoop e heF (h'.trans h.symm)).elim
      · exact Or.inr (Prod.ext (by simp [w,h']) h)
  have hw : w ≠ root := by
    intro heq
    rcases hPair with hp | hp <;> exact hLoop e heF (by simp [hp,heq])
  have hr₀ := reachable_after_erase_in_even_copy_family ends F hLoop hEven e heF
  have hr : (quotientCopySupport ends (F.erase e)).Reachable w root := by
    rcases hPair with hp | hp
    · simpa [hp] using hr₀.symm
    · simpa [hp] using hr₀
  obtain ⟨p,hp⟩ := hr.exists_isPath
  obtain ⟨W,hW,hCopies,hVerts,hEdges⟩ := lifted_walk_exists ends (F.erase e) p
  refine ⟨w,W,hw,.cons hPair hW,hCopies,?_,hVerts.symm ▸ hp.support_nodup⟩
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨x,hx,heq⟩ := List.mem_map.mp h
    exact (mem_erase.mp (hCopies x hx)).1 heq
  · have hN : (W.map (fun x => s((ends x.1).1,(ends x.1).2))).Nodup := hEdges.symm ▸ hp.isTrail.edges_nodup
    have hEq : W.map (fun x => s((ends x.1).1,(ends x.1).2)) =
        (W.map Prod.fst).map (fun x => s((ends x).1,(ends x).2)) := by rw [List.map_map]; rfl
    rw [hEq] at hN
    exact hN.of_map _

private def routeCrossings : Bool → List Bool → ℕ
  | _, [] => 0
  | a, b :: rest => (if a = b then 0 else 1) + routeCrossings b rest

private theorem routeCrossings_append_false (a : Bool) (L : List Bool) :
    routeCrossings a (L ++ [false]) = shoreCrossings a L := by
  induction L generalizing a with
  | nil => cases a <;> rfl
  | cons b L ih => simp only [List.cons_append,routeCrossings,shoreCrossings,ih]

private theorem CopyRoute.cut_count {ends : E → Q × Q} {a b : Q} {W : List (E × Q)}
    (h : CopyRoute ends a W b) (hNodup : (W.map Prod.fst).Nodup) (X : Finset Q) :
    (crossingCopies ends (W.map Prod.fst).toFinset X).card =
      routeCrossings (decide (a ∈ X)) (W.map (fun p => decide (p.2 ∈ X))) := by
  induction h with
  | nil => simp [crossingCopies,routeCrossings]
  | @cons a b z e W he hTail ih =>
    have hN := List.nodup_cons.mp hNodup
    simp only [List.map_cons,List.toFinset_cons,routeCrossings]
    change ((insert e (W.map Prod.fst).toFinset).filter (fun x => CopyCrosses X (ends x))).card = _
    rw [filter_insert]
    have hFlag : CopyCrosses X (ends e) ↔ decide (a ∈ X) ≠ decide (b ∈ X) := by
      rcases he with he | he <;> rw [he] <;> unfold CopyCrosses <;>
        by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha,hb]
    by_cases hCross : CopyCrosses X (ends e)
    · rw [ite_eq_left hCross,card_insert_of_notMem (fun hm => hN.1 (List.mem_toFinset.mp (mem_filter.mp hm).1))]
      rw [ite_eq_right (hFlag.mp hCross),← ih hN.2]
      exact Nat.add_comm _ _
    · rw [ite_eq_right hCross,ite_eq_left (Classical.not_not.mp ((not_congr hFlag).mp hCross)),← ih hN.2]
      exact (Nat.zero_add _).symm

private theorem CopyRoute.split_last {ends : E → Q × Q} {a b : Q} {W : List (E × Q)}
    (h : CopyRoute ends a W b) (hW : W ≠ []) :
    ∃ (P : List (E × Q)) (f : E), W = P ++ [(f,b)] := by
  induction h with
  | nil => exact (hW rfl).elim
  | @cons a b z e W he hTail ih =>
    by_cases hn : W = []
    · subst W
      cases hTail
      exact ⟨[],e,rfl⟩
    · obtain ⟨P,f,hP⟩ := ih hn
      exact ⟨(e,b) :: P,f,by rw [hP]; rfl⟩

/-- Ordering of the actual copies in a circuit, starting at a chosen
incidence and closing at the root. -/
structure RootedCircuitOrder (ends : E → Q × Q) (C : Finset E) (v : Q) (e : E) where
  first : Q
  middle : List (E × Q)
  last : E
  route : CopyRoute ends v ((e,first) :: (middle ++ [(last,v)])) v
  nodup_copies : (((e,first) :: (middle ++ [(last,v)])).map Prod.fst).Nodup
  nodup_arrivals : (first :: (middle.map Prod.snd ++ [v])).Nodup
  covers : (((e,first) :: (middle ++ [(last,v)])).map Prod.fst).toFinset = C

/-- A closed route with distinct copies exhausts a connected
2-regular family containing it. -/
private theorem closed_route_covers_circuit [Fintype Q] (ends : E → Q × Q) (C : Finset E)
    (hC : IsQuotientCircuit ends C) (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2)
    (v w : Q) (e f : E) (P : List (E × Q))
    (hRoute : CopyRoute ends v ((e,w) :: (P ++ [(f,v)])) v)
    (hNodup : (((e,w) :: (P ++ [(f,v)])).map Prod.fst).Nodup)
    (hSub : (((e,w) :: (P ++ [(f,v)])).map Prod.fst).toFinset ⊆ C) :
    (((e,w) :: (P ++ [(f,v)])).map Prod.fst).toFinset = C := by
  let W := (e,w) :: (P ++ [(f,v)])
  let D := (W.map Prod.fst).toFinset
  let V := circuitVertices ends D
  have hCrossEven (X : Finset Q) (hX : v ∉ X) : Even (crossingCopies ends D X).card := by
    have hc := hRoute.cut_count hNodup X
    change (crossingCopies ends D X).card = _ at hc
    simp only [List.map_cons,List.map_append,decide_eq_false hX] at hc
    change (crossingCopies ends D X).card =
      routeCrossings false ((decide (w ∈ X) :: P.map (fun p => decide (p.2 ∈ X))) ++ [false]) at hc
    rw [hc,routeCrossings_append_false,shoreCrossings_eq_twice_rises_add]
    simp
  have hEvenD (x : Q) : Even (quotientIncidences ends D x).card := by
    rw [← crossingCopies_singleton_eq_incident ends D x (fun e he => hLoop e (hSub he))]
    by_cases hv : v = x
    · rw [← crossingCopies_compl ends D ({x} : Finset Q)]
      exact hCrossEven _ (by simp [hv])
    · exact hCrossEven _ (by simp [hv])
  have hSaturates (x : Q) (hx : x ∈ V) :
      quotientIncidences ends D x = quotientIncidences ends C x := by
    have hN := (mem_filter.mp hx).2
    have hI : quotientIncidences ends D x ⊆ quotientIncidences ends C x :=
      filter_subset_filter _ hSub
    have hCrd := hC.2.1 x (hN.mono hI)
    have hPos := card_pos.mpr hN
    have hCap := card_le_card hI
    have hE := Nat.even_iff.mp (hEvenD x)
    exact eq_of_subset_of_card_le hI (by omega)
  have hNoCross : (crossingCopies ends C V).card = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro f hf hCross
    have hSide (x : Q) (hx : x ∈ V) (hInc : Incident ends f x) : f ∈ D := by
      have hMem : f ∈ quotientIncidences ends C x := mem_filter.mpr ⟨hf,hInc⟩
      have hMem' : f ∈ quotientIncidences ends D x := (hSaturates x hx).symm ▸ hMem
      exact (mem_filter.mp hMem').1
    rcases hCross with h | h
    · have hD := hSide _ h.1 (Or.inl rfl)
      exact h.2 (mem_filter.mpr ⟨mem_univ _,f,mem_filter.mpr ⟨hD,Or.inr rfl⟩⟩)
    · have hD := hSide _ h.1 (Or.inr rfl)
      exact h.2 (mem_filter.mpr ⟨mem_univ _,f,mem_filter.mpr ⟨hD,Or.inl rfl⟩⟩)
  have hNonempty : ∃ x ∈ circuitVertices ends C, x ∈ V := by
    have he : e ∈ D := List.mem_toFinset.mpr (List.mem_cons_self)
    refine ⟨(ends e).1,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨hSub he,Or.inl rfl⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
  have hVS : circuitVertices ends C ⊆ V :=
    ((circuit_crossing_zero_iff ends C hC V).mp hNoCross).resolve_right
      (fun hd => by obtain ⟨x,hx,hv⟩ := hNonempty; exact (Finset.disjoint_left.mp hd) hx hv)
  apply le_antisymm hSub
  intro x hx
  have hIC : x ∈ quotientIncidences ends C (ends x).1 := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have hv : (ends x).1 ∈ V := hVS (mem_filter.mpr ⟨mem_univ _,x,hIC⟩)
  exact (mem_filter.mp ((hSaturates _ hv).symm ▸ hIC)).1

theorem exists_rooted_circuit_order [Fintype Q]
    (ends : E → Q × Q) (C : Finset E) (hC : IsQuotientCircuit ends C)
    (hLoop : ∀ e ∈ C, (ends e).1 ≠ (ends e).2)
    (v : Q) (e : E) (he : e ∈ quotientIncidences ends C v) :
    Nonempty (RootedCircuitOrder ends C v e) := by
  have hEven (x : Q) : Even (quotientIncidences ends C x).card := by
    by_cases hn : (quotientIncidences ends C x).Nonempty
    · rw [hC.2.1 x hn]
      decide
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Even.zero
  obtain ⟨w,W,hw,hRoute,hOld,hNodup,hVerts⟩ := exists_rooted_copy_route ends C hLoop hEven v e he
  have hW : W ≠ [] := by
    intro hn
    subst W
    cases hRoute with
    | cons _ hTail =>
      cases hTail
      exact hw rfl
  have hTail : CopyRoute ends w W v := by cases hRoute with | cons _ ht => exact ht
  obtain ⟨P,f,rfl⟩ := hTail.split_last hW
  have hSub : (((e,w) :: (P ++ [(f,v)])).map Prod.fst).toFinset ⊆ C := by
    intro x hx
    have hm := List.mem_toFinset.mp hx
    change x ∈ e :: ((P ++ [(f,v)]).map Prod.fst) at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (mem_filter.mp he).1
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      exact (mem_erase.mp (hOld p hp)).2
  have hCovers := closed_route_covers_circuit ends C hC hLoop v w e f P hRoute hNodup hSub
  exact ⟨⟨w,P,f,hRoute,hNodup,by simpa only [List.map_append,List.map_singleton] using hVerts,hCovers⟩⟩

private theorem CopyRoute.endpoints_mem {ends : E → Q × Q} {a b : Q} {W : List (E × Q)}
    (h : CopyRoute ends a W b) (f : E) (hf : f ∈ W.map Prod.fst) :
    (ends f).1 ∈ a :: W.map Prod.snd ∧ (ends f).2 ∈ a :: W.map Prod.snd := by
  induction h with
  | nil => simp at hf
  | @cons a b z e W hEnds hTail ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases hEnds with he | he <;> simp [he]
    · exact ⟨List.mem_cons_of_mem _ (ih hf).1,List.mem_cons_of_mem _ (ih hf).2⟩

private theorem CopyRoute.arrival_incident {ends : E → Q × Q} {a b : Q} {W : List (E × Q)}
    (h : CopyRoute ends a W b) (x : Q) (hx : x ∈ W.map Prod.snd) :
    ∃ e ∈ W.map Prod.fst, Incident ends e x := by
  induction h with
  | nil => simp at hx
  | @cons a b z e W hEnds hTail ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨e,List.mem_cons_self,by rcases hEnds with he | he <;> simp [Incident,he]⟩
    · obtain ⟨e,he,hInc⟩ := ih hx
      exact ⟨e,List.mem_cons_of_mem _ he,hInc⟩

private theorem CopyRoute.last_incident {ends : E → Q × Q} {a v : Q} {P : List (E × Q)} {f : E}
    (h : CopyRoute ends a (P ++ [(f,v)]) v) : Incident ends f v := by
  induction P generalizing a with
  | nil =>
    cases h with
    | cons hEnds _ => rcases hEnds with he | he <;> simp [Incident,he]
  | cons p P ih =>
    rcases p with ⟨e,b⟩
    cases h with
    | cons _ ht => exact ih ht

private theorem CopyRoute.last_crosses {ends : E → Q × Q} {a v : Q} {P : List (E × Q)} {f : E}
    (h : CopyRoute ends a (P ++ [(f,v)]) v) (X : Finset Q) (hX : v ∉ X) :
    CopyCrosses X (ends f) ↔
      shoreLast (decide (a ∈ X)) (P.map (fun p => decide (p.2 ∈ X))) = true := by
  induction P generalizing a with
  | nil =>
    cases h with
    | cons hEnds _ => rcases hEnds with he | he <;> simp [shoreLast,CopyCrosses,he,hX]
  | cons p P ih =>
    rcases p with ⟨e,b⟩
    cases h with
    | cons _ ht => exact ih ht

section RootedOrder

variable {ends : E → Q × Q} {C : Finset E} {v : Q} {e : E}
variable (o : RootedCircuitOrder ends C v e)

theorem RootedCircuitOrder.first_ends : ends e = (v,o.first) ∨ ends e = (o.first,v) := by
  cases o.route with | cons h _ => exact h

theorem RootedCircuitOrder.last_incident : Incident ends o.last v := by
  have ht : CopyRoute ends o.first (o.middle ++ [(o.last,v)]) v := by
    cases o.route with | cons _ ht => exact ht
  exact ht.last_incident

theorem RootedCircuitOrder.ne_last : e ≠ o.last := by
  have hn := (List.nodup_cons.mp o.nodup_copies).1
  intro he
  apply hn
  apply List.mem_map.mpr
  exact ⟨(o.last,v),List.mem_append_right _ List.mem_cons_self,he.symm⟩

theorem RootedCircuitOrder.root_incidence_pair (hC : IsQuotientCircuit ends C) :
    quotientIncidences ends C v = {e,o.last} := by
  have he : e ∈ C := o.covers ▸ List.mem_toFinset.mpr List.mem_cons_self
  have hf₀ : o.last ∈ (((e,o.first) :: (o.middle ++ [(o.last,v)])).map Prod.fst).toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(o.last,v),List.mem_append_right _ List.mem_cons_self,rfl⟩
  have hf : o.last ∈ C := Eq.mp (congrArg (fun D : Finset E => o.last ∈ D) o.covers) hf₀
  have he' : e ∈ quotientIncidences ends C v :=
    mem_filter.mpr ⟨he,by rcases o.first_ends with h | h <;> simp [Incident,h]⟩
  have hf' : o.last ∈ quotientIncidences ends C v := mem_filter.mpr ⟨hf,o.last_incident⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset he' (singleton_subset_iff.mpr hf'))
  rw [card_pair o.ne_last,hC.2.1 v ⟨e,he'⟩]

theorem RootedCircuitOrder.nonroot_vertices [Fintype Q] (x : Q) :
    x ∈ o.first :: o.middle.map Prod.snd ↔ x ≠ v ∧ x ∈ circuitVertices ends C := by
  have hn : v ∉ o.first :: o.middle.map Prod.snd := by
    have h := o.nodup_arrivals
    rw [← List.cons_append,List.nodup_append] at h
    exact fun he => h.2.2 _ he _ (List.mem_cons_self) rfl
  constructor
  · intro hx
    have hne : x ≠ v := fun h => hn (h ▸ hx)
    have hm : x ∈ (((e,o.first) :: (o.middle ++ [(o.last,v)]))).map Prod.snd := by
      simpa only [List.map_cons,List.map_append,List.map_nil,← List.cons_append] using List.mem_append_left [v] hx
    obtain ⟨f,hf,hi⟩ := o.route.arrival_incident x hm
    have hf' : f ∈ C := o.covers ▸ List.mem_toFinset.mpr hf
    exact ⟨hne,mem_filter.mpr ⟨mem_univ _,f,mem_filter.mpr ⟨hf',hi⟩⟩⟩
  · rintro ⟨hne,hx⟩
    obtain ⟨f,hf⟩ := (mem_filter.mp hx).2
    have hf' := List.mem_toFinset.mp (o.covers.symm ▸ (mem_filter.mp hf).1)
    have hEnds := o.route.endpoints_mem f hf'
    have ha : x ∈ v :: (o.first :: o.middle.map Prod.snd) ++ [v] := by
      rcases (mem_filter.mp hf).2 with hx | hx
      · exact hx ▸ (by simpa only [List.map_cons,List.map_append,List.map_nil,← List.cons_append] using hEnds.1)
      · exact hx ▸ (by simpa only [List.map_cons,List.map_append,List.map_nil,← List.cons_append] using hEnds.2)
    exact (List.mem_append.mp ((List.mem_cons.mp ha).resolve_left hne)).resolve_right
      (fun h => hne (List.mem_singleton.mp h))

theorem RootedCircuitOrder.crossing_count (X : Finset Q) (hX : v ∉ X) :
    (crossingCopies ends C X).card = shoreCrossings false
      (decide (o.first ∈ X) :: o.middle.map (fun p => decide (p.2 ∈ X))) := by
  have hc := o.route.cut_count o.nodup_copies X
  rw [o.covers] at hc
  simp only [List.map_cons,List.map_append,decide_eq_false hX] at hc
  change (crossingCopies ends C X).card = routeCrossings false
    ((decide (o.first ∈ X) :: o.middle.map (fun p => decide (p.2 ∈ X))) ++ [false]) at hc
  exact hc.trans (routeCrossings_append_false _ _)

theorem RootedCircuitOrder.marked_crossing_count {L : Type*} (label : Q → E → L)
    (hC : IsQuotientCircuit ends C) (X : Finset Q) (hX : v ∉ X) :
    (classCutCopies ends label C X v (label v e)).card =
      (if o.first ∈ X then 1 else 0) +
      (if label v o.last = label v e ∧
          shoreLast (decide (o.first ∈ X)) (o.middle.map (fun p => decide (p.2 ∈ X))) = true then 1 else 0) := by
  have hFilter (x : E) : x ∈ classCutCopies ends label C X v (label v e) ↔
      x ∈ quotientIncidences ends C v ∧ CopyCrosses X (ends x) ∧ label v x = label v e := by
    constructor
    · intro hx
      obtain ⟨hi,hl⟩ := mem_filter.mp hx
      obtain ⟨hc,hv⟩ := mem_filter.mp hi
      obtain ⟨hm,hs⟩ := mem_filter.mp hc
      exact ⟨mem_filter.mpr ⟨hm,hv⟩,hs,hl⟩
    · rintro ⟨hi,hs,hl⟩
      obtain ⟨hm,hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hs⟩,hv⟩,hl⟩
  have hSet : classCutCopies ends label C X v (label v e) =
      ({e,o.last} : Finset E).filter (fun x => CopyCrosses X (ends x) ∧ label v x = label v e) := by
    ext x
    rw [hFilter,o.root_incidence_pair hC]
    exact (@mem_filter E (fun f => CopyCrosses X (ends f) ∧ label v f = label v e) _ {e,o.last} x).symm
  have hHead : CopyCrosses X (ends e) ↔ o.first ∈ X := by
    rcases o.first_ends with he | he <;> simp [CopyCrosses,he,hX]
  have hTail : CopyRoute ends o.first (o.middle ++ [(o.last,v)]) v := by
    cases o.route with | cons _ ht => exact ht
  have hLastPred : (CopyCrosses X (ends o.last) ∧ label v o.last = label v e) ↔
      (label v o.last = label v e ∧
        shoreLast (decide (o.first ∈ X)) (o.middle.map (fun p => decide (p.2 ∈ X))) = true) :=
    ⟨fun h => ⟨h.2,(hTail.last_crosses X hX).mp h.1⟩,fun h => ⟨(hTail.last_crosses X hX).mpr h.2,h.1⟩⟩
  rw [hSet,filter_insert,filter_singleton]
  simp only [hLastPred,and_true,hHead]
  by_cases hf : o.first ∈ X <;>
    by_cases hl : label v o.last = label v e ∧
      shoreLast (decide (o.first ∈ X)) (o.middle.map (fun p => decide (p.2 ∈ X))) = true
  · simp only [ite_eq_left hf,ite_eq_left hl,card_pair o.ne_last]
  · simp only [ite_eq_left hf,ite_eq_right hl,insert_empty_eq,card_singleton]
  · simp only [ite_eq_right hf,ite_eq_left hl,card_singleton]
  · simp only [ite_eq_right hf,ite_eq_right hl,card_empty]

end RootedOrder

/-- The circuit-partition instance of Fan–Zhang Lemma 5.1.
The ordered bad circuits and all endpoint crossing counts are obtained
from the actual copies of the discharged decomposition. -/
theorem exists_circuit_orders_antiChain_iff_admissible
    {L : Type*} [Fintype Q] (ends : E → Q × Q) (F : Finset E) (label : Q → E → L)
    (v : Q) (e : E) {k : ℕ} (C : Fin k → Finset E) (special : Fin k)
    (hLoop : ∀ x ∈ F, (ends x).1 ≠ (ends x).2)
    (hC : ∀ i, C i ⊆ F ∧ IsQuotientCircuit ends (C i) ∧
      RespectsIncidenceClasses ends (dischargeIncidence label v e) (C i))
    (hCover : ∀ x ∈ F, ∃! i, x ∈ C i)
    (he : e ∈ quotientIncidences ends (C special) v)
    (hSpecial : ∀ x ∈ quotientIncidences ends (C special) v, label v x = label v e)
    (hOrdinary : ∀ i, i ≠ special → RespectsIncidenceClasses ends label (C i)) :
    let V (i : Fin k) := circuitVertices ends (C i)
    let bad (i : Fin k) :=
      ((quotientIncidences ends (C i) v).filter (fun x => label v x = label v e)).Nonempty
    ∃ (head : Fin k → Q) (tail : Fin k → List Q),
      HasAdmissibleAntiChain (antiChainArc v special bad V head tail) (antiChainStart v special bad V)
        (fun x => x ≠ v ∧ x ∈ V special) ↔ CutAdmissible ends label F := by
  intro V bad
  let active (i : Fin k) : Prop := i = special ∨ bad i
  have hSelect (i : Fin k) (hi : active i) :
      ∃ x ∈ quotientIncidences ends (C i) v, label v x = label v e ∧
        (i = special → x = e) := by
    by_cases hi' : i = special
    · subst i
      exact ⟨e,he,rfl,fun _ => rfl⟩
    · obtain ⟨x,hx⟩ := hi.resolve_left hi'
      exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,fun h => (hi' h).elim⟩
  choose x hx hLabel hId using hSelect
  let ord (i : Fin k) (hi : active i) : RootedCircuitOrder ends (C i) v (x i hi) :=
    Classical.choice (exists_rooted_circuit_order ends (C i) (hC i).2.1
      (fun a ha => hLoop a ((hC i).1 ha)) v _ (hx i hi))
  let head (i : Fin k) : Q := if hi : active i then (ord i hi).first else v
  let tail (i : Fin k) : List Q := if hi : active i then (ord i hi).middle.map Prod.snd else []
  have hHead (i : Fin k) (hi : active i) : head i = (ord i hi).first := dif_pos hi
  have hTail (i : Fin k) (hi : active i) : tail i = (ord i hi).middle.map Prod.snd := dif_pos hi
  refine ⟨head,tail,antiChain_iff_admissible_of_ordered_discharge ends F label v e C special
    hLoop hC hCover head tail ?_ ?_ ?_ ?_⟩
  · intro i hi a
    rw [hHead i hi,hTail i hi]
    exact (ord i hi).nonroot_vertices a
  · intro X hX i hi
    rw [hHead i hi,hTail i hi,List.map_map]
    exact (ord i hi).crossing_count X hX
  · intro X hX
    have hi : active special := Or.inl rfl
    let o := ord special hi
    have hc := o.marked_crossing_count label (hC special).2.1 X hX
    have heq := hLabel special hi
    have heq' : label v o.last = label v (x special hi) := by
      rw [heq]
      apply hSpecial
      rw [o.root_incidence_pair (hC special).2.1]
      exact mem_insert_of_mem (mem_singleton_self _)
    simp only [heq',true_and] at hc
    rw [heq] at hc
    dsimp only
    rw [hHead special hi,hTail special hi,List.map_map]
    exact hc
  · intro X hX i hi hb
    have ha : active i := Or.inr hb
    let o := ord i ha
    have hn : label v o.last ≠ label v (x i ha) := by
      intro heq
      have hp := o.root_incidence_pair (hC i).2.1
      have hLast : o.last ∈ quotientIncidences ends (C i) v :=
        hp.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      exact o.ne_last ((hOrdinary i hi) v _ _ hLast (hx i ha) heq).symm
    have hc := o.marked_crossing_count label (hC i).2.1 X hX
    simp only [hn,false_and,ite_false,add_zero] at hc
    rw [hLabel i ha] at hc
    dsimp only
    rw [hHead i ha]
    exact hc

/-- Discharging one incidence of a minimal counterexample produces
an actual circuit partition and an admissible anti-chain. -/
theorem IsMinimalIncidenceCounterexample.exists_admissible_antiChain
    [Fintype Q] {ends : E → Q × Q} {F : Finset E} {label : Q → E → E}
    (h : IsMinimalIncidenceCounterexample ends F label)
    (hLoop : ∀ e ∈ F, (ends e).1 ≠ (ends e).2)
    (v : Q) (x y : E) (hx : x ∈ quotientIncidences ends F v)
    (hy : y ∈ quotientIncidences ends F v) (hne : x ≠ y) (hEq : label v x = label v y) :
    ∃ (k : ℕ) (C : Fin k → Finset E) (i : Fin k) (head : Fin k → Q) (tail : Fin k → List Q),
      (∀ j, C j ⊆ F ∧ IsQuotientCircuit ends (C j) ∧
        RespectsIncidenceClasses ends (dischargeIncidence label v x) (C j)) ∧
      (∀ e ∈ F, ∃! j, e ∈ C j) ∧
      (∀ j, j ≠ i → RespectsIncidenceClasses ends label (C j)) ∧
      (let V (j : Fin k) := circuitVertices ends (C j)
       let bad (j : Fin k) :=
         ((quotientIncidences ends (C j) v).filter (fun e => label v e = label v x)).Nonempty
       HasAdmissibleAntiChain (antiChainArc v i bad V head tail) (antiChainStart v i bad V)
         (fun w => w ≠ v ∧ w ∈ V i)) := by
  obtain ⟨k,C,i,z,hC,hCover,hi,_,hxz,hOrd⟩ := h.discharge_distinguished_circuit v x y hx hy hne hEq
  have hx' : x ∈ quotientIncidences ends (C i) v := hi.symm ▸ mem_insert_self _ _
  have hSpecial (e : E) (he : e ∈ quotientIncidences ends (C i) v) : label v e = label v x := by
    rw [hi] at he
    rcases mem_insert.mp he with rfl | he
    · rfl
    · rw [mem_singleton.mp he]
      exact hxz.symm
  obtain ⟨head,tail,hEquiv⟩ := exists_circuit_orders_antiChain_iff_admissible ends F label v x C i
    hLoop hC hCover hx' hSpecial hOrd
  exact ⟨k,C,i,head,tail,hC,hCover,hOrd,hEquiv.mpr h.2.1⟩

end OverfullWork.ChenShan
