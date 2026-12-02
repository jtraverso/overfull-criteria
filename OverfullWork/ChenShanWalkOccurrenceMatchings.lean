module

public import OverfullWork.ChenShanRefinedBiUniversalWalk
public import GalvinMultigraph.Local.Konig

@[expose] public section

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset GalvinMultigraph.Local
open scoped Classical

/-- Number the actual occurrences of both parts, using the same matching
number at the source and target of each occurrence. -/
theorem exists_part_occurrence_matchings {E I : Type*} [Fintype E] [Fintype I]
    (src dst : E → I) (part : E → Bool) (d : ℕ)
    (h : ∀ b x, partDegree src part b x = d ∧ partDegree dst part b x = d) :
    ∃ (order : E ≃ Bool × (Fin d × I)) (perm : Bool → Fin d → Equiv.Perm I),
      ∀ e, (order e).1 = part e ∧ (order e).2.2 = src e ∧
        perm (order e).1 (order e).2.1 (src e) = dst e := by
  classical
  have hColour (b : Bool) :
      ∃ c : E → ℕ, (∀ e, part e = b → c e < d) ∧
        ∀ e f, part e = b → part f = b → e ≠ f →
          (src e = src f ∨ dst e = dst f) → c e ≠ c f := by
    let S := (univ : Finset E).filter fun e => part e = b
    have hL (x : I) : degLOn src S x = d := by
      simpa only [degLOn,S,filter_filter,partDegree] using (h b x).1
    have hR (x : I) : degROn dst S x = d := by
      simpa only [degROn,S,filter_filter,partDegree] using (h b x).2
    obtain ⟨c,hLt,hProper⟩ := konig_multigraph src dst S d
      (fun x => (hL x).le) (fun x => (hR x).le)
    have hMem (e : E) (he : part e = b) : e ∈ S := mem_filter.mpr ⟨mem_univ e,he⟩
    exact ⟨c,fun e he => hLt e (hMem e he),
      fun e f he hf hne hadj => hProper e (hMem e he) f (hMem f hf) hne hadj⟩
  choose c hLt hProper using hColour
  let slot (e : E) : Fin d := ⟨c (part e) e,hLt (part e) e rfl⟩
  have layout (endpoint : E → I) (hCard : ∀ b x, partDegree endpoint part b x = d)
      (hAdjacent : ∀ e f, endpoint e = endpoint f → src e = src f ∨ dst e = dst f) :
      Function.Bijective (fun e => (part e,slot e,endpoint e)) := by
    constructor
    · intro e f heq
      by_contra hne
      have hb : part e = part f := congrArg Prod.fst heq
      have hc : slot e = slot f := congrArg (fun p => p.2.1) heq
      have hx : endpoint e = endpoint f := congrArg (fun p => p.2.2) heq
      apply hProper (part e) e f rfl hb.symm hne (hAdjacent e f hx)
      simpa only [slot,← hb] using congrArg Fin.val hc
    · intro ⟨b,j,x⟩
      let S := (univ : Finset E).filter fun e => part e = b ∧ endpoint e = x
      let f : S ↪ Fin d := ⟨fun e => slot e,by
        intro a z hEq
        obtain ⟨ha,hax⟩ := (mem_filter.mp a.prop).2
        obtain ⟨hz,hzx⟩ := (mem_filter.mp z.prop).2
        apply Subtype.ext
        by_contra hne
        apply hProper b a z ha hz hne (hAdjacent a z (hax.trans hzx.symm))
        simpa only [slot,ha,hz] using congrArg Fin.val hEq⟩
      have hEq : Fintype.card S = Fintype.card (Fin d) := by
        rw [Fintype.card_coe,Fintype.card_fin]
        exact hCard b x
      obtain ⟨e,he⟩ := ((Fintype.bijective_iff_injective_and_card (⇑f)).mpr ⟨f.injective,hEq⟩).2 j
      obtain ⟨hb,hx⟩ := (mem_filter.mp e.prop).2
      exact ⟨e,Prod.ext hb (Prod.ext he hx)⟩
  let a := Equiv.ofBijective _ (layout src (fun b x => (h b x).1) (fun _ _ h => Or.inl h))
  let z := Equiv.ofBijective _ (layout dst (fun b x => (h b x).2) (fun _ _ h => Or.inr h))
  have hCoord (p : Bool × (Fin d × I)) :
      (z (a.symm p)).1 = p.1 ∧ (z (a.symm p)).2.1 = p.2.1 := by
    have he := a.apply_symm_apply p
    change part (a.symm p) = p.1 ∧ slot (a.symm p) = p.2.1
    exact ⟨congrArg Prod.fst he,congrArg (fun q => q.2.1) he⟩
  have hCoord' (p : Bool × (Fin d × I)) :
      (a (z.symm p)).1 = p.1 ∧ (a (z.symm p)).2.1 = p.2.1 := by
    have he := z.apply_symm_apply p
    change part (z.symm p) = p.1 ∧ slot (z.symm p) = p.2.1
    exact ⟨congrArg Prod.fst he,congrArg (fun q => q.2.1) he⟩
  let M (b : Bool) (j : Fin d) : Equiv.Perm I := {
    toFun := fun x => (z (a.symm (b,j,x))).2.2
    invFun := fun x => (a (z.symm (b,j,x))).2.2
    left_inv := by
      intro x
      have he : (b,j,(z (a.symm (b,j,x))).2.2) = z (a.symm (b,j,x)) :=
        Prod.ext (hCoord (b,j,x)).1.symm (Prod.ext (hCoord (b,j,x)).2.symm rfl)
      change (a (z.symm (b,j,(z (a.symm (b,j,x))).2.2))).2.2 = x
      rw [he,z.symm_apply_apply,a.apply_symm_apply]
    right_inv := by
      intro x
      have he : (b,j,(a (z.symm (b,j,x))).2.2) = a (z.symm (b,j,x)) :=
        Prod.ext (hCoord' (b,j,x)).1.symm (Prod.ext (hCoord' (b,j,x)).2.symm rfl)
      change (z (a.symm (b,j,(a (z.symm (b,j,x))).2.2))).2.2 = x
      rw [he,a.symm_apply_apply,z.apply_symm_apply] }
  refine ⟨a,M,fun e => ⟨rfl,rfl,?_⟩⟩
  change (z (a.symm (a e))).2.2 = dst e
  rw [a.symm_apply_apply]
  rfl

end OverfullWork.ChenShan.BiUniversalWalkPadding

namespace OverfullWork.ChenShan.ExpandedCycleVisit

open DirectedRobustExpansion BiUniversalWalkPadding
open scoped Classical

/-- Coordinates for the two parts of the refined walk, with every
elementary chord still attached to its original row pair. -/
structure BiWalkOccurrenceLayout {I : Type*} {len : ℕ} (s : Equiv.Perm I)
    (parent : Fin len → I) (colour : Fin len → Bool) (d : ℕ) where
  shore : I → Bool
  tail : I → List I
  chords : ChordPositions tail ↪ Fin len
  order : Fin len ≃ Bool × (Fin d × I)
  perm : Bool → Fin d → Equiv.Perm I
  occurrence : ∀ i, (order i).1 = colour i ∧ (order i).2.2 = parent i ∧
    perm (order i).1 (order i).2.1 (parent i) = parent (finRotate len i)
  successor_alternates : ∀ x, shore (s x) = !shore x
  alternates : ∀ i, shore (parent (finRotate len i)) = !shore (parent i)
  chord_ends : ∀ j, parent (chords j) = chordSource s tail j ∧
    parent (finRotate len (chords j)) = chordTarget tail j ∧ colour (chords j) = shore j.1
  other_arcs : ∀ i, (¬ ∃ j, chords j = i) → parent (finRotate len i) = s (parent i)
  route_end : ∀ j, (j :: tail j).getLast? = some (s (s j))
  route_size : ∀ j, 4*(tail j).length*(tail j).length ≤ 2*d

/-- Change the numerical width of the cluster index, preserving the
successor and the membership of both shores. -/
def BiWalkOccurrenceLayout.castWidth {a b len d : ℕ} (h : a = b)
    {parent : Fin len → Fin a} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout (finRotate a) parent colour d) :
    BiWalkOccurrenceLayout (finRotate b) (fun i => finCongr h (parent i)) colour d := by
  subst b
  exact W

@[simp] theorem BiWalkOccurrenceLayout.castWidth_shore {a b len d : ℕ} (h : a = b)
    {parent : Fin len → Fin a} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout (finRotate a) parent colour d) (i : Fin a) :
    (W.castWidth h).shore (finCongr h i) = W.shore i := by
  subst b
  rfl

/-- Use a single index for matching slots while keeping the
coarse cluster as the second coordinate. -/
noncomputable def BiWalkOccurrenceLayout.clusterOrder {I : Type*} {len d : ℕ}
    {s : Equiv.Perm I} {parent : Fin len → I} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d) : Fin len ≃ Fin (2*d) × I :=
  let bit : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq Fintype.card_bool
  let slots : Bool × Fin d ≃ Fin (2*d) :=
    (bit.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  W.order.trans ((Equiv.prodAssoc Bool (Fin d) I).symm.trans (slots.prodCongr (Equiv.refl I)))

@[simp] theorem BiWalkOccurrenceLayout.clusterOrder_parent {I : Type*} {len d : ℕ}
    {s : Equiv.Perm I} {parent : Fin len → I} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d) (i : Fin len) :
    (W.clusterOrder i).2 = parent i :=
  (W.occurrence i).2.1

/-- Each coarse cluster has the same number of visits, counting both
parts of the walk. -/
theorem BiWalkOccurrenceLayout.card_parent_fibre {I : Type*} {len d : ℕ}
    {s : Equiv.Perm I} {parent : Fin len → I} {colour : Fin len → Bool}
    (W : BiWalkOccurrenceLayout s parent colour d) (x : I) :
    ((Finset.univ : Finset (Fin len)).filter (fun i => parent i = x)).card = 2*d := by
  classical
  let e : {i // parent i = x} ≃ Bool × Fin d := {
    toFun := fun i => ((W.order i).1,(W.order i).2.1)
    invFun := fun p => ⟨W.order.symm (p.1,p.2,x),by
      rw [← (W.occurrence _).2.1,W.order.apply_symm_apply]⟩
    left_inv := by
      intro i
      apply Subtype.ext
      apply W.order.injective
      rw [W.order.apply_symm_apply]
      exact Prod.ext rfl (Prod.ext rfl ((W.occurrence i).2.1.trans i.prop).symm)
    right_inv := by
      intro p
      simp only [W.order.apply_symm_apply] }
  let f : {i // parent i = x} ≃
      ↥((Finset.univ : Finset (Fin len)).filter (fun i => parent i = x)) :=
    Equiv.subtypeEquivRight (fun i => by simp)
  rw [← Fintype.card_coe,Fintype.card_congr (f.symm.trans e)]
  simp

/-- Relabel the walk by the actual cluster order. Its step indices
are untouched, so the matching and chord coordinates address the
same physical row pairs. -/
theorem exists_occurrence_layout_of_refined_walk
    {I K : Type*} [Fintype I] [Fintype K] {d : ℕ}
    {R : Digraph I} {s : Equiv.Perm I} (p : I → Bool) (tail : I → List I)
    (W : RefinedBiUniversalWalk R s d (chordSource s tail) (chordTarget tail)
      (fun j => p j.1))
    (e : K ≃ I) (t : Equiv.Perm K) (hs : ∀ x, e (t x) = s (e x))
    (hp : ∀ x y, R.Adj x y → p y = !p x) (hCycle : ∀ x, R.Adj x (s x))
    (hEnd : ∀ j, (j :: tail j).getLast? = some (s (s j)))
    (hSize : ∀ j, 4*(tail j).length*(tail j).length ≤ 2*d) :
    ∃ layout : BiWalkOccurrenceLayout t (fun i => e.symm (W.visits i).1) W.part d,
      layout.shore = p ∘ e := by
  classical
  let parent (i : Fin W.length) := e.symm (W.visits i).1
  have hIndex (endpt : Fin W.length → I) (b : Bool) (x : K) :
      partDegree (e.symm ∘ endpt) W.part b x = partDegree endpt W.part b (e x) := by
    unfold partDegree
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,
      Equiv.symm_apply_eq]
  obtain ⟨order,perm,hOrder⟩ := exists_part_occurrence_matchings parent
    (parent ∘ finRotate W.length) W.part d (by
    intro b x
    obtain ⟨hOut,hIn⟩ := W.degrees b (e x)
    exact ⟨(hIndex _ b x).trans hOut,(hIndex _ b x).trans hIn⟩)
  let l (x : K) := (tail (e x)).map e.symm
  let conv : ChordPositions l ≃ ChordPositions tail :=
    Equiv.sigmaCongr e (fun x => finCongr (List.length_map _))
  have hSucc (x : I) : e.symm (s x) = t (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,hs,e.apply_symm_apply]
  have hPred (x : I) : e.symm (s.symm x) = t.symm (e.symm x) := by
    apply t.injective
    rw [← hSucc,s.apply_symm_apply,t.apply_symm_apply]
  refine ⟨⟨p ∘ e,l,conv.toEmbedding.trans W.chords,order,perm,hOrder,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro x
    change p (e (t x)) = !p (e x)
    rw [hs]
    exact hp _ _ (hCycle _)
  · intro i
    simpa only [parent,Function.comp_apply,e.apply_symm_apply] using hp _ _ (W.arc i)
  · intro ⟨j,u⟩
    obtain ⟨hSrc,hDst,hPart⟩ := W.chord_ends (conv ⟨j,u⟩)
    change parent (W.chords (conv ⟨j,u⟩)) = _ ∧
      parent (finRotate W.length (W.chords (conv ⟨j,u⟩))) = _ ∧ _
    refine ⟨?_,?_,hPart⟩
    · unfold parent
      rw [hSrc]
      simp only [chordSource,hPred]
      congr 1
      have hu : u.val < (tail (e j)).length := by
        simpa only [l,List.length_map] using u.isLt
      change e.symm ((e j :: tail (e j))[u.val]'(Nat.lt_succ_of_lt hu)) =
        (j :: l j)[u.val]'(Nat.lt_succ_of_lt u.isLt)
      simp only [List.getElem_cons,l,List.getElem_map]
      split <;> simp_all
    · unfold parent
      rw [hDst]
      have hu : u.val < (tail (e j)).length := by
        simpa only [l,List.length_map] using u.isLt
      change e.symm ((tail (e j))[u.val]'hu) = (l j)[u.val]
      simp only [l,List.getElem_map]
  · intro i hi
    have he := W.other_arcs i (by
      rintro ⟨j,hj⟩
      exact hi ⟨conv.symm j,by simpa using hj⟩)
    exact (congrArg e.symm he).trans (hSucc _)
  · intro j
    have hl : j :: l j = ((e j) :: tail (e j)).map e.symm := by simp [l]
    rw [hl,List.getLast?_map,hEnd]
    simp only [Option.map_some,hSucc,e.symm_apply_apply]
  · intro j
    simpa only [l,List.length_map] using hSize (e j)

end OverfullWork.ChenShan.ExpandedCycleVisit
