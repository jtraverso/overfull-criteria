module

public import OverfullWork.ChenShanExpandedReducedWalk
public import OverfullWork.ChenShanBiUniversalWalkSplice
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan

open Finset Function DirectedRobustExpansion DirectedPrefactor
open scoped Classical

private theorem exists_orbit_order {E : Type*} [Fintype E] (ρ : Equiv.Perm E) (root : E)
    (hOrbit : ∀ x, ρ.SameCycle root x) :
    ∃ n : ℕ, ∃ e : Fin n ≃ E, ∀ i, e (finRotate n i) = ρ (e i) := by
  let f : E → E := ρ
  let n := minimalPeriod f root
  let step (i : Fin n) := f^[i.val] root
  have hinj : Injective step := fun i j h =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  have hsurj : Surjective step := by
    intro x
    have h := (orbit_mem_iff ρ root x).mpr (hOrbit x)
    rw [orbit_eq_forward_trace] at h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact ⟨⟨i,mem_range.mp hi⟩,he⟩
  refine ⟨n,Equiv.ofBijective step ⟨hinj,hsurj⟩,?_⟩
  intro i
  change f^[(finRotate n i).val] root = f (f^[i.val] root)
  rw [finRotate_val_modulo,iterate_mod_minimalPeriod_eq,iterate_succ_apply']

private theorem filter_count_comp_equiv {E F : Type*} [Fintype E] [Fintype F]
    (e : E ≃ F) (p : F → Prop) :
    ((univ : Finset E).filter (fun i => p (e i))).card = ((univ : Finset F).filter p).card := by
  have h : ((univ : Finset E).filter (fun i => p (e i))).map e.toEmbedding =
      (univ : Finset F).filter p := by
    ext v
    simp only [mem_filter,mem_map,mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hv
      exact ⟨e.symm v,by simpa only [Equiv.apply_symm_apply],e.apply_symm_apply v⟩
  rw [←h,card_map]

private theorem part_degree_comp_equiv {E F I : Type*} [Fintype E] [Fintype F]
    (e : E ≃ F) (a : F → I) (p : F → Bool) (b : Bool) (x : I) :
    BiUniversalWalkPadding.partDegree (a ∘ e) (p ∘ e) b x =
      BiUniversalWalkPadding.partDegree a p b x := by
  unfold BiUniversalWalkPadding.partDegree
  convert filter_count_comp_equiv e (fun i => p i = b ∧ a i = x) using 1 <;>
    congr 1 <;> ext i <;> simp


private theorem visit_count_of_part_degrees {E I : Type*} [Fintype E]
    (a : E → I) (p : E → Bool) (L : ℕ)
    (h : ∀ b x, BiUniversalWalkPadding.partDegree a p b x = L) (x : I) :
    ((univ : Finset E).filter (fun i => a i = x)).card = 2*L := by
  have hSplit := card_filter_add_card_filter_not (s := (univ : Finset E).filter (fun i => a i = x))
    (p := fun i => p i = false)
  have hFalse : ((univ.filter (fun i => a i = x)).filter (fun i => p i = false)).card =
      BiUniversalWalkPadding.partDegree a p false x := by
    unfold BiUniversalWalkPadding.partDegree
    congr 1
    ext i
    simp [and_comm]
  have hTrue : ((univ.filter (fun i => a i = x)).filter (fun i => ¬ p i = false)).card =
      BiUniversalWalkPadding.partDegree a p true x := by
    unfold BiUniversalWalkPadding.partDegree
    congr 1
    ext i
    cases hp : p i <;> simp [hp]
  rw [hFalse,hTrue,h false,h true] at hSplit
  omega

/-- A numbered walk whose positions and refined cells correspond
bijectively. The marked cell of a cluster may touch only cycle pairs. -/
structure RefinedBiUniversalWalk {I J : Type*} (R : Digraph I) (s : Equiv.Perm I)
    (L : ℕ) (src dst : J → I) (colour : J → Bool) where
  length : ℕ
  visits : Fin length ≃ I × Fin (2*L)
  part : Fin length → Bool
  chords : J ↪ Fin length
  mark : I → Fin (2*L)
  arc : ∀ i, R.Adj (visits i).1 (visits (finRotate length i)).1
  chord_ends : ∀ j, (visits (chords j)).1 = src j ∧
    (visits (finRotate length (chords j))).1 = dst j ∧ part (chords j) = colour j
  other_arcs : ∀ i, (¬ ∃ j, chords j = i) → (visits (finRotate length i)).1 = s (visits i).1
  degrees : ∀ b x,
    BiUniversalWalkPadding.partDegree (fun i => (visits i).1) part b x = L ∧
    BiUniversalWalkPadding.partDegree (fun i => (visits (finRotate length i)).1) part b x = L
  chronological : ∀ i j, (visits i).1 = (visits j).1 →
    ((visits i).2 < (visits j).2 ↔ i < j)
  unmarked_off_cycle : ∀ i, (visits (finRotate length i)).1 ≠ s (visits i).1 →
    (visits i).2 ≠ mark (visits i).1 ∧
      (visits (finRotate length i)).2 ≠ mark (visits (finRotate length i)).1

/-- If the added vertices are confined to the marked cells, both
cells of a refined walk pair off the Hamilton cycle contain only
original vertices. -/
theorem RefinedBiUniversalWalk.off_cycle_cells_subset_original {I J V : Type*}
    {R : Digraph I} {s : Equiv.Perm I} {L : ℕ}
    {src dst : J → I} {colour : J → Bool}
    (W : RefinedBiUniversalWalk R s L src dst colour)
    (cell : I × Fin (2*L) → Finset V) (original : I → Finset V)
    (hAdded : ∀ z, ∀ x ∈ cell z, x ∉ original z.1 → z.2 = W.mark z.1)
    (i : Fin W.length) (hi : (W.visits (finRotate W.length i)).1 ≠ s (W.visits i).1) :
    cell (W.visits i) ⊆ original (W.visits i).1 ∧
      cell (W.visits (finRotate W.length i)) ⊆ original (W.visits (finRotate W.length i)).1 := by
  obtain ⟨hSrc,hDst⟩ := W.unmarked_off_cycle i hi
  constructor
  · intro x hx
    by_contra hn
    exact hSrc (hAdded _ x hx hn)
  · intro x hx
    by_contra hn
    exact hDst (hAdded _ x hx hn)

/-- Insert the two cycle traversals, order every occurrence, and use
chronological ranks to identify the two-dimensional refinement cells. -/
theorem exists_refined_walk_after_splice {E I J : Type*} [Fintype E] [Fintype I]
    (R : Digraph I) (s : Equiv.Perm I) (L : ℕ) (a b : E → I) (p : E → Bool)
    (σ : Equiv.Perm E) (root : E) (chord : J ↪ E)
    (hAlign : ∀ e, a (σ e) = b e ∧ R.Adj (a e) (b e))
    (hOld : ∀ e, σ.SameCycle root e)
    (hCycle : ∀ x, s.SameCycle (a root) x) (hs : ∀ x, R.Adj x (s x))
    (hOther : ∀ e, (¬ ∃ j, chord j = e) → b e = s (a e))
    (hDeg : ∀ bit x, BiUniversalWalkPadding.partDegree a p bit x = L ∧
      BiUniversalWalkPadding.partDegree b p bit x = L) :
    Nonempty (RefinedBiUniversalWalk R s (L+1) (a ∘ chord) (b ∘ chord) (p ∘ chord)) := by
  open BiUniversalWalkSplice in
  obtain ⟨ρ,hOrbit,hAlign',hPrev⟩ := exists_splice a b s σ root (fun e => (hAlign e).1) hOld hCycle
  open BiUniversalWalkSplice in
  obtain ⟨lift,hLift,hRest⟩ := chords_after_splice chord a b s p hOther
  obtain ⟨n,o,hNext⟩ := exists_orbit_order ρ (Sum.inl root) hOrbit
  let a' := BiUniversalWalkSplice.source a
  let b' := BiUniversalWalkSplice.target b s
  let p' := BiUniversalWalkSplice.part (I := I) p
  have hOut (bit : Bool) (x : I) : BiUniversalWalkPadding.partDegree a' p' bit x = L+1 :=
    (BiUniversalWalkSplice.out_count a p bit x).trans (congrArg (·+1) (hDeg bit x).1)
  have hIn (bit : Bool) (x : I) : BiUniversalWalkPadding.partDegree b' p' bit x = L+1 :=
    (BiUniversalWalkSplice.in_count b s p bit x).trans (congrArg (·+1) (hDeg bit x).2)
  have hVisit (x : I) : ((univ : Finset (Fin n)).filter (fun i => a' (o i) = x)).card = 2*(L+1) :=
    (filter_count_comp_equiv o (fun e => a' e = x)).trans (visit_count_of_part_degrees a' p' _ hOut x)
  obtain ⟨v,hv,hChron⟩ := exists_ordered_walk_visits (a' ∘ o) hVisit
  have hSrc (i : Fin n) : (v i).1 = a' (o i) := hv i
  have hDst (i : Fin n) : (v (finRotate n i)).1 = b' (o i) := by
    rw [hSrc,hNext]
    exact hAlign' (o i)
  let c := lift.trans o.symm.toEmbedding
  have hc (j : J) : o (c j) = lift j := o.apply_symm_apply (lift j)
  let d (x : I) := BiUniversalWalkSplice.designated (E := E) (a root) x
  let mark (x : I) := (v (o.symm (d x))).2
  have hFirst (x : I) : (v (o.symm (d x))).1 = x := by
    rw [hSrc,o.apply_symm_apply]
    exact BiUniversalWalkSplice.source_designated a (a root) x
  have hMark (i : Fin n) (hi : (v i).2 = mark (v i).1) :
      o i = d (v i).1 := by
    have he : v i = v (o.symm (d (v i).1)) :=
      Prod.ext (hFirst (v i).1).symm hi
    exact (congrArg o (v.injective he)).trans (o.apply_symm_apply _)
  refine ⟨⟨n,v,p' ∘ o,c,mark,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [hDst,hSrc]
    rcases o i with e | (x | x)
    · exact (hAlign e).2
    · exact hs x
    · exact hs x
  · intro j
    change (v (c j)).1 = a (chord j) ∧ (v (finRotate n (c j))).1 = b (chord j) ∧
      p' (o (c j)) = p (chord j)
    rw [hSrc,hDst,hc]
    exact hLift j
  · intro i hi
    rw [hDst,hSrc]
    exact hRest (o i) (fun ⟨j,hj⟩ => hi ⟨j,o.injective ((hc j).trans hj)⟩)
  · intro bit x
    have hA : (fun i => (v i).1) = a' ∘ o := funext hSrc
    have hB : (fun i => (v (finRotate n i)).1) = b' ∘ o := funext hDst
    rw [hA,hB,part_degree_comp_equiv,part_degree_comp_equiv]
    exact ⟨hOut bit x,hIn bit x⟩
  · intro i j hij
    exact hChron i j ((hSrc i).symm.trans (hij.trans (hSrc j)))
  · intro i hi
    rw [hDst,hSrc] at hi
    constructor
    · intro hh
      exact (BiUniversalWalkSplice.off_cycle_avoids_designated a b s ρ (a root)
        hPrev (o i) hi (v i).1).1 (hMark i hh)
    · intro hh
      exact (BiUniversalWalkSplice.off_cycle_avoids_designated a b s ρ (a root)
        hPrev (o i) hi (v (finRotate n i)).1).2 ((hNext i).symm.trans (hMark _ hh))

namespace ExpandedCycleVisit

open BiUniversalWalkPadding

/-- The expanded reduced graph has a numbered walk with one marked
visit at each cluster, suitable for assigning added vertices to the
common refinement. The parameter after insertion is `2*(L+1)`. -/
theorem exists_refined_expanded_bi_universal_walk {I : Type*} [Fintype I]
    {h f : ℕ} (hh : 0 < h) (hf : 0 < f)
    (base : Fin h ≃ I) (s : Equiv.Perm I) (R : Digraph I) (p : I → Bool)
    (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hSym : ∀ x y, R.Adj x y → R.Adj y x)
    (hBase : ∀ i, base (finRotate h i) = s (base i)) (hs : ∀ x, R.Adj x (s x))
    (n r t L : ℕ) (hSize : ∀ bit, Fintype.card (Side p bit) = n)
    (hr : 0 < r) (hrt : r ≤ t) (hWidth : 2*t ≤ n) (hSmall : 6*r ≤ n)
    (hScale : 144*n^4 ≤ (2*L)*r^4) (hExp : BipartiteExpandsAt R p r t)
    (hOut : ∀ x, 2*t+r ≤ outDegree R x) (hIn : ∀ x, 2*t ≤ inDegree R x) :
    let proj (x : Copy (Fin f) I) := x.2.1
    let D := fibrePullback R proj proj
    let e := cycleOrder (f := f) base s
    let g := e.permCongr (finRotate (f*(h*3)))
    ∃ tail : Copy (Fin f) I → List (Copy (Fin f) I),
      (∀ j, DirectedListRoutes.Route (reindexSources D g.symm) j (g (g j)) (tail j) ∧
        (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ 2*(L+1)) ∧
      Nonempty (RefinedBiUniversalWalk D g (L+1) (chordSource g tail) (chordTarget tail)
        (fun j => p (proj j.1))) := by
  intro proj D e g
  let root := e ⟨0,by positivity⟩
  have hInitial := exists_expanded_bi_universal_walk hh hf base s R p
    hBip hSym hBase hs n r t L hSize hr hrt hWidth hSmall hScale hExp hOut hIn
  obtain ⟨tail,hRoutes,pad,a,b,part,σ,hOrbit,hAlign,hChords,hOther,hDegree⟩ := hInitial
  refine ⟨tail,fun j => ⟨(hRoutes j).1,(hRoutes j).2.1,(hRoutes j).2.2.trans (by omega)⟩,?_⟩
  let J := ChordPositions tail
  let E := (Bool × Copy (Fin f) I) ⊕ (J ⊕ Padding pad)
  let chord : J ↪ E := Function.Embedding.inl.trans Function.Embedding.inr
  have hL : 0 < L := by
    by_contra! h
    have he : L = 0 := by omega
    rw [he] at hScale
    simp only [Nat.mul_zero,Nat.zero_mul, Nat.le_zero] at hScale
    have hn : 0 < n := by omega
    exact (Nat.ne_of_gt (by positivity : 0 < 144*n^4)) hScale
  let S : Finset E := univ.filter (fun j => part j = false ∧ a j = root)
  have hCard : S.card = partDegree a part false root := by
    unfold partDegree
    congr 1
    ext j
    simp [S]
  have hPos : 0 < S.card := by rw [hCard,(hDegree false root).1]; exact hL
  obtain ⟨e₀,he₀⟩ := card_pos.mp hPos
  have hRoot : a e₀ = root := (mem_filter.mp he₀).2.2
  have hg (x : Copy (Fin f) I) : D.Adj x (g x) := by
    obtain ⟨i,rfl⟩ := e.surjective x
    have hNext : g (e i) = e (finRotate _ i) := by
      simp only [g,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rw [hNext]
    exact required_over_base_cycle s (finRotate f) (base ⟨0,hh⟩) R.Adj hSym hs
      (Or.inl (cycleOrder_succ hh hf base s hBase i))
  have hw := exists_refined_walk_after_splice D g L a b part σ e₀ chord hAlign
    (fun x => (hOrbit e₀).symm.trans (hOrbit x))
    (fun x => by rw [hRoot]; exact spanning_conjugate_finRotate e root x) hg hOther hDegree
  have ha : a ∘ chord = chordSource g tail := funext fun j => (hChords j).1
  have hb : b ∘ chord = chordTarget tail := funext fun j => (hChords j).2.1
  have hp : part ∘ chord = (fun j => p (proj j.1)) := funext fun j => (hChords j).2.2
  rwa [ha,hb,hp] at hw

end ExpandedCycleVisit

end OverfullWork.ChenShan
