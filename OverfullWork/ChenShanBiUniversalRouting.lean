module

public import OverfullWork.ChenShanBiUniversalChordBalance
import Mathlib.Tactic

@[expose] public section

/-! The bipartite chord route in Granet, Appendix D, is a path in one
side after shifting the sources by the Hamilton predecessor. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset DirectedRobustExpansion DirectedListRoutes
open scoped Classical

variable {I : Type*} [Fintype I]

abbrev Side (p : I → Bool) (b : Bool) := {x : I // p x = b}

def shiftedSide (R : Digraph I) (s : Equiv.Perm I) (p : I → Bool) (b : Bool) :
    Digraph (Side p b) :=
  ⟨fun u v => R.Adj (s.symm u.val) v.val⟩

/-- Select simple paths with one unit of interior congestion per
occurrence of a vertex. A saturated endpoint may still be used as an
endpoint. -/
private theorem exists_side_routes {V : Type*} [Fintype V] (D : Digraph V)
    (target : V → V) (r g t cap budget : ℕ)
    (hRobust : IsRobustAt D r t) (hg : 0 < g) (hBudget : budget+g ≤ r)
    (hOut : ∀ v, t+budget ≤ outDegree D v) (hIn : ∀ v, t ≤ inDegree D v)
    (hMass : Fintype.card V*(Fintype.card V/g+3) < cap*(budget+1)) :
    ∃ l : V → List V,
      (∀ j, Route D j (target j) (l j) ∧ (j :: l j).Nodup ∧
        (l j).length ≤ Fintype.card V/g+3) ∧
      ∀ v, (∑ j, (l j).dropLast.count v) ≤ cap+1 := by
  classical
  let ok (j : V) (l : List V) :=
    Route D j (target j) l ∧ (j :: l).Nodup ∧ l.length ≤ Fintype.card V/g+3
  apply exists_saturation_avoiding_selection ok (fun l v => l.dropLast.count v)
    cap (Fintype.card V/g+3) 1 budget hMass
  · intro j l hl
    rw [sum_count_vertices,List.length_dropLast]
    exact (Nat.sub_le _ _).trans hl.2.2
  · intro j l hl v
    exact List.nodup_iff_count_le_one.mp (hl.2.1.of_cons.sublist (List.dropLast_sublist _)) v
  · intro j Z hZ
    let X := Z \ {j,target j}
    have hX : X.card ≤ budget := (card_le_card sdiff_subset).trans hZ
    obtain ⟨l,hl,hSimple,hLen,hAvoid⟩ := DirectedRobustShortPaths.exists_short_path_avoiding
      D X r g t hRobust hg (by omega) j (target j) (by simp [X]) (by simp [X])
      ((Nat.add_le_add_left hX t).trans (hOut j)) (hIn (target j))
    refine ⟨l,⟨hl,hSimple,hLen⟩,fun v hv => List.count_eq_zero_of_not_mem ?_⟩
    intro hvl
    have hMem := List.dropLast_subset _ hvl
    have hvj : v ≠ j := fun he => (List.nodup_cons.mp hSimple).1 (he ▸ hMem)
    have hve : v ≠ target j := by
      have hNonempty : l ≠ [] := by rintro rfl; simp at hvl
      have hLast : l.getLast? = some (target j) := by
        cases l with
        | nil => contradiction
        | cons u us => simpa only [List.getLast?_cons_cons] using hl.2
      have hSplit : l.dropLast ++ [target j] = l :=
        List.dropLast_append_getLast? _ (by simp [hLast])
      have hN := hSimple.of_cons
      rw [← hSplit,List.nodup_append] at hN
      intro he
      exact hN.2.2 v hvl (target j) (by simp) he
    exact hAvoid v (List.mem_cons_of_mem _ hMem)
      (mem_sdiff.mpr ⟨hv,by simp [hvj,hve]⟩)

private theorem mapped_route {V W : Type*} (D : Digraph V) (D' : Digraph W) (f : V → W)
    (h : ∀ u v, D.Adj u v → D'.Adj (f u) (f v)) (u v : V) (l : List V)
    (hr : Route D u v l) : Route D' (f u) (f v) (l.map f) := by
  change ((u :: l).map f).IsChain D'.Adj ∧ ((u :: l).map f).getLast? = _
  exact ⟨List.isChain_map_of_isChain f h hr.1,by rw [List.getLast?_map,hr.2]; rfl⟩

/-- A route from j to s²(j) in its side gives a chord sequence of the
same length in the original reduced graph. The outgoing chord load in
each family is at most the interior congestion plus one endpoint and
the one-unit increase allowed by greedy selection. -/
theorem exists_bi_chord_routes_of_shifted_expansion
    (R : Digraph I) (s : Equiv.Perm I) (p : I → Bool)
    (hp : ∀ j, p (s (s j)) = p j)
    (r g t cap budget k : ℕ) (hg : 0 < g) (hBudget : budget+g ≤ r)
    (hRobust : ∀ b, IsRobustAt (shiftedSide R s p b) r t)
    (hOut : ∀ b v, t+budget ≤ outDegree (shiftedSide R s p b) v)
    (hIn : ∀ b v, t ≤ inDegree (shiftedSide R s p b) v)
    (hLength : ∀ b, Fintype.card (Side p b)/g+3 ≤ k)
    (hMass : ∀ b, Fintype.card (Side p b)*k < cap*(budget+1)) :
    ∃ tail : I → List I,
      (∀ j, Route (reindexSources R s.symm) j (s (s j)) (tail j) ∧
        (j :: tail j).Nodup ∧ (tail j).length ≤ k) ∧
      ∀ b x, (∑ j : I, if p j = b then (chordSources s j (tail j)).count x else 0) ≤ cap+2 := by
  classical
  have hSide (b : Bool) :=
    exists_side_routes (shiftedSide R s p b) (fun v => ⟨s (s v.val),(hp v.val).trans v.prop⟩)
      r g t cap budget (hRobust b) hg hBudget (hOut b) (hIn b)
      ((Nat.mul_le_mul_left _ (hLength b)).trans_lt (hMass b))
  choose paths hPaths hLoad using hSide
  let tail (j : I) := (paths (p j) ⟨j,rfl⟩).map Subtype.val
  have hTail (b : Bool) (j : Side p b) : tail j.val = (paths b j).map Subtype.val := by
    rcases j with ⟨j,hj⟩
    subst b
    rfl
  refine ⟨tail,?_,?_⟩
  · intro j
    let v : Side p (p j) := ⟨j,rfl⟩
    obtain ⟨hr,hn,hl⟩ := hPaths (p j) v
    exact ⟨mapped_route _ _ Subtype.val (fun _ _ h => h) _ _ _ hr,
      hn.map Subtype.val_injective, by simpa [tail] using hl.trans (hLength (p j))⟩
  · intro b x
    rw [←sum_filter, sum_subtype (p := fun j => p j = b) (univ.filter (fun j => p j = b)) (fun j => by simp)]
    have hPer (j : Side p b) :
        (chordSources s j.val (tail j.val)).count x ≤
          ((tail j.val).dropLast).count (s x) + if s x = j.val then 1 else 0 := by
      unfold chordSources
      rw [show (((j.val :: tail j.val).dropLast).map s.symm).count x =
        (j.val :: tail j.val).dropLast.count (s x) from by
          simpa only [Equiv.symm_apply_apply] using List.count_map_of_injective
            (j.val :: tail j.val).dropLast s.symm s.symm.injective (s x)]
      cases tail j.val with
      | nil => simp
      | cons u l =>
        rw [List.dropLast_cons_cons]
        by_cases he : j.val = s x
        · rw [he,List.count_cons_self]
          simp
        · rw [List.count_cons_of_ne he]
          simp [Ne.symm he]
    have hEnd : (∑ j : Side p b, if s x = j.val then (1 : ℕ) else 0) ≤ 1 := by
      by_cases hx : p (s x) = b
      · let v : Side p b := ⟨s x,hx⟩
        have hEq (j : Side p b) : (s x = j.val) ↔ v = j := by
          change v.val = j.val ↔ v = j
          exact Subtype.ext_iff.symm
        simp [hEq]
      · have hNe (j : Side p b) : s x ≠ j.val := fun h => hx (h ▸ j.prop)
        simp [hNe]
    have hInt : (∑ j : Side p b, (tail j.val).dropLast.count (s x)) ≤ cap+1 := by
      by_cases hx : p (s x) = b
      · let v : Side p b := ⟨s x,hx⟩
        have hEq (j : Side p b) : (tail j.val).dropLast.count (s x) =
            @List.count (Side p b) (@instBEqOfDecidableEq _ (Classical.decEq _)) v
              (paths b j).dropLast := by
          rw [hTail b j,←List.map_dropLast]
          change List.countP (fun u : I => u == s x) ((paths b j).dropLast.map Subtype.val) =
            List.countP (fun u : Side p b => @BEq.beq _ (@instBEqOfDecidableEq _ (Classical.decEq _)) u v)
              (paths b j).dropLast
          rw [List.countP_map]
          apply List.countP_congr
          intro u _
          simp only [Function.comp_apply,beq_iff_eq]
          change u.val = v.val ↔ u = v
          exact Subtype.ext_iff.symm
        simpa only [hEq] using hLoad b v
      · have hZero (j : Side p b) : (tail j.val).dropLast.count (s x) = 0 := by
          rw [hTail b j,←List.map_dropLast]
          apply List.count_eq_zero_of_not_mem
          intro h
          obtain ⟨v,_,hv⟩ := List.mem_map.mp h
          exact hx (hv ▸ v.prop)
        simp [hZero]
    have hh := sum_le_sum (s := (univ : Finset (Side p b))) (fun j _ => hPer j)
    rw [sum_add_distrib] at hh
    exact hh.trans (by omega)

end OverfullWork.ChenShan.BiUniversalWalkPadding
