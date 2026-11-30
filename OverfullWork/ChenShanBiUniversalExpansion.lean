module

public import OverfullWork.ChenShanBiUniversalRouting
import Mathlib.Tactic

@[expose] public section

namespace OverfullWork.ChenShan.BiUniversalWalkPadding

open Finset DirectedRobustExpansion
open scoped Classical

variable {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem predecessor_part (s : Equiv.Perm I) (p : I → Bool)
    (hp : ∀ x, p (s x) = !p x) (x : I) : p (s.symm x) = !p x := by
  have h := hp (s.symm x)
  rw [s.apply_symm_apply] at h
  simp only [h,Bool.not_not]

omit [Fintype I] in
/-- Identify the opposite side of the reduced graph with the given
side using the predecessor on the Hamilton cycle. -/
private def predecessorSide (s : Equiv.Perm I) (p : I → Bool)
    (hp : ∀ x, p (s x) = !p x) (b : Bool) : Side p b ≃ Side p (!b) where
  toFun u := ⟨s.symm u.val, (predecessor_part s p hp u.val).trans (congrArg Bool.not u.prop)⟩
  invFun u := ⟨s u.val, (hp u.val).trans (by simp [u.prop])⟩
  left_inv u := Subtype.ext (s.apply_symm_apply u.val)
  right_inv u := Subtype.ext (s.symm_apply_apply u.val)

private def sourceEmbedding (s : Equiv.Perm I) (p : I → Bool) (b : Bool) : Side p b ↪ I :=
  (Function.Embedding.subtype _).trans s.symm.toEmbedding

omit [Fintype I] in
private theorem mem_map_source (s : Equiv.Perm I) (p : I → Bool) (b : Bool)
    (S : Finset (Side p b)) (u : I) :
    u ∈ S.map (sourceEmbedding s p b) ↔ ∃ v ∈ S, s.symm v.val = u := by
  simp only [mem_map]
  rfl

omit [Fintype I] in
private theorem indegree_map (R : Digraph I) (s : Equiv.Perm I)
    (p : I → Bool) (b : Bool) (S : Finset (Side p b)) (u : Side p b) :
    inNeighbours (shiftedSide R s p b) S u =
      inNeighbours R (S.map (sourceEmbedding s p b)) u.val := by
  unfold inNeighbours
  rw [filter_map,card_map]
  rfl

theorem shiftedSide_outDegree (R : Digraph I) (s : Equiv.Perm I)
    (p : I → Bool) (b : Bool) (u : Side p b)
    (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hp : ∀ x, p (s x) = !p x) :
    outDegree (shiftedSide R s p b) u = outDegree R (s.symm u.val) := by
  unfold outDegree
  let emb : Side p b ↪ I := Function.Embedding.subtype _
  have hEq : ((univ : Finset (Side p b)).filter (fun v =>
      (shiftedSide R s p b).Adj u v)).map emb =
      (univ : Finset I).filter (fun v => R.Adj (s.symm u.val) v) := by
    ext v
    simp only [mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hv
      have hvb := hBip _ _ hv
      rw [predecessor_part s p hp,Bool.not_not,u.prop] at hvb
      exact ⟨⟨v,hvb⟩,hv,rfl⟩
  rw [←hEq,card_map]

theorem shiftedSide_inDegree (R : Digraph I) (s : Equiv.Perm I)
    (p : I → Bool) (b : Bool) (u : Side p b)
    (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hp : ∀ x, p (s x) = !p x) :
    inDegree (shiftedSide R s p b) u = inDegree R u.val := by
  unfold inDegree
  rw [indegree_map]
  unfold inNeighbours
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  have hSide := hBip _ _ hv
  rw [u.prop] at hSide
  rw [mem_map_source]
  exact ⟨⟨s v,(hp v).trans hSide.symm⟩,mem_univ _,s.symm_apply_apply v⟩

/-- Directional robust out-expansion with the cutoff measured in the
source side. Since the radius is positive, every robust neighbour of
a source set lies on the opposite side. -/
def BipartiteExpandsAt (R : Digraph I) (p : I → Bool) (r t : ℕ) : Prop :=
  ∀ (b : Bool) (S : Finset I), (∀ x ∈ S, p x = b) →
    t ≤ S.card → S.card + t ≤ Fintype.card (Side p b) →
    S.card + r ≤ (neighbourhood R r S).card

/-- Transport bipartite robust expansion through the Hamilton
predecessor to the two shifted route digraphs. -/
theorem shiftedSide_robust (R : Digraph I) (s : Equiv.Perm I) (p : I → Bool)
    (r t : ℕ) (hr : 0 < r) (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hp : ∀ x, p (s x) = !p x) (hRobust : BipartiteExpandsAt R p r t) (b : Bool) :
    IsRobustAt (shiftedSide R s p b) r t := by
  intro S hLo hHi
  let T := S.map (sourceEmbedding s p b)
  have ht : ∀ x ∈ T, p x = !b := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := (mem_map_source s p b S x).mp hx
    rw [predecessor_part s p hp,v.prop]
  have hCard : Fintype.card (Side p b) = Fintype.card (Side p (!b)) :=
    Fintype.card_congr (predecessorSide s p hp b)
  have hTCard : T.card = S.card := card_map _
  have hGrow := hRobust (!b) T ht (by rwa [hTCard]) (by rwa [hTCard,←hCard])
  have hMap : (neighbourhood (shiftedSide R s p b) r S).map (Function.Embedding.subtype _) =
      neighbourhood R r T := by
    ext v
    simp only [neighbourhood,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rwa [indegree_map] at hu
    · intro hv
      have hPos : 0 < (T.filter (fun x => R.Adj x v)).card :=
        hr.trans_le hv
      obtain ⟨u,hu⟩ := card_pos.mp hPos
      obtain ⟨huT,huv⟩ := mem_filter.mp hu
      have hvb := hBip _ _ huv
      rw [ht u huT,Bool.not_not] at hvb
      refine ⟨⟨v,hvb⟩,?_,rfl⟩
      rwa [indegree_map]
  rwa [hTCard,←hMap,card_map] at hGrow

/-- Route all chord demands under explicit finite bipartite
expansion and semidegree budgets. -/
theorem exists_bi_chord_routes_of_bipartite_expansion
    (R : Digraph I) (s : Equiv.Perm I) (p : I → Bool)
    (hp : ∀ j, p (s j) = !p j) (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (r g t cap budget k : ℕ) (hg : 0 < g) (hBudget : budget + g ≤ r)
    (hRobust : BipartiteExpandsAt R p r t)
    (hOut : ∀ v, t+budget ≤ outDegree R v) (hIn : ∀ v, t ≤ inDegree R v)
    (hLength : ∀ b, Fintype.card (Side p b)/g+3 ≤ k)
    (hMass : ∀ b, Fintype.card (Side p b)*k < cap*(budget+1)) :
    ∃ tail : I → List I,
      (∀ j, DirectedListRoutes.Route (reindexSources R s.symm) j (s (s j)) (tail j) ∧
        (j :: tail j).Nodup ∧ (tail j).length ≤ k) ∧
      ∀ b x, (∑ j : I, if p j = b then (chordSources s j (tail j)).count x else 0) ≤ cap+2 := by
  have hr : 0 < r := by omega
  have hSquare (j : I) : p (s (s j)) = p j := by rw [hp,hp,Bool.not_not]
  refine exists_bi_chord_routes_of_shifted_expansion R s p hSquare
    r g t cap budget k hg hBudget (shiftedSide_robust R s p r t hr hBip hp hRobust) ?_ ?_
    hLength hMass
  · intro b v
    rw [shiftedSide_outDegree R s p b v hBip hp]
    exact hOut _
  · intro b v
    rw [shiftedSide_inDegree R s p b v hBip hp]
    exact hIn _

/-- Integer budgets at the parameter threshold of Granet's Lemma 7.2
with the robust radius expressed as a fraction of the side order. -/
theorem bi_routing_budgets (n r L : ℕ) (hr : 0 < r) (hSmall : 6*r ≤ n)
    (hScale : 36*n*n ≤ (2*L)*r*r) :
    let z := r/3
    let g := r-z
    let k := n/g+3
    0 < g ∧ z+g ≤ r ∧ n*k < (L-3)*(z+1) ∧ 4*k*k ≤ 2*L ∧ 3 ≤ L := by
  dsimp only
  let z := r/3
  let g := r-z
  let q := n/g
  let k := q+3
  change 0 < g ∧ z+g ≤ r ∧ n*k < (L-3)*(z+1) ∧ 4*k*k ≤ 2*L ∧ 3 ≤ L
  have hz : 3*z ≤ r ∧ r < 3*(z+1) := by dsimp [z]; omega
  have hg : 0 < g ∧ z+g = r ∧ 2*r ≤ 3*g := by dsimp [g]; omega
  have hq : q*g ≤ n := Nat.div_mul_le_self n g
  have hLen : r*k ≤ 2*n := by
    have h₁ := Nat.mul_le_mul_right q hg.2.2
    dsimp [k]
    nlinarith only [h₁,hq,hSmall]
  have hNr : r ≤ n := by omega
  have hn : 0 < n := hr.trans_le hNr
  have hL : 6 ≤ L := by
    by_contra! h
    have hSq := Nat.mul_le_mul hNr hNr
    have hMul := Nat.mul_le_mul_right (r*r) (show L ≤ 5 by omega)
    nlinarith only [hSq,hMul,hScale,show 0 < n*n from Nat.mul_pos hn hn]
  have hMass : n*k < (L-3)*(z+1) := by
    by_contra! h
    have h₁ := Nat.mul_le_mul h (le_refl r)
    have h₂ := Nat.mul_le_mul_left n hLen
    have h₃ := Nat.mul_le_mul (show L ≤ 2*(L-3) by omega) hz.2.le
    have h₄ := Nat.mul_le_mul_right r h₃
    nlinarith only [h₁,h₂,h₄,hScale,show 0 < n*n from Nat.mul_pos hn hn]
  have hSqrt : 4*k*k ≤ 2*L := by
    have hSq := Nat.mul_le_mul hLen hLen
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (r*r) h.le
    nlinarith only [hSq,h₁,hScale,show 0 < n*n from Nat.mul_pos hn hn]
  exact ⟨hg.1,hg.2.1.le,hMass,hSqrt,by omega⟩

/-- Construct the routes and the exact bi-universal walk from finite
bipartite robust expansion. The bound `4 * length^2 ≤ 2 * L` is
(BU2) for parameter `2 * L`. -/
theorem exists_bi_universal_walk_of_bipartite_expansion
    (R : Digraph I) (s : Equiv.Perm I) (root : I) (p : I → Bool) (n r t L : ℕ)
    (hp : ∀ x, p (s x) = !p x) (hBip : ∀ x y, R.Adj x y → p y = !p x)
    (hs : ∀ x, R.Adj x (s x)) (hCycle : ∀ x, s.SameCycle root x)
    (hSize : ∀ b, Fintype.card (Side p b) = n)
    (hr : 0 < r) (hSmall : 6*r ≤ n) (hScale : 36*n*n ≤ (2*L)*r*r)
    (hRobust : BipartiteExpandsAt R p r t)
    (hOut : ∀ v, t+r/3 ≤ outDegree R v) (hIn : ∀ v, t ≤ inDegree R v) :
    ∃ tail : I → List I,
      (∀ j, DirectedListRoutes.Route (reindexSources R s.symm) j (s (s j)) (tail j) ∧
        (j :: tail j).Nodup ∧ 4*(tail j).length*(tail j).length ≤ 2*L) ∧
      ∃ (pad : Bool → I → ℕ),
        let E := (Bool × I) ⊕ (ChordPositions tail ⊕ Padding pad)
        ∃ (a b : E → I) (part : E → Bool) (ρ : Equiv.Perm E),
          (∀ e, ρ.SameCycle (Sum.inl (false,root)) e) ∧
          (∀ e, a (ρ e) = b e ∧ R.Adj (a e) (b e)) ∧
          (∀ e : ChordPositions tail, a (Sum.inr (Sum.inl e)) = chordSource s tail e ∧
            b (Sum.inr (Sum.inl e)) = chordTarget tail e ∧ part (Sum.inr (Sum.inl e)) = p e.1) ∧
          (∀ e, (¬ ∃ c : ChordPositions tail, Sum.inr (Sum.inl c) = e) → b e = s (a e)) ∧
          ∀ bit x, partDegree a part bit x = L ∧ partDegree b part bit x = L := by
  obtain ⟨hg,hBudget,hMass,hSqrt,hL⟩ := bi_routing_budgets n r L hr hSmall hScale
  obtain ⟨tail,hRoute,hCap⟩ := exists_bi_chord_routes_of_bipartite_expansion R s p hp hBip
    r (r-r/3) t (L-3) (r/3) (n/(r-r/3)+3) hg hBudget hRobust hOut hIn
    (fun b => by rw [hSize]) (fun b => by rw [hSize]; exact hMass)
  refine ⟨tail,fun j => ⟨(hRoute j).1,(hRoute j).2.1,?_⟩,?_⟩
  · have hj := (hRoute j).2.2
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hj) hj).trans hSqrt
  · have hSquare (j : I) : p (s (s j)) = p j := by rw [hp,hp,Bool.not_not]
    exact exists_walk_of_bi_chord_routes R s root L tail p hSquare hs hCycle
      (fun j => (hRoute j).1) (fun b x => (hCap b x).trans_lt (by omega))

end OverfullWork.ChenShan.BiUniversalWalkPadding
