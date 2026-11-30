module

public import OverfullWork.ChenShanBiUniversalExpansion
public import OverfullWork.RealDirectedRobustHamilton
public import OverfullWork.DirectedRobustCycleFactor
public import OverfullWork.MergePathExpansion
public import OverfullWork.KuhnOsthusWindingIntervalGeometry

@[expose] public section

/-! The matching contraction used by Granet, Corollary 5.5.
First use Hall to find a directed perfect matching, then apply
the nonbipartite Hamilton theorem to its contraction. -/

namespace OverfullWork.ChenShan.BiUniversalWalkPadding
open Finset DirectedRobustExpansion
open scoped Classical
universe u
variable {I : Type u} [Fintype I]

omit [Fintype I] in
private def exchangeSides (p : I → Bool) (e : Side p false ≃ Side p true) : I → I :=
  fun x => if hx : p x = false then (e ⟨x,hx⟩).val
    else (e.symm ⟨x,by cases h : p x <;> simp_all⟩).val

omit [Fintype I] in
private theorem exchangeSides_false (p : I → Bool) (e : Side p false ≃ Side p true)
    (x : Side p false) : exchangeSides p e x.val = (e x).val := by
  simp [exchangeSides,x.prop]

omit [Fintype I] in
private theorem exchangeSides_true (p : I → Bool) (e : Side p false ≃ Side p true)
    (x : Side p true) : exchangeSides p e x.val = (e.symm x).val := by
  simp [exchangeSides,x.prop]

omit [Fintype I] in
private def exchangePerm (p : I → Bool) (e : Side p false ≃ Side p true) : Equiv.Perm I :=
  Function.Involutive.toPerm (f := exchangeSides p e) (by
    intro x
    cases h : p x
    · rw [exchangeSides_false p e ⟨x,h⟩,exchangeSides_true]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩)
    · rw [exchangeSides_true p e ⟨x,h⟩,exchangeSides_false]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩))

omit [Fintype I] in
private theorem exchangePerm_predecessor (p : I → Bool) (e : Side p false ≃ Side p true)
    (x : Side p false) : (exchangePerm p e).symm x.val = (e x).val :=
  exchangeSides_false p e x

omit [Fintype I] in
private theorem exchangePerm_crosses (p : I → Bool) (e : Side p false ≃ Side p true) :
    ∀ x, p (exchangePerm p e x) = !p x := by
  intro x
  change p (exchangeSides p e x) = !p x
  cases h : p x
  · rw [exchangeSides_false p e ⟨x,h⟩]
    exact (e ⟨x,h⟩).prop
  · rw [exchangeSides_true p e ⟨x,h⟩]
    exact (e.symm ⟨x,h⟩).prop

/-- In a balanced bipartite robust outexpander, Hall's theorem in a
reindexed side gives a perfect matching from the true side to the
false side. The initial side equivalence uses only the side orders. -/
theorem exists_perfect_matching_of_bipartite_expansion (R : Digraph I) (p : I → Bool)
    (r t : ℕ) (hr : 0 < r)
    (hBal : Fintype.card (Side p false) = Fintype.card (Side p true))
    (hCross : ∀ x y, R.Adj x y → p y = !p x)
    (hRob : BipartiteExpandsAt R p r t)
    (hIn : ∀ x, t < inDegree R x) (hOut : ∀ x, t ≤ outDegree R x) :
    ∃ e : Side p false ≃ Side p true, ∀ x, R.Adj (e x).val x.val := by
  let e₀ := Classical.choice (Fintype.card_eq.mp hBal)
  let s := exchangePerm p e₀
  have hs := exchangePerm_crosses p e₀
  obtain ⟨σ,hσ⟩ := exists_cycle_factor (shiftedSide R s p false) r t
    (shiftedSide_robust R s p r t hr hCross hs hRob false) hr
    (fun x => (shiftedSide_inDegree R s p false x hCross hs).symm ▸ hIn x.val)
    (fun x => (shiftedSide_outDegree R s p false x hCross hs).symm ▸ hOut (s.symm x.val))
  refine ⟨σ.symm.trans e₀,fun x => ?_⟩
  have he := hσ (σ.symm x)
  change R.Adj (s.symm (σ.symm x).val) (σ (σ.symm x)).val at he
  rw [σ.apply_symm_apply,exchangePerm_predecessor p e₀] at he
  exact he

/-- A directed Hamilton cycle in a balanced bipartite robust
outexpander. The ordinary robust Hamilton theorem is applied to the
matching contraction, which has one vertex per matching edge. -/
theorem exists_bipartite_hamilton_threshold (ν τ α : ℝ)
    (hν : 0 < ν) (hντ : ν ≤ τ) (hτα : 16*τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V) (p : V → Bool) (n : ℕ),
      N ≤ n → (∀ b, Fintype.card (Side p b) = n) →
      (∀ x y, D.Adj x y → p y = !p x) →
      BipartiteExpandsAt D p ⌈ν*(n:ℝ)⌉₊ ⌈τ*(n:ℝ)⌉₊ →
      (∀ x, α*(n:ℝ) ≤ (inDegree D x:ℝ)) →
      (∀ x, α*(n:ℝ) ≤ (outDegree D x:ℝ)) →
      HasSpanningCycle D.Adj := by
  have hτ : 0 < τ := hν.trans_le hντ
  obtain ⟨N,hHam⟩ := DirectedAbsorbingLadder.exists_hamilton_threshold.{u} ν τ α hν hντ hτα hα
  refine ⟨max N ⌈1/τ⌉₊,?_⟩
  intro V _ D p n hN hSides hCross hRob hIn hOut
  have hInv : 1/τ ≤ (n:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right N ⌈1/τ⌉₊).trans hN)
  have hSize : 1 ≤ τ*(n:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hτ).mp hInv
  have hn : (0:ℝ) < n := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hSize) hτ.le
  let r := ⌈ν*(n:ℝ)⌉₊
  let t := ⌈τ*(n:ℝ)⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (mul_pos hν hn)
  have hIn' (v : V) : t < inDegree D v := by
    have hαn := mul_le_mul_of_nonneg_right hτα hn.le
    have hCeil := Nat.ceil_lt_add_one (mul_nonneg hτ.le hn.le)
    exact_mod_cast (show (t:ℝ) < (inDegree D v:ℝ) by
      dsimp only [t]
      linarith only [hSize,hCeil,hαn,hIn v])
  have hOut' (v : V) : t ≤ outDegree D v := Nat.ceil_le.mpr (by
    have hh := mul_le_mul_of_nonneg_right hτα hn.le
    linarith only [hh,hOut v,hSize])
  obtain ⟨e,hMatch⟩ := exists_perfect_matching_of_bipartite_expansion D p r t hr
    ((hSides false).trans (hSides true).symm) hCross hRob hIn' hOut'
  let s := exchangePerm p e
  have hs := exchangePerm_crosses p e
  let H := shiftedSide D s p true
  have hR := shiftedSide_robust D s p r t hr hCross hs hRob true
  have hReal : IsRealRobust H ν τ := by
    refine real_of_integer_at_ceil_interval H r ν τ hτ.le ?_ ?_
    · simpa only [hSides] using hR
    · rw [hSides]; exact Nat.le_ceil _
  obtain ⟨T,z,hND,hAll,hHead,hChain⟩ := hHam H (by rw [hSides]; omega) hReal
    (fun x => by rw [hSides,shiftedSide_inDegree D s p true x hCross hs]; exact hIn x.val)
    (fun x => by rw [hSides,shiftedSide_outDegree D s p true x hCross hs]; exact hOut (s.symm x.val))
  let P (x : Side p true) : DirectedAbsorbingLadder.PathRequest D :=
    ⟨x.val,(e.symm x).val,[(e.symm x).val],
      ⟨List.IsChain.cons_cons (by simpa using hMatch (e.symm x)) (.singleton _),rfl⟩,
      by
        have hNe : x.val ≠ (e.symm x).val := by
          intro h
          have he := congrArg p h
          rw [x.prop,(e.symm x).prop] at he
          contradiction
        simpa using hNe⟩
  have hMem (v : V) (x : Side p true) :
      v ∈ (P x).vertices ↔ v = x.val ∨ v = (e.symm x).val := by
    simp [P,DirectedAbsorbingLadder.PathRequest.vertices]
  have hDis (x y : Side p true) (hxy : x ≠ y) : List.Disjoint (P x).vertices (P y).vertices := by
    intro v hv hw
    rcases (hMem v x).mp hv with h | h <;> rcases (hMem v y).mp hw with h' | h'
    · exact hxy (Subtype.ext (h.symm.trans h'))
    · have he := congrArg p (h.symm.trans h')
      rw [x.prop,(e.symm y).prop] at he
      contradiction
    · have he := congrArg p (h.symm.trans h')
      rw [(e.symm x).prop,y.prop] at he
      contradiction
    · exact hxy (e.symm.injective (Subtype.ext (h.symm.trans h')))
  have hCover (v : V) : ∃ x, v ∈ (P x).vertices := by
    cases hv : p v
    · exact ⟨e ⟨v,hv⟩,(hMem v _).mpr (Or.inr (congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)).symm)⟩
    · exact ⟨⟨v,hv⟩,(hMem v _).mpr (Or.inl rfl)⟩
  refine expand_auxiliary_merge_cycle_spanning D P hDis hCover ⟨T,z,hND,hAll,hHead,?_⟩
  apply hChain.imp
  intro x y hxy
  change D.Adj (s.symm x.val) y.val at hxy
  have he : s.symm x.val = (e.symm x).val := exchangeSides_true p e x
  rw [he] at hxy
  exact hxy

/-- Number a spanning cycle in successor order, including the wraparound
edge. These are the coordinates used by the expanded reduced walk. -/
theorem exists_spanning_cycle_order (R : Digraph I) (hCycle : HasSpanningCycle R.Adj) :
    ∃ e : Fin (Fintype.card I) ≃ I, ∀ i, R.Adj (e i) (e (finRotate (Fintype.card I) i)) := by
  obtain ⟨T,a,hND,hAll,hHead,hChain⟩ := hCycle
  cases T with
  | nil => simp at hHead
  | cons x L =>
    have hx : x = a := by simpa using hHead
    subst a
    let T := x :: L
    have hSurj : Function.Surjective T.get := by
      intro v
      obtain ⟨k,hk,hv⟩ := List.mem_iff_getElem.mp (hAll v)
      exact ⟨⟨k,hk⟩,hv⟩
    let b : Fin T.length ≃ I := Equiv.ofBijective T.get ⟨hND.injective_get,hSurj⟩
    have hCard : T.length = Fintype.card I := (Fintype.card_fin _).symm.trans (Fintype.card_congr b)
    have hArc (i : Fin T.length) : R.Adj (b i) (b (finRotate T.length i)) := by
      have hBound : i.val + 1 < (T ++ [x]).length := by simp only [List.length_append,List.length_singleton]; omega
      have he := List.isChain_iff_getElem.mp hChain i.val hBound
      change R.Adj (T ++ [x])[i.val] (T ++ [x])[i.val+1] at he
      rw [List.getElem_append_left i.isLt] at he
      by_cases hi : i.val+1 < T.length
      · have hNext : finRotate T.length i = ⟨i.val+1,hi⟩ := by
          apply Fin.ext
          rw [finRotate_val_modulo,Nat.mod_eq_of_lt hi]
        rw [hNext]
        rw [List.getElem_append_left hi] at he
        exact he
      · have hLast : i.val+1 = T.length := by omega
        have hNext : finRotate T.length i = ⟨0,by simp [T]⟩ := by
          apply Fin.ext
          rw [finRotate_val_modulo,hLast,Nat.mod_self]
        rw [hNext]
        simp only [List.getElem_append_right hLast.ge,Nat.sub_eq_zero_of_le hLast.le,List.getElem_cons_zero] at he
        exact he
    refine ⟨(finCongr hCard.symm).trans b,?_⟩
    intro i
    have hRot : finCongr hCard.symm (finRotate (Fintype.card I) i) =
        finRotate T.length (finCongr hCard.symm i) := by
      apply Fin.ext
      simp only [finCongr_apply,Fin.val_cast,finRotate_val_modulo,hCard]
    simpa only [Equiv.trans_apply,hRot] using hArc (finCongr hCard.symm i)

end OverfullWork.ChenShan.BiUniversalWalkPadding
