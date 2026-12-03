module

public import OverfullWork.ChenShanFanZhangThreeClassCertificate

@[expose] public section

namespace OverfullWork.ChenShan.ThreeClassCertificate

open Finset ShannonColouring

def CopySpec.orderKey (s : CopySpec) : ℕ :=
  16 * s.first.val + 4 * s.second.val + 2 * s.markFirst.toNat + s.markSecond.toNat

/-- An order-independent representation of the copies, retaining both marks. -/
def sortedCopies (p : Profile) : List CopySpec :=
  (p.map CopySpec.normalize).mergeSort (fun a b => decide (a.orderKey ≤ b.orderKey))

private theorem copyCounts_eq_countP (p : Profile) (s : CopySpec) :
    copyCounts p s = (p.map CopySpec.normalize).countP (fun t => decide (t = s)) := by
  have hFin : (List.finRange p.length).toFinset = (univ : Finset (Fin p.length)) := by
    ext e
    simp
  unfold copyCounts
  rw [← hFin,(List.nodup_finRange _).card_eq_countP,List.countP_map]
  have hMap : (List.finRange p.length).map p.get = p := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_get]
  calc
    _ = (((List.finRange p.length).map p.get).map CopySpec.normalize).countP (fun t => decide (t = s)) := by
      rw [List.countP_map,List.countP_map]
      rfl
    _ = _ := by rw [List.countP_map,hMap]

theorem copyCounts_eq_of_sortedCopies_eq (p q : Profile)
    (h : sortedCopies p = sortedCopies q) : ∀ s, copyCounts p s = copyCounts q s := by
  have hp : List.Perm (sortedCopies p) (p.map CopySpec.normalize) := List.mergeSort_perm _ _
  have hq : List.Perm (sortedCopies q) (q.map CopySpec.normalize) := List.mergeSort_perm _ _
  intro s
  rw [copyCounts_eq_countP,copyCounts_eq_countP]
  exact (hp.symm.trans (h.symm ▸ hq)).countP_eq _

def CopySpec.rename (π : Equiv.Perm (Fin 4)) (s : CopySpec) : CopySpec :=
  ⟨π s.first,π s.second,s.markFirst,s.markSecond⟩

def renameProfile (π : Equiv.Perm (Fin 4)) (p : Profile) : Profile :=
  p.map (CopySpec.rename π)

theorem decomposition_of_renameProfile (π : Equiv.Perm (Fin 4)) (p : Profile)
    (hD : HasCompatibleCircuitDecomposition (ends p) (label p) univ) :
    HasCompatibleCircuitDecomposition (ends (renameProfile π p)) (label (renameProfile π p)) univ := by
  let q := renameProfile π p
  let σ : Fin p.length ≃ Fin q.length := finCongr (by simp [q,renameProfile])
  let φ : Fin p.length ≃ ↥(univ : Finset (Fin q.length)) :=
    ⟨fun e => ⟨σ e,mem_univ _⟩,fun e => σ.symm e.val,
      fun e => σ.symm_apply_apply e,fun e => Subtype.ext (σ.apply_symm_apply e.val)⟩
  have hGet (e : Fin p.length) : q.get (σ e) = (p.get e).rename π := by
    change (p.map (CopySpec.rename π))[e.val] = _
    simp
  refine compatible_decomposition_of_copy_coordinates (ends p) (label p)
    (ends q) (label q) univ π φ (fun e => Or.inl ?_) ?_ hD
  · change ends q (σ e) = _
    simp only [ends,hGet,CopySpec.rename]
  · intro v e f _ _ he
    have hMarks (a : Fin p.length) : marked q (π v) (σ a) = marked p v a := by
      simp only [marked,hGet,CopySpec.rename]
      have h (w : Fin 4) : (π v == π w) = (v == w) :=
        Bool.eq_iff_iff.mpr (by simp)
      rw [h,h]
    change label q (π v) (σ e) = label q (π v) (σ f) at he
    unfold label at he ⊢
    rw [hMarks,hMarks] at he
    by_cases hm : marked p v e = true <;> by_cases hn : marked p v f = true
    · simp [hm,hn]
    · simp [hm,hn] at he
    · simp [hm,hn] at he
    · have hf := σ.injective (Option.some.inj (by simpa only [ite_eq_right hm,ite_eq_right hn] using he))
      subst f
      rfl

/-- The swaps enumerate coordinate systems by fixing one vertex at a time. -/
def vertexPermutations : List (Equiv.Perm (Fin 4)) := do
  let a ← List.finRange 4
  let b ← (List.finRange 4).filter (fun b => b != 0)
  let c ← ([2,3] : List (Fin 4))
  pure ((Equiv.swap 2 c).trans ((Equiv.swap 1 b).trans (Equiv.swap 0 a)))

def catalogueKeys : List (List CopySpec) :=
  catalogue.flatMap (fun t => vertexPermutations.map (fun π => sortedCopies (renameProfile π t.profile)))

/-- The catalogue key at a specified witness and vertex permutation. -/
def catalogueKeyAt (i : Fin catalogue.length) (j : Fin vertexPermutations.length) : Profile :=
  sortedCopies (renameProfile (vertexPermutations.get j) (catalogue.get i).profile)

theorem catalogueKeyAt_mem (i : Fin catalogue.length) (j : Fin vertexPermutations.length) :
    catalogueKeyAt i j ∈ catalogueKeys := by
  refine List.mem_flatMap.mpr ⟨catalogue.get i,List.get_mem _ _,?_⟩
  exact List.mem_map.mpr ⟨vertexPermutations.get j,List.get_mem _ _,rfl⟩

/-- A local list of witnesses can be used for a finite check. -/
theorem mem_catalogueKeys_of_local_check (localKeys candidates : List Profile)
    (hKeys : ∀ p ∈ localKeys, p ∈ catalogueKeys)
    (hCheck : candidates.all (fun p => localKeys.any (fun q => decide (p = q))) = true) :
    ∀ p ∈ candidates, p ∈ catalogueKeys := by
  intro p hp
  obtain ⟨q,hq,heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCheck p hp)
  exact of_decide_eq_true heq ▸ hKeys q hq

def catalogueMatches (p : Profile) : Bool :=
  catalogueKeys.any (fun k => decide (k = sortedCopies p))

/-- The executable check just compares the sorted copies with the
relabelings of the verified witnesses. -/
theorem decomposition_of_catalogueMatches (p : Profile) (h : catalogueMatches p = true) :
    HasCompatibleCircuitDecomposition (ends p) (label p) univ := by
  obtain ⟨K,hK,hEq⟩ := List.any_eq_true.mp h
  obtain ⟨t,ht,hK⟩ := List.mem_flatMap.mp hK
  obtain ⟨π,_,rfl⟩ := List.mem_map.mp hK
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
  exact decomposition_of_copyCounts_eq _ _ (copyCounts_eq_of_sortedCopies_eq _ _ (of_decide_eq_true hEq))
    (decomposition_of_renameProfile π t.profile (hi ▸ catalogue_decomposition i))

end OverfullWork.ChenShan.ThreeClassCertificate
